import Monge.ApproxLoss
import Monge.ApproxCorrect
import Monge.Cutoff

/-! Oscillatory approximation with exact marginals. -/

open Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Monge.FrameLaw
variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [NeZero d]

/-- A fixed oscillatory amplitude gives a weakly converging sequence of samples. -/
private theorem sample_weak (u : S d) (K : C(G × CircleOne, ℝ)) (f : C(G, ℝ))
    (hmean : ∀ g, (∫ t, K (g, t) ∂dt) = f g)
    (he : ∀ J : C(G × CircleOne, ℝ),
      Tendsto (fun n => ∫ g, J (g, phase u n (L.p 0 g)) ∂L.m)
        atTop (𝓝 (∫ g, ∫ t, J (g, t) ∂dt ∂L.m))) (h : C(G, ℝ)) :
    Tendsto (fun n => ∫ g, h g * L.samplePhase u K n g ∂L.m)
      atTop (𝓝 (∫ g, h g * f g ∂L.m)) := by
  let J : C(G × CircleOne, ℝ) := ⟨fun z => h z.1 * K z, by fun_prop⟩
  have hj (g : G) : (∫ t, J (g, t) ∂dt) = h g * f g := by
    change (∫ t, h g * K (g, t) ∂dt) = _
    rw [integral_const_mul, hmean]
  have ht := he J
  simp_rw [hj] at ht
  exact ht

/-- The first marginal is exact, and all other marginal errors tend uniformly to zero. -/
private theorem sample_marginals (u : S d) (K : C(G × CircleOne, ℝ)) (f : C(G, ℝ))
    (hmean : ∀ g, (∫ t, K (g, t) ∂dt) = f g)
    (hfirst : ∀ n, L.avg 0 (L.samplePhase u K n) = L.avg 0 f)
    (he : ∀ (i : Fin d), i ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y,
        |(∫ g, K (g, phase u n (L.p 0 g)) ∂L.k i y) -
          (∫ g, ∫ t, K (g, t) ∂dt ∂L.k i y)| < ε) :
    Tendsto (fun n => fun i => L.avg i (L.samplePhase u K n - f)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  change Tendsto (fun n => L.avg i (L.samplePhase u K n - f)) atTop (𝓝 0)
  by_cases hi : i = 0
  · subst i
    simp only [map_sub, hfirst, sub_self]
    exact tendsto_const_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he i hi ε hε] with n hn
  rw [dist_zero_right]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun y => ?_
  rw [map_sub, ContinuousMap.sub_apply, Real.norm_eq_abs, L.avg_apply, L.avg_apply]
  have hy := hn y
  simp_rw [hmean] at hy
  exact hy

/-- Densities admitting arbitrarily accurate deterministic predictors are weakly dense. -/
theorem approximable_of_law [IsProbabilityMeasure σ]
    (he : L.oscillates) (hp : L.predictable) (hc : L.correctable) : L.approximable := by
  intro f hf ε hε
  obtain ⟨u, hu, hos, hcond⟩ := he
  obtain ⟨χ, hχ, hχ', hz, hsmall⟩ := exists_phase_cutoff u hu (ε / 8) (by positivity)
  obtain ⟨H, P, hH, hm, hb, hP, herr⟩ := hp f hf (ε / 4) (by positivity)
  let K := L.blend f χ H
  let a := L.samplePhase u K
  have hmean : ∀ g, (∫ t, K (g, t) ∂dt) = f g := L.blend_mean f χ H hm
  have hstat : ∀ g, ⟪(L.p 0 g : E d), (u : E d)⟫ = 0 → ∀ t, K (g, t) = K (g, 0) := by
    intro g hg t
    simp [K, blend, hz _ hg]
  have havg := L.sample_marginals u K f hmean (L.blend_first f hf χ H hb u)
    (fun i hi => hcond i hi K hstat)
  obtain ⟨w, hw, hclose⟩ := L.correct_approximation hc f hf a
    (L.blend_lower f hf χ hχ hχ' H hH u) havg
  refine ⟨w, hw, L.weak_shift f a w hclose (L.sample_weak u K f hmean hos), ?_⟩
  have hloss : ∀ᶠ n in atTop,
      (∫ g, L.samplePhase u (L.lossTest H P) n g ∂L.m) < ε / 2 :=
    (hos (L.lossTest H P)).eventually (gt_mem_nhds (herr.trans (by linarith)))
  have hnear : ∀ᶠ n in atTop, ‖w n - a n‖ < ε / 8 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hclose).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hloss, hnear] with n hn hn'
  refine ⟨predictPhase u P n, (L.loss_bound f hf χ hχ' H hH P hP u n (w n)).trans_lt ?_⟩
  change (∫ g, L.samplePhase u (L.lossTest H P) n g ∂L.m) +
    2 * (∫ x, 1 - χ x ∂σ) + 2 * ‖w n - a n‖ < ε
  linarith only [hn, hsmall, hn']

end Monge.FrameLaw
