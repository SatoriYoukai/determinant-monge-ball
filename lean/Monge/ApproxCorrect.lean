import Monge.Phase

/-! Correct small marginal errors while retaining strict positivity. -/

open Filter MeasureTheory
open scoped Topology

namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)}

/-- Correct a uniformly positive sequence in the tail and use the original feasible
density on the remaining finite prefix. The corrections vanish in the uniform norm. -/
theorem correct_approximation (L : FrameLaw d G σ) [NeZero d] (hc : L.correctable)
    (f : C(G, ℝ)) (hf : L.feasible f) (a : ℕ → C(G, ℝ))
    (hpos : ∃ b : ℝ, 0 < b ∧ ∀ n g, b ≤ a n g)
    (herr : Tendsto (fun n => fun i => L.avg i (a n - f)) atTop (𝓝 0)) :
    ∃ w : ℕ → C(G, ℝ), (∀ n, L.feasible (w n)) ∧
      Tendsto (fun n => w n - a n) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := hc
  obtain ⟨b, hb, ha⟩ := hpos
  choose v havg hbound using fun n => hK (a n - f)
  have hv : Tendsto v atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    simpa only [norm_zero, mul_zero] using herr.norm.const_mul K
  have hsmall : ∀ᶠ n in atTop, ‖v n‖ < b :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually (gt_mem_nhds hb)
  refine ⟨fun n => if ‖v n‖ < b then a n - v n else f, ?_, ?_⟩
  · intro n
    change L.feasible (if ‖v n‖ < b then a n - v n else f)
    split_ifs with hn
    · constructor
      · intro g
        rw [ContinuousMap.sub_apply, sub_pos]
        have hvg : v n g ≤ ‖v n‖ := (le_abs_self (v n g)).trans ((v n).norm_coe_le_norm g)
        exact hvg.trans_lt (hn.trans_le (ha n g))
      · intro i
        rw [map_sub, havg n i, map_sub, sub_sub_cancel, hf.2 i]
    · exact hf
  · have hneg : Tendsto (fun n => -v n) atTop (𝓝 0) := by
      simpa only [neg_zero] using hv.neg
    refine hneg.congr' ?_
    filter_upwards [hsmall] with n hn
    rw [if_pos hn]
    abel

/-- A uniformly vanishing perturbation of densities preserves convergence against
every continuous test function. -/
theorem weak_shift (L : FrameLaw d G σ) (f : C(G, ℝ)) (a w : ℕ → C(G, ℝ))
    (hw : Tendsto (fun n => w n - a n) atTop (𝓝 0))
    (ha : ∀ h : C(G, ℝ), Tendsto (fun n => ∫ g, h g * a n g ∂L.m) atTop
      (𝓝 (∫ g, h g * f g ∂L.m))) :
    ∀ h : C(G, ℝ), Tendsto (fun n => ∫ g, h g * w n g ∂L.m) atTop
      (𝓝 (∫ g, h g * f g ∂L.m)) := by
  intro h
  have hint (u : C(G, ℝ)) : Integrable (fun g => h g * u g) L.m :=
    (h.continuous.mul u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht : Tendsto (fun n => ‖h‖ * ‖w n - a n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hw.norm.const_mul ‖h‖
  have hdiff : Tendsto (fun n =>
      (∫ g, h g * w n g ∂L.m) - ∫ g, h g * a n g ∂L.m) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ ht
    intro n
    rw [← integral_sub (hint (w n)) (hint (a n))]
    have hx : ∀ᵐ g ∂L.m, ‖h g * w n g - h g * a n g‖ ≤ ‖h‖ * ‖w n - a n‖ := by
      filter_upwards with g
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (h.norm_coe_le_norm g) ((w n - a n).norm_coe_le_norm g)
        (norm_nonneg _) (norm_nonneg _)
    simpa using norm_integral_le_of_norm_le_const hx
  simpa only [sub_add_cancel, zero_add] using hdiff.add (ha h)

end Monge.FrameLaw
