import Monge.Phase
import Monge.LawTools

/-! A positive phase-dependent density which is stationary on the exceptional equator. -/

open Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Monge.FrameLaw
variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [NeZero d]

def phaseMap (u : S d) (n : ℕ) : C(S d, CircleOne) :=
  ⟨phase u n, (AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_const.mul (continuous_subtype_val.inner continuous_const))⟩

def samplePhase (u : S d) (H : C(G × CircleOne, ℝ)) (n : ℕ) : C(G, ℝ) :=
  ⟨fun g => H (g, phase u n (L.p 0 g)),
    H.continuous.comp (continuous_id.prodMk
      ((phaseMap u n).continuous.comp (L.p 0).continuous))⟩

def blend (f : C(G, ℝ)) (χ : C(S d, ℝ)) (H : C(G × CircleOne, ℝ)) :
    C(G × CircleOne, ℝ) :=
  ⟨fun z => f z.1 * (1 - χ (L.p 0 z.1)) + χ (L.p 0 z.1) * H z, by fun_prop⟩

theorem blend_mean (f : C(G, ℝ)) (χ : C(S d, ℝ)) (H : C(G × CircleOne, ℝ))
    (hm : ∀ g, (∫ t, H (g, t) ∂dt) = f g) (g : G) :
    (∫ t, L.blend f χ H (g, t) ∂dt) = f g := by
  have hi : Integrable (fun t => H (g, t)) dt :=
    integrableOn_univ.mp ((H.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_compact isCompact_univ)
  change (∫ t, f g * (1 - χ (L.p 0 g)) + χ (L.p 0 g) * H (g, t) ∂dt) = _
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul (χ (L.p 0 g)), hm]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem blend_first (f : C(G, ℝ)) (hf : L.feasible f) (χ : C(S d, ℝ))
    (H : C(G × CircleOne, ℝ)) (hb : ∀ x t, (∫ g, H (g, t) ∂L.k 0 x) = 1)
    (u : S d) (n : ℕ) :
    L.avg 0 (L.samplePhase u (L.blend f χ H) n) = L.avg 0 f := by
  ext x
  let t := phase u n x
  have hi : Integrable f (L.k 0 x) :=
    integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)
  have hj : Integrable (fun g => H (g, t)) (L.k 0 x) :=
    integrableOn_univ.mp ((H.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      |>.integrableOn_compact isCompact_univ)
  rw [L.avg_apply]
  calc
    _ = ∫ g, f g * (1 - χ x) + χ x * H (g, t) ∂L.k 0 x := by
      apply integral_congr_ae
      filter_upwards [L.fiber 0 x] with g hg
      change f g * (1 - χ (L.p 0 g)) + χ (L.p 0 g) * H (g, phase u n (L.p 0 g)) = _
      rw [hg]
    _ = _ := by
      rw [integral_add (hi.mul_const _) (hj.const_mul _), integral_mul_const, integral_const_mul,
        hb, ← L.avg_apply, hf.2]
      simp

theorem blend_lower (f : C(G, ℝ)) (hf : L.feasible f) (χ : C(S d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hχ' : ∀ x, χ x < 1) (H : C(G × CircleOne, ℝ))
    (hH : ∀ z, 0 ≤ H z) (u : S d) :
    ∃ b : ℝ, 0 < b ∧ ∀ n g, b ≤ L.samplePhase u (L.blend f χ H) n g := by
  have hne : Nonempty G := nonempty_of_isProbabilityMeasure L.m
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set
    (G × CircleOne)).Nonempty) (L.blend f χ H).continuous.continuousOn
  refine ⟨L.blend f χ H z, ?_, fun n g => hz (show (g, phase u n (L.p 0 g)) ∈ univ
    from mem_univ _)⟩
  exact add_pos_of_pos_of_nonneg (mul_pos (hf.1 _) (sub_pos.mpr (hχ' _)))
    (mul_nonneg (hχ _) (hH _))

end Monge.FrameLaw
