import Monge.Basic

open MeasureTheory
open scoped RealInnerProductSpace

namespace Monge

/-- Almost every offset has a nonzero component perpendicular to a fixed unit vector. -/
theorem coord_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (x : V) (hx : ‖x‖ = 1) :
    ∀ᵐ a : V ∂volume, ∃ k c : ℝ, 0 < k ∧ ∀ t : ℝ,
      ⟪x, t • x + a⟫ / ‖t • x + a‖ = (t + c) / Real.sqrt ((t + c) ^ 2 + k) := by
  have hx₀ : x ≠ 0 := by
    intro h
    simp [h] at hx
  let L : Submodule ℝ V := Submodule.span ℝ {x}
  have hL : L ≠ ⊤ := by
    intro h
    have hr : Module.finrank ℝ L = 1 := finrank_span_singleton hx₀
    rw [h, finrank_top] at hr
    omega
  have hae : ∀ᵐ a : V ∂volume, a ∉ L := by
    rw [ae_iff]
    simpa only [not_not, SetLike.setOfPred_mem_eq] using Measure.addHaar_submodule volume L hL
  filter_upwards [hae] with a ha
  let c : ℝ := ⟪x, a⟫
  let b : V := a - c • x
  have hb₀ : b ≠ 0 := by
    intro h
    exact ha (Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp h).symm⟩)
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hb : ⟪x, b⟫ = 0 := by
    simp only [b, inner_sub_right, real_inner_smul_right, hxx, mul_one, c, sub_self]
  refine ⟨‖b‖ ^ 2, c, sq_pos_of_pos (norm_pos_iff.mpr hb₀), fun t => ?_⟩
  have hdecomp : t • x + a = (t + c) • x + b := by
    rw [add_smul]
    unfold b
    abel
  have horth : ⟪(t + c) • x, b⟫ = 0 := by rw [real_inner_smul_left, hb, mul_zero]
  have hsq : ‖t • x + a‖ ^ 2 = (t + c) ^ 2 + ‖b‖ ^ 2 := by
    calc
      ‖t • x + a‖ ^ 2 = ‖(t + c) • x‖ ^ 2 + ‖b‖ ^ 2 := by
        rw [hdecomp]
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
      _ = _ := by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖t • x + a‖ = Real.sqrt ((t + c) ^ 2 + ‖b‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnum : ⟪x, t • x + a⟫ = t + c := by
    simp only [inner_add_right, real_inner_smul_right, hxx, mul_one, c]
  rw [hnum, hnorm]

end Monge
