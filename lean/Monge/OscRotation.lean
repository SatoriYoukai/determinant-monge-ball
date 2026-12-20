import Monge.RotationPair

/-! A common equator for comparing oscillatory phases. -/

open Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Monge

/-- Rotate the normal `v` to `y`, aligning `u` with its normalized projection onto
the new equator when the projection is nonzero. On the old equator the phase
then changes only by a nonnegative scale. -/
theorem exists_osc_rotation {d : ℕ} (hd : 3 ≤ d) (u v y : S d)
    (huv : ⟪u.val, v.val⟫ = 0) :
    ∃ (a : G d) (r : ℝ), a • v = y ∧ 0 ≤ r ∧
      ∀ x : S d, ⟪x.val, v.val⟫ = 0 →
        ⟪(a • x : S d).val, u.val⟫ = r * ⟪x.val, u.val⟫ := by
  let w := u.val - ⟪y.val, u.val⟫ • y.val
  have hw : ⟪y.val, w⟫ = 0 := by
    unfold w
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp y.property, one_pow, mul_one, sub_self]
  have hrot : ∃ a : G d, a • v = y ∧ w = ‖w‖ • (a • u : S d).val := by
    by_cases h : w = 0
    · obtain ⟨a, ha⟩ := exists_rotation hd v y
      exact ⟨a, ha, by rw [h, norm_zero, zero_smul]⟩
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr h
    let z : S d := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩
    have hyz : ⟪y.val, z.val⟫ = 0 := by
      change ⟪y.val, ‖w‖⁻¹ • w⟫ = 0
      rw [real_inner_smul_right, hw, mul_zero]
    obtain ⟨a, hav, hau⟩ := exists_rotation_pair hd v u y z
      ((real_inner_comm u.val v.val).trans huv) hyz
    refine ⟨a, hav, ?_⟩
    rw [hau]
    exact (smul_inv_smul₀ hn.ne' w).symm
  obtain ⟨a, hav, haw⟩ := hrot
  refine ⟨a, ‖w‖, hav, norm_nonneg _, ?_⟩
  intro x hx
  have hxy : ⟪(a • x : S d).val, y.val⟫ = 0 := by
    rw [← hav, rotation_inner, hx]
  calc
    _ = ⟪(a • x : S d).val, w⟫ := by
      unfold w
      rw [inner_sub_right, real_inner_smul_right, hxy, mul_zero, sub_zero]
    _ = ⟪(a • x : S d).val, ‖w‖ • (a • u : S d).val⟫ :=
      congrArg (fun b : E d => ⟪(a • x : S d).val, b⟫) haw
    _ = _ := by rw [real_inner_smul_right, rotation_inner]

end Monge
