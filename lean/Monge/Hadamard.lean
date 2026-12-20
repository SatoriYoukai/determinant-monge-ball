import Monge.Basic

/-! A pointwise upper bound for the absolute determinant by separable marginal costs. -/

open scoped EuclideanSpace

namespace Monge

/-- Hadamard's inequality on the columns, followed by AM–GM on their norm powers. -/
theorem abs_cost_le {d : ℕ} [NeZero d] (x : Tuple d) :
    |cost x| ≤ (∑ i, ‖x i‖ ^ d) / (d : ℝ) := by
  calc
    |cost x| ≤ ∏ i, ‖x i‖ := by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      have hm : b.toBasis.toMatrix x = Matrix.of (fun i j : Fin d => x j i) := by
        ext i j
        exact b.coe_toBasis_repr_apply (x j) i
      have h := b.toBasis.orientation.abs_volumeForm_apply_le x
      rw [b.toBasis.orientation.volumeForm_robust b rfl, Module.Basis.det_apply, hm] at h
      exact h
    _ ≤ (∑ i, ‖x i‖ ^ d) / (d : ℝ) := by
      have hs : (∑ _i : Fin d, (1 : ℝ)) = (d : ℝ) := by simp
      have hp : 0 ≤ ∏ i, ‖x i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => 1)
        (fun i => ‖x i‖ ^ d) (fun _ _ => zero_le_one)
        (by rw [hs]; exact Nat.cast_pos.mpr (NeZero.pos d))
        (fun _ _ => pow_nonneg (norm_nonneg _) _)
      simpa only [hs, Real.rpow_one, one_mul, Finset.prod_pow,
        Real.pow_rpow_inv_natCast hp (NeZero.ne d)] using h

end Monge
