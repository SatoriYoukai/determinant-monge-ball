import Monge.Basic

/-! The planar graph given by a positive quarter-turn. -/

open MeasureTheory Set Metric

noncomputable section
namespace Monge

private def quarterTurnFun (x : E 2) : E 2 :=
  WithLp.toLp 2 ![-x 1, x 0]

private def quarterTurnInv (x : E 2) : E 2 :=
  WithLp.toLp 2 ![x 1, -x 0]

private def quarterTurn : E 2 ≃ₗᵢ[ℝ] E 2 where
  toFun := quarterTurnFun
  invFun := quarterTurnInv
  left_inv x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change -(-x 1) = x 1
      exact neg_neg _
  right_inv x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change -(-x 0) = x 0
      exact neg_neg _
    · rfl
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change -(x 1 + y 1) = -x 1 + -y 1
      ring
    · rfl
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change -(c * x 1) = c * (-x 1)
      exact (mul_neg _ _).symm
    · rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-x 1) ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2
    ring

private theorem map_mu_quarterTurn : (mu 2).map quarterTurn = mu 2 := by
  have hpre : quarterTurn ⁻¹' B 2 = B 2 := by
    ext x
    change quarterTurn x ∈ B 2 ↔ x ∈ B 2
    simp only [B, mem_ball, dist_zero_right, quarterTurn.norm_map]
  have hB : MeasurableSet (B 2) := by
    unfold B
    exact measurableSet_ball
  have h := quarterTurn.measurePreserving.restrict_preimage hB
  rw [hpre] at h
  simp only [mu, Measure.map_smul, h.map_eq]

theorem plane_graph : ∃ T : E 2 → Tuple 2, BallGraph 2 T := by
  refine ⟨fun x => ![x, quarterTurn x], ?_, ?_, ?_, ?_, ?_⟩
  · apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_id
    · exact quarterTurn.continuous.measurable
  · intro x
    rfl
  · intro x hx i
    fin_cases i
    · exact hx
    · change quarterTurn x ∈ B 2
      simpa only [B, mem_ball, dist_zero_right, quarterTurn.norm_map] using hx
  · intro i
    fin_cases i
    · exact Measure.map_id
    · exact map_mu_quarterTurn
  · apply Filter.Eventually.of_forall
    intro x
    rw [cost, Matrix.det_fin_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x 0 * x 0 - (-x 1) * x 1 = x 0 ^ 2 + x 1 ^ 2
    ring

end Monge
