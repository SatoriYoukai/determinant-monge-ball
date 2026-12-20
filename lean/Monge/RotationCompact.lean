import Monge.RotationDef

/-! Compactness of the rotation group in the operator norm topology. -/

open Set Metric
noncomputable section
namespace Monge

private theorem range_rotCLM (d : ℕ) :
    range (rotCLM (d := d)) =
      {T : E d →L[ℝ] E d | T.det = 1} ∩ {T | ∀ x : E d, ‖T x‖ = ‖x‖} := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.property, g.val.norm_map⟩
  · rintro ⟨hdet, hnorm⟩
    let i : E d →ₗᵢ[ℝ] E d := ⟨T.toLinearMap, hnorm⟩
    refine ⟨⟨i.toLinearIsometryEquiv rfl, hdet⟩, ?_⟩
    exact ContinuousLinearMap.ext fun _ => rfl

instance instRotationCompactSpace (d : ℕ) : CompactSpace (G d) := by
  constructor
  rw [rotCLM_isEmbedding.isCompact_iff, image_univ, range_rotCLM]
  refine (isCompact_closedBall (0 : E d →L[ℝ] E d) 1).of_isClosed_subset ?_ ?_
  · refine (isClosed_eq ContinuousLinearMap.continuous_det continuous_const).inter ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun x => ?_
    have h : Continuous fun T : E d →L[ℝ] E d => T x :=
      continuous_id.clm_apply continuous_const
    exact isClosed_eq h.norm continuous_const
  · rintro T ⟨_, hnorm⟩
    rw [mem_closedBall, dist_zero_right]
    exact T.opNorm_le_bound zero_le_one fun x => (hnorm x).le.trans_eq (one_mul _).symm

end Monge
