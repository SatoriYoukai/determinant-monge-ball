import Monge.CorrectionLower
import Monge.CorrectionOnto

/-! Exact correction of marginal errors by a bounded change of the input. -/

namespace Monge

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- On the closure of the range of `B`, the pairing separates the kernel of `BA`
from the nonzero vectors. The compact-square Fredholm argument therefore gives
an inverse on this whole closed subspace. Applying `A` to a preimage corrects
the prescribed error `B x` at cost bounded by a constant times its norm. -/
theorem correction (A : Y →L[ℝ] X) (B : X →L[ℝ] Y)
    (hc : IsCompactOperator ((B.comp A - 1).comp (B.comp A - 1)))
    (P : Y → Y → ℝ) (hcont : ∀ u, Continuous (fun y => P y u))
    (hpos : ∀ u, P u u = 0 → u = 0)
    (horth : ∀ u, B (A u) = 0 → ∀ x, P (B x) u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∃ v : X, B v = B x ∧ ‖v‖ ≤ C * ‖B x‖ := by
  let Z := B.toLinearMap.range.topologicalClosure
  have hZ : IsClosed (Z : Set Y) := B.toLinearMap.range.isClosed_topologicalClosure
  have : CompleteSpace Z := hZ.completeSpace_coe
  have hB (x : X) : B x ∈ Z := B.toLinearMap.range.le_topologicalClosure ⟨x, rfl⟩
  let D : Z →L[ℝ] Z := (B.comp A).restrict (p := Z) (q := Z) (fun u _ => hB (A u))
  have hker (u : Z) (hu : D u = 0) : u = 0 := by
    have hz : B (A u) = 0 := congrArg Subtype.val hu
    have hs : (B.toLinearMap.range : Set Y) ⊆ {y | P y u = 0} := by
      rintro _ ⟨x, rfl⟩
      exact horth u hz x
    have ht : IsClosed {y | P y u = 0} := isClosed_eq (hcont u) continuous_const
    exact Subtype.ext (hpos u (closure_minimal hs ht u.property))
  have hi : Function.Injective D := by
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
  have hcompact : IsCompactOperator ((D - 1).comp (D - 1)) := by
    have hK (v : Y) (hv : v ∈ Z) : (B.comp A - 1) v ∈ Z :=
      Z.sub_mem (hB (A v)) hv
    have ht := (hc.comp_clm Z.subtypeL).codRestrict
      (V := Z) (fun u => hK _ (hK u u.property)) hZ
    convert! ht using 1
  have hsurj := correction_surjective D hcompact (correction_closedEmbedding D hcompact hi)
  obtain ⟨C, hC, hpre⟩ := D.exists_preimage_norm_le hsurj
  refine ⟨‖A‖ * C + 1, by positivity, fun x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hpre ⟨B x, hB x⟩
  refine ⟨A u, congrArg Subtype.val hu, ?_⟩
  calc
    ‖A u‖ ≤ ‖A‖ * ‖(u : Y)‖ := A.le_opNorm u
    _ ≤ ‖A‖ * (C * ‖B x‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖A‖ * C * ‖B x‖ := (mul_assoc _ _ _).symm
    _ ≤ (‖A‖ * C + 1) * ‖B x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end Monge
