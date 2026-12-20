import Monge.MatrixPair
import Monge.CompactTuple
import Monge.Correction

/-! Exact continuous correction for a frame law with compact two-step averaging. -/

open MeasureTheory
noncomputable section

namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ)

/-- The off-diagonal blocks are all the same equatorial averaging operator. -/
theorem offDiag_apply (u : Fin d → C(S d, ℝ)) (i : Fin d) :
    (L.avgAll.comp L.pullSum - 1) u i = ∑ j ∈ Finset.univ.erase i, L.F (u j) := by
  change L.avg i (L.pullSum u) - u i = _
  rw [pullSum_apply, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    L.avg_comp, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun j hj => L.cross i j (Finset.mem_erase.mp hj).1.symm (u j)

variable [IsProbabilityMeasure σ]

/-- Orthogonality follows already from almost-everywhere vanishing on frames.
No full-support assumption on the frame measure is required. -/
theorem tuplePair_orthogonal (u : Fin d → C(S d, ℝ)) (hu : L.avgAll (L.pullSum u) = 0)
    (f : C(G, ℝ)) : tuplePair σ (L.avgAll f) u = 0 := by
  have hz : ContinuousMap.toLp 2 L.m ℝ (L.pullSum u) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← L.tuplePair_adjoint, hu]
    simp [tuplePair]
  rw [L.tuplePair_adjoint, hz, inner_zero_left]

/-- Every continuous error arising from a frame density has a continuous correction
bounded in the uniform norm by a fixed multiple of its largest marginal error. -/
theorem correctable_of_compact [σ.IsOpenPosMeasure]
    (hc : IsCompactOperator (L.F.comp L.F)) : L.correctable := by
  have hK := compactTuple L.F (L.avgAll.comp L.pullSum - 1) L.offDiag_apply hc
  obtain ⟨C, hC, h⟩ := correction L.pullSum L.avgAll hK (tuplePair σ)
    continuous_tuplePair tuplePair_definite L.tuplePair_orthogonal
  refine ⟨C, hC, fun f => ?_⟩
  obtain ⟨v, hv, hv'⟩ := h f
  exact ⟨v, fun i => congrFun hv i, hv'⟩

end Monge.FrameLaw
