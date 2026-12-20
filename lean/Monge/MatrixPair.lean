import Monge.LawTools

/-! The marginal operator and its adjoint for the sum of the spherical L² pairings. -/

open MeasureTheory
noncomputable section

namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ)

/-- Sum the pullbacks of the components along their respective columns. -/
def pullSum : (Fin d → C(S d, ℝ)) →L[ℝ] C(G, ℝ) :=
  ∑ i : Fin d, (ContinuousMap.compCLM ℝ ℝ (L.p i)).comp
    (ContinuousLinearMap.proj (φ := fun _ : Fin d => C(S d, ℝ)) i)

theorem pullSum_apply (u : Fin d → C(S d, ℝ)) :
    L.pullSum u = ∑ i, (u i).comp (L.p i) := by
  rw [pullSum, sum_apply]
  rfl

/-- Collect all conditional expectations, in the sup norm. -/
def avgAll : C(G, ℝ) →L[ℝ] (Fin d → C(S d, ℝ)) :=
  ContinuousLinearMap.pi L.avg

theorem avgAll_apply (f : C(G, ℝ)) (i : Fin d) : L.avgAll f i = L.avg i f := rfl

variable [IsProbabilityMeasure σ]

def tuplePair (σ : Measure (S d)) [IsProbabilityMeasure σ] (y u : Fin d → C(S d, ℝ)) : ℝ :=
  ∑ i, inner ℝ (ContinuousMap.toLp 2 σ ℝ (u i)) (ContinuousMap.toLp 2 σ ℝ (y i))

theorem continuous_tuplePair (u : Fin d → C(S d, ℝ)) :
    Continuous (fun y => tuplePair σ y u) := by
  unfold tuplePair
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.inner
    ((ContinuousMap.toLp (E := ℝ) 2 σ ℝ).continuous.comp (continuous_apply i))

theorem tuplePair_definite [σ.IsOpenPosMeasure] (u : Fin d → C(S d, ℝ))
    (h : tuplePair σ u u = 0) : u = 0 := by
  funext i
  unfold tuplePair at h
  have hn (j : Fin d) (_ : j ∈ Finset.univ) :
      0 ≤ inner ℝ (ContinuousMap.toLp 2 σ ℝ (u j)) (ContinuousMap.toLp 2 σ ℝ (u j)) :=
    real_inner_self_nonneg
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h i (Finset.mem_univ i)
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) σ
  rw [Pi.zero_apply, map_zero]
  exact inner_self_eq_zero.mp hi

theorem tuplePair_adjoint
    (f : C(G, ℝ)) (u : Fin d → C(S d, ℝ)) :
    tuplePair σ (L.avgAll f) u =
      inner ℝ (ContinuousMap.toLp 2 L.m ℝ (L.pullSum u)) (ContinuousMap.toLp 2 L.m ℝ f) := by
  rw [pullSum_apply, map_sum, sum_inner]
  unfold tuplePair
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [avgAll_apply, ContinuousMap.inner_toLp, conj_trivial]
  exact (L.integral_avg_mul i f (u i)).symm

end Monge.FrameLaw
