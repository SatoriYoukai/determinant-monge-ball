import Monge.Basic

/-! Continuous averaging operators and equivariance of their pushforwards. -/

open MeasureTheory Set
noncomputable section
namespace Monge.HaarFiber

variable {H X : Type} [MetricSpace H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [MetricSpace X] [CompactSpace X]

/-- Integrating against weakly continuous probabilities defines a bounded linear operator. -/
def average (k : X → Measure H) (kp : ∀ x, IsProbabilityMeasure (k x))
    (kc : ∀ f : C(H, ℝ), Continuous (fun x => ∫ g, f g ∂k x)) :
    C(H, ℝ) →L[ℝ] C(X, ℝ) := by
  let A : C(H, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun f => ⟨fun x => ∫ g, f g ∂k x, kc f⟩
      map_add' := by
        intro f h
        apply ContinuousMap.ext
        intro x
        have := kp x
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro r f
        apply ContinuousMap.ext
        intro x
        exact integral_smul r f }
  refine A.mkContinuous 1 ?_
  intro f
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  have := kp x
  change ‖∫ g, f g ∂k x‖ ≤ ‖f‖
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := k x) (f := f)
      (Filter.Eventually.of_forall f.norm_coe_le_norm))

variable [Group H] [IsTopologicalGroup H]

/-- Inverting Haar probability gives the right invariant probability needed for disintegration. -/
theorem exists_right (H : Type) [Group H] [MetricSpace H] [CompactSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] :
    ∃ m : Measure H, IsProbabilityMeasure m ∧ m.IsMulRightInvariant := by
  let m : Measure H := Measure.haarMeasure ⊤
  have h : m univ = 1 := Measure.haarMeasure_self (K₀ := ⊤)
  exact ⟨m.inv, ⟨by simpa only [Measure.inv_apply, Set.inv_univ] using h⟩, inferInstance⟩

variable [MeasurableSpace X] [BorelSpace X] [MulAction H X] [ContinuousSMul H X]

omit [CompactSpace H] [CompactSpace X] in
/-- Pushing a left-invariant law through an equivariant projection preserves invariance. -/
theorem map_fixed (μ : Measure H) (a : H) (ha : μ.map (fun g => a * g) = μ)
    (q : C(H, X)) (hq : ∀ g, q (a * g) = a • q g) :
    (μ.map q).map (fun x => a • x) = μ.map q := by
  have sm : Measurable (fun x : X => a • x) :=
    (continuous_const.smul continuous_id).measurable
  have ml : Measurable (fun g : H => a * g) :=
    (continuous_const.mul continuous_id).measurable
  calc
    _ = (μ.map (fun g => a * g)).map q := by
      rw [Measure.map_map sm q.continuous.measurable, Measure.map_map q.continuous.measurable ml]
      exact Measure.map_congr (Filter.Eventually.of_forall fun g => (hq g).symm)
    _ = _ := by rw [ha]

end Monge.HaarFiber
