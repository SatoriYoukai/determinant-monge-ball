import Monge.Basic

/-! Haar probabilities on the fibers of a transitive compact group action. -/

open MeasureTheory
noncomputable section
namespace Monge.HaarFiber

variable {H X : Type} [Group H] [MetricSpace H] [CompactSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [MetricSpace X] [MulAction H X] [ContinuousSMul H X]
  (a : X) (ha : ∀ x : X, ∃ g : H, g • a = x)

local notation "K" => (MulAction.stabilizer H a : Type)

local instance compactStabilizer : CompactSpace K := by
  have hc : IsClosed {g : H | g • a = a} :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  exact isCompact_iff_compactSpace.mp hc.isCompact

local notation "μ₀" => (Measure.haarMeasure ⊤ : Measure K)

omit [CompactSpace H] [ContinuousSMul H X] [MetricSpace X] in
private theorem measurable_translate (t : H) : Measurable (fun u : K => t * (u : H)) :=
  (continuous_const.mul continuous_subtype_val).measurable

/-- Translate normalized Haar measure of the stabilizer by a representative. -/
def k (x : X) : Measure H :=
  (μ₀).map (fun u : K => (ha x).choose * (u : H))

theorem prob (x : X) : IsProbabilityMeasure (k a ha x) := by
  have : IsProbabilityMeasure μ₀ := ⟨Measure.haarMeasure_self (G := K) (K₀ := ⊤)⟩
  unfold k
  exact Measure.isProbabilityMeasure_map
    (measurable_translate a (ha x).choose).aemeasurable

theorem fiber (x : X) : ∀ᵐ g ∂k a ha x, g • a = x := by
  unfold k
  refine (ae_map_iff (measurable_translate a (ha x).choose).aemeasurable
    ?_).2 ?_
  · exact (isClosed_eq (continuous_id.smul continuous_const) continuous_const).measurableSet
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp u.property, (ha x).choose_spec]

/-- Any representative gives the same probability by left invariance on the stabilizer. -/
private theorem k_eq (g : H) :
    k a ha (g • a) = (μ₀).map (fun u : K => g * (u : H)) := by
  let t := (ha (g • a)).choose
  have ht : t • a = g • a := (ha (g • a)).choose_spec
  let v : K := ⟨t⁻¹ * g, MulAction.mem_stabilizer_iff.mpr (by
    rw [mul_smul, ← ht, inv_smul_smul])⟩
  change (μ₀).map (fun u : K => t * (u : H)) = _
  conv_lhs => rw [← map_mul_left_eq_self μ₀ v]
  rw [Measure.map_map (measurable_translate a t)
    (measurable_const_mul v)]
  congr 1
  funext u
  change t * ((t⁻¹ * g) * (u : H)) = g * (u : H)
  rw [← mul_assoc, mul_inv_cancel_left]

theorem equiv (g : H) (x : X) : (k a ha x).map (g * ·) = k a ha (g • x) := by
  obtain ⟨t, rfl⟩ := ha x
  rw [← mul_smul, k_eq, k_eq, Measure.map_map (measurable_const_mul g)
    (measurable_translate a t)]
  congr 1
  funext u
  exact (mul_assoc g t (u : H)).symm

/-- Descend the continuous integral along the quotient map, avoiding a continuous section. -/
theorem continuous_avg (f : C(H, ℝ)) : Continuous (fun x => ∫ g, f g ∂k a ha x) := by
  have hc : Continuous (fun g : H => g • a) := continuous_id.smul continuous_const
  apply (hc.isClosedMap.isQuotientMap hc ha).continuous_iff.mpr
  have h : Continuous (fun t : H => ∫ u : K, f (t * (u : H)) ∂μ₀) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ₀)
        (f := fun (t : H) (u : K) => f (t * (u : H)))
        (f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
        isCompact_univ)
  refine h.congr fun t => ?_
  change _ = ∫ g, f g ∂k a ha (t • a)
  rw [k_eq]
  exact (integral_map (measurable_translate a t).aemeasurable
    f.continuous.aestronglyMeasurable).symm

end Monge.HaarFiber
