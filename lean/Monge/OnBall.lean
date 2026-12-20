import Monge.Attained

/-! Restrict the Borel graph to the actual ball, and test it against every joint law
on the product of balls, using the subtype Borel structures. -/

open MeasureTheory
noncomputable section
namespace Monge

abbrev BallPoint (d : ℕ) := ↥(B d)
abbrev BallTuple (d : ℕ) := Fin d → BallPoint d

def ballLaw (d : ℕ) : Measure (BallPoint d) := (mu d).comap Subtype.val

variable {d : ℕ}

theorem map_ballLaw (d : ℕ) :
    (ballLaw d).map (fun x : BallPoint d => (x : E d)) = mu d := by
  rw [ballLaw, map_comap_subtype_coe (measurableSet_B d),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_B d)]

instance ballLaw_prob (d : ℕ) : IsProbabilityMeasure (ballLaw d) where
  measure_univ := by
    have h := congrArg (fun ν : Measure (E d) => ν Set.univ) (map_ballLaw d)
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h

def ambient (x : BallTuple d) : Tuple d := fun i => x i

theorem measurable_ambient : Measurable (ambient (d := d)) :=
  measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)

def OnBall (d : ℕ) [NeZero d] : Prop :=
  ∃ T : BallPoint d → BallTuple d, Measurable T ∧ (∀ x, T x 0 = x) ∧
    (∀ i, (ballLaw d).map (fun x => T x i) = ballLaw d) ∧
    (∫ x, cost (ambient (T x)) ∂ballLaw d) = 1 / 2 ∧
    ∀ γ : Measure (BallTuple d), IsProbabilityMeasure γ →
      (∀ i, γ.map (fun x => x i) = ballLaw d) →
      (∫ x, cost (ambient x) ∂γ) ≤ ∫ x, cost (ambient (T x)) ∂ballLaw d

variable [NeZero d]

theorem Attained.onBall (h : Attained d) : OnBall d := by
  obtain ⟨F, hF, _, _, hint, _, hval, hsup⟩ := h
  let T (x : BallPoint d) (i : Fin d) : BallPoint d := ⟨F x i, hF.2.2.1 x x.property i⟩
  have hm (i : Fin d) : Measurable (fun x => T x i) :=
    ((measurable_pi_apply i).comp (hF.1.comp measurable_subtype_coe)).subtype_mk
  have half : (∫ x, cost (ambient (T x)) ∂ballLaw d) = 1 / 2 := by
    have he : (∫ x, cost (ambient (T x)) ∂ballLaw d) =
        ∫ x, cost (F x) ∂(ballLaw d).map (fun x : BallPoint d => (x : E d)) :=
      (integral_map measurable_subtype_coe.aemeasurable
        (continuous_cost.measurable.comp hF.1).aestronglyMeasurable).symm
    rw [he, map_ballLaw, hint, hval, hsup]
  refine ⟨T, measurable_pi_iff.mpr hm, fun x => Subtype.ext (hF.2.1 x), ?_, half, ?_⟩
  · intro i
    apply (MeasurableEmbedding.subtype_coe (measurableSet_B d)).map_injective
    rw [Measure.map_map measurable_subtype_coe (hm i), map_ballLaw]
    have hf := (measurable_pi_apply i).comp hF.1
    change (ballLaw d).map (((fun y : Tuple d => y i) ∘ F) ∘ Subtype.val) = mu d
    rw [← Measure.map_map hf measurable_subtype_coe, map_ballLaw]
    exact hF.2.2.2.1 i
  · intro γ hγ hmarg
    have hc : Coupling (γ.map ambient) := by
      refine ⟨Measure.isProbabilityMeasure_map measurable_ambient.aemeasurable, fun i => ?_⟩
      rw [Measure.map_map (measurable_pi_apply i) measurable_ambient]
      change γ.map (Subtype.val ∘ fun x : BallTuple d => x i) = mu d
      rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply i), hmarg i, map_ballLaw]
    have hu := value_le_half hc
    rw [value, integral_map measurable_ambient.aemeasurable
      continuous_cost.aestronglyMeasurable] at hu
    exact hu.trans_eq half.symm

end Monge
