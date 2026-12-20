import Monge.FrameLaw

/-! Probability laws induced by strictly positive feasible densities. -/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section
namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ)

theorem feasible_const_one : L.feasible 1 := by
  refine ⟨fun g => by simp, fun i => ?_⟩
  ext x
  rw [L.avg_apply]
  simp

variable [NeZero d] [IsProbabilityMeasure σ]

/-- Feasibility in just the first column already fixes the total mass. -/
def feasibleLaw (f : C(G, ℝ)) (hf : L.feasible f) : ProbabilityMeasure G := by
  refine ⟨L.m.withDensity (fun g => ENNReal.ofReal (f g)), ⟨?_⟩⟩
  have hint : Integrable f L.m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ᵐ[L.m] (f : G → ℝ) := Eventually.of_forall fun g => (hf.1 g).le
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ← L.disintegrate 0 f, hf.2 0]
  simp

theorem integral_feasibleLaw (f : C(G, ℝ)) (hf : L.feasible f) (φ : C(G, ℝ)) :
    (∫ g, φ g ∂(L.feasibleLaw f hf : Measure G)) = ∫ g, f g * φ g ∂L.m := by
  change (∫ g, φ g ∂L.m.withDensity (fun g => ENNReal.ofReal (f g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul f.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    simp only [ENNReal.toReal_ofReal (hf.1 g).le, smul_eq_mul]

end Monge.FrameLaw
