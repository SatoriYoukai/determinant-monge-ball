import Monge.Baire
import Monge.FeasibleLaw
import Monge.FeasibleMarginals
import Monge.Phase

/-! From approximation of feasible densities to a Borel graph on the sphere. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [NeZero d] [IsProbabilityMeasure σ]

private theorem test_feasibleLaw (f : C(G, ℝ)) (hf : L.feasible f) (φ : C(G, ℝ)) :
    (∫ g, φ g ∂(L.feasibleLaw f hf : Measure G)) = ∫ g, φ g * f g ∂L.m := by
  rw [L.integral_feasibleLaw f hf φ]
  exact integral_congr_ae (Eventually.of_forall fun g => mul_comm (f g) (φ g))

/-- Weak approximation and small prediction error yield a single exact graph. -/
theorem angular_of_approximable (h : L.approximable) : Angular d σ := by
  let A : Set (ProbabilityMeasure G) :=
    {μ | ∃ (f : C(G, ℝ)) (hf : L.feasible f), μ = L.feasibleLaw f hf}
  have hA : A.Nonempty :=
    ⟨L.feasibleLaw 1 L.feasible_const_one, 1, L.feasible_const_one, rfl⟩
  refine angular_of_dense_predictors L.p σ A hA L.frame ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact L.marginal_of_feasible f hf _ (L.integral_feasibleLaw f hf)
  rintro ε hε _ ⟨f, hf, rfl⟩
  obtain ⟨w, hw, hweak, hpred⟩ := h f hf ε hε
  have hlim : Tendsto (fun n => L.feasibleLaw (w n) (hw n)) atTop
      (𝓝 (L.feasibleLaw f hf)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    let ψ := φ.toContinuousMap
    change Tendsto (fun n => ∫ g, ψ g ∂(L.feasibleLaw (w n) (hw n) : Measure G))
      atTop (𝓝 (∫ g, ψ g ∂(L.feasibleLaw f hf : Measure G)))
    simp_rw [L.test_feasibleLaw]
    exact hweak ψ
  apply mem_closure_of_tendsto hlim
  filter_upwards [hpred] with n hn
  obtain ⟨P, hP⟩ := hn
  refine ⟨⟨w n, hw n, rfl⟩, P, ?_⟩
  have ht : Continuous L.tuple := continuous_pi fun i => (L.p i).continuous.subtype_val
  let loss : C(G, ℝ) := ⟨fun g => dist (L.tuple g) (P (L.p 0 g)),
    ht.dist (P.continuous.comp (L.p 0).continuous)⟩
  exact (L.test_feasibleLaw (w n) (hw n) loss).trans_lt hP

end Monge.FrameLaw
