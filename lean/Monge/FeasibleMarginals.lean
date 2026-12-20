import Monge.FrameLaw

/-! Feasible densities have the prescribed column marginals. -/

open MeasureTheory

noncomputable section
namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [IsProbabilityMeasure σ]

theorem marginal_of_feasible (f : C(G, ℝ)) (hf : L.feasible f)
    (ν : ProbabilityMeasure G)
    (hν : ∀ φ : C(G, ℝ), (∫ g, φ g ∂(ν : Measure G)) = ∫ g, f g * φ g ∂L.m)
    (i : Fin d) : (ν : Measure G).map (L.p i) = σ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  let q : C(G, ℝ) := φ.toContinuousMap.comp (L.p i)
  have havg (x : S d) : L.avg i (f * q) x = φ x := by
    calc
      L.avg i (f * q) x = ∫ g, (f * q) g ∂(L.k i x) := L.avg_apply i _ x
      _ = ∫ g, f g * φ x ∂(L.k i x) := by
        apply integral_congr_ae
        filter_upwards [L.fiber i x] with g hg
        change f g * φ (L.p i g) = f g * φ x
        rw [hg]
      _ = φ x := by
        rw [integral_mul_const, ← L.avg_apply i f x, hf.2 i]
        simp
  calc
    (∫ x, φ x ∂((ν : Measure G).map (L.p i))) = ∫ g, q g ∂(ν : Measure G) :=
      integral_map (L.p i).continuous.measurable.aemeasurable
        φ.continuous.measurable.aestronglyMeasurable
    _ = ∫ g, (f * q) g ∂L.m := hν q
    _ = ∫ x, L.avg i (f * q) x ∂σ := (L.disintegrate i (f * q)).symm
    _ = ∫ x, φ x ∂σ := integral_congr_ae (Filter.Eventually.of_forall havg)

end Monge.FrameLaw
