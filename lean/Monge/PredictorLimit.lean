import Monge.Basic

/-! Exact recovery from continuous predictors with arbitrarily small mean error. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Monge

/-- A summably accurate sequence recovers the tuple almost everywhere.
Taking the limit on the sphere gives a Borel function of the first column alone. -/
theorem exists_measurable_predictor {G : Type} [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} [NeZero d]
    (p : Fin d → C(G, S d)) (μ : ProbabilityMeasure G)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ P : C(S d, Tuple d),
      (∫ g, dist (fun i => (p i g : E d)) (P (p 0 g)) ∂(μ : Measure G)) < ε) :
    ∃ F : S d → Tuple d, Measurable F ∧
      ∀ᵐ g ∂(μ : Measure G), F (p 0 g) = fun i => (p i g : E d) := by
  choose P hP using fun n : ℕ => happrox ((1 / 2 : ℝ) ^ n) (by positivity)
  let target : G → Tuple d := fun g i => (p i g : E d)
  let err : ℕ → G → Tuple d := fun n g => target g - P n (p 0 g)
  have htarget : Continuous target :=
    continuous_pi fun i => continuous_subtype_val.comp (p i).continuous
  have hint (n : ℕ) : Integrable (err n) (μ : Measure G) :=
    (htarget.sub ((P n).continuous.comp (p 0).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : (∑' n, eLpNorm (err n) 1 (μ : Measure G)) ≠ ∞ := by
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) summable_geometric_two.tsum_ofReal_lt_top).ne
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hint n)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [dist_eq_norm, err, target] using (hP n).le
  have hae := summable_norm_of_tsum_eLpNorm_ne_top le_rfl
    (fun n => (hint n).aestronglyMeasurable) hsum
  refine ⟨fun x => limUnder atTop (fun n => P n x), ?_, ?_⟩
  · exact (StronglyMeasurable.limUnder (l := atTop) (f := fun n x => P n x)
      (fun n => (P n).continuous.stronglyMeasurable)).measurable
  · filter_upwards [hae] with g hg
    apply Tendsto.limUnder_eq
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => dist (P n (p 0 g)) (target g)) atTop (𝓝 0)
    simp only [dist_comm _ (target g), dist_eq_norm]
    exact hg.tendsto_atTop_zero

end Monge
