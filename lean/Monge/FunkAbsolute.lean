import Mathlib

/-! Lifting absolute continuity from a parameter that separates compact group orbits. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Monge

/-- For invariant probabilities, absolute continuity of the parameter laws lifts to
absolute continuity on the original space if every fiber lies in a single orbit. -/
theorem funk_absolute {H S : Type} [Group H] [MetricSpace H] [CompactSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [MulAction H S] [ContinuousSMul H S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ h : H, μ.map (fun z => h • z) = μ)
    (hν : ∀ h : H, ν.map (fun z => h • z) = ν)
    (p : S → ℝ) (hp : Continuous p)
    (horb : ∀ x y, p x = p y → ∃ h : H, h • x = y)
    (hac : μ.map p ≪ ν.map p) : μ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hνs
  let m := Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts H)
  have hm : m univ = 1 := Measure.haarMeasure_self
  let g : S → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  let f : S → H → ℝ≥0∞ := fun z h => g (h⁻¹ • z)
  have hf : Measurable (Function.uncurry f) :=
    hg.comp (show Continuous (fun x : S × H => x.2⁻¹ • x.1) by fun_prop).measurable
  let F : S → ℝ≥0∞ := fun z => ∫⁻ h, f z h ∂m
  have hF : Measurable F := hf.lintegral_prod_right
  -- Inverting the averaging variable lets us use just left invariance of Haar measure.
  have hconst (x y : S) (hxy : p x = p y) : F x = F y := by
    obtain ⟨a, rfl⟩ := horb x y hxy
    simpa only [F, f, mul_inv_rev, inv_inv, mul_smul] using
      (lintegral_mul_left_eq_self (μ := m) (f x) a⁻¹).symm
  let A := {z | F z ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun hF measurable_const).compl
  have hnull (ρ : Measure S) [IsProbabilityMeasure ρ]
      (hinv : ∀ h : H, ρ.map (fun z => h • z) = ρ) : ρ A = 0 ↔ ρ s = 0 := by
    have havg (h : H) : (∫⁻ z, f z h ∂ρ) = ρ s := by
      have hact : Measurable (fun z : S => h⁻¹ • z) :=
        (show Continuous (fun z : S => h⁻¹ • z) by fun_prop).measurable
      exact (lintegral_map (μ := ρ) hg hact).symm.trans (by
        rw [hinv h⁻¹]
        exact lintegral_indicator_one hs)
    have htotal : (∫⁻ z, F z ∂ρ) = ρ s := by
      unfold F
      rw [lintegral_lintegral_swap hf.aemeasurable]
      simp_rw [havg, lintegral_const, hm, mul_one]
    rw [← htotal, lintegral_eq_zero_iff hF]
    exact (ae_iff (μ := ρ) (p := fun z => F z = 0)).symm
  have hνA := (hnull ν hν).mpr hνs
  apply (hnull μ hμ).mp
  by_contra hpos
  obtain ⟨K, hKA, hK, hμK⟩ := hA.exists_lt_isCompact (pos_iff_ne_zero.mpr hpos)
  -- Saturating a compact subset by the fibers gives a Borel subset of A.
  have hsub : p ⁻¹' (p '' K) ⊆ A := by
    rintro y ⟨x, hx, hxy⟩
    exact fun hy => hKA hx ((hconst x y hxy).trans hy)
  have hmeas := (hK.image hp).measurableSet
  have hzero : ν.map p (p '' K) = 0 := by
    rw [Measure.map_apply hp.measurable hmeas]
    exact measure_mono_null hsub hνA
  have hzero' := hac hzero
  rw [Measure.map_apply hp.measurable hmeas] at hzero'
  exact hμK.ne' (measure_mono_null (subset_preimage_image p K) hzero')

end Monge
