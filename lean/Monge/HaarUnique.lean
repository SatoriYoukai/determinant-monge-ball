import Monge.Basic

/-! Uniqueness of an invariant probability concentrated on a single orbit. -/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace Monge

/-- The predicate need only hold almost surely. It need not itself be measurable. -/
theorem orbit_unique (H : Type) {X : Type} [Group H] [MetricSpace H] [CompactSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction H X] [ContinuousSMul H X]
    (p : X → Prop) (trans : ∀ x y, p x → p y → ∃ g : H, g • x = y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, p x) (hν : ∀ᵐ x ∂ν, p x)
    (invμ : ∀ g : H, μ.map (fun x => g • x) = μ)
    (invν : ∀ g : H, ν.map (fun x => g • x) = ν) : μ = ν := by
  let K : PositiveCompacts H := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let m := Measure.haarMeasure K
  have : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  obtain ⟨a, ha⟩ := hμ.exists
  refine (Measure.ext_iff_lintegral ..).2 ?_
  intro f hf
  -- The inverse lets us use only left invariance of Haar measure.
  let F : H → X → ℝ≥0∞ := fun g x => f (g⁻¹ • x)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (continuous_fst.inv.smul continuous_snd).measurable
  have avg (x : X) (hx : p x) : (∫⁻ g, F g x ∂m) = ∫⁻ g, F g a ∂m := by
    obtain ⟨k, rfl⟩ := trans a x ha hx
    simpa only [F, mul_inv_rev, inv_inv, mul_smul] using
      lintegral_mul_left_eq_self (μ := m) (fun g => F g a) k⁻¹
  have eval (ρ : Measure X) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, p x)
      (invρ : ∀ g : H, ρ.map (fun x => g • x) = ρ) :
      (∫⁻ x, f x ∂ρ) = ∫⁻ g, F g a ∂m := by
    have h (g : H) : (∫⁻ x, F g x ∂ρ) = ∫⁻ x, f x ∂ρ := by
      have hg : Measurable (fun x : X => g⁻¹ • x) :=
        (continuous_const.smul continuous_id).measurable
      exact (lintegral_map (μ := ρ) hf hg).symm.trans (by rw [invρ])
    calc
      _ = ∫⁻ g, ∫⁻ x, F g x ∂ρ ∂m := by simp [h, lintegral_const]
      _ = ∫⁻ x, ∫⁻ g, F g x ∂m ∂ρ := lintegral_lintegral_swap (f := F) hF.aemeasurable
      _ = ∫⁻ _x, (∫⁻ g, F g a ∂m) ∂ρ := lintegral_congr_ae (hρ.mono avg)
      _ = _ := by simp [lintegral_const]
  exact (eval μ hμ invμ).trans (eval ν hν invν).symm

end Monge
