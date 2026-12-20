import Monge.HaarUnique

/-! An orbit of the subgroup fixing one point has at most one invariant probability. -/

open MeasureTheory Set

namespace Monge

theorem stabilizer_unique (H : Type) {X : Type} [Group H] [MetricSpace H] [CompactSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction H X] [ContinuousSMul H X]
    (x : X) (p : X → Prop)
    (trans : ∀ y z, p y → p z → ∃ g : H, g • x = x ∧ g • y = z)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ y ∂μ, p y) (hν : ∀ᵐ y ∂ν, p y)
    (invμ : ∀ g : H, g • x = x → μ.map (fun y => g • y) = μ)
    (invν : ∀ g : H, g • x = x → ν.map (fun y => g • y) = ν) : μ = ν := by
  have hc : IsClosed (MulAction.stabilizer H x : Set H) := by
    change IsClosed {g : H | g • x = x}
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have : CompactSpace ↥(MulAction.stabilizer H x) :=
    isCompact_iff_compactSpace.mp hc.isCompact
  refine orbit_unique ↥(MulAction.stabilizer H x) p ?_ μ ν hμ hν
    (fun g => invμ g.val g.property) (fun g => invν g.val g.property)
  intro y z hy hz
  obtain ⟨g, h, h'⟩ := trans y z hy hz
  exact ⟨⟨g, h⟩, h'⟩

end Monge
