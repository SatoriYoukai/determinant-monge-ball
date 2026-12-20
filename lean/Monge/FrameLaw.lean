import Monge.Basic

/-! Continuous conditional expectations for a probability on oriented frames. -/

open MeasureTheory Set Metric
noncomputable section
namespace Monge

structure FrameLaw (d : ℕ) (G : Type) [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (σ : Measure (S d)) where
  m : Measure G
  prob : IsProbabilityMeasure m
  p : Fin d → C(G, S d)
  frame : ∀ g, IsFrame (fun i => (p i g : E d))
  k : Fin d → S d → Measure G
  kprob : ∀ i x, IsProbabilityMeasure (k i x)
  fiber : ∀ i x, ∀ᵐ g ∂k i x, p i g = x
  avg : Fin d → C(G, ℝ) →L[ℝ] C(S d, ℝ)
  avg_apply : ∀ i f x, avg i f x = ∫ g, f g ∂k i x
  disintegrate : ∀ i (f : C(G, ℝ)), (∫ x, avg i f x ∂σ) = ∫ g, f g ∂m
  F : C(S d, ℝ) →L[ℝ] C(S d, ℝ)
  cross : ∀ i j, i ≠ j → ∀ f : C(S d, ℝ), avg i (f.comp (p j)) = F f

namespace FrameLaw
variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ)

attribute [instance] prob kprob

def feasible (f : C(G, ℝ)) : Prop :=
  (∀ g, 0 < f g) ∧ ∀ i, L.avg i f = 1

def correctable : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : C(G, ℝ), ∃ v : C(G, ℝ),
    (∀ i, L.avg i v = L.avg i f) ∧ ‖v‖ ≤ C * ‖fun i => L.avg i f‖

def tuple (g : G) : Tuple d := fun i => (L.p i g : E d)

end FrameLaw
end Monge
