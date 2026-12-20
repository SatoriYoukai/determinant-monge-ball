import Monge.ApproxAngular
import Monge.Radial
import Monge.Attained

/-! The transition from weak density of predictors on the sphere to the ball. -/

namespace Monge
open MeasureTheory

variable {d : ℕ} [NeZero d] {X : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem FrameLaw.attained_of_approximable (L : FrameLaw d X (sigma d))
    (h : L.approximable) : Attained d := by
  obtain ⟨T, hT⟩ := ballGraph_of_angular (L.angular_of_approximable h)
  exact attained_of_ballGraph hT

end Monge
