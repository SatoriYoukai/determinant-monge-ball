import Monge.Approx
import Monge.Matrix
import Monge.Predict
import Monge.Recovery

/-! Oscillation and compactness of two-step averaging suffice for attainment. -/

namespace Monge
open MeasureTheory

variable {d : ℕ} [NeZero d] {X : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem FrameLaw.attained_of_oscillation (L : FrameLaw d X (sigma d))
    (ho : L.oscillates) (hc : IsCompactOperator (L.F.comp L.F)) : Attained d :=
  L.attained_of_approximable
    (L.approximable_of_law ho L.predictable_of_law (L.correctable_of_compact hc))

end Monge
