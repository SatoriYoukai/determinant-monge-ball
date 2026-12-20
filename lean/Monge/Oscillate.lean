import Monge.Equator
import Monge.OscAverage
import Monge.OscFiber

/-! Phase mixing for the invariant frame law in dimensions at least three. -/

open MeasureTheory
namespace Monge

theorem law_oscillates {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (L : FrameLaw d (G d) (sigma d)) (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x)) :
    L.oscillates := by
  refine Osc.oscillates_of_coord L tendsto_circle_average_ac hd hp hk ?_ ?_
  · exact (sphere_coord hd (axis 0)).1.trans Measure.absolutelyContinuous_restrict
  · intro i hi
    exact (equator_coord hd L hp hk i 0 hi (axis i) (axis 0)
      (axis_orthogonal hi)).trans Measure.absolutelyContinuous_restrict

end Monge
