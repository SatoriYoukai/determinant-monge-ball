import Monge.Attained
import Monge.Plane

/-! The two-dimensional case is realized by a positive quarter turn. -/
namespace Monge

theorem plane_attained : Attained 2 := by
  obtain ⟨T, hT⟩ := plane_graph
  exact attained_of_ballGraph hT

end Monge
