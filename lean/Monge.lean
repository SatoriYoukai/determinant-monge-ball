import Monge.FunkCompact
import Monge.Haar
import Monge.OnBall
import Monge.Oscillate
import Monge.Planar
import Monge.Reduction

/-! Signed determinant maximization by a graph, in every dimension at least two. -/

namespace Monge

theorem high_dimensional {d : ℕ} [NeZero d] (hd : 3 ≤ d) : Attained d := by
  obtain ⟨L, hp, hk⟩ := exists_haar_law hd
  exact L.attained_of_oscillation (law_oscillates hd L hp hk) (funk_compact hd L hp hk)

/-- The optimal coupling is carried by a Borel graph, and the signed optimum is 1/2. -/
theorem carlier_nazaret (d : ℕ) (hd : 2 ≤ d) : @Attained d ⟨by omega⟩ := by
  rcases hd.eq_or_lt with rfl | h
  · exact plane_attained
  · have : NeZero d := ⟨by omega⟩
    exact high_dimensional h

/-- The same statement on the Borel subtype of the open unit ball. -/
theorem carlier_nazaret_on_ball (d : ℕ) (hd : 2 ≤ d) : @OnBall d ⟨by omega⟩ := by
  have : NeZero d := ⟨by omega⟩
  exact (carlier_nazaret d hd).onBall

end Monge
