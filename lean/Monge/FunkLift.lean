import Monge.FunkAbsolute
import Monge.FunkLaw
import Monge.RotationPair
import Monge.RotationSigma

/-! A scalar coordinate determines the absolute continuity of the two-step law. -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace Monge

theorem funkLaw_ac {d : ℕ} [NeZero d] (hd : 3 ≤ d) (L : FrameLaw d (G d) (sigma d))
    (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x))
    (i j : Fin d)
    (hac : (L.k i (axis j)).map (fun b => ⟪(L.p j b : E d), (axis i : E d)⟫) ≪
      (sigma d).map (fun z : S d => ⟪(z : E d), (axis i : E d)⟫)) :
    funkLaw L i j ≪ sigma d := by
  let H := MulAction.stabilizer (G d) (axis i)
  have hc : IsClosed (H : Set (G d)) := by
    change IsClosed {g : G d | g • axis i = axis i}
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hc.isCompact
  refine funk_absolute (H := ↥H) (funkLaw L i j) (sigma d)
    (fun h => funkLaw_invariant L hk i j h.val h.property)
    (fun h => map_smul_sigma h.val)
    (fun z : S d => ⟪(z : E d), (axis i : E d)⟫) (continuous_subtype_val.inner continuous_const)
    ?_ ?_
  · intro x y hxy
    obtain ⟨g, hg, hfix⟩ := exists_rotation_pair_of_inner_eq hd x (axis i) y (axis i) hxy
    exact ⟨⟨g, hfix⟩, hg⟩
  · rw [funkLaw_coord L hp i j]
    exact hac

end Monge
