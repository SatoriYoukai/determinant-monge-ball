import Monge.Equator
import Monge.FunkAscoli
import Monge.FunkLift

/-! Compactness of the square of equatorial averaging on the sphere. -/

open MeasureTheory

namespace Monge

/-- Two orthogonal steps have an absolutely continuous endpoint law. Translating
this law by rotations gives a compact operator on continuous functions. -/
theorem funk_compact {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (L : FrameLaw d (G d) (sigma d)) (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x)) :
    IsCompactOperator (L.F.comp L.F) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hc := equator_coord hd L hp hk i j hij (axis j) (axis i) (axis_orthogonal hij.symm)
  have hac := funkLaw_ac hd L hp hk i j (hc.trans (sphere_coord hd (axis i)).2)
  exact funk_ascoli (G := G d) (axis i) (exists_rotation hd (axis i)) (sigma d)
    (funkLaw L i j) map_smul_sigma hac (L.F.comp L.F) (funkLaw_eval L hp hk i j hij)

end Monge
