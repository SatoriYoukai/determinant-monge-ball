import Monge.HaarAssembly
import Monge.HaarFiber
import Monge.Rotation

/-! Continuous disintegration of Haar frames on the rotation group. -/

open MeasureTheory
namespace Monge

/-- In dimension at least three the conditional law of any other column is the common
equatorial law, and left translation carries the conditional frame laws to each other. -/
theorem exists_haar_law {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    ∃ L : FrameLaw d (G d) (sigma d), L.p = P ∧
      ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x) := by
  let ha := fun (i : Fin d) => exists_rotation hd (axis i)
  let k := fun i => HaarFiber.k (axis i) (ha i)
  refine HaarFiber.assemble hd (sigma d) map_smul_sigma P P_isFrame P_mul
    (fun _ _ h => P_orthogonal h) (fun x y z => exists_rotation_pair hd x y x z)
    k (fun i => HaarFiber.prob (axis i) (ha i)) ?_
    (fun a i => HaarFiber.equiv (axis i) (ha i) a)
    (fun i => HaarFiber.continuous_avg (axis i) (ha i))
  intro i x
  exact HaarFiber.fiber (axis i) (ha i) x

end Monge
