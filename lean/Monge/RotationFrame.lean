import Monge.RotationDef

/-! Column projections of rotations and the positive orientation of every resulting frame. -/

open scoped RealInnerProductSpace

noncomputable section
namespace Monge

variable {d : ℕ}

/-- The coordinate unit vector, viewed as a point on the unit sphere. -/
def axis (i : Fin d) : S d :=
  ⟨EuclideanSpace.basisFun (Fin d) ℝ i, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i)⟩

theorem axis_orthogonal {i j : Fin d} (hij : i ≠ j) :
    ⟪(axis i : E d), (axis j : E d)⟫ = 0 :=
  (EuclideanSpace.basisFun (Fin d) ℝ).inner_eq_zero hij

/-- Evaluation on a coordinate unit vector. -/
def P (i : Fin d) : C(G d, S d) :=
  ⟨fun g => g • axis i, continuous_id.smul continuous_const⟩

theorem P_apply (i : Fin d) (g : G d) : P i g = g • axis i := rfl

theorem P_mul (i : Fin d) (g h : G d) : P i (g * h) = g • P i h :=
  mul_smul g h (axis i)

@[simp] theorem P_one (i : Fin d) : P i 1 = axis i := rfl

theorem P_orthogonal {i j : Fin d} (hij : i ≠ j) (g : G d) :
    ⟪(P i g : E d), (P j g : E d)⟫ = 0 :=
  (rotation_inner g (axis i) (axis j)).trans (axis_orthogonal hij)

theorem P_isFrame (g : G d) : IsFrame (fun i => (P i g : E d)) := by
  constructor
  · exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp_linearIsometryEquiv g.val
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    let f := g.val.toLinearEquiv.toLinearMap
    have hm : (Matrix.of fun i j : Fin d => (P j g : E d) i) =
        LinearMap.toMatrix b.toBasis b.toBasis f := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
      rfl
    unfold cost
    rw [hm, LinearMap.det_toMatrix]
    exact rotation_det g

end Monge
