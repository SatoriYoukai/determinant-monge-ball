import Monge.Basic

/-! The special orthogonal group with the operator-norm metric, acting on the sphere. -/

open Metric Topology
open scoped RealInnerProductSpace

noncomputable section
namespace Monge

/-- The determinant-one subgroup of the Euclidean linear isometries. -/
def rotationSubgroup (d : ℕ) : Subgroup (E d ≃ₗᵢ[ℝ] E d) where
  carrier := {f | LinearMap.det f.toLinearEquiv.toLinearMap = 1}
  one_mem' := LinearMap.det_id
  mul_mem' := by
    intro f g hf hg
    change LinearMap.det f.toLinearEquiv.toLinearMap = 1 at hf
    change LinearMap.det g.toLinearEquiv.toLinearMap = 1 at hg
    change LinearMap.det (f.toLinearEquiv.toLinearMap.comp g.toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, hf, hg, one_mul]
  inv_mem' := by
    intro f hf
    change LinearMap.det f.toLinearEquiv.toLinearMap = 1 at hf
    have h := f.toLinearEquiv.det_mul_det_symm
    rw [hf, one_mul] at h
    exact h

abbrev G (d : ℕ) := ↥(rotationSubgroup d)

variable {d : ℕ}

theorem rotation_det (g : G d) : LinearMap.det g.val.toLinearEquiv.toLinearMap = 1 :=
  g.property

/-- The concrete operator underlying a rotation. -/
def rotCLM (g : G d) : E d →L[ℝ] E d :=
  g.val.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem rotCLM_apply (g : G d) (x : E d) : rotCLM g x = g.val x := rfl

theorem rotCLM_injective : Function.Injective (rotCLM (d := d)) := by
  intro g h e
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  exact DFunLike.congr_fun e x

instance instRotationMetricSpace (d : ℕ) : MetricSpace (G d) :=
  MetricSpace.induced rotCLM rotCLM_injective inferInstance

theorem rotCLM_isEmbedding : IsEmbedding (rotCLM (d := d)) :=
  rotCLM_injective.isEmbedding_induced

@[fun_prop] theorem continuous_rotCLM : Continuous (rotCLM (d := d)) :=
  rotCLM_isEmbedding.continuous

instance instRotationMeasurableSpace (d : ℕ) : MeasurableSpace (G d) := borel (G d)

instance instRotationBorelSpace (d : ℕ) : BorelSpace (G d) := ⟨rfl⟩

theorem rotCLM_inv (g : G d) : rotCLM g⁻¹ = ContinuousLinearMap.adjoint (rotCLM g) :=
  g.val.adjoint_eq_symm.symm

instance instRotationTopologicalGroup (d : ℕ) : IsTopologicalGroup (G d) where
  continuous_mul := by
    apply rotCLM_isEmbedding.continuous_iff.mpr
    change Continuous fun p : G d × G d => (rotCLM p.1).comp (rotCLM p.2)
    exact (continuous_rotCLM.comp continuous_fst).clm_comp (continuous_rotCLM.comp continuous_snd)
  continuous_inv := by
    apply rotCLM_isEmbedding.continuous_iff.mpr
    change Continuous fun g : G d => rotCLM g⁻¹
    simp_rw [rotCLM_inv]
    exact ContinuousLinearMap.adjoint.continuous.comp continuous_rotCLM

instance instRotationAction (d : ℕ) : MulAction (G d) (S d) where
  smul g x := ⟨g.val x.val, mem_sphere_zero_iff_norm.mpr <|
    (g.val.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem coe_rotation_smul (g : G d) (x : S d) : (g • x : S d).val = g.val x.val := rfl

instance instRotationContinuousSMul (d : ℕ) : ContinuousSMul (G d) (S d) where
  continuous_smul := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous fun p : G d × S d => rotCLM p.1 p.2.val
    exact (continuous_rotCLM.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)

theorem rotation_inner (g : G d) (x y : S d) :
    ⟪(g • x : S d).val, (g • y : S d).val⟫ = ⟪x.val, y.val⟫ :=
  g.val.inner_map_map x.val y.val

end Monge
