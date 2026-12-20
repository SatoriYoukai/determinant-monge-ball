import Monge.RotationDef

/-! Unit spheres in the hyperplanes perpendicular to given unit vectors. -/

open Metric Submodule
open scoped RealInnerProductSpace

noncomputable section
namespace Monge

variable {d : ℕ}

abbrev equatorSpace (x : S d) : Submodule ℝ (E d) :=
  (ℝ ∙ (x : E d))ᗮ

abbrev EquatorSphere (x : S d) :=
  ↥(sphere (0 : equatorSpace x) 1)

def equatorInclusion (x : S d) (y : EquatorSphere x) : S d :=
  ⟨y.val.val, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.property)⟩

theorem continuous_equatorInclusion (x : S d) : Continuous (equatorInclusion x) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem equatorInclusion_orthogonal (x : S d) (y : EquatorSphere x) :
    ⟪(x : E d), (equatorInclusion x y : E d)⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp y.val.property

theorem equatorSpace_dim (hd : 3 ≤ d) (x : S d) :
    2 ≤ Module.finrank ℝ (equatorSpace x) := by
  have hxnorm := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : E d) ≠ 0 := by
    intro h
    simp [h] at hxnorm
  have h := finrank_add_finrank_orthogonal (ℝ ∙ (x : E d))
  rw [finrank_span_singleton hx, finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ (equatorSpace x) = d at h
  omega

/-- A rotation fixing the pole restricts to a linear isometry of its orthogonal hyperplane. -/
def equatorRestriction (x : S d) (a : G d) (ha : a • x = x) :
    equatorSpace x ≃ₗᵢ[ℝ] equatorSpace x := by
  have hfix : a.val (x : E d) = (x : E d) := congrArg Subtype.val ha
  have hinner (z : E d) : ⟪(x : E d), a.val z⟫ = ⟪(x : E d), z⟫ := calc
    _ = ⟪a.val (x : E d), a.val z⟫ := by rw [hfix]
    _ = _ := a.val.inner_map_map _ _
  have hmap : (equatorSpace x).map (a.val : E d →ₗ[ℝ] E d) = equatorSpace x := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.mp hz
      change a.val y = z at hyz
      rw [← hyz, mem_orthogonal_singleton_iff_inner_right, hinner]
      exact mem_orthogonal_singleton_iff_inner_right.mp hy
    · intro hz
      refine Submodule.mem_map.mpr ⟨a.val.symm z, ?_, a.val.apply_symm_apply z⟩
      rw [mem_orthogonal_singleton_iff_inner_right, ← hinner (a.val.symm z),
        a.val.apply_symm_apply]
      exact mem_orthogonal_singleton_iff_inner_right.mp hz
  exact ((a.val).submoduleMap (equatorSpace x)).trans (LinearIsometryEquiv.ofEq _ _ hmap)

theorem equatorRestriction_apply (x : S d) (a : G d) (ha : a • x = x)
    (z : equatorSpace x) :
    (equatorRestriction x a ha z : E d) = a.val z := rfl

end Monge
