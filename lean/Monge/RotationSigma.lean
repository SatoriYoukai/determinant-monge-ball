import Monge.RotationDef
import Monge.Sphere

/-! Invariance of sphere measure under linear isometries. -/

open MeasureTheory Set Metric
open scoped Pointwise
noncomputable section
namespace Monge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Restrict a linear isometry to the unit sphere. -/
def isometrySphereMap (f : V ≃ₗᵢ[ℝ] V) (x : sphere (0 : V) 1) :
    sphere (0 : V) 1 :=
  ⟨f x.val, mem_sphere_zero_iff_norm.mpr <|
    (f.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property)⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A linear isometry preserves the angular factor of Euclidean volume. -/
theorem map_isometry_toSphere (f : V ≃ₗᵢ[ℝ] V) :
    (volume : Measure V).toSphere.map (isometrySphereMap f) = volume.toSphere := by
  let a := isometrySphereMap f
  have ha : Measurable a :=
    (f.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  have hsurj : Function.Surjective a := fun x =>
    ⟨isometrySphereMap f.symm x, Subtype.ext (f.apply_symm_apply x.val)⟩
  change (volume : Measure V).toSphere.map a = volume.toSphere
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply ha hs, Measure.toSphere_apply' _ (ha hs),
    Measure.toSphere_apply' _ hs]
  let v : (sphere (0 : V) 1) → V := Subtype.val
  let radii : Set ℝ := Ioo 0 1
  change _ * volume (radii • (v '' (a ⁻¹' s))) = _ * volume (radii • (v '' s))
  have himage : (f : V → V) '' (radii • (v '' (a ⁻¹' s))) = radii • (v '' s) := by
    simp only [← Set.image2_smul]
    rw [Set.image_image2_distrib_right (fun r x => f.map_smul r x)]
    rw [Set.image_image, show (fun x => f (v x)) = (fun x => v (a x)) from rfl,
      ← Set.image_image v a (a ⁻¹' s), Set.image_preimage_eq s hsurj]
  have hf : MeasurableEmbedding (f : V → V) := f.toHomeomorph.measurableEmbedding
  have hpreimage := f.injective.preimage_image (radii • (v '' (a ⁻¹' s)))
  rw [himage] at hpreimage
  rw [← hpreimage, ← hf.map_apply, f.measurePreserving.map_eq]

/-- Rotations preserve the normalized angular factor of Euclidean volume. -/
theorem map_smul_sigma {d : ℕ} [NeZero d] (g : G d) :
    (sigma d).map (fun x : S d => g • x) = sigma d := by
  change (sigma d).map (isometrySphereMap g.val) = sigma d
  simp only [sigma, Measure.map_smul, map_isometry_toSphere]

end Monge
