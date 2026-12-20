import Monge.Sphere
import Monge.Uniform

/-! Polar factorization of the uniform probability on the open ball. -/

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Monge

private theorem map_polar_volume (d : ℕ) [NeZero d] :
    ((volume : Measure (E d)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))).map
        (fun p : S d × Ioi (0 : ℝ) => p.2.val • (p.1.val : E d)) = volume := by
  let e := homeomorphUnitSphereProd (E d)
  have hcomp : (Subtype.val ∘ e.symm) ∘ e = Subtype.val := by
    funext x
    simp
  change Measure.map (Subtype.val ∘ e.symm) _ = _
  rw [← (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd.map_eq,
    Measure.map_map (measurable_subtype_coe.comp e.symm.measurable) e.measurable,
    hcomp, map_comap_subtype_coe (measurableSet_singleton _).compl,
    restrict_compl_singleton]

/-- Independent sampling of a uniform direction and a positive radius gives the
uniform ball law. The radial factor is the power density cut off at radius one. -/
theorem exists_radial_law (d : ℕ) [NeZero d] :
    ∃ ρ : Measure (Ioi (0 : ℝ)), SigmaFinite ρ ∧
      ((sigma d).prod ρ).map
        (fun p : S d × Ioi (0 : ℝ) => p.2.val • (p.1.val : E d)) = mu d := by
  let τ := (volume : Measure (E d)).toSphere
  let ν := Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)
  let R : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr one_pos⟩
  let f := fun p : S d × Ioi (0 : ℝ) => p.2.val • (p.1.val : E d)
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : f ⁻¹' B d = univ ×ˢ Iio R := by
    ext ⟨x, r⟩
    have hr : 0 < (r : ℝ) := mem_Ioi.mp r.property
    change (r.val • (x : E d) ∈ ball (0 : E d) 1) ↔ True ∧ r.val < 1
    rw [mem_ball, dist_zero_right]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp x.property,
      mul_one, true_and]
  have hball : (τ.prod (ν.restrict (Iio R))).map f = volume.restrict (B d) := by
    have hvol : (τ.prod ν).map f = volume := map_polar_volume d
    rw [← hvol, Measure.restrict_map hf (measurableSet_B d), hpre,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hτ : τ univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hτ' : τ univ ≠ ∞ := measure_ne_top _ _
  let c := τ univ * (volume (B d))⁻¹
  refine ⟨c • ν.restrict (Iio R), ?_, ?_⟩
  · have hc : c < ∞ :=
      ENNReal.mul_lt_top hτ'.lt_top (ENNReal.inv_lt_top.mpr (volume_B_pos d))
    have : IsFiniteMeasure (c • ν.restrict (Iio R)) := by
      constructor
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      apply ENNReal.mul_lt_top hc
      unfold ν
      rw [Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top
    infer_instance
  · change (((τ univ)⁻¹ • τ).prod (c • ν.restrict (Iio R))).map f = _
    rw [mu, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      show (τ univ)⁻¹ * c = (volume (B d))⁻¹ from ENNReal.inv_mul_cancel_left hτ hτ',
      Measure.map_smul, hball]

end Monge
