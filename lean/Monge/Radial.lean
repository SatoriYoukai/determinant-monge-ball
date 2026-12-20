import Monge.Polar

/-!
# Radial extension of a Borel graph of oriented frames

The direction at zero can be chosen arbitrarily. Multiplication by the radius
makes every lifted column zero there. In particular the first column is the
identity everywhere, including at the origin.
-/

open MeasureTheory Set Metric
noncomputable section
namespace Monge

theorem cost_smul_all {d : ℕ} (r : ℝ) (v : Tuple d) :
    cost (fun i => r • v i) = r ^ d * cost v := by
  have h : (Matrix.of fun i j : Fin d => (r • v j) i) =
      r • (Matrix.of fun i j : Fin d => v j i) := by
    ext i j
    simp [PiLp.smul_apply]
  unfold cost
  rw [h, Matrix.det_smul, Fintype.card_fin]

namespace Radial

variable {d : ℕ} [NeZero d]

/-- A Borel direction function, with a fixed choice at zero. -/
def direction (x : E d) : S d := by
  classical
  exact if hx : x ∈ ({0}ᶜ : Set (E d)) then
    (homeomorphUnitSphereProd (E d) ⟨x, hx⟩).1
  else Classical.choice (nonempty_of_isProbabilityMeasure (sigma d))

theorem measurable_direction : Measurable (direction (d := d)) := by
  classical
  exact (homeomorphUnitSphereProd (E d)).measurable.fst.dite
    (g := fun _ => Classical.choice (nonempty_of_isProbabilityMeasure (sigma d)))
    measurable_const (measurableSet_singleton _).compl

theorem recover (x : E d) : ‖x‖ • (direction x).val = x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : x ∈ ({0}ᶜ : Set (E d)) := hx
    rw [direction, dif_pos hx']
    simp [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

def assemble (p : S d × Ioi (0 : ℝ)) : E d := p.2.val • p.1.val

omit [NeZero d] in
theorem measurable_assemble : Measurable (assemble (d := d)) :=
  measurable_snd.subtype_coe.smul measurable_fst.subtype_coe

omit [NeZero d] in
theorem norm_assemble (p : S d × Ioi (0 : ℝ)) : ‖assemble p‖ = p.2.val := by
  rw [assemble, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < p.2.val from p.2.property),
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

theorem direction_assemble (p : S d × Ioi (0 : ℝ)) : direction (assemble p) = p.1 := by
  let e := homeomorphUnitSphereProd (E d)
  have h : assemble p ∈ ({0}ᶜ : Set (E d)) := (e.symm p).property
  rw [direction, dif_pos h]
  exact congrArg Prod.fst (e.apply_symm_apply p)

/-- Pulling a null exceptional set of directions back to the ball preserves nullness. -/
theorem direction_quasi :
    Measure.QuasiMeasurePreserving direction (mu d) (sigma d) := by
  obtain ⟨ρ, _, hρ⟩ := exists_radial_law d
  change ((sigma d).prod ρ).map assemble = mu d at hρ
  have he : direction ∘ assemble (d := d) = Prod.fst := funext direction_assemble
  refine ⟨measurable_direction, ?_⟩
  rw [← hρ, Measure.map_map measurable_direction measurable_assemble, he]
  exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous

/-- Extend one spherical column by positive homogeneity. -/
def liftColumn (f : S d → S d) (x : E d) : E d := ‖x‖ • (f (direction x)).val

theorem measurable_liftColumn {f : S d → S d} (hf : Measurable f) :
    Measurable (liftColumn f) :=
  measurable_id.norm.smul (hf.comp measurable_direction).subtype_coe

theorem norm_liftColumn (f : S d → S d) (x : E d) : ‖liftColumn f x‖ = ‖x‖ := by
  rw [liftColumn, norm_smul, Real.norm_eq_abs, abs_norm,
    mem_sphere_zero_iff_norm.mp (f (direction x)).property, mul_one]

/-- Changing only the direction by a measure-preserving function preserves the ball law. -/
theorem map_liftColumn {f : S d → S d} (hf : MeasurePreserving f (sigma d) (sigma d)) :
    (mu d).map (liftColumn f) = mu d := by
  obtain ⟨ρ, hσ, hρ⟩ := exists_radial_law d
  change ((sigma d).prod ρ).map assemble = mu d at hρ
  have he : liftColumn f ∘ assemble = assemble ∘ Prod.map f id := by
    funext p
    rw [Function.comp_apply, liftColumn, direction_assemble, norm_assemble]
    rfl
  have hp := hf.prod (MeasurePreserving.id ρ)
  rw [← hρ, Measure.map_map (measurable_liftColumn hf.measurable) measurable_assemble,
    he, ← Measure.map_map measurable_assemble hp.measurable, hp.map_eq]

end Radial

open Radial

/-- A graph of positively oriented frames on the sphere induces an optimal-cost
graph on the ball by keeping the radius fixed in each column. -/
theorem ballGraph_of_angular {d : ℕ} [NeZero d] (h : Angular d (sigma d)) :
    ∃ T : E d → Tuple d, BallGraph d T := by
  obtain ⟨U, hU, hfirst, hmap, hframe⟩ := h
  let f : Fin d → S d → S d := fun i x => U x i
  have hf (i : Fin d) : Measurable (f i) := (measurable_pi_apply i).comp hU
  refine ⟨fun x i => liftColumn (f i) x, measurable_pi_iff.mpr
    (fun i => measurable_liftColumn (hf i)), ?_, ?_, ?_, ?_⟩
  · intro x
    change ‖x‖ • (U (direction x) 0).val = x
    rw [hfirst, recover]
  · intro x hx i
    simpa only [B, mem_ball, dist_zero_right, norm_liftColumn] using hx
  · exact fun i => map_liftColumn ⟨hf i, hmap i⟩
  · filter_upwards [direction_quasi.ae hframe] with x hx
    change cost (fun i => ‖x‖ • (U (direction x) i).val) = ‖x‖ ^ d
    rw [cost_smul_all, hx.2, mul_one]

end Monge
