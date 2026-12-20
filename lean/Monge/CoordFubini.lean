import Monge.Basic

/-! Reduce a null-set test for a spherical coordinate to line sections of
ambient Lebesgue measure. Neither the spherical density nor polar coordinates
are needed for this reduction. -/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Monge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Translate Lebesgue measure along the axis and interchange the two variables. -/
private theorem coord_translate (x : V) (s : Set ℝ) (hs : MeasurableSet s) :
    (∀ᵐ a : V ∂volume, ⟪x, a⟫ / ‖a‖ ∉ s) ↔
    ∀ᵐ a : V ∂volume, ∀ᵐ t : ℝ ∂volume, ⟪x, t • x + a⟫ / ‖t • x + a‖ ∉ s := by
  let p : V → Prop := fun a => ⟪x, a⟫ / ‖a‖ ∉ s
  have hm : Measurable (fun z : ℝ × V => ⟪x, z.1 • x + z.2⟫ / ‖z.1 • x + z.2‖) := by
    fun_prop
  calc
    _ ↔ ∀ᵐ _t : ℝ ∂volume, ∀ᵐ a : V ∂volume, p a := eventually_const.symm
    _ ↔ ∀ᵐ t : ℝ ∂volume, ∀ᵐ a : V ∂volume, p (t • x + a) :=
      eventually_congr (Eventually.of_forall fun t =>
        (eventually_add_left_iff volume (t • x) (p := p)).symm)
    _ ↔ _ := Measure.ae_ae_comm (p := fun t a => p (t • x + a)) (hm hs.compl)

/-- By reflection invariance, one may replace the fixed axis by the direction
of a Lebesgue variable. The latter can be sliced along the sampled point. -/
theorem coord_sections [Nontrivial V] (ρ : Measure (sphere (0 : V) 1)) [SFinite ρ]
    (hinv : ∀ R : V ≃ₗᵢ[ℝ] V,
      ρ.map (fun x => (⟨R x.val, by simp⟩ : ↥(sphere (0 : V) 1))) = ρ)
    (u : V) (hu : ‖u‖ = 1) (s : Set ℝ) (hs : MeasurableSet s) :
    ρ.map (fun x => ⟪x.val, u⟫) s = 0 ↔
    ∀ᵐ x ∂ρ, ∀ᵐ a : V ∂volume, ∀ᵐ t : ℝ ∂volume,
      ⟪x.val, t • x.val + a⟫ / ‖t • x.val + a‖ ∉ s := by
  let p : ↥(sphere (0 : V) 1) → V → Prop := fun x a => ⟪x.val, a⟫ / ‖a‖ ∉ s
  have hm : Measurable (fun z : ↥(sphere (0 : V) 1) × V => ⟪z.1.val, z.2⟫ / ‖z.2‖) := by fun_prop
  have hu' : Measurable (fun x : ↥(sphere (0 : V) 1) => ⟪x.val, u⟫) := by fun_prop
  have changeAxis (a : V) (ha : a ≠ 0) :
      (∀ᵐ x ∂ρ, ⟪x.val, u⟫ ∉ s) ↔ ∀ᵐ x ∂ρ, p x a := by
    let R := (ℝ ∙ (NormedSpace.normalize a - u))ᗮ.reflection
    have hR : R (NormedSpace.normalize a) = u :=
      Submodule.reflection_sub ((NormedSpace.norm_normalize ha).trans hu.symm)
    let T : sphere (0 : V) 1 → sphere (0 : V) 1 :=
      fun x => ⟨R x.val, by simp⟩
    have hT : Measurable T := (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
    have he (x : ↥(sphere (0 : V) 1)) : ⟪(T x).val, u⟫ = ⟪x.val, a⟫ / ‖a‖ := by
      change ⟪R x.val, u⟫ = _
      rw [← hR, R.inner_map_map, NormedSpace.normalize, real_inner_smul_right, div_eq_mul_inv,
        mul_comm]
    have hmap : ρ.map T = ρ := hinv R
    calc
      _ ↔ ∀ᵐ x ∂ρ.map T, ⟪x.val, u⟫ ∉ s := by rw [hmap]
      _ ↔ ∀ᵐ x ∂ρ, ⟪(T x).val, u⟫ ∉ s :=
        ae_map_iff (p := fun x => ⟪x.val, u⟫ ∉ s) hT.aemeasurable (hu' hs.compl)
      _ ↔ _ := eventually_congr (Eventually.of_forall fun x => by unfold p; rw [he])
  calc
    _ ↔ ∀ᵐ x ∂ρ, ⟪x.val, u⟫ ∉ s := by
      rw [Measure.map_apply hu' hs]
      exact measure_eq_zero_iff_ae_notMem
    _ ↔ ∀ᵐ _a : V ∂volume, ∀ᵐ x ∂ρ, ⟪x.val, u⟫ ∉ s := eventually_const.symm
    _ ↔ ∀ᵐ a : V ∂volume, ∀ᵐ x ∂ρ, p x a :=
      eventually_congr ((Measure.ae_ne volume (0 : V)).mono changeAxis)
    _ ↔ ∀ᵐ x ∂ρ, ∀ᵐ a : V ∂volume, p x a := (Measure.ae_ae_comm (p := p) (hm hs.compl)).symm
    _ ↔ _ := eventually_congr (Eventually.of_forall fun x => coord_translate x.val s hs)

end Monge
