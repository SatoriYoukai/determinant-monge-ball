import Monge.Basic

/-! The normalized coordinate on an affine line has Lebesgue measure class on (-1,1). -/

open MeasureTheory Set

namespace Monge

/-- Both the coordinate and its inverse preserve null sets by differentiability. -/
theorem coord_line (k c : ℝ) (hk : 0 < k) (s : Set ℝ) (hs : MeasurableSet s) :
    (∀ᵐ t : ℝ ∂volume, (t+c) / Real.sqrt ((t+c)^2 + k) ∉ s) ↔
    (∀ᵐ r : ℝ ∂volume.restrict (Set.Ioo (-1:ℝ) 1), r ∉ s) := by
  let f : ℝ → ℝ := fun t => (t+c) / Real.sqrt ((t+c)^2 + k)
  let g : ℝ → ℝ := fun r => r * Real.sqrt (k / (1 - r^2)) - c
  have hpos (t : ℝ) : 0 < (t+c)^2 + k := by positivity
  have hgap (r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - r^2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one r).mpr (abs_lt.mpr hr))
  have hden (t : ℝ) : 1 - (f t)^2 = k / ((t+c)^2 + k) := by
    dsimp only [f]
    rw [div_pow, Real.sq_sqrt (hpos t).le, eq_div_iff (hpos t).ne',
      sub_mul, one_mul, div_mul_cancel₀ _ (hpos t).ne', add_sub_cancel_left]
  have hmem (t : ℝ) : f t ∈ Ioo (-1 : ℝ) 1 := by
    apply abs_lt.mp
    apply (sq_lt_one_iff_abs_lt_one _).mp
    apply sub_pos.mp
    rw [hden]
    exact div_pos hk (hpos t)
  have hgf (t : ℝ) : g (f t) = t := by
    dsimp only [g]
    rw [hden, div_div_cancel₀ hk.ne']
    exact (congrArg (fun y => y - c) (div_mul_cancel₀ (t+c)
      (Real.sqrt_pos.mpr (hpos t)).ne')).trans (add_sub_cancel_right t c)
  have hfg (r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) : f (g r) = r := by
    have hp := div_pos hk (hgap r hr)
    have hd : (r * Real.sqrt (k / (1 - r^2)))^2 + k = k / (1 - r^2) := by
      rw [mul_pow, Real.sq_sqrt hp.le]
      have he := mul_div_cancel₀ k (hgap r hr).ne'
      rw [sub_mul, one_mul] at he
      linear_combination -he
    dsimp only [f, g]
    rw [sub_add_cancel, hd, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne']
  have hf : DifferentiableOn ℝ f (f ⁻¹' s) := by
    intro t _
    have ht : DifferentiableAt ℝ (fun x : ℝ => x+c) t :=
      differentiableAt_id.add (differentiableAt_const c)
    exact (ht.div (((ht.pow 2).add (differentiableAt_const k)).sqrt (hpos t).ne')
      (Real.sqrt_pos.mpr (hpos t)).ne').differentiableWithinAt
  have hg : DifferentiableOn ℝ g (s ∩ Ioo (-1 : ℝ) 1) := by
    intro r hr
    have hp := hgap r hr.2
    have ht : DifferentiableAt ℝ (fun x : ℝ => 1 - x^2) r :=
      (differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)
    have hu := ((differentiableAt_const k).div ht hp.ne').sqrt (div_pos hk hp).ne'
    exact ((differentiableAt_id.mul hu).sub (differentiableAt_const c)).differentiableWithinAt
  simp only [ae_iff, not_not, ofPred_mem_eq, Measure.restrict_apply hs]
  change volume (f ⁻¹' s) = 0 ↔ volume (s ∩ Ioo (-1 : ℝ) 1) = 0
  constructor
  · intro h
    refine measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf h)
    intro r hr
    refine ⟨g r, ?_, hfg r hr.2⟩
    exact show f (g r) ∈ s from (hfg r hr.2).symm ▸ hr.1
  · intro h
    refine measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg h)
    exact fun t ht => ⟨f t, ⟨ht, hmem t⟩, hgf t⟩

end Monge
