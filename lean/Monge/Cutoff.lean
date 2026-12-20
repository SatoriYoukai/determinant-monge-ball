import Monge.Phase

/-! Suppress oscillation at the zero section while retaining almost all mass. -/

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Monge.FrameLaw

theorem exists_phase_cutoff {d : ℕ} {σ : Measure (S d)} [IsProbabilityMeasure σ]
    (u : S d) (hu : ∀ᵐ (x : S d) ∂σ, ⟪(x : E d), (u : E d)⟫ ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : C(S d, ℝ), (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x < 1) ∧
      (∀ x : S d, ⟪(x : E d), (u : E d)⟫ = 0 → χ x = 0) ∧
      (∫ x, 1 - χ x ∂σ) < ε := by
  let r (n : ℕ) (x : S d) := ((n : ℝ) * |⟪(x : E d), (u : E d)⟫| + 1)⁻¹
  have hc (n : ℕ) : Continuous (r n) := by
    unfold r
    exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  have hp (n : ℕ) (x : S d) : 0 < r n x := by unfold r; positivity
  have hb (n : ℕ) (x : S d) : r n x ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact le_add_of_nonneg_left (by positivity)
  have ht : Tendsto (fun n => ∫ x, r n x ∂σ) atTop (𝓝 (∫ _ : S d, (0 : ℝ) ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hc n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (hp n x)]
        exact hb n x
    · filter_upwards [hu] with x hx
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hx)))
  rw [integral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨⟨fun x => 1 - r n x, continuous_const.sub (hc n)⟩,
    fun x => sub_nonneg.mpr (hb n x), fun x => sub_lt_self _ (hp n x), ?_, ?_⟩
  · intro x hx
    change 1 - r n x = 0
    simp [r, hx]
  · change (∫ x, 1 - (1 - r n x) ∂σ) < ε
    simpa only [sub_sub_cancel] using hn

end Monge.FrameLaw
