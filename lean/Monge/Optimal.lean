import Monge.Uniform
import Monge.Hadamard

/-! A sharp bound over all couplings and equality for the deterministic construction. -/

open MeasureTheory Metric

namespace Monge

theorem continuous_cost {d : ℕ} : Continuous (cost (d := d)) := by
  have hc : Continuous (fun x : Tuple d => Matrix.of fun i j : Fin d => x j i) := by
    refine continuous_matrix fun i j => ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_apply j)
  exact hc.matrix_det

theorem integrable_moment (d : ℕ) : Integrable (fun x : E d => ‖x‖ ^ d) (mu d) := by
  refine (integrable_const (μ := mu d) (1 : ℝ)).mono'
    (continuous_id.norm.pow d).aestronglyMeasurable ?_
  filter_upwards [ae_mem_B d] with x hx
  have hnorm : ‖x‖ < 1 := by simpa [B, mem_ball] using hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_one₀ (norm_nonneg _) hnorm.le

variable {d : ℕ} [NeZero d] {γ : Measure (Tuple d)} {T : E d → Tuple d}

/-- Each term in the separable bound has the same integral, by the marginal condition. -/
theorem Coupling.cost_bounds (h : Coupling γ) :
    Integrable cost γ ∧ value γ ≤ ∫ x, ‖x‖ ^ d ∂mu d := by
  let f : Fin d → Tuple d → ℝ := fun i x => ‖x i‖ ^ d
  have hi (i : Fin d) : Integrable (f i) γ := by
    have hp : MeasurePreserving (fun x : Tuple d => x i) γ (mu d) :=
      ⟨measurable_pi_apply i, h.2 i⟩
    exact hp.integrable_comp_of_integrable (integrable_moment d)
  have he (i : Fin d) : (∫ x, f i x ∂γ) = ∫ y, ‖y‖ ^ d ∂mu d := by
    rw [← h.2 i]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (continuous_id.norm.pow d).aestronglyMeasurable).symm
  have hb : Integrable (fun x => (∑ i, f i x) / (d : ℝ)) γ :=
    (integrable_finsetSum Finset.univ (f := f) (fun i _ => hi i)).div_const _
  have hc : Integrable cost γ := by
    refine hb.mono' continuous_cost.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_cost_le x
  refine ⟨hc, ?_⟩
  calc
    value γ ≤ ∫ x, (∑ i, f i x) / (d : ℝ) ∂γ :=
      integral_mono hc hb (fun x => (le_abs_self _).trans (abs_cost_le x))
    _ = ∫ y, ‖y‖ ^ d ∂mu d := by
      rw [integral_div, integral_finsetSum Finset.univ (f := f) (fun i _ => hi i)]
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))

theorem Coupling.integrable_cost (h : Coupling γ) : Integrable cost γ :=
  h.cost_bounds.1

theorem value_le_moment (h : Coupling γ) : value γ ≤ ∫ x, ‖x‖ ^ d ∂mu d :=
  h.cost_bounds.2

theorem BallGraph.coupling (h : BallGraph d T) : Coupling ((mu d).map T) := by
  refine ⟨Measure.isProbabilityMeasure_map h.1.aemeasurable, fun i => ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) h.1]
  exact h.2.2.2.1 i

/-- Under the pushforward, the first column determines the entire tuple almost surely. -/
theorem BallGraph.ae_graph (h : BallGraph d T) :
    ∀ᵐ y ∂(mu d).map T, y = T (y 0) := by
  have hm : Measurable (fun y : Tuple d => T (y 0)) := h.1.comp (measurable_pi_apply 0)
  refine (ae_map_iff (p := fun y => y = T (y 0)) h.1.aemeasurable
    (measurableSet_eq_fun measurable_id hm)).2 ?_
  exact ae_of_all _ fun x => (congrArg T (h.2.1 x)).symm

theorem BallGraph.value_eq_integral (h : BallGraph d T) :
    value ((mu d).map T) = ∫ x, cost (T x) ∂mu d :=
  integral_map h.1.aemeasurable continuous_cost.aestronglyMeasurable

theorem BallGraph.value_eq_moment (h : BallGraph d T) :
    value ((mu d).map T) = ∫ x, ‖x‖ ^ d ∂mu d :=
  h.value_eq_integral.trans (integral_congr_ae h.2.2.2.2)

theorem answer_of_ballGraph (h : BallGraph d T) : Answer d := by
  refine ⟨T, h, h.coupling, h.value_eq_integral.symm, fun γ hγ => ?_⟩
  exact (value_le_moment hγ).trans_eq h.value_eq_moment.symm

end Monge
