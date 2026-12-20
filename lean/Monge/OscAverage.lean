import Monge.Phase

/-! Averaging a rapidly rotating circle variable against an absolutely continuous law. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Monge

private lemma tendsto_translation_L1 {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun u : ℝ => ∫ x, ‖g (x + u) - g x‖) (𝓝 0) (𝓝 0) := by
  let T : ℝ → C(ℝ, ℝ) := fun u => ⟨fun x => x + u, by fun_prop⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.add continuous_fst)
  have hmp (u : ℝ) : MeasurePreserving (T u) volume volume :=
    measurePreserving_add_right volume u
  let F := fun u => Lp.compMeasurePreserving (T u) (hmp u) (hg.toL1 g)
  have hF : Continuous F :=
    (continuous_const (y := hg.toL1 g)).compMeasurePreservingLp hT hmp (by simp)
  have hae (u : ℝ) : (F u : ℝ → ℝ) =ᵐ[volume] fun x => g (x + u) :=
    (Lp.coeFn_compMeasurePreserving (hg.toL1 g) (hmp u)).trans
      ((hmp u).quasiMeasurePreserving.ae_eq hg.coeFn_toL1)
  have h := (hF.tendsto 0).dist (tendsto_const_nhds (x := F 0))
  rw [dist_self] at h
  refine h.congr' (.of_forall fun u => ?_)
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hae u, hae 0] with x hx hx0
  simp only [hx, hx0, add_zero, dist_eq_norm]

/-- A fixed phase shift is a translation of size t/r on the line. -/
private lemma tendsto_phase_diff (ν : Measure ℝ) [IsFiniteMeasure ν] (hac : ν ≪ volume)
    (b : C(CircleOne, ℝ)) (t : CircleOne) :
    Tendsto (fun r : ℝ => (∫ y, b ↑(r * y) ∂ν) - ∫ y, b (↑(r * y) + t) ∂ν)
      atTop (𝓝 0) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  let g := fun x => (ν.rnDeriv volume x).toReal
  have hg : Integrable g := Measure.integrable_toReal_rnDeriv
  have hlim : Tendsto (fun r : ℝ => s / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hbound := ((tendsto_translation_L1 hg).comp hlim).mul_const ‖b‖
  rw [zero_mul] at hbound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let f : ℝ → ℝ := fun y => b (↑(r * y) + (s : CircleOne))
  have hf : Continuous f :=
    b.continuous.comp (((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const (y := r) |>.mul continuous_id')).add (continuous_const (y := (s : CircleOne))))
  have hb : ∀ᵐ y, ‖f y‖ ≤ ‖b‖ := .of_forall fun _ => b.norm_coe_le_norm _
  have hshift : Integrable (fun x => g (x + s / r)) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving
      (measurePreserving_add_right volume (s / r)))
  have heq : (∫ y, b ↑(r * y) ∂ν) = ∫ y, g (y + s / r) * f y := by
    rw [← integral_toReal_rnDeriv_mul hac]
    change (∫ y, g y * b ↑(r * y)) = _
    rw [← integral_add_right_eq_self (fun y => g y * b ↑(r * y)) (s / r)]
    simp only [f, mul_add, mul_div_cancel₀ _ hr.ne', AddCircle.coe_add]
  change ‖(∫ y, b ↑(r * y) ∂ν) - ∫ y, f y ∂ν‖ ≤ (∫ x, ‖g (x + s / r) - g x‖) * ‖b‖
  rw [heq, ← integral_toReal_rnDeriv_mul hac (f := f)]
  change ‖(∫ y, g (y + s / r) * f y) - ∫ y, g y * f y‖ ≤ _
  rw [← integral_sub (hshift.mul_bdd hf.aestronglyMeasurable hb)
      (hg.mul_bdd hf.aestronglyMeasurable hb), ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hshift.sub hg).norm.mul_const ‖b‖)
  filter_upwards [hb] with x hx
  change ‖g (x + s / r) * f x - g x * f x‖ ≤ ‖g (x + s / r) - g x‖ * ‖b‖
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- A finite absolutely continuous measure on the line becomes equidistributed
on the unit circle under large real dilations, with its original total mass. -/
theorem tendsto_circle_average_ac (ν : Measure ℝ) [IsFiniteMeasure ν] (hac : ν ≪ volume)
    (b : C(CircleOne, ℝ)) :
    Tendsto (fun r : ℝ => ∫ y, b ↑(r * y) ∂ν) atTop
      (𝓝 (ν.real univ * ∫ t, b t ∂dt)) := by
  let A := fun (r : ℝ) (t : CircleOne) => ∫ y, b (↑(r * y) + t) ∂ν
  let I := fun r : ℝ => ∫ y, b ↑(r * y) ∂ν
  have hprod (r : ℝ) :
      Integrable (fun z : CircleOne × ℝ => b (↑(r * z.2) + z.1)) (dt.prod ν) := by
    have hc : Continuous (fun z : CircleOne × ℝ => b (↑(r * z.2) + z.1)) :=
      b.continuous.comp (((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.mul continuous_snd)).add continuous_fst)
    exact Integrable.of_bound hc.aestronglyMeasurable ‖b‖ (.of_forall fun _ =>
      b.norm_coe_le_norm _)
  have hA (r : ℝ) : Integrable (A r) dt := (hprod r).integral_prod_left
  have hmean (r : ℝ) : (∫ t, A r t ∂dt) = ν.real univ * ∫ t, b t ∂dt := by
    unfold A
    rw [integral_integral_swap (f := fun t y => b (↑(r * y) + t)) (hprod r)]
    simp_rw [integral_add_left_eq_self (μ := dt) b]
    rw [integral_const, smul_eq_mul]
  have hlim : Tendsto (fun r => ∫ t, I r - A r t ∂dt) atTop
      (𝓝 (∫ _ : CircleOne, (0 : ℝ) ∂dt)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖b‖ * ν.real univ + ‖b‖ * ν.real univ)
      (.of_forall fun r => ((integrable_const (I r)).sub (hA r)).aestronglyMeasurable)
      (.of_forall fun r => .of_forall fun t => ?_) (integrable_const _)
      (.of_forall fun t => tendsto_phase_diff ν hac b t)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_integral_le_of_norm_le_const (.of_forall fun _ => b.norm_coe_le_norm _)
    · exact norm_integral_le_of_norm_le_const (.of_forall fun _ => b.norm_coe_le_norm _)
  rw [integral_zero] at hlim
  rw [← tendsto_sub_nhds_zero_iff]
  refine hlim.congr' (.of_forall fun r => ?_)
  rw [integral_sub (integrable_const _) (hA r), hmean]
  simp [I]

end Monge
