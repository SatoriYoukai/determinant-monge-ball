import Monge.Basic

/-! A continuous smoothing kernel whose average over an arc retains almost all its
squared mass. The loss is bounded by the length of the two end strips. -/

open MeasureTheory
noncomputable section

namespace Monge.Predict

local notation "T" => AddCircle (1 : ℝ)
local notation "m" => (@AddCircle.haarAddCircle 1 inferInstance)

private theorem normalizedTent {r : ℝ} (hr : 0 < r) :
    ∃ k : C(T, ℝ), (∀ t, 0 ≤ k t) ∧ (∫ t, k t ∂m) = 1 ∧
      ∀ t, r ≤ ‖t‖ → k t = 0 := by
  let f : T → ℝ := fun t => max (r - ‖t‖) 0
  have hf : Continuous f := (continuous_const.sub continuous_id.norm).max continuous_const
  have hn : 0 ≤ f := fun _ => le_max_right _ _
  have hp : 0 < ∫ t, f t ∂m := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0) hf
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) hn ?_
    simpa [f, max_eq_left hr.le] using hr.ne'
  refine ⟨⟨fun t => f t / (∫ u, f u ∂m), hf.div_const _⟩, ?_, ?_, ?_⟩
  · exact fun t => div_nonneg (hn t) hp.le
  · change (∫ t, f t / (∫ u, f u ∂m) ∂m) = 1
    rw [integral_div, div_self hp.ne']
  · intro t ht
    change (max (r - ‖t‖) 0) / (∫ u, f u ∂m) = 0
    rw [max_eq_right (sub_nonpos.mpr ht), zero_div]

private theorem fullPeriod (f : T → ℝ) (a : ℝ) :
    (∫ s in a..a + 1, f (s : T)) = ∫ t, f t ∂m := by
  rw [AddCircle.intervalIntegral_preimage 1 a f, AddCircle.integral_haarAddCircle,
    inv_one, one_smul]

/-- In the interior of the arc the complementary arc misses the support of the kernel. -/
private theorem interiorMass {r : ℝ} (hr : 0 < r) (k : C(T, ℝ))
    (hm : (∫ t, k t ∂m) = 1) (hsupp : ∀ t, r ≤ ‖t‖ → k t = 0)
    {a b t : ℝ} (hb : b ≤ a + 1) (hl : a + r ≤ t) (hu : t ≤ b - r) :
    (∫ s in a..b, k ((t : T) - (s : T))) = 1 := by
  have hc : Continuous (fun s : ℝ => k (s : T)) :=
    k.continuous.comp (AddCircle.continuous_mk' 1)
  have hzero : (∫ s in (t - a)..(t - b + 1), k (s : T)) = 0 := by
    calc
      _ = ∫ _ in (t - a)..(t - b + 1), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) ?_
        intro s hs
        have hs₀ : 0 ≤ s := by linarith [hs.1]
        have hs₁ : s < 1 := by linarith [hs.2]
        apply hsupp
        rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hs₀, hs₁⟩]
        exact le_min (by linarith [hs.1]) (by linarith [hs.2])
      _ = 0 := by simp
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (t - b) (t - a)) (hc.intervalIntegrable (t - a) (t - b + 1))
  rw [hzero, add_zero, fullPeriod k, hm] at hi
  exact (intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (fun s : ℝ => k (s : T)) t).trans hi

/-- The loss of squared mass is at most the prescribed total boundary width,
uniformly over all arcs of length at most one. -/
theorem kernel (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : C(T, ℝ), (∀ t, 0 ≤ k t) ∧ (∫ t, k t ∂m) = 1 ∧
      ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
        b - a - δ ≤ ∫ t, (∫ s in a..b, k (t - (s : T))) ^ 2 ∂m := by
  have hr := half_pos hδ
  obtain ⟨k, hn, hm, hsupp⟩ := normalizedTent hr
  refine ⟨k, hn, hm, ?_⟩
  intro a b _ hb
  by_cases h : a + δ / 2 ≤ b - δ / 2
  · let F : T → ℝ := fun t => ∫ s in a..b, k (t - (s : T))
    have hF : Continuous F := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t : T => fun s : ℝ => k (t - (s : T))) ?_ a b
      exact k.continuous.comp (continuous_fst.sub ((AddCircle.continuous_mk' 1).comp continuous_snd))
    have hc : Continuous (fun t : ℝ => F (t : T) ^ 2) :=
      (hF.comp (AddCircle.continuous_mk' 1)).pow 2
    calc
      b - a - δ = ∫ _ in (a + δ / 2)..(b - δ / 2), (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ = ∫ t in (a + δ / 2)..(b - δ / 2), F (t : T) ^ 2 := by
        refine intervalIntegral.integral_congr_Ioo_of_le h ?_
        intro t ht
        dsimp only [F]
        rw [interiorMass hr k hm hsupp hb ht.1.le ht.2.le, one_pow]
      _ ≤ ∫ t in a..a + 1, F (t : T) ^ 2 := by
        exact intervalIntegral.integral_mono_interval (by linarith) h (by linarith)
          (ae_of_all _ fun t => sq_nonneg _) (hc.intervalIntegrable a (a + 1))
      _ = ∫ t, F t ^ 2 ∂m := fullPeriod (fun t => F t ^ 2) a
  · exact le_trans (by linarith : b - a - δ ≤ 0) (integral_nonneg fun _ => sq_nonneg _)

end Monge.Predict
