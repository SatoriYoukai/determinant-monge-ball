import Monge.Basic

/-! Continuous averaging over the consecutive phase intervals of a partition of unity. -/

open MeasureTheory
noncomputable section
namespace Monge.Predict

local notation "T" => AddCircle (1 : ℝ)
local notation "m" => (@AddCircle.haarAddCircle 1 inferInstance)

private theorem full_phase (k : C(T, ℝ)) (hm : (∫ t, k t ∂m) = 1) (t : T) :
    (∫ s in (0 : ℝ)..1, k (t - (s : T))) = 1 := by
  have h := UnitAddCircle.intervalIntegral_preimage 0 (fun y => k (t - y))
  rw [zero_add, integral_sub_left_eq_self k volume t] at h
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul] at hm
  exact h.trans hm

private theorem phase_mass (k : C(T, ℝ)) (hm : (∫ t, k t ∂m) = 1) (a u : ℝ) :
    (∫ t, (∫ s in (0 : ℝ)..1, k (t - ((a + u * s : ℝ) : T))) ∂m) = 1 := by
  let F : ℝ → T → ℝ := fun s t => k (t - ((a + u * s : ℝ) : T))
  have hc : Continuous F.uncurry :=
    k.continuous.comp (continuous_snd.sub ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.add (continuous_const.mul continuous_fst))))
  have hi : Integrable F.uncurry ((volume.restrict (Set.uIoc 0 1)).prod m) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (integrable_const ‖k‖).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => k.norm_coe_le_norm _)
  change (∫ t, (∫ s in (0 : ℝ)..1, F s t) ∂m) = 1
  rw [← intervalIntegral_integral_swap hi]
  have ht (s : ℝ) : (∫ t, F s t ∂m) = 1 :=
    (integral_sub_right_eq_self (μ := m) k ((a + u * s : ℝ) : T)).trans hm
  simp [ht]

/-- Average a circle kernel on each subinterval, allowing degenerate intervals.
Keeping the integration domain fixed preserves continuity as weights vanish. -/
theorem beta {X : Type} [MetricSpace X] [CompactSpace X] {n : ℕ}
    (w : Fin n → C(X, ℝ)) (hw : ∀ j x, 0 ≤ w j x) (hs : ∀ x, ∑ j, w j x = 1)
    (δ : ℝ) (k : C(T, ℝ)) (hk : ∀ t, 0 ≤ k t) (hm : (∫ t, k t ∂m) = 1)
    (h2 : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 →
      b - a - δ ≤ ∫ t, (∫ s in a..b, k (t - (s : T))) ^ 2 ∂m) :
    ∃ B : Fin n → C(X × T, ℝ), (∀ j x t, 0 ≤ B j (x,t)) ∧
      (∀ j x, (∫ t, B j (x,t) ∂m) = 1) ∧
      (∀ x t, ∑ j, w j x * B j (x,t) = 1) ∧
      ∀ j x, (∫ t, w j x * B j (x,t) * (1 - w j x * B j (x,t)) ∂m) ≤ δ := by
  let v (i : ℕ) : C(X, ℝ) := if h : i < n then w ⟨i, h⟩ else 0
  let a (i : ℕ) (x : X) := ∑ l ∈ Finset.range i, v l x
  have ca (i : ℕ) : Continuous (a i) := continuous_finsetSum _ fun l _ => (v l).continuous
  have ha (j : Fin n) (x : X) : a (j.val + 1) x = a j.val x + w j x := by
    simp only [a, Finset.sum_range_succ, v, dif_pos j.isLt]
  have ha₀ (x : X) : a 0 x = 0 := by simp [a]
  have ha₁ (x : X) : a n x = 1 := by
    rw [← hs x, Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [v, dif_pos (Finset.mem_range.mp hl)]
  let F (j : Fin n) (p : X × T) (s : ℝ) :=
    k (p.2 - ((a j.val p.1 + w j p.1 * s : ℝ) : T))
  have cf (j : Fin n) : Continuous (F j).uncurry :=
    k.continuous.comp ((continuous_snd.comp continuous_fst).sub
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (((ca j.val).comp (continuous_fst.comp continuous_fst)).add
          (((w j).continuous.comp (continuous_fst.comp continuous_fst)).mul continuous_snd))))
  let B (j : Fin n) : C(X × T, ℝ) :=
    ⟨fun p => ∫ s in (0 : ℝ)..1, F j p s,
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cf j) 0 1⟩
  have hB (j : Fin n) (x : X) : (∫ t, B j (x,t) ∂m) = 1 :=
    phase_mass k hm (a j.val x) (w j x)
  have hwB (j : Fin n) (x : X) (t : T) :
      w j x * B j (x,t) = ∫ s in a j.val x..a (j.val + 1) x, k (t - (s : T)) := by
    rw [ha]
    change w j x * (∫ s in (0 : ℝ)..1, F j (x,t) s) = _
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using!
      intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
        (fun s : ℝ => k (t - (s : T))) (w j x) (a j.val x)
  refine ⟨B, ?_, hB, ?_, ?_⟩
  · intro j x t
    exact intervalIntegral.integral_nonneg_of_forall (f := F j (x,t)) zero_le_one fun _ => hk _
  · intro x t
    have hc : Continuous fun s : ℝ => k (t - (s : T)) :=
      k.continuous.comp (continuous_const.sub (AddCircle.continuous_mk' (1 : ℝ)))
    simp_rw [hwB]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ s in a i x..a (i + 1) x, k (t - (s : T))) n,
      intervalIntegral.sum_integral_adjacent_intervals (a := fun i => a i x)
        (fun _ _ => hc.intervalIntegrable _ _), ha₀, ha₁]
    exact full_phase k hm t
  · intro j x
    have hu : w j x ≤ 1 := by
      rw [← hs x]
      exact Finset.single_le_sum (f := fun l => w l x) (fun l _ => hw l x) (Finset.mem_univ j)
    have hsq := h2 (a j.val x) (a (j.val + 1) x) (by rw [ha]; exact le_add_of_nonneg_right (hw j x))
      (by rw [ha]; exact add_le_add_right hu _)
    simp_rw [← hwB] at hsq
    rw [ha] at hsq
    have hc : Continuous fun t : T => w j x * B j (x,t) :=
      continuous_const.mul ((B j).continuous.comp (continuous_const.prodMk continuous_id))
    have hi := hc.integrable_of_hasCompactSupport (μ := m) (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun t => (w j x * B j (x,t)) ^ 2) m :=
      (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he (z : ℝ) : z * (1 - z) = z - z ^ 2 := by ring
    simp_rw [he]
    rw [integral_sub hi hi2, integral_const_mul, hB]
    linarith

end Monge.Predict
