import Monge.Phase

/-! A quantitative estimate for the error of a convex predictor along a single fiber. -/

open MeasureTheory
noncomputable section

namespace Monge.Predict

variable {n : ℕ} {G V : Type} [MetricSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_combination (z : Fin n → V) (hz : ∀ j, ‖z j‖ ≤ 1)
    (q : Fin n → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1) :
    ‖∑ j, q j • z j‖ ≤ 1 := by
  calc
    _ ≤ ∑ j, ‖q j • z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, q j := Finset.sum_le_sum fun j _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq j)]
      exact mul_le_of_le_one_right (hq j) (hz j)
    _ = 1 := hs

theorem dist_combination (z : Fin n → V) (hz : ∀ j, ‖z j‖ ≤ 1)
    (q : Fin n → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1) (j : Fin n) :
    dist (z j) (∑ i, q i • z i) ≤ 2 * (1 - q j) := by
  rw [dist_eq_norm]
  have h : z j - ∑ i, q i • z i = ∑ i, q i • (z j - z i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [h]
  calc
    _ ≤ ∑ i, ‖q i • (z j - z i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (2 * q i - if i = j then 2 * q j else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq i), mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hz i, hz j])) (hq i)
    _ = 2 * (1 - q j) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      simp [mul_sub]

theorem int_of_cont {μ : Measure G} [IsFiniteMeasure μ] {u : G → ℝ}
    (hu : Continuous u) : Integrable u μ :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem int_sum (μ : Measure G) [IsFiniteMeasure μ]
    (a : Fin n → C(G, ℝ)) (c : Fin n → ℝ) :
    (∫ g, ∑ j, a j g * c j ∂μ) = ∑ j, (∫ g, a j g ∂μ) * c j := by
  rw [integral_finsetSum _ (f := fun j g => a j g * c j)
    (fun j _ => int_of_cont ((a j).continuous.mul continuous_const))]
  simp only [integral_mul_const]

private theorem int_cost (b : CircleOne → ℝ) (hb : Continuous b)
    (w r δ : ℝ) (hm : (∫ t, b t ∂dt) = 1)
    (he : (∫ t, w * b t * (1 - w * b t) ∂dt) ≤ δ) :
    w * (∫ t, b t * (r + 2 * (1 - w * b t)) ∂dt) ≤ w * r + 2 * δ := by
  rw [← integral_const_mul]
  calc
    _ = ∫ t, (w * r) * b t + 2 * (w * b t * (1 - w * b t)) ∂dt := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    _ = (w * r) * (∫ t, b t ∂dt) + 2 * (∫ t, w * b t * (1 - w * b t) ∂dt) := by
      rw [integral_add (int_of_cont (by fun_prop)) (int_of_cont (by fun_prop)),
        integral_const_mul, integral_const_mul]
    _ ≤ w * r + 2 * δ := by rw [hm, mul_one]; linarith

/-- If the weights of the barycenter concentrate on single vertices on average, its
prediction error loses at most twice the sum of the individual mixing errors. -/
theorem fiber_bound (μ : Measure G) [IsFiniteMeasure μ] (r δ : ℝ)
    (a : Fin n → C(G, ℝ)) (ha : ∀ j g, 0 ≤ a j g)
    (u : G → V) (z : Fin n → V) (hz : ∀ j, ‖z j‖ ≤ 1)
    (hnear : ∀ j g, a j g ≠ 0 → dist (u g) (z j) ≤ r)
    (w : Fin n → ℝ) (hw : ∀ j, (∫ g, a j g ∂μ) = w j) (hs : ∑ j, w j = 1)
    (b : Fin n → CircleOne → ℝ) (hb : ∀ j, Continuous (b j))
    (hp : ∀ j t, 0 ≤ b j t) (hm : ∀ j, (∫ t, b j t ∂dt) = 1)
    (ht : ∀ t, ∑ j, w j * b j t = 1)
    (he : ∀ j, (∫ t, w j * b j t * (1 - w j * b j t) ∂dt) ≤ δ) :
    (∫ g, ∫ t, (∑ j, a j g * b j t) *
      dist (u g) (∑ j, (w j * b j t) • z j) ∂dt ∂μ) ≤ r + n * (2 * δ) := by
  let c (j : Fin n) (t : CircleOne) := b j t * (r + 2 * (1 - w j * b j t))
  have hc (j : Fin n) : Continuous (c j) := by unfold c; fun_prop
  let C (j : Fin n) := ∫ t, c j t ∂dt
  have hC (j : Fin n) : w j * C j ≤ w j * r + 2 * δ :=
    int_cost (b j) (hb j) (w j) r δ (hm j) (he j)
  have hnonneg (j : Fin n) (t : CircleOne) : 0 ≤ w j * b j t := by
    rw [← hw]
    exact mul_nonneg (integral_nonneg (ha j)) (hp j t)
  have hmain (g : G) :
      (∫ t, (∑ j, a j g * b j t) * dist (u g) (∑ j, (w j * b j t) • z j) ∂dt)
        ≤ ∑ j, a j g * C j := by
    calc
      _ ≤ ∫ t, ∑ j, a j g * c j t ∂dt := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => mul_nonneg
            (Finset.sum_nonneg fun j _ => mul_nonneg (ha j g) (hp j t)) dist_nonneg)
          (int_of_cont (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)))
          (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        change a j g * b j t * dist (u g) (∑ i, (w i * b i t) • z i) ≤ a j g * c j t
        by_cases hj : a j g = 0
        · simp [hj]
        have hd := (dist_triangle (u g) (z j) (∑ i, (w i * b i t) • z i)).trans
          (add_le_add (hnear j g hj)
            (dist_combination z hz (fun i => w i * b i t) (fun i => hnonneg i t) (ht t) j))
        unfold c
        rw [← mul_assoc (a j g) (b j t)]
        exact mul_le_mul_of_nonneg_left hd (mul_nonneg (ha j g) (hp j t))
      _ = ∑ j, a j g * C j := by
        rw [integral_finsetSum _ (f := fun j t => a j g * c j t)
          (fun j _ => int_of_cont (continuous_const.mul (hc j)))]
        simp only [C, integral_const_mul]
  calc
    _ ≤ ∫ g, ∑ j, a j g * C j ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun g =>
        integral_nonneg fun t => mul_nonneg
          (Finset.sum_nonneg fun j _ => mul_nonneg (ha j g) (hp j t)) dist_nonneg)
        (int_of_cont (continuous_finsetSum _ fun j _ => (a j).continuous.mul continuous_const))
        (Filter.Eventually.of_forall hmain)
    _ = ∑ j, w j * C j := by rw [int_sum]; simp only [hw]
    _ ≤ ∑ j, (w j * r + 2 * δ) := Finset.sum_le_sum fun j _ => hC j
    _ = r + n * (2 * δ) := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs]; simp

end Monge.Predict
