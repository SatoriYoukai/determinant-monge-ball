import Monge.Phase

/-!
# Averaging a periodic function with a variable amplitude

Approximate the continuous map into the space of periodic functions in L¹.
The same approximation controls all oscillatory samples and the mean.
-/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section

namespace Monge.Osc

/-- The one-dimensional statement needed for a simple amplitude. -/
def ScalarAverage : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν ≪ volume → ∀ b : C(CircleOne, ℝ),
    Tendsto (fun r : ℝ => ∫ y, b ↑(r * y) ∂ν) atTop
      (𝓝 (ν.real univ * ∫ t, b t ∂dt))

theorem mean_le (a b : C(CircleOne, ℝ)) :
    ‖(∫ t, a t ∂dt) - (∫ t, b t ∂dt)‖ ≤ ‖a - b‖ := by
  rw [← integral_sub
    (a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := dt) (f := fun t => a t - b t)
      (ae_of_all _ fun t => (a - b).norm_coe_le_norm t))

section Simple
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem simple_decomp (f : SimpleFunc X C(CircleOne, ℝ))
    (T : X → C(CircleOne, ℝ) → ℝ) (hT : ∀ b, Integrable (fun x => T x b) μ) :
    Integrable (fun x => T x (f x)) μ ∧
      (∫ x, T x (f x) ∂μ) = ∑ b ∈ f.range, ∫ x in f ⁻¹' {b}, T x b ∂μ := by
  classical
  let F := fun b => (f ⁻¹' {b}).indicator (fun x => T x b)
  have hF (b) : Integrable (F b) μ := (hT b).indicator (f.measurableSet_preimage _)
  have he : (fun x => T x (f x)) = fun x => ∑ b ∈ f.range, F b x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
    · simp [F]
    · intro b _ hb
      simp [F, Ne.symm hb]
  rw [he]
  refine ⟨integrable_finsetSum _ (f := F) (fun b _ => hF b), ?_⟩
  rw [integral_finsetSum _ (f := F) (fun b _ => hF b)]
  exact Finset.sum_congr rfl fun b _ => integral_indicator (f.measurableSet_preimage _)

private theorem simple_bound [IsFiniteMeasure μ] (f : SimpleFunc X C(CircleOne, ℝ))
    (A : X → C(CircleOne, ℝ)) (hA : Integrable A μ)
    (T : X → C(CircleOne, ℝ) → ℝ)
    (hT : ∀ b, Integrable (fun x => T x b) μ) (hTA : Integrable (fun x => T x (A x)) μ)
    (hL : ∀ x a b, ‖T x a - T x b‖ ≤ ‖a - b‖) :
    dist (∫ x, T x (f x) ∂μ) (∫ x, T x (A x) ∂μ) ≤ ∫ x, ‖f x - A x‖ ∂μ := by
  rw [dist_eq_norm, ← integral_sub (simple_decomp μ f T hT).1 hTA]
  exact norm_integral_le_of_norm_le (f.integrable_of_isFiniteMeasure.sub hA).norm
    (ae_of_all _ fun x => hL x _ _)

end Simple

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (φ : C(X, ℝ))

def angle (r : ℝ) (x : X) : CircleOne := ↑(r * φ x)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem angle_continuous (r : ℝ) : Continuous (angle φ r) :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.mul φ.continuous)

omit [MeasurableSpace X] [BorelSpace X] in
theorem mean_continuous (H : C(X × CircleOne, ℝ)) :
    Continuous fun x => ∫ t, H (x, t) ∂dt := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := dt)
      (f := fun x t => H (x, t)) H.continuous isCompact_univ)

private theorem simple_average (h : ScalarAverage) (hac : μ.map φ ≪ volume)
    (f : SimpleFunc X C(CircleOne, ℝ)) :
    Tendsto (fun r : ℝ => ∫ x, f x (angle φ r x) ∂μ) atTop
      (𝓝 (∫ x, ∫ t, f x t ∂dt ∂μ)) := by
  have he (r : ℝ) := (simple_decomp μ f (fun x b => b (angle φ r x))
    (fun b => (b.continuous.comp (angle_continuous φ r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).2
  have hm := (simple_decomp μ f (fun _ b => ∫ t, b t ∂dt)
    (fun _ => integrable_const _)).2
  simp_rw [he, hm]
  refine tendsto_finsetSum _ fun b _ => ?_
  let ν := μ.restrict (f ⁻¹' {b})
  have hν : ν ≪ μ := Measure.absolutelyContinuous_restrict
  have ha := h (ν.map φ) ((hν.map φ.continuous.measurable).trans hac) b
  have ht (r : ℝ) : (∫ y, b ↑(r * y) ∂ν.map φ) = ∫ x, b (angle φ r x) ∂ν :=
    integral_map φ.continuous.aemeasurable
      (b.continuous.comp ((AddCircle.continuous_mk' 1).comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hv : (ν.map φ).real univ = ν.real univ := by
    rw [measureReal_def, Measure.map_apply φ.continuous.measurable MeasurableSet.univ,
      preimage_univ, measureReal_def]
  simp_rw [ht, hv] at ha
  rw [integral_const, smul_eq_mul]
  exact ha

theorem average (h : ScalarAverage) (hac : μ.map φ ≪ volume)
    (H : C(X × CircleOne, ℝ)) :
    Tendsto (fun r : ℝ => ∫ x, H (x, ↑(r * φ x)) ∂μ) atTop
      (𝓝 (∫ x, ∫ t, H (x, t) ∂dt ∂μ)) := by
  borelize C(CircleOne, ℝ)
  have hi : Integrable H.curry μ :=
    H.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  have happ := tendsto_integral_norm_approxOn_sub H.curry.continuous.measurable hi
  obtain ⟨n, hn⟩ := (happ.eventually (gt_mem_nhds he)).exists
  let f := SimpleFunc.approxOn H.curry H.curry.continuous.measurable
    (range H.curry ∪ {0}) 0 (by simp) n
  change (∫ x, ‖f x - H.curry x‖ ∂μ) < ε / 3 at hn
  filter_upwards [Metric.tendsto_nhds.mp (simple_average μ φ h hac f) _ he] with r hr
  have hs := (simple_bound μ f H.curry hi (fun x b => b (angle φ r x))
    (fun b => (b.continuous.comp (angle_continuous φ r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((H.continuous.comp (continuous_id.prodMk (angle_continuous φ r))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun x a b => (a - b).norm_coe_le_norm _)).trans_lt hn
  have hm := (simple_bound μ f H.curry hi (fun _ b => ∫ t, b t ∂dt)
    (fun _ => integrable_const _)
    ((mean_continuous H).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => mean_le)).trans_lt hn
  rw [dist_comm] at hs
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    (lt_of_lt_of_eq (add_lt_add (add_lt_add hs hr) hm) (by ring))

end Monge.Osc
