import Monge.OscGeneral

/-!
# Uniform phase averaging along a compact family

At a positive limiting scale one can freeze the amplitude and let the
frequency grow. At scale zero the limiting amplitude is constant in phase
almost everywhere, so no restriction on the frequencies is needed.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Monge.Osc

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (φ : C(X, ℝ))

private theorem integral_dist {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {c : ℝ} (h : ∀ x, ‖f x - g x‖ ≤ c) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ c := by
  rw [dist_eq_norm, ← integral_sub
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x) (ae_of_all _ h))

private theorem sample_dist (H J : C(X × CircleOne, ℝ)) (r : ℝ) :
    dist (∫ x, H (x, angle φ r x) ∂μ) (∫ x, J (x, angle φ r x) ∂μ) ≤ dist H J := by
  rw [dist_eq_norm H J]
  exact integral_dist μ (H.continuous.comp (continuous_id.prodMk (angle_continuous φ r)))
    (J.continuous.comp (continuous_id.prodMk (angle_continuous φ r)))
    (fun x => (H - J).norm_coe_le_norm (x, angle φ r x))

private theorem mean_dist (H J : C(X × CircleOne, ℝ)) :
    dist (∫ x, ∫ t, H (x, t) ∂dt ∂μ) (∫ x, ∫ t, J (x, t) ∂dt ∂μ) ≤ dist H J := by
  rw [dist_eq_norm H J]
  refine integral_dist μ (mean_continuous H) (mean_continuous J) fun x => ?_
  refine (mean_le (H.curry x) (J.curry x)).trans ?_
  exact (ContinuousMap.norm_le _ (norm_nonneg (H - J))).mpr fun t =>
    (H - J).norm_coe_le_norm (x, t)

theorem uniform_average (h : ScalarAverage) (hac : μ.map φ ≪ volume)
    {Y : Type*} [MetricSpace Y] {s : Set Y} (hs : IsCompact s)
    (A : C(Y, C(X × CircleOne, ℝ))) (r : C(Y, ℝ))
    (hr : ∀ y ∈ s, 0 ≤ r y)
    (hz : ∀ y ∈ s, r y = 0 → ∀ᵐ x ∂μ, ∀ t : CircleOne, A y (x, t) = A y (x, 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ s,
      |(∫ x, A y (x, angle φ ((n : ℝ) * r y) x) ∂μ) -
        (∫ x, ∫ t, A y (x, t) ∂dt ∂μ)| < ε := by
  rw [eventually_atTop]
  by_contra! hbad
  choose n hn y hy hfail using hbad
  obtain ⟨b, hb, k, hk, hlim⟩ := hs.tendsto_subseq hy
  let w := fun j => (n (k j) : ℝ) * r (y (k j))
  have hfix : Tendsto (fun j => ∫ x, A b (x, angle φ (w j) x) ∂μ) atTop
      (𝓝 (∫ x, ∫ t, A b (x, t) ∂dt ∂μ)) := by
    rcases (hr b hb).eq_or_lt with hzero | hpos
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
      apply integral_congr_ae
      filter_upwards [hz b hb hzero.symm] with x hx
      exact integral_eq_const (ae_of_all _ fun t => (hx t).trans (hx _).symm)
    · have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
      have hn'' : Tendsto (fun j => (n (k j) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (hn'.comp hk.tendsto_atTop)
      have hw : Tendsto w atTop atTop :=
        hn''.atTop_mul_pos hpos ((r.continuous.tendsto b).comp hlim)
      exact (average μ φ h hac (A b)).comp hw
  have hd := (A.continuous.tendsto b).comp hlim
  have he : 0 < ε / 3 := by positivity
  obtain ⟨j, hj, hj'⟩ := ((Metric.tendsto_nhds.mp hd _ he).and
    (Metric.tendsto_nhds.mp hfix _ he)).exists
  change dist (A (y (k j))) (A b) < ε / 3 at hj
  have hsamp := (sample_dist μ φ (A (y (k j))) (A b) (w j)).trans_lt hj
  have hav := (mean_dist μ (A (y (k j))) (A b)).trans_lt hj
  rw [dist_comm] at hav
  have hlt := lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    (lt_of_lt_of_eq (add_lt_add (add_lt_add hsamp hj') hav)
      (show ε / 3 + ε / 3 + ε / 3 = ε by ring))
  rw [Real.dist_eq] at hlt
  exact (hfail (k j)).not_gt hlt

end Monge.Osc
