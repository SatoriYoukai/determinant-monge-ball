import Monge.Uniform

/-! The common upper bound and the value of every equal-radius positive frame. -/

open MeasureTheory Set Metric

namespace Monge

private lemma radial_integral (d : ℕ) [NeZero d] :
    (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • (Iio 1).indicator (fun t : ℝ => t ^ d) r) =
      1 / (2 * (d : ℝ)) := by
  have hd := NeZero.pos d
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iio 1).indicator (fun t : ℝ => t ^ (d - 1 + d)) r := by
      apply integral_congr_ae
      filter_upwards with r
      by_cases h : r ∈ Iio (1 : ℝ) <;> simp [h, pow_add]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_succ,
        show (d - 1 + d).succ = d + d by omega, Nat.cast_add, two_mul]

/-- With normalized volume on the unit ball, the mean of the d-th power of the
radius is one half. The polar Jacobian contributes the factor r^(d-1). -/
theorem integral_norm_pow_mu (d : ℕ) [NeZero d] :
    (∫ x, ‖x‖ ^ d ∂mu d) = (1 : ℝ) / 2 := by
  have hball : (∫ x in B d, ‖x‖ ^ d) =
      ∫ x : E d, (Iio 1).indicator (fun r : ℝ => r ^ d) ‖x‖ := by
    rw [← integral_indicator (measurableSet_B d)]
    apply integral_congr_ae
    filter_upwards with x
    simp [B, indicator]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hv : 0 < (volume (B d)).toReal :=
    ENNReal.toReal_pos (volume_B_pos d).ne' (volume_B_lt_top d).ne
  rw [mu, integral_smul_measure, ENNReal.toReal_inv, hball,
    integral_fun_norm_addHaar volume ((Iio 1).indicator (fun r : ℝ => r ^ d)),
    finrank_euclideanSpace_fin, radial_integral, measureReal_def]
  unfold B at hv ⊢
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp

end Monge
