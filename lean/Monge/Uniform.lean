import Monge.Basic

/-! The normalized volume of the open ball is a probability concentrated on the ball. -/

open MeasureTheory Metric
open scoped ENNReal

namespace Monge

theorem measurableSet_B (d : ℕ) : MeasurableSet (B d) :=
  measurableSet_ball

theorem volume_B_pos (d : ℕ) : 0 < volume (B d) :=
  Metric.measure_ball_pos volume (0 : E d) zero_lt_one

theorem volume_B_lt_top (d : ℕ) : volume (B d) < ∞ :=
  measure_ball_lt_top

instance mu_prob (d : ℕ) : IsProbabilityMeasure (mu d) where
  measure_univ := by
    rw [mu, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (volume_B_pos d).ne' (volume_B_lt_top d).ne

theorem ae_mem_B (d : ℕ) : ∀ᵐ x ∂mu d, x ∈ B d :=
  Measure.ae_smul_measure (ae_restrict_mem (measurableSet_B d)) _

end Monge
