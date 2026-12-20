import Monge.Basic

/-! Probability surface measure on the Euclidean unit sphere. -/

open MeasureTheory Set
noncomputable section
namespace Monge

/-- The angular factor in polar coordinates, normalized to total mass one. -/
def sigma (d : ℕ) [NeZero d] : Measure (S d) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere

instance sigma_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (sigma d) := by
  let : NeZero (volume : Measure (E d)).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  unfold sigma
  infer_instance

instance sigma_openPos (d : ℕ) [NeZero d] : (sigma d).IsOpenPosMeasure := by
  unfold sigma
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

end Monge
