import Monge.CoordFubini
import Monge.CoordLine
import Monge.CoordNorm

/-! A coordinate of a random unit vector under any orthogonally invariant
probability in dimension at least two has the Lebesgue null sets of (-1, 1). -/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Monge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Spherical coordinates have the Lebesgue measure class on the open interval.
The proof works also in dimension two and does not require a full-support hypothesis. -/
theorem coord_law (hd : 2 ≤ Module.finrank ℝ V)
    (ρ : Measure (sphere (0 : V) 1)) [IsProbabilityMeasure ρ]
    (hinv : ∀ R : V ≃ₗᵢ[ℝ] V,
      ρ.map (fun x => (⟨R x.val, by simp⟩ : ↥(sphere (0 : V) 1))) = ρ)
    (u : V) (hu : ‖u‖ = 1) :
    (ρ.map (fun x => ⟪x.val, u⟫) ≪ volume.restrict (Ioo (-1 : ℝ) 1)) ∧
    (volume.restrict (Ioo (-1 : ℝ) 1) ≪ ρ.map (fun x => ⟪x.val, u⟫)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hnull (s : Set ℝ) (hs : MeasurableSet s) :
      ρ.map (fun x => ⟪x.val, u⟫) s = 0 ↔ volume.restrict (Ioo (-1 : ℝ) 1) s = 0 := by
    rw [coord_sections ρ hinv u hu s hs, measure_eq_zero_iff_ae_notMem]
    refine Iff.trans ?_ (eventually_const (f := ae ρ))
    apply eventually_congr
    refine Eventually.of_forall fun x => ?_
    refine Iff.trans ?_ (eventually_const (f := ae (volume : Measure V)))
    apply eventually_congr
    have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    filter_upwards [coord_norm hd x.val hx] with a ha
    obtain ⟨k, c, hk, hkc⟩ := ha
    simp_rw [hkc]
    exact coord_line k c hk s hs
  exact ⟨Measure.AbsolutelyContinuous.mk fun s hs => (hnull s hs).mpr,
    Measure.AbsolutelyContinuous.mk fun s hs => (hnull s hs).mp⟩

end Monge
