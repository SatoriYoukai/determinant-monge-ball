import Monge.FrameLaw

/-! Elementary identities for integrals along the column fibers. -/

open MeasureTheory
noncomputable section
namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ)

theorem avg_comp (i : Fin d) (h : C(S d, ℝ)) :
    L.avg i (h.comp (L.p i)) = h := by
  ext x
  rw [L.avg_apply]
  calc
    _ = ∫ _g, h x ∂L.k i x := by
      apply integral_congr_ae
      filter_upwards [L.fiber i x] with g hg
      exact congrArg h hg
    _ = h x := by simp

theorem avg_mul_comp (i : Fin d) (f : C(G, ℝ)) (h : C(S d, ℝ)) :
    L.avg i (f * h.comp (L.p i)) = L.avg i f * h := by
  ext x
  rw [L.avg_apply, ContinuousMap.mul_apply, L.avg_apply, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [L.fiber i x] with g hg
  exact congrArg (fun y => f g * h y) hg

theorem continuous_tuple : Continuous L.tuple := by
  exact continuous_pi fun i => continuous_subtype_val.comp (L.p i).continuous

theorem tuple_norm_le (g : G) : ‖L.tuple g‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  exact le_of_eq (mem_sphere_zero_iff_norm.mp (L.p i g).property)

theorem integral_avg_mul (i : Fin d) (f : C(G, ℝ)) (h : C(S d, ℝ)) :
    (∫ g, f g * h (L.p i g) ∂L.m) = ∫ x, L.avg i f x * h x ∂σ := by
  have t := L.disintegrate i (f * h.comp (L.p i))
  rw [L.avg_mul_comp] at t
  exact t.symm

end Monge.FrameLaw
