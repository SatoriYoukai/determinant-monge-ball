import Monge.PredictEstimate
import Monge.LawTools

/-! Assembling the predictor from a finite partition of the original density. -/

open MeasureTheory
noncomputable section
namespace Monge.Predict

variable {d n : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [NeZero d]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_mean (F : C(G × CircleOne, ℝ)) :
    Continuous fun g => ∫ t, F (g,t) ∂dt := by
  refine continuous_of_dominated (F := fun g t => F (g,t)) (bound := fun _ => ‖F‖)
    (fun g => ?_) (fun g => Filter.Eventually.of_forall fun t => F.norm_coe_le_norm (g,t))
    (integrable_const _) (Filter.Eventually.of_forall fun t => ?_)
  · exact (F.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact F.continuous.comp (continuous_id.prodMk continuous_const)

theorem weight_sum (f : C(G, ℝ)) (hf : L.feasible f) (a : Fin n → C(G, ℝ))
    (hs : ∀ g, ∑ j, a j g = f g) (x : S d) :
    ∑ j, L.avg 0 (a j) x = 1 := by
  calc
    _ = ∫ g, ∑ j, a j g ∂L.k 0 x := by
      rw [integral_finsetSum _ (f := fun j g => a j g)
        (fun j _ => int_of_cont (a j).continuous)]
      simp only [L.avg_apply]
    _ = L.avg 0 f x := by simp only [hs, L.avg_apply]
    _ = 1 := by rw [hf.2, ContinuousMap.one_apply]

theorem assemble [IsProbabilityMeasure σ] (f : C(G, ℝ)) (r δ ε : ℝ)
    (heps : r + n * (2 * δ) < ε)
    (a : Fin n → C(G, ℝ)) (ha : ∀ j g, 0 ≤ a j g) (hs : ∀ g, ∑ j, a j g = f g)
    (z : Fin n → Tuple d) (hz : ∀ j, ‖z j‖ ≤ 1)
    (hnear : ∀ j g, a j g ≠ 0 → dist (L.tuple g) (z j) ≤ r)
    (w : Fin n → C(S d, ℝ)) (hw : ∀ j x, (∫ g, a j g ∂L.k 0 x) = w j x)
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (b : Fin n → C(S d × CircleOne, ℝ)) (hb : ∀ j x t, 0 ≤ b j (x,t))
    (hm : ∀ j x, (∫ t, b j (x,t) ∂dt) = 1)
    (ht : ∀ x t, ∑ j, w j x * b j (x,t) = 1)
    (he : ∀ j x, (∫ t, w j x * b j (x,t) * (1 - w j x * b j (x,t)) ∂dt) ≤ δ) :
    ∃ H : C(G × CircleOne, ℝ), ∃ P : C(S d × CircleOne, Tuple d),
      (∀ y, 0 ≤ H y) ∧
      (∀ g, (∫ t, H (g, t) ∂dt) = f g) ∧
      (∀ x t, (∫ g, H (g, t) ∂L.k 0 x) = 1) ∧
      (∀ y, ‖P y‖ ≤ 1) ∧
      (∫ g, ∫ t, H (g, t) * dist (L.tuple g) (P (L.p 0 g, t)) ∂dt ∂L.m) < ε := by
  let H : C(G × CircleOne, ℝ) :=
    ⟨fun y => ∑ j, a j y.1 * b j (L.p 0 y.1, y.2), by fun_prop⟩
  let P : C(S d × CircleOne, Tuple d) :=
    ⟨fun y => ∑ j, (w j y.1 * b j y) • z j, by fun_prop⟩
  have cb (j : Fin n) (x : S d) : Continuous fun t => b j (x,t) :=
    (b j).continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨H, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    change 0 ≤ ∑ j, a j y.1 * b j (L.p 0 y.1, y.2)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j y.1) (hb j (L.p 0 y.1) y.2)
  · intro g
    change (∫ t, ∑ j, a j g * b j (L.p 0 g,t) ∂dt) = f g
    rw [integral_finsetSum _ (f := fun j t => a j g * b j (L.p 0 g,t))
      (fun j _ => int_of_cont (continuous_const.mul (cb j _)))]
    simp only [integral_const_mul, hm, mul_one, hs]
  · intro x t
    calc
      _ = ∫ g, ∑ j, a j g * b j (x,t) ∂L.k 0 x := by
        apply integral_congr_ae
        filter_upwards [L.fiber 0 x] with g hg
        change (∑ j, a j g * b j (L.p 0 g,t)) = _
        rw [hg]
      _ = 1 := by
        rw [int_sum (L.k 0 x) a (fun j => b j (x,t))]
        simp only [hw, ht]
  · rintro ⟨x,t⟩
    exact norm_combination z hz (fun i => w i x * b i (x,t))
      (fun j => mul_nonneg (hw0 j x) (hb j x t)) (ht x t)
  · let F : C(G × CircleOne, ℝ) :=
      ⟨fun y => H y * dist (L.tuple y.1) (P (L.p 0 y.1, y.2)),
        H.continuous.mul ((L.continuous_tuple.comp continuous_fst).dist
          (P.continuous.comp (((L.p 0).continuous.comp continuous_fst).prodMk continuous_snd)))⟩
    let A : C(G, ℝ) := ⟨fun g => ∫ t, F (g,t) ∂dt, continuous_mean F⟩
    have havg (x : S d) : L.avg 0 A x ≤ r + n * (2 * δ) := by
      rw [L.avg_apply]
      refine le_trans (le_of_eq ?_) (fiber_bound (L.k 0 x) r δ a ha L.tuple z hz hnear
        (fun j => w j x) (fun j => hw j x) (hw1 x)
        (fun j t => b j (x,t)) (fun j => cb j x) (fun j => hb j x) (fun j => hm j x)
        (ht x) (fun j => he j x))
      apply integral_congr_ae
      filter_upwards [L.fiber 0 x] with g hg
      change (∫ t, (∑ j, a j g * b j (L.p 0 g,t)) *
        dist (L.tuple g) (∑ j, (w j (L.p 0 g) * b j (L.p 0 g,t)) • z j) ∂dt) = _
      rw [hg]
    change (∫ g, A g ∂L.m) < ε
    rw [← L.disintegrate 0 A]
    refine lt_of_le_of_lt ?_ heps
    calc
      _ ≤ ∫ _x, r + n * (2 * δ) ∂σ :=
        integral_mono (int_of_cont (L.avg 0 A).continuous) (integrable_const _) havg
      _ = _ := by simp

end Monge.Predict
