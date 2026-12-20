import Monge.ApproxMask

/-! An error estimate which does not require uniform control of the predictors' oscillation. -/

open Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Monge.FrameLaw
variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [NeZero d]

def lossTest (H : C(G × CircleOne, ℝ)) (P : C(S d × CircleOne, Tuple d)) :
    C(G × CircleOne, ℝ) :=
  ⟨fun z => H z * dist (L.tuple z.1) (P (L.p 0 z.1, z.2)),
    H.continuous.mul ((L.continuous_tuple.comp continuous_fst).dist
      (P.continuous.comp (((L.p 0).continuous.comp continuous_fst).prodMk continuous_snd)))⟩

def predictPhase (u : S d) (P : C(S d × CircleOne, Tuple d)) (n : ℕ) : C(S d, Tuple d) :=
  ⟨fun x => P (x, phase u n x), P.continuous.comp
    (continuous_id.prodMk (phaseMap u n).continuous)⟩

private theorem loss_pointwise {r p q c b w : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 2) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : c ≤ 1) (hw : w - (p * (1 - c) + c * q) ≤ b) (hb : 0 ≤ b) :
    r * w ≤ q * r + 2 * (p * (1 - c)) + 2 * b := by
  have h : w ≤ q + (p * (1 - c) + b) := by
    linarith [mul_le_of_le_one_left hq hc]
  calc
    r * w ≤ r * (q + (p * (1 - c) + b)) := mul_le_mul_of_nonneg_left h hr
    _ = q * r + r * (p * (1 - c) + b) := by ring
    _ ≤ q * r + 2 * (p * (1 - c) + b) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hr'
        (add_nonneg (mul_nonneg hp (sub_nonneg.mpr hc)) hb)) _
    _ = _ := by ring

theorem loss_bound (f : C(G, ℝ)) (hf : L.feasible f) (χ : C(S d, ℝ))
    (hχ : ∀ x, χ x < 1) (H : C(G × CircleOne, ℝ)) (hH : ∀ z, 0 ≤ H z)
    (P : C(S d × CircleOne, Tuple d)) (hP : ∀ z, ‖P z‖ ≤ 1) (u : S d) (n : ℕ)
    (w : C(G, ℝ)) :
    (∫ g, dist (L.tuple g) (predictPhase u P n (L.p 0 g)) * w g ∂L.m) ≤
      (∫ g, L.samplePhase u (L.lossTest H P) n g ∂L.m) + 2 * (∫ x, 1 - χ x ∂σ) +
      2 * ‖w - L.samplePhase u (L.blend f χ H) n‖ := by
  let b := ‖w - L.samplePhase u (L.blend f χ H) n‖
  let D : C(G, ℝ) := L.samplePhase u (L.lossTest H P) n
  let F : C(G, ℝ) := f * (1 - χ).comp (L.p 0)
  let R : C(G, ℝ) := ⟨fun g => dist (L.tuple g) (predictPhase u P n (L.p 0 g)),
    L.continuous_tuple.dist ((predictPhase u P n).continuous.comp (L.p 0).continuous)⟩
  have hint (v : C(G, ℝ)) : Integrable v L.m :=
    integrableOn_univ.mp (v.continuous.continuousOn.integrableOn_compact isCompact_univ)
  have hF : (∫ g, F g ∂L.m) = ∫ x, 1 - χ x ∂σ := by
    have h := L.integral_avg_mul 0 f (1 - χ)
    rw [hf.2] at h
    change (∫ g, f g * (1 - χ (L.p 0 g)) ∂L.m) = _
    simpa only [ContinuousMap.one_apply, one_mul, ContinuousMap.sub_apply] using h
  have hp (g : G) : R g * w g ≤ D g + 2 * F g + 2 * b := by
    have hr0 : 0 ≤ R g := dist_nonneg (x := L.tuple g) (y := predictPhase u P n (L.p 0 g))
    have hr : R g ≤ 2 := (dist_le_norm_add_norm _ _).trans
      ((add_le_add (L.tuple_norm_le g) (hP (L.p 0 g, phase u n (L.p 0 g)))).trans
        (by norm_num))
    have hw := (w - L.samplePhase u (L.blend f χ H) n).norm_coe_le_norm g
    exact loss_pointwise (r := R g) (p := f g) (q := H (g, phase u n (L.p 0 g)))
      (c := χ (L.p 0 g)) hr0 hr (hf.1 g).le (hH _) (hχ _).le
      ((le_abs_self _).trans hw) (norm_nonneg _)
  have hDF : Integrable (fun g => D g + 2 * F g) L.m :=
    (hint D).add ((hint F).const_mul 2)
  calc
    _ ≤ ∫ g, D g + 2 * F g + 2 * b ∂L.m :=
      integral_mono (hint (R * w)) (((hint D).add ((hint F).const_mul 2)).add
        (integrable_const _)) hp
    _ = _ := by
      rw [integral_add hDF (integrable_const _),
        integral_add (hint D) ((hint F).const_mul 2), integral_const_mul, hF]
      simp only [integral_const, probReal_univ, one_smul]
      rfl

end Monge.FrameLaw
