import Monge.OscUniform
import Monge.OscRotation
import Monge.RotationCompact
import Monge.RotationFrame
import Monge.Sphere
import Monge.LawTools

/-! Uniform phase averaging on moving fibers, by reduction to a single equator. -/

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Monge.Osc

variable {d : ℕ}

/-- Alignment makes the moving phase a nonnegative multiple of a fixed one.
Its multiplier is obtained by testing on the unit vector defining the phase. -/
def scale (u : S d) : C(G d, ℝ) :=
  ⟨fun a => ⟪(a • u : S d).val, u.val⟫,
    (continuous_subtype_val.comp (continuous_id.smul continuous_const)).inner continuous_const⟩

def aligned (u v : S d) : Set (G d) :=
  {a | 0 ≤ scale u a} ∩
    ⋂ x ∈ {x : S d | ⟪x.val, v.val⟫ = 0},
      {a | ⟪(a • x : S d).val, u.val⟫ = scale u a * ⟪x.val, u.val⟫}

theorem compact_aligned (u v : S d) : IsCompact (aligned u v) := by
  refine IsClosed.isCompact ((isClosed_le continuous_const (scale u).continuous).inter ?_)
  refine isClosed_biInter fun x _ => ?_
  exact isClosed_eq
    ((continuous_subtype_val.comp (continuous_id.smul continuous_const)).inner continuous_const)
    ((scale u).continuous.mul continuous_const)

theorem aligned_surjective (hd : 3 ≤ d) (u v : S d) (huv : ⟪u.val, v.val⟫ = 0)
    (y : S d) : ∃ a ∈ aligned u v, a • v = y := by
  obtain ⟨a, r, ha, hr, hp⟩ := exists_osc_rotation hd u v y huv
  have he : scale u a = r := by
    change ⟪(a • u : S d).val, u.val⟫ = r
    rw [hp u huv, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property,
      one_pow, mul_one]
  refine ⟨a, ⟨hr.trans_eq he.symm, mem_iInter₂.mpr ?_⟩, ha⟩
  intro x hx
  exact (hp x hx).trans (congrArg (fun c => c * ⟪x.val, u.val⟫) he.symm)

def rotated (H : C(G d × CircleOne, ℝ)) : C(G d, C(G d × CircleOne, ℝ)) :=
  (⟨fun z => H (z.1 * z.2.1, z.2.2),
    H.continuous.comp ((continuous_fst.mul (continuous_snd.fst)).prodMk continuous_snd.snd)⟩ :
    C(G d × (G d × CircleOne), ℝ)).curry

variable [NeZero d] (L : FrameLaw d (G d) (sigma d))

def coord (u : S d) : C(G d, ℝ) :=
  ⟨fun g => ⟪(L.p 0 g).val, u.val⟫,
    (continuous_subtype_val.comp (L.p 0).continuous).inner continuous_const⟩

theorem first_law : L.m.map (L.p 0) = sigma d := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (L.p 0).continuous.aemeasurable f.continuous.aestronglyMeasurable]
  exact (L.disintegrate 0 (f.toContinuousMap.comp (L.p 0))).symm.trans
    (by rw [L.avg_comp]; rfl)

theorem aligned_coord (hp : L.p = P) (u v : S d) (i : Fin d) (hi : i ≠ 0)
    (a : G d) (ha : a ∈ aligned u v) :
    ∀ᵐ g ∂L.k i v, coord L u (a * g) = scale u a * coord L u g := by
  filter_upwards [L.fiber i v] with g hg
  have hperp : ⟪(L.p 0 g).val, v.val⟫ = 0 := by
    rw [← hg]
    exact (L.frame g).1.inner_eq_zero hi.symm
  change ⟪(L.p 0 (a * g)).val, u.val⟫ = _
  rw [show L.p 0 (a * g) = a • L.p 0 g by rw [hp, P_mul]]
  exact mem_iInter₂.mp ha.2 _ hperp

theorem fiber_average (h : ScalarAverage) (hd : 3 ≤ d)
    (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x))
    (u v : S d) (huv : ⟪u.val, v.val⟫ = 0) (i : Fin d) (hi : i ≠ 0)
    (hac : (L.k i v).map (coord L u) ≪ volume) (H : C(G d × CircleOne, ℝ))
    (hzero : ∀ g, coord L u g = 0 → ∀ t, H (g, t) = H (g, 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y,
      |(∫ g, H (g, FrameLaw.phase u n (L.p 0 g)) ∂L.k i y) -
        (∫ g, ∫ t, H (g, t) ∂dt ∂L.k i y)| < ε := by
  have hz : ∀ a ∈ aligned u v, scale u a = 0 →
      ∀ᵐ g ∂L.k i v, ∀ t, rotated H a (g, t) = rotated H a (g, 0) := by
    intro a ha hscale
    filter_upwards [aligned_coord L hp u v i hi a ha] with g hg
    exact hzero (a * g) (hg.trans (by rw [hscale, zero_mul]))
  have hunif := uniform_average (L.k i v) (coord L u) h hac (compact_aligned u v)
    (rotated H) (scale u) (fun _ ha => ha.1) hz ε hε
  filter_upwards [hunif] with n hn
  intro y
  obtain ⟨a, ha, rfl⟩ := aligned_surjective hd u v huv y
  have hmul : Measurable (fun g : G d => a * g) := (continuous_const.mul continuous_id).measurable
  have hs : Continuous (fun g => H (g, FrameLaw.phase u n (L.p 0 g))) :=
    H.continuous.comp (continuous_id.prodMk (angle_continuous (coord L u) n))
  rw [← hk, integral_map hmul.aemeasurable hs.aestronglyMeasurable,
    integral_map hmul.aemeasurable (mean_continuous H).aestronglyMeasurable]
  have he : (∫ g, H (a * g, FrameLaw.phase u n (L.p 0 (a * g))) ∂L.k i v) =
      ∫ g, rotated H a (g, angle (coord L u) ((n : ℝ) * scale u a) g) ∂L.k i v := by
    apply integral_congr_ae
    filter_upwards [aligned_coord L hp u v i hi a ha] with g hg
    change H (a * g, ↑((n : ℝ) * coord L u (a * g))) =
      H (a * g, ↑((n : ℝ) * scale u a * coord L u g))
    rw [hg, mul_assoc]
  rw [he]
  exact hn a ha

theorem oscillates_of_coord (h : ScalarAverage) (hd : 3 ≤ d)
    (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x))
    (hσ : (sigma d).map (fun x => ⟪x.val, (axis (0 : Fin d)).val⟫) ≪ volume)
    (hκ : ∀ i : Fin d, i ≠ 0 → (L.k i (axis i)).map (coord L (axis 0)) ≪ volume) :
    L.oscillates := by
  let u := axis (0 : Fin d)
  let ψ := fun x : S d => ⟪x.val, u.val⟫
  have hm : Measurable ψ := (continuous_subtype_val.inner continuous_const).measurable
  have hq : Measure.QuasiMeasurePreserving ψ (sigma d) volume := ⟨hm, hσ⟩
  refine ⟨u, hq.ae (volume.ae_ne (0 : ℝ)), ?_, ?_⟩
  · intro H
    have hac : L.m.map (coord L u) ≪ volume := by
      change L.m.map (ψ ∘ L.p 0) ≪ volume
      rw [← Measure.map_map hm (L.p 0).continuous.measurable, first_law L]
      exact hσ
    exact (average L.m (coord L u) h hac H).comp tendsto_natCast_atTop_atTop
  · intro i hi
    exact fiber_average L h hd hp hk u (axis i) (axis_orthogonal hi.symm) i hi (hκ i hi)

end Monge.Osc
