import Monge.FrameLaw
import Monge.RotationCompact
import Monge.RotationFrame

/-! The law of two successive equatorial averages, in terms of independent frames. -/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

namespace Monge

variable {d : ℕ} {σ : Measure (S d)} (L : FrameLaw d (G d) σ)
  (hp : L.p = P) (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x))
  (i j : Fin d)

private def twoStepPoint (j : Fin d) (p : G d × G d) : S d := p.1 • P j p.2

private theorem twoStepPoint_continuous (j : Fin d) : Continuous (twoStepPoint j) :=
  continuous_fst.smul ((P j).continuous.comp continuous_snd)

/-- Starting from `axis i`, select the next point as `a • axis j`. A frame `b`
chosen independently with its `i`-th column equal to `axis j` gives the final
point `a • P j b`. -/
def funkLaw : Measure (S d) :=
  ((L.k i (axis i)).prod (L.k i (axis j))).map (twoStepPoint j)

instance funkLaw_prob : IsProbabilityMeasure (funkLaw L i j) :=
  Measure.isProbabilityMeasure_map (twoStepPoint_continuous j).measurable.aemeasurable

include hp hk in
private theorem funk_translate (hij : i ≠ j) (f : C(S d, ℝ)) (a : G d) (x : S d) :
    L.F f (a • x) = ∫ b, f (a • P j b) ∂L.k i x := by
  have hm : Measurable (fun b : G d => a * b) := (continuous_const.mul continuous_id).measurable
  rw [← L.cross i j hij f, L.avg_apply, ← hk a i x,
    integral_map hm.aemeasurable (f.comp (L.p j)).continuous.measurable.aestronglyMeasurable]
  simp only [ContinuousMap.comp_apply, hp, P_mul]

include hp hk in
theorem funkLaw_eval (hij : i ≠ j) (f : C(S d, ℝ)) (g : G d) :
    (L.F.comp L.F) f (g • axis i) = ∫ z, f (g • z) ∂funkLaw L i j := by
  have h : Continuous (fun z : S d => f (g • z)) := by fun_prop
  have h' : Integrable (fun p => f (g • twoStepPoint j p))
      ((L.k i (axis i)).prod (L.k i (axis j))) :=
    integrableOn_univ.mp
      ((h.comp (twoStepPoint_continuous j)).continuousOn.integrableOn_compact isCompact_univ)
  rw [ContinuousLinearMap.comp_apply, funk_translate L hp hk i j hij, funkLaw,
    integral_map (twoStepPoint_continuous j).measurable.aemeasurable
      h.measurable.aestronglyMeasurable, integral_prod _ h']
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simpa only [P_apply, twoStepPoint, mul_smul] using
    funk_translate L hp hk i j hij f (g * a) (axis j)

include hk in
theorem funkLaw_invariant (a : G d) (ha : a • axis i = axis i) :
    (funkLaw L i j).map (fun z => a • z) = funkLaw L i j := by
  have hm : Measurable (fun b : G d => a * b) := (continuous_const.mul continuous_id).measurable
  have hinv := (Measure.map_prod_map (L.k i (axis i)) (L.k i (axis j)) hm measurable_id).symm
  rw [hk, ha, Measure.map_id] at hinv
  have hs : Measurable (fun z : S d => a • z) := by fun_prop
  have hq := (twoStepPoint_continuous j).measurable
  rw [funkLaw, Measure.map_map hs hq]
  have heq : (fun z : S d => a • z) ∘ twoStepPoint j =
      twoStepPoint j ∘ Prod.map (fun b => a * b) id := by
    funext p
    exact (mul_smul a p.1 (P j p.2)).symm
  rw [heq, ← Measure.map_map hq (hm.prodMap measurable_id), hinv]

include hp in
theorem funkLaw_coord :
    (funkLaw L i j).map (fun z : S d => ⟪(z : E d), (axis i : E d)⟫) =
      (L.k i (axis j)).map (fun b => ⟪(L.p j b : E d), (axis i : E d)⟫) := by
  have hfix : ∀ᵐ a ∂L.k i (axis i), a • axis i = axis i := by
    simpa only [hp, P_apply] using L.fiber i (axis i)
  have hfst : ∀ᵐ p ∂(L.k i (axis i)).prod (L.k i (axis j)), p.1 • axis i = axis i :=
    Measure.quasiMeasurePreserving_fst.ae hfix
  let c (z : S d) := ⟪(z : E d), (axis i : E d)⟫
  have hc : Continuous c := continuous_subtype_val.inner continuous_const
  change (funkLaw L i j).map c = (L.k i (axis j)).map (c ∘ L.p j)
  rw [hp, funkLaw, Measure.map_map hc.measurable (twoStepPoint_continuous j).measurable]
  calc
    _ = ((L.k i (axis i)).prod (L.k i (axis j))).map ((c ∘ P j) ∘ Prod.snd) := by
      apply Measure.map_congr
      filter_upwards [hfst] with p hp'
      have hh := rotation_inner p.1 (P j p.2) (axis i)
      rw [hp'] at hh
      exact hh
    _ = _ := by
      rw [← Measure.map_map (hc.comp (P j).continuous).measurable measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]

end Monge
