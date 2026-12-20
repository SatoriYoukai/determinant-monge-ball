import Monge.Basic

open MeasureTheory

noncomputable section

namespace Monge

/-- The average of an equivariant family of probabilities agrees with right Haar probability
when tested against a continuous function whose fiber averages are continuous. -/
theorem haar_disintegrate {H X : Type*}
    [Group H] [MetricSpace H] [CompactSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction H X] [ContinuousSMul H X]
    (m : Measure H) [IsProbabilityMeasure m] [m.IsMulRightInvariant]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (inv : ∀ g : H, σ.map (fun x => g • x) = σ)
    (k : X → Measure H) (kp : ∀ x, IsProbabilityMeasure (k x))
    (ke : ∀ (g : H) x, (k x).map (g * ·) = k (g • x))
    (f : C(H, ℝ)) (A : C(X, ℝ))
    (hA : ∀ x, A x = ∫ g, f g ∂k x) :
    (∫ x, A x ∂σ) = ∫ g, f g ∂m := by
  have htranslate (g : H) (x : X) : A (g • x) = ∫ h, f (g * h) ∂k x := by
    have hmul : Measurable (fun h : H => g * h) :=
      (continuous_const.mul continuous_id).measurable
    calc
      A (g • x) = ∫ h, f h ∂k (g • x) := hA _
      _ = ∫ h, f h ∂(k x).map (g * ·) := by rw [ke g x]
      _ = ∫ h, f (g * h) ∂k x :=
        integral_map hmul.aemeasurable f.continuous.stronglyMeasurable.aestronglyMeasurable
  have havg (x : X) : (∫ g, A (g • x) ∂m) = ∫ g, f g ∂m := by
    let : IsProbabilityMeasure (k x) := kp x
    have hf : Continuous (fun z : H × H => f (z.1 * z.2)) :=
      f.continuous.comp (continuous_fst.mul continuous_snd)
    have hfint : Integrable (fun z : H × H => f (z.1 * z.2)) (m.prod (k x)) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      (∫ g, A (g • x) ∂m) = ∫ g, ∫ h, f (g * h) ∂k x ∂m :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => htranslate g x)
      _ = ∫ h, ∫ g, f (g * h) ∂m ∂k x := integral_integral_swap hfint
      _ = ∫ _ : H, (∫ g, f g ∂m) ∂k x :=
        integral_congr_ae (Filter.Eventually.of_forall fun h =>
          integral_mul_right_eq_self (μ := m) f h)
      _ = ∫ g, f g ∂m := by simp only [integral_const, probReal_univ, one_smul]
  have hinv (g : H) : (∫ x, A (g • x) ∂σ) = ∫ x, A x ∂σ := by
    have hsmul : Measurable (fun x : X => g • x) :=
      (continuous_const.smul continuous_id).measurable
    calc
      (∫ x, A (g • x) ∂σ) = ∫ x, A x ∂σ.map (fun x => g • x) :=
        (integral_map hsmul.aemeasurable
          A.continuous.stronglyMeasurable.aestronglyMeasurable).symm
      _ = ∫ x, A x ∂σ := by rw [inv g]
  have hcont : Continuous (fun z : H × X => A (z.1 • z.2)) :=
    A.continuous.comp (continuous_fst.smul continuous_snd)
  have hInt : Integrable (fun z : H × X => A (z.1 • z.2)) (m.prod σ) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ x, A x ∂σ) = ∫ _ : H, (∫ x, A x ∂σ) ∂m := by
      simp only [integral_const, probReal_univ, one_smul]
    _ = ∫ g, ∫ x, A (g • x) ∂σ ∂m :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => (hinv g).symm)
    _ = ∫ x, ∫ g, A (g • x) ∂m ∂σ := integral_integral_swap hInt
    _ = ∫ _ : X, (∫ g, f g ∂m) ∂σ :=
      integral_congr_ae (Filter.Eventually.of_forall havg)
    _ = ∫ g, f g ∂m := by simp only [integral_const, probReal_univ, one_smul]

end Monge
