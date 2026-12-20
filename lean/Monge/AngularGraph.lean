import Monge.Basic

/-! A measurable predictor of the frame yields a spherical Monge graph. -/

open MeasureTheory Set Metric

noncomputable section
namespace Monge

theorem angular_of_measurable_predictor {G : Type} [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} [NeZero d]
    (p : Fin d → C(G, S d)) (σ : Measure (S d)) (μ : ProbabilityMeasure G)
    (hframe : ∀ g, IsFrame (fun i => (p i g : E d)))
    (hmarg : ∀ i, (μ : Measure G).map (p i) = σ)
    (F : S d → Tuple d) (hF : Measurable F)
    (hae : ∀ᵐ g ∂(μ : Measure G), F (p 0 g) = fun i => (p i g : E d)) :
    Angular d σ := by
  classical
  let V (x : S d) (i : Fin d) : E d :=
    if i = 0 then (x : E d)
    else if F x i ∈ sphere (0 : E d) 1 then F x i else (x : E d)
  have hV_mem (x : S d) (i : Fin d) : V x i ∈ sphere (0 : E d) 1 := by
    unfold V
    split
    · exact x.property
    · split
      · assumption
      · exact x.property
  let T (x : S d) (i : Fin d) : S d := ⟨V x i, hV_mem x i⟩
  have hT_coord (i : Fin d) : Measurable (fun x => T x i) := by
    have hV : Measurable (fun x => V x i) := by
      by_cases hi : i = 0
      · simpa [V, hi] using (measurable_subtype_coe : Measurable (fun x : S d => (x : E d)))
      · have hFi : Measurable (fun x => F x i) := (measurable_pi_apply i).comp hF
        have hs : MeasurableSet {x | F x i ∈ sphere (0 : E d) 1} :=
          hFi (Metric.isClosed_sphere.measurableSet)
        simp only [V, if_neg hi]
        exact Measurable.ite hs hFi measurable_subtype_coe
    exact hV.subtype_mk
  have hT : Measurable T := measurable_pi_iff.mpr hT_coord
  have hp0 : Measurable (p 0 : G → S d) := (p 0).continuous.measurable
  let columns : G → Fin d → S d := fun g i => p i g
  have hT_eq : ∀ᵐ g ∂(μ : Measure G), T (p 0 g) = columns g := by
    filter_upwards [hae] with g hg
    funext i
    apply Subtype.ext
    change V (p 0 g) i = (p i g : E d)
    by_cases hi : i = 0
    · subst i
      simp [V]
    · have hcoord : F (p 0 g) i = (p i g : E d) := congrFun hg i
      simp [V, hi, hcoord]
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change V x 0 = (x : E d)
    simp [V]
  · intro i
    calc
      σ.map (fun x => T x i) = (μ : Measure G).map ((fun x => T x i) ∘ p 0) := by
        rw [← hmarg 0, Measure.map_map (hT_coord i) hp0]
      _ = (μ : Measure G).map (p i) := by
        apply Measure.map_congr
        filter_upwards [hT_eq] with g hg
        exact congrFun hg i
      _ = σ := hmarg i
  · have hclosed : IsClosed (range columns) :=
      (isCompact_range (continuous_pi fun i => (p i).continuous)).isClosed
    have hmem : ∀ᵐ x ∂σ, T x ∈ range columns := by
      rw [← hmarg 0]
      exact (ae_map_iff hp0.aemeasurable (hT hclosed.measurableSet)).mpr <|
        hT_eq.mono fun g hg => ⟨g, hg.symm⟩
    filter_upwards [hmem] with x hx
    obtain ⟨g, hg⟩ := hx
    rw [← hg]
    exact hframe g

end Monge
