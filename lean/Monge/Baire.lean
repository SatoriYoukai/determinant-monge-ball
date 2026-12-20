import Monge.PredictorLimit
import Monge.AngularGraph

/-! A single weak limit law with arbitrarily accurate predictions of its frame. -/

open MeasureTheory Set
noncomputable section
namespace Monge

/-- The error may have a different witness at each accuracy. Work on the compact
closure, since the family of strictly positive densities need not be closed. -/
private theorem approximate_on_closure {X I : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (A : Set X) (hA : A.Nonempty)
    (err : I → X → ℝ) (hcont : ∀ i, Continuous (err i))
    (hdense : ∀ ε : ℝ, 0 < ε → A ⊆ closure {x | x ∈ A ∧ ∃ i, err i x < ε}) :
    ∃ x ∈ closure A, ∀ ε : ℝ, 0 < ε → ∃ i, err i x < ε := by
  have : CompactSpace (closure A) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  obtain ⟨a, ha⟩ := hA
  have : Nonempty (closure A) := ⟨⟨a, subset_closure ha⟩⟩
  let V (n : ℕ) : Set (closure A) := {x | ∃ i, err i x.val < 1 / (n + 1 : ℝ)}
  have ho (n : ℕ) : IsOpen (V n) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨i, hi⟩
    refine ⟨{y : closure A | err i y.val < 1 / (n + 1 : ℝ)},
      fun _ hy => ⟨i, hy⟩, ?_, hi⟩
    exact isOpen_lt ((hcont i).comp continuous_subtype_val) continuous_const
  have hd (n : ℕ) : Dense (V n) := by
    rw [Subtype.dense_iff]
    apply closure_minimal _ isClosed_closure
    refine (hdense (1 / (n + 1 : ℝ)) (by positivity)).trans (closure_mono ?_)
    rintro x ⟨hx, hi⟩
    exact ⟨⟨x, subset_closure hx⟩, hi, rfl⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
  refine ⟨x.val, x.property, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, hi⟩ := mem_iInter.mp hx n
  exact ⟨i, hi.trans hn⟩

variable {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} [NeZero d]

omit [CompactSpace G] [NeZero d] in
/-- The fixed-marginal constraint is closed in the weak topology. -/
private theorem marginal_on_closure (q : C(G, S d)) (σ : Measure (S d))
    (A : Set (ProbabilityMeasure G)) (hA : A.Nonempty)
    (hmarg : ∀ ν ∈ A, (ν : Measure G).map q = σ)
    (μ : ProbabilityMeasure G) (hμ : μ ∈ closure A) : (μ : Measure G).map q = σ := by
  obtain ⟨ν₀, h₀⟩ := hA
  let push (ν : ProbabilityMeasure G) : ProbabilityMeasure (S d) :=
    ν.map q.continuous.measurable.aemeasurable
  have hclosed : IsClosed {ν | push ν = push ν₀} :=
    isClosed_eq (ProbabilityMeasure.continuous_map q.continuous) continuous_const
  have hsub : A ⊆ {ν | push ν = push ν₀} := by
    intro ν hν
    exact ProbabilityMeasure.toMeasure_injective ((hmarg ν hν).trans (hmarg ν₀ h₀).symm)
  have heq : push μ = push ν₀ := closure_minimal hsub hclosed hμ
  exact (congrArg ProbabilityMeasure.toMeasure heq).trans (hmarg ν₀ h₀)

/-- Arbitrarily accurate continuous predictors on weakly dense subfamilies
produce an exact Borel frame with all prescribed marginals. -/
theorem angular_of_dense_predictors (p : Fin d → C(G, S d)) (σ : Measure (S d))
    (A : Set (ProbabilityMeasure G)) (hA : A.Nonempty)
    (hframe : ∀ g, IsFrame (fun i => (p i g : E d)))
    (hmarg : ∀ μ ∈ A, ∀ i, (μ : Measure G).map (p i) = σ)
    (hdense : ∀ ε : ℝ, 0 < ε → A ⊆ closure {μ : ProbabilityMeasure G | μ ∈ A ∧
      ∃ P : C(S d, Tuple d), (∫ g, dist (fun i => (p i g : E d)) (P (p 0 g))
        ∂(μ : Measure G)) < ε}) : Angular d σ := by
  let loss (P : C(S d, Tuple d)) : C(G, ℝ) :=
    ⟨fun g => dist (fun i => (p i g : E d)) (P (p 0 g)),
      (continuous_pi fun i => (p i).continuous.subtype_val).dist
        (P.continuous.comp (p 0).continuous)⟩
  let err (P : C(S d, Tuple d)) (μ : ProbabilityMeasure G) := ∫ g, loss P g ∂(μ : Measure G)
  have hcont (P) : Continuous (err P) :=
    ProbabilityMeasure.continuous_integral_continuousMap (loss P)
  obtain ⟨μ, hμ, happrox⟩ := approximate_on_closure A hA err hcont hdense
  obtain ⟨F, hF, hae⟩ := exists_measurable_predictor p μ happrox
  exact angular_of_measurable_predictor p σ μ hframe
    (fun i => marginal_on_closure (p i) σ A hA (fun ν hν => hmarg ν hν i) μ hμ) F hF hae

end Monge
