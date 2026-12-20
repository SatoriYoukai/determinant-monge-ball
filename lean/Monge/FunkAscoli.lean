import Mathlib

open MeasureTheory Set Metric
open scoped BoundedContinuousFunction

namespace Monge

/-- Averaging over a measure absolutely continuous with respect to the invariant measure
is compact on continuous functions on a compact homogeneous space. -/
theorem funk_ascoli {G X : Type*} [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (x : X) (hx : ∀ y : X, ∃ g : G, g • x = y)
    (σ μ : Measure X) [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (hσ : ∀ g : G, σ.map (fun z : X ↦ g • z) = σ) (hac : μ ≪ σ)
    (T : C(X, ℝ) →L[ℝ] C(X, ℝ))
    (hT : ∀ (f : C(X, ℝ)) (g : G), T f (g • x) = ∫ z, f (g • z) ∂μ) :
    IsCompactOperator T := by
  let orbit : C(G, X) := ⟨fun g ↦ g • x, continuous_id.smul continuous_const⟩
  let pull (f : C(X, ℝ)) : G →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (f.comp orbit)
  have hpull : Isometry pull := by
    apply Isometry.of_dist_eq
    intro f q
    apply le_antisymm
    · exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun g ↦
        ContinuousMap.dist_apply_le_dist (g • x)
    · apply (ContinuousMap.dist_le dist_nonneg).mpr
      intro y
      obtain ⟨g, rfl⟩ := hx y
      exact BoundedContinuousFunction.dist_coe_le_dist (f := pull f) (g := pull q) g
  let A : Set (G →ᵇ ℝ) := (fun f : C(X, ℝ) ↦ pull (T f)) '' closedBall 0 1
  have hunit (f : C(X, ℝ)) (hf : f ∈ closedBall 0 1) : ‖f‖ ≤ 1 := by
    simpa using hf
  have hval (f : C(X, ℝ)) (hf : ‖f‖ ≤ 1) (z : X) : ‖f z‖ ≤ 1 :=
    (f.norm_coe_le_norm z).trans hf
  have hbound (F : G →ᵇ ℝ) (g : G) (hF : F ∈ A) : F g ∈ closedBall (0 : ℝ) 1 := by
    obtain ⟨f, hf, rfl⟩ := hF
    have hnorm : ‖T f (g • x)‖ ≤ 1 := by
      rw [hT]
      simpa using
        (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
          (ae_of_all μ fun z ↦ hval f (hunit f hf) (g • z)))
    simpa [pull, orbit] using hnorm
  -- Approximate the Radon–Nikodym density by a bounded continuous function in L¹.
  let ρ (z : X) : ℝ := (μ.rnDeriv σ z).toReal
  have hρ : Integrable ρ σ := Measure.integrable_toReal_rnDeriv
  have hRN (f : C(X, ℝ)) (g : G) :
      T f (g • x) = ∫ z, ρ z * f (g • z) ∂σ := by
    rw [hT, ← Measure.withDensity_rnDeriv_eq μ σ hac]
    exact integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv μ σ) (Measure.rnDeriv_lt_top μ σ) _
  have hEqui : Equicontinuous ((↑) : A → G → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨b, hb, hb_int⟩ := hρ.exists_boundedContinuous_integral_sub_le
      (show 0 < ε / 4 by positivity)
    let J (f : C(X, ℝ)) (g : G) : ℝ := ∫ z, b z * f (g • z) ∂σ
    have hnear (f : C(X, ℝ)) (hf : ‖f‖ ≤ 1) (g : G) :
        dist (T f (g • x)) (J f g) ≤ ε / 4 := by
      have hf_cont : Continuous (fun z : X ↦ f (g • z)) :=
        f.continuous.comp (continuous_const.smul continuous_id)
      have hpoint : ∀ᵐ z ∂σ, ‖f (g • z)‖ ≤ 1 :=
        ae_of_all _ fun z ↦ hval f hf (g • z)
      rw [dist_eq_norm, hRN]
      dsimp only [J]
      rw [← integral_sub (hρ.mul_bdd hf_cont.aestronglyMeasurable hpoint)
        (hb_int.mul_bdd hf_cont.aestronglyMeasurable hpoint)]
      refine (norm_integral_le_of_norm_le (hρ.sub hb_int).norm (ae_of_all σ fun z ↦ ?_)).trans hb
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hval f hf (g • z))
    -- Translate the approximating density using invariance of σ.
    have hJ (f : C(X, ℝ)) (g : G) : J f g = ∫ z, b (g⁻¹ • z) * f z ∂σ := by
      have hg : Measurable (fun z : X ↦ g • z) :=
        (continuous_const.smul continuous_id : Continuous (fun z : X ↦ g • z)).measurable
      have hCont : Continuous (fun z : X ↦ b (g⁻¹ • z) * f z) :=
        (b.continuous.comp (continuous_const.smul continuous_id)).mul f.continuous
      calc
        J f g = ∫ z, b (g⁻¹ • (g • z)) * f (g • z) ∂σ := by simp [J, smul_smul]
        _ = ∫ z, b (g⁻¹ • z) * f z ∂(σ.map (fun z : X ↦ g • z)) :=
          (integral_map hg.aemeasurable hCont.aestronglyMeasurable).symm
        _ = _ := by rw [hσ]
    let k (p : G × X) : ℝ := b (p.1⁻¹ • p.2)
    have hk : Continuous k := b.continuous.comp (continuous_fst.inv.smul continuous_snd)
    obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hk) (ε / 4) (by positivity)
    refine ⟨δ, hδ, fun a g hag F ↦ ?_⟩
    obtain ⟨f, hf, heq⟩ := F.property
    have hclose (z : X) : ‖b (a⁻¹ • z) - b (g⁻¹ • z)‖ ≤ ε / 4 := by
      have hdist : dist (a, z) (g, z) < δ := by
        simpa [Prod.dist_eq] using hag
      simpa only [dist_eq_norm, k] using (hU hdist).le
    have hmiddle : dist (J f a) (J f g) ≤ ε / 4 := by
      have hInt (q : G) : Integrable (fun z : X ↦ b (q⁻¹ • z) * f z) σ :=
        ((b.continuous.comp (continuous_const.smul continuous_id)).mul
          f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [dist_eq_norm, hJ, hJ, ← integral_sub (hInt a) (hInt g)]
      have hbnd : ∀ᵐ z ∂σ, ‖b (a⁻¹ • z) * f z - b (g⁻¹ • z) * f z‖ ≤ ε / 4 :=
        ae_of_all _ fun z ↦ by
          rw [← sub_mul, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hval f (hunit f hf) z)).trans (hclose z)
      simpa using norm_integral_le_of_norm_le_const hbnd
    change dist (F.val a) (F.val g) < ε
    rw [← heq]
    change dist (T f (a • x)) (T f (g • x)) < ε
    have h₁ := dist_triangle (T f (a • x)) (J f a) (T f (g • x))
    have h₂ := dist_triangle (J f a) (J f g) (T f (g • x))
    rw [dist_comm (J f g) (T f (g • x))] at h₂
    linarith [hnear f (hunit f hf) a, hnear f (hunit f hf) g]
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : ℝ) 1) A hbound hEqui
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact
    (T : C(X, ℝ) → C(X, ℝ))).mpr
  refine ⟨closedBall 0 1, closedBall_mem_nhds _ zero_lt_one, pull ⁻¹' closure A,
    hpull.isClosedEmbedding.isCompact_preimage hcompact, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact subset_closure (show pull (T f) ∈ A from ⟨f, hf, rfl⟩)

end Monge