import Monge.Coord
import Monge.EquatorGeometry
import Monge.FrameLaw
import Monge.HaarOrbit
import Monge.Rotation

/-! Coordinate laws of sphere measure and of conditional frame columns. -/

open MeasureTheory Set Metric Submodule
open scoped RealInnerProductSpace

noncomputable section
namespace Monge

private def sphereProbability (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Measure (sphere (0 : V) 1) :=
  ((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere

private theorem sphereProbability_isProbability (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] : IsProbabilityMeasure (sphereProbability V) := by
  let : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  unfold sphereProbability
  infer_instance

private theorem map_sphereProbability_isometry {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (R : V ≃ₗᵢ[ℝ] V) :
    (sphereProbability V).map (isometrySphereMap R) = sphereProbability V := by
  simp only [sphereProbability, Measure.map_smul, map_isometry_toSphere]

variable {d : ℕ} [NeZero d]

private theorem conditional_equator_law (hd : 3 ≤ d) (L : FrameLaw d (G d) (sigma d))
    (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x))
    (i j : Fin d) (hij : i ≠ j) (x : S d) :
    (L.k i x).map (L.p j) = (sphereProbability (equatorSpace x)).map (equatorInclusion x) := by
  let ρ := sphereProbability (equatorSpace x)
  let μ := (L.k i x).map (L.p j)
  let ν := ρ.map (equatorInclusion x)
  let p : S d → Prop := fun y => ⟪(x : E d), (y : E d)⟫ = 0
  have hdim := equatorSpace_dim hd x
  let : Nontrivial (equatorSpace x) :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hdim)
  let : IsProbabilityMeasure ρ := sphereProbability_isProbability _
  have hpj : Measurable (L.p j) := (L.p j).continuous.measurable
  have hinc : Measurable (equatorInclusion x) := (continuous_equatorInclusion x).measurable
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hpj.aemeasurable
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hinc.aemeasurable
  have hpMeas : MeasurableSet {y | p y} :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hμ : ∀ᵐ y ∂μ, p y := by
    apply (ae_map_iff hpj.aemeasurable hpMeas).2
    filter_upwards [L.fiber i x] with g hg
    change ⟪(x : E d), (L.p j g : E d)⟫ = 0
    rw [← hg]
    exact (L.frame g).1.inner_eq_zero hij
  have hν : ∀ᵐ y ∂ν, p y :=
    (ae_map_iff hinc.aemeasurable hpMeas).2
      (Filter.Eventually.of_forall (equatorInclusion_orthogonal x))
  refine stabilizer_unique (G d) x p (fun y z hy hz => exists_rotation_pair hd x y x z hy hz)
    μ ν hμ hν ?_ ?_
  · intro a ha
    have haMeas : Measurable (fun y : S d => a • y) :=
      (continuous_id.const_smul a).measurable
    have hMul : Measurable (fun g : G d => a * g) :=
      (continuous_const.mul continuous_id).measurable
    have hcomm : (fun y : S d => a • y) ∘ L.p j = L.p j ∘ (fun g : G d => a * g) := by
      funext g
      simp only [Function.comp_apply, hp, P_mul]
    change ((L.k i x).map (L.p j)).map _ = (L.k i x).map (L.p j)
    rw [Measure.map_map haMeas hpj, hcomm, ← Measure.map_map hpj hMul, hk, ha]
  · intro a ha
    let R := equatorRestriction x a ha
    have haMeas : Measurable (fun y : S d => a • y) :=
      (continuous_id.const_smul a).measurable
    have hR : Measurable (isometrySphereMap R) :=
      (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
    have hcomm : (fun y : S d => a • y) ∘ equatorInclusion x =
        equatorInclusion x ∘ isometrySphereMap R := by
      funext z
      apply Subtype.ext
      change a.val z.val.val = (R z.val : E d)
      exact (equatorRestriction_apply x a ha z.val).symm
    change (ρ.map (equatorInclusion x)).map _ = ρ.map (equatorInclusion x)
    rw [Measure.map_map haMeas hinc, hcomm, ← Measure.map_map hinc hR]
    rw [show ρ.map (isometrySphereMap R) = ρ from map_sphereProbability_isometry R]

/-- A coordinate in the equator has an absolutely continuous law on the open unit interval. -/
theorem equator_coord (hd : 3 ≤ d) (L : FrameLaw d (G d) (sigma d))
    (hp : L.p = P)
    (hk : ∀ (a : G d) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x))
    (i j : Fin d) (hij : i ≠ j) (x u : S d)
    (hxu : ⟪(x : E d), (u : E d)⟫ = 0) :
    (L.k i x).map (fun g => ⟪(L.p j g : E d), (u : E d)⟫) ≪
      volume.restrict (Ioo (-1 : ℝ) 1) := by
  let f : S d → ℝ := fun y => ⟪(y : E d), (u : E d)⟫
  have hf : Measurable f := (continuous_subtype_val.inner continuous_const).measurable
  have hpj : Measurable (L.p j) := (L.p j).continuous.measurable
  have hinc : Measurable (equatorInclusion x) := (continuous_equatorInclusion x).measurable
  change (L.k i x).map (f ∘ L.p j) ≪ _
  rw [← Measure.map_map hf hpj, conditional_equator_law hd L hp hk i j hij x,
    Measure.map_map hf hinc]
  let v : equatorSpace x := ⟨u, mem_orthogonal_singleton_iff_inner_right.mpr hxu⟩
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hdim := equatorSpace_dim hd x
  let : Nontrivial (equatorSpace x) :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hdim)
  let : IsProbabilityMeasure (sphereProbability (equatorSpace x)) :=
    sphereProbability_isProbability _
  change (sphereProbability (equatorSpace x)).map (fun y : EquatorSphere x => ⟪y.val, v⟫) ≪ _
  exact (coord_law hdim _ (fun R => map_sphereProbability_isometry R) v hv).1

/-- A coordinate of a uniform unit vector has the Lebesgue null sets of the open interval. -/
theorem sphere_coord (hd : 3 ≤ d) (u : S d) :
    ((sigma d).map (fun x : S d => ⟪(x : E d), (u : E d)⟫) ≪ volume.restrict (Ioo (-1 : ℝ) 1)) ∧
    (volume.restrict (Ioo (-1 : ℝ) 1) ≪ (sigma d).map (fun x : S d => ⟪(x : E d), (u : E d)⟫)) := by
  have hdim : 2 ≤ Module.finrank ℝ (E d) := by
    rw [finrank_euclideanSpace_fin]
    omega
  refine coord_law hdim (sigma d) (fun R => ?_) (u : E d)
    (mem_sphere_zero_iff_norm.mp u.property)
  change (sphereProbability (E d)).map (isometrySphereMap R) = sphereProbability (E d)
  exact map_sphereProbability_isometry R

end Monge
