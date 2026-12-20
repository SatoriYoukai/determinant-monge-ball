import Monge.FrameLaw
import Monge.HaarAverage
import Monge.HaarOrbit
import Monge.HaarDisintegrate

/-! Assemble a frame law from equivariant conditional measures. The only geometric
input for the common off-diagonal operator is transitivity on perpendicular pairs. -/

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Monge.HaarFiber

variable {d : ℕ} {H : Type} [Group H] [MetricSpace H] [CompactSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H (S d)] [ContinuousSMul H (S d)]

private theorem cross_eq
    (p : Fin d → C(H, S d))
    (pe : ∀ i g h, p i (g * h) = g • p i h)
    (po : ∀ i j, i ≠ j → ∀ g, ⟪(p i g : E d), (p j g : E d)⟫ = 0)
    (trans : ∀ x y z : S d, ⟪(x : E d), (y : E d)⟫ = 0 →
      ⟪(x : E d), (z : E d)⟫ = 0 → ∃ a : H, a • x = x ∧ a • y = z)
    (k : Fin d → S d → Measure H)
    (kp : ∀ i x, IsProbabilityMeasure (k i x))
    (kf : ∀ i x, ∀ᵐ g ∂k i x, p i g = x)
    (ke : ∀ (a : H) i x, (k i x).map (fun g => a * g) = k i (a • x))
    (x : S d) (i j u v : Fin d) (hij : i ≠ j) (huv : u ≠ v) :
    (k i x).map (p j) = (k u x).map (p v) := by
  have hi := kp i x
  have hu := kp u x
  have : IsProbabilityMeasure ((k i x).map (p j)) :=
    Measure.isProbabilityMeasure_map (p j).continuous.measurable.aemeasurable
  have : IsProbabilityMeasure ((k u x).map (p v)) :=
    Measure.isProbabilityMeasure_map (p v).continuous.measurable.aemeasurable
  have hs : MeasurableSet {y : S d | ⟪(x : E d), (y : E d)⟫ = 0} := by
    have hc : Continuous (fun y : S d => ⟪(x : E d), (y : E d)⟫) := by fun_prop
    exact (isClosed_eq hc continuous_const).measurableSet
  have support (r s : Fin d) (hrs : r ≠ s) :
      ∀ᵐ y : S d ∂(k r x).map (p s), ⟪(x : E d), (y : E d)⟫ = 0 := by
    apply (ae_map_iff (p s).continuous.measurable.aemeasurable hs).mpr
    filter_upwards [kf r x] with g hg
    rw [← hg]
    exact po r s hrs g
  have fixed (r s : Fin d) (a : H) (ha : a • x = x) :
      ((k r x).map (p s)).map (fun y => a • y) = (k r x).map (p s) :=
    map_fixed (k r x) a (by rw [ke, ha]) (p s) (pe s a)
  exact stabilizer_unique H x (fun y => ⟪(x : E d), (y : E d)⟫ = 0)
    (trans x) _ _ (support i j hij) (support u v huv) (fixed i j) (fixed u v)

/-- The first two distinct columns can be used to define the common conditional operator. -/
theorem assemble (hd : 3 ≤ d) (σ : Measure (S d)) [IsProbabilityMeasure σ]
    (inv : ∀ a : H, σ.map (fun x => a • x) = σ)
    (p : Fin d → C(H, S d))
    (frame : ∀ g, IsFrame (fun i => (p i g : E d)))
    (pe : ∀ i g h, p i (g * h) = g • p i h)
    (po : ∀ i j, i ≠ j → ∀ g, ⟪(p i g : E d), (p j g : E d)⟫ = 0)
    (trans : ∀ x y z : S d, ⟪(x : E d), (y : E d)⟫ = 0 →
      ⟪(x : E d), (z : E d)⟫ = 0 → ∃ a : H, a • x = x ∧ a • y = z)
    (k : Fin d → S d → Measure H)
    (kp : ∀ i x, IsProbabilityMeasure (k i x))
    (kf : ∀ i x, ∀ᵐ g ∂k i x, p i g = x)
    (ke : ∀ (a : H) i x, (k i x).map (fun g => a * g) = k i (a • x))
    (kc : ∀ i (f : C(H, ℝ)), Continuous (fun x => ∫ g, f g ∂k i x)) :
    ∃ L : FrameLaw d H σ, L.p = p ∧
      ∀ (a : H) i x, (L.k i x).map (fun g => a * g) = L.k i (a • x) := by
  obtain ⟨m, hm, hm'⟩ := exists_right H
  let A := fun i => average (k i) (kp i) (kc i)
  let u : Fin d := ⟨0, by omega⟩
  let v : Fin d := ⟨1, by omega⟩
  have huv : u ≠ v := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let F : C(S d, ℝ) →L[ℝ] C(S d, ℝ) :=
    (A u).comp (ContinuousMap.compCLM ℝ ℝ (p v))
  have dis (i : Fin d) (f : C(H, ℝ)) :
      (∫ x, A i f x ∂σ) = ∫ g, f g ∂m :=
    haar_disintegrate m σ inv (k i) (kp i) (fun g => ke g i) f (A i f) (fun _ => rfl)
  have cross (i j : Fin d) (hij : i ≠ j) (f : C(S d, ℝ)) :
      A i (f.comp (p j)) = F f := by
    apply ContinuousMap.ext
    intro x
    change (∫ g, f (p j g) ∂k i x) = ∫ g, f (p v g) ∂k u x
    rw [← integral_map (p j).continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map (p v).continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      cross_eq p pe po trans k kp kf ke x i j u v hij huv]
  exact ⟨⟨m, hm, p, frame, k, kp, kf, A, fun _ _ _ => rfl, dis, F, cross⟩, rfl, ke⟩

end Monge.HaarFiber
