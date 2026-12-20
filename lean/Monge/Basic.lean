import Mathlib

/-! The uniform ball problem, stated on ambient Euclidean space. -/

open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Monge

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) := ↥(sphere (0 : E d) 1)
abbrev Tuple (d : ℕ) := Fin d → E d

def B (d : ℕ) : Set (E d) := ball 0 1

def mu (d : ℕ) : Measure (E d) :=
  (volume (B d))⁻¹ • volume.restrict (B d)

def cost {d : ℕ} (x : Tuple d) : ℝ :=
  (Matrix.of fun i j : Fin d => x j i).det

def Coupling {d : ℕ} (γ : Measure (Tuple d)) : Prop :=
  IsProbabilityMeasure γ ∧ ∀ i, γ.map (fun x => x i) = mu d

def value {d : ℕ} (γ : Measure (Tuple d)) : ℝ := ∫ x, cost x ∂γ

def IsFrame {d : ℕ} (x : Tuple d) : Prop :=
  Orthonormal ℝ x ∧ cost x = 1

def Angular (d : ℕ) [NeZero d] (σ : Measure (S d)) : Prop :=
  ∃ T : S d → Fin d → S d, Measurable T ∧ (∀ x, T x 0 = x) ∧
    (∀ i, σ.map (fun x => T x i) = σ) ∧
    ∀ᵐ x ∂σ, IsFrame (fun i => (T x i : E d))

def BallGraph (d : ℕ) [NeZero d] (T : E d → Tuple d) : Prop :=
  Measurable T ∧ (∀ x, T x 0 = x) ∧
  (∀ x ∈ B d, ∀ i, T x i ∈ B d) ∧
  (∀ i, (mu d).map (fun x => T x i) = mu d) ∧
  ∀ᵐ x ∂mu d, cost (T x) = ‖x‖ ^ d

def Answer (d : ℕ) [NeZero d] : Prop :=
  ∃ T : E d → Tuple d, BallGraph d T ∧ Coupling ((mu d).map T) ∧
    (∫ x, cost (T x) ∂mu d) = value ((mu d).map T) ∧
    (∀ γ : Measure (Tuple d), Coupling γ → value γ ≤ value ((mu d).map T))

end Monge
