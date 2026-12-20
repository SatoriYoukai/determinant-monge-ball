import Monge.FrameLaw

/-! Interfaces for oscillatory approximation and recovery of deterministic maps. -/

open Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Monge

abbrev CircleOne := AddCircle (1 : ℝ)
abbrev dt : Measure CircleOne := AddCircle.haarAddCircle

namespace FrameLaw
variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)} (L : FrameLaw d G σ) [NeZero d]

def predictable : Prop :=
  ∀ f : C(G, ℝ), L.feasible f → ∀ ε : ℝ, 0 < ε →
    ∃ H : C(G × CircleOne, ℝ), ∃ P : C(S d × CircleOne, Tuple d),
      (∀ z, 0 ≤ H z) ∧
      (∀ g, (∫ t, H (g, t) ∂dt) = f g) ∧
      (∀ x t, (∫ g, H (g, t) ∂L.k 0 x) = 1) ∧
      (∀ z, ‖P z‖ ≤ 1) ∧
      (∫ g, ∫ t, H (g, t) * dist (L.tuple g) (P (L.p 0 g, t)) ∂dt ∂L.m) < ε

def phase (u : S d) (n : ℕ) (x : S d) : CircleOne :=
  ↑((n : ℝ) * ⟪(x : E d), (u : E d)⟫)

def oscillates : Prop :=
  ∃ u : S d,
    (∀ᵐ (x : S d) ∂σ, ⟪(x : E d), (u : E d)⟫ ≠ 0) ∧
    (∀ H : C(G × CircleOne, ℝ),
      Tendsto (fun n => ∫ g, H (g, phase u n (L.p 0 g)) ∂L.m)
        atTop (𝓝 (∫ g, ∫ t, H (g, t) ∂dt ∂L.m))) ∧
    ∀ (i : Fin d), i ≠ 0 → ∀ H : C(G × CircleOne, ℝ),
      (∀ g, ⟪(L.p 0 g : E d), (u : E d)⟫ = 0 → ∀ t, H (g, t) = H (g, 0)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y,
        |(∫ g, H (g, phase u n (L.p 0 g)) ∂L.k i y) -
          (∫ g, ∫ t, H (g, t) ∂dt ∂L.k i y)| < ε

def approximable : Prop :=
  ∀ f : C(G, ℝ), L.feasible f → ∀ ε : ℝ, 0 < ε →
    ∃ w : ℕ → C(G, ℝ), (∀ n, L.feasible (w n)) ∧
      (∀ h : C(G, ℝ), Tendsto (fun n => ∫ g, h g * w n g ∂L.m) atTop
        (𝓝 (∫ g, h g * f g ∂L.m))) ∧
      ∀ᶠ n in atTop, ∃ P : C(S d, Tuple d),
        (∫ g, dist (L.tuple g) (P (L.p 0 g)) * w n g ∂L.m) < ε

end FrameLaw
end Monge
