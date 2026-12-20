import Monge.Mean
import Monge.Optimal

/-! Translate attainment to the signed supremum over all joint laws. -/

open MeasureTheory
noncomputable section
namespace Monge

def signedSup (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ γ : Measure (Tuple d), Coupling γ ∧ value γ = r}

variable {d : ℕ} [NeZero d]

/-- The graph is induced by a single Borel map on the ambient space, whose restriction
to the ball takes values in the product of balls and has first coordinate the identity. -/
def Attained (d : ℕ) [NeZero d] : Prop :=
  ∃ T : E d → Tuple d, BallGraph d T ∧ Coupling ((mu d).map T) ∧
    (∀ᵐ y ∂(mu d).map T, y = T (y 0)) ∧
    (∫ x, cost (T x) ∂mu d) = value ((mu d).map T) ∧
    (∀ γ : Measure (Tuple d), Coupling γ → value γ ≤ value ((mu d).map T)) ∧
    value ((mu d).map T) = signedSup d ∧ signedSup d = 1 / 2

theorem value_le_half {γ : Measure (Tuple d)} (h : Coupling γ) : value γ ≤ 1 / 2 :=
  (value_le_moment h).trans_eq (integral_norm_pow_mu d)

theorem attained_of_ballGraph {T : E d → Tuple d} (h : BallGraph d T) : Attained d := by
  have half := h.value_eq_moment.trans (integral_norm_pow_mu d)
  have ub (γ : Measure (Tuple d)) (hγ : Coupling γ) :
      value γ ≤ value ((mu d).map T) := (value_le_half hγ).trans_eq half.symm
  have hm : IsGreatest {r : ℝ | ∃ γ : Measure (Tuple d), Coupling γ ∧ value γ = r}
      (value ((mu d).map T)) := by
    refine ⟨⟨_, h.coupling, rfl⟩, ?_⟩
    rintro r ⟨γ, hγ, rfl⟩
    exact ub γ hγ
  exact ⟨T, h, h.coupling, h.ae_graph, h.value_eq_integral.symm, ub,
    hm.csSup_eq.symm, hm.csSup_eq.trans half⟩

theorem Attained.answer (h : Attained d) : Answer d := by
  obtain ⟨T, hT, _⟩ := h
  exact answer_of_ballGraph hT

end Monge
