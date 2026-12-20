import Monge.Basic

open Set Metric

namespace Monge.Predict

/-- A finite partition of unity whose active centers approximate a continuous map. -/
theorem alpha {G V : Type} [MetricSpace G] [CompactSpace G] [NormedAddCommGroup V]
    (u : G → V) (hu : Continuous u) (h1 : ∀ g, ‖u g‖ ≤ 1) (r : ℝ) (hr : 0 < r) :
    ∃ (n : ℕ) (a : Fin n → C(G, ℝ)) (z : Fin n → V),
      (∀ j g, 0 ≤ a j g) ∧ (∀ g, ∑ j, a j g = 1) ∧
      (∀ j, ‖z j‖ ≤ 1) ∧ ∀ j g, a j g ≠ 0 → dist (u g) (z j) ≤ r := by
  classical
  let U : G → Set G := fun x => u ⁻¹' ball (u x) r
  have hU_open (x : G) : IsOpen (U x) := isOpen_ball.preimage hu
  have hU_cover : (univ : Set G) ⊆ ⋃ x, U x := by
    intro g _
    exact mem_iUnion.mpr ⟨g, mem_ball_self hr⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let e : s ≃ Fin s.card := s.equivFin
  let z : Fin s.card → V := fun j => u (e.symm j)
  have hnear (g : G) : ∃ j, dist (u g) (z j) < r := by
    obtain ⟨x, hx, hgx⟩ := mem_iUnion₂.mp (hs (mem_univ g))
    have hdist : dist (u g) (u x) < r := hgx
    exact ⟨e ⟨x, hx⟩, by simpa [z] using hdist⟩
  let w : Fin s.card → G → ℝ := fun j g => max 0 (r - dist (u g) (z j))
  have hw_cont (j : Fin s.card) : Continuous (w j) :=
    continuous_const.max (continuous_const.sub (hu.dist continuous_const))
  have hw_nonneg (j : Fin s.card) (g : G) : 0 ≤ w j g := le_max_left _ _
  let total : G → ℝ := fun g => ∑ j, w j g
  have htotal_cont : Continuous total := continuous_finsetSum _ fun j _ => hw_cont j
  have htotal_pos (g : G) : 0 < total g := by
    obtain ⟨j, hj⟩ := hnear g
    have hpos : 0 < w j g := (sub_pos.mpr hj).trans_le (le_max_right _ _)
    exact hpos.trans_le (Finset.single_le_sum (fun k _ => hw_nonneg k g) (Finset.mem_univ j))
  let a : Fin s.card → C(G, ℝ) := fun j =>
    ⟨fun g => w j g / total g, (hw_cont j).div htotal_cont fun g => (htotal_pos g).ne'⟩
  refine ⟨s.card, a, z, ?_, ?_, fun j => h1 (e.symm j), ?_⟩
  · intro j g
    exact div_nonneg (hw_nonneg j g) (htotal_pos g).le
  · intro g
    change (∑ j, w j g / total g) = 1
    rw [← Finset.sum_div]
    exact div_self (htotal_pos g).ne'
  · intro j g hj
    by_contra! hfar
    have hw_zero : w j g = 0 := max_eq_left (sub_nonpos.mpr hfar.le)
    apply hj
    change w j g / total g = 0
    rw [hw_zero, zero_div]

end Monge.Predict
