/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta

Adapted from Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean.
The argument below uses compactness of the square of the perturbation.
-/
import Mathlib

namespace Monge

open Module End

set_option backward.isDefEq.respectTransparency.types false in
/-- Separate consecutive closed ranges of the powers of a proper embedding. -/
private theorem correction_separation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : End ℝ Y} (hS : ¬ (S : Y → Y).Surjective) (he : Topology.IsClosedEmbedding S) :
    ∃ f : ℕ → Y, (∀ n, ‖f n‖ ≤ 3) ∧ (∀ n, f n ∈ (S ^ n).range) ∧
      (∀ n, ∀ y ∈ (S ^ (n + 1)).range, 1 ≤ ‖f n - y‖) := by
  let V (n : ℕ) : Submodule ℝ Y := S.iterateRange n
  have hV_succ (n : ℕ) : V (n + 1) = (V n).map S := LinearMap.iterateRange_succ
  have hV_closed (n : ℕ) : IsClosed (V n : Set Y) := by
    induction n with
    | zero => simp [V, Module.End.one_eq_id]
    | succ n ih =>
      rw [hV_succ]
      apply he.isClosedMap _ ih
  have sep (n : ℕ) : ∃ x ∈ V n, ‖x‖ ≤ 3 ∧ ∀ y ∈ V (n + 1), 1 ≤ ‖x - y‖ := by
    have h₁ : IsClosed ((V (n + 1)).comap (V n).subtype : Set (V n)) := by
      simpa using! (hV_closed (n + 1)).preimage_val
    have h₂ : ∃ x : V n, x ∉ (V (n + 1)).comap (V n).subtype := by
      simpa [iterate_succ, V, (iterate_injective he.injective n).eq_iff,
        Function.Surjective] using! hS
    obtain ⟨⟨x, hx⟩, hxn, hxy⟩ := riesz_lemma_of_norm_lt
      (show 1 < ‖(2 : ℝ)‖ by norm_num) (show ‖(2 : ℝ)‖ < 3 by norm_num) h₁ h₂
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Subtype.forall] at hxn hxy
    exact ⟨x, hx, hxn, fun y hy ↦ hxy y (S.iterateRange.monotone (by simp) hy) hy⟩
  choose f hf hnorm hfar using sep
  exact ⟨f, hnorm, hf, hfar⟩

/-- A closed embedding with compact squared perturbation of the identity is onto.
Completeness is unnecessary because all the iterated ranges are already closed. -/
theorem correction_surjective {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Y →L[ℝ] Y) (hc : IsCompactOperator ((D - 1).comp (D - 1)))
    (he : Topology.IsClosedEmbedding D) : Function.Surjective D := by
  by_contra h
  let S : End ℝ Y := D.toLinearMap
  let T := (D - 1).comp (D - 1)
  let V (n : ℕ) : Submodule ℝ Y := S.iterateRange n
  obtain ⟨f, hnorm, hf, hfar⟩ := correction_separation (S := S) h he
  have down {m n : ℕ} (hmn : m ≤ n) : V n ≤ V m := S.iterateRange.monotone hmn
  have step {n : ℕ} {x : Y} (hx : x ∈ V n) : D x ∈ V (n + 1) := by
    have hs : V (n + 1) = (V n).map S := LinearMap.iterateRange_succ
    rw [hs]
    exact ⟨x, hx, rfl⟩
  -- On each successive quotient V n / V (n+1), T acts as the identity.
  have shift (n : ℕ) : f n - T (f n) ∈ V (n + 1) := by
    have hd : D (f n) ∈ V (n + 1) := step (n := n) (hf n)
    have hdd : D (D (f n)) ∈ V (n + 1) := step (down (Nat.le_succ n) hd)
    rw [show f n - T (f n) = D (f n) - (D (D (f n)) - D (f n)) by
      simp only [T, ContinuousLinearMap.comp_apply, _root_.sub_apply, one_apply_eq_self, map_sub]
      abel]
    exact (V _).sub_mem hd ((V _).sub_mem hdd hd)
  have sep {m n : ℕ} (hmn : m < n) : 1 ≤ ‖T (f m) - T (f n)‖ := by
    have htn : T (f n) ∈ V n := by
      simpa only [sub_sub_cancel] using
        (V n).sub_mem (hf n) (down (Nat.le_succ n) (shift n))
    have hu := (V (m + 1)).add_mem (shift m) (down (Nat.succ_le_of_lt hmn) htn)
    simpa only [← sub_sub, sub_sub_cancel] using hfar m _ hu
  obtain ⟨K, hK, hK'⟩ := hc.image_closedBall_subset_compact 3
  obtain ⟨_, _, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun n ↦ T (f n))
    (fun n ↦ hK' ⟨f n, by simpa using hnorm n, rfl⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq 1 zero_lt_one
  have hclose : ‖T (f (ψ N)) - T (f (ψ (N + 1)))‖ < 1 := by
    rw [norm_sub_rev]
    simpa only [Function.comp_apply, dist_eq_norm_sub] using hN (N + 1) (Nat.le_succ N)
  exact hclose.not_ge (sep (hψ (Nat.lt_succ_self N)))

end Monge
