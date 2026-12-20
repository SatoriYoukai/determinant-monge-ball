import Monge.RotationDef

/-! Transitivity of rotations on ordered pairs with a prescribed inner product. -/

open Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace Monge

variable {d : ℕ}

private theorem det_hyperplane {z : E d} (hz : z ≠ 0) :
    LinearMap.det (ℝ ∙ z)ᗮ.reflection.toLinearMap = -1 := by
  rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hz, pow_one]

/-- Move one vector and fix a second one by a hyperplane reflection.
If no move is needed, use the normal to a hyperplane containing both vectors. -/
private theorem exists_reflection_fixing (hd : 3 ≤ d) (x u p : E d)
    (hn : ‖x‖ = ‖u‖) (hp : ⟪p, x⟫ = ⟪p, u⟫) :
    ∃ f : E d ≃ₗᵢ[ℝ] E d, LinearMap.det f.toLinearMap = -1 ∧ f x = u ∧ f p = p := by
  by_cases h : x = u
  · subst u
    let b : Bool → E d := fun t => cond t x p
    let K := span ℝ (Set.range b)
    have hK : Kᗮ ≠ ⊥ := by
      intro hbot
      have hdim := finrank_le_of_span_eq_top (R := ℝ) (v := b)
        (orthogonal_eq_bot_iff.mp hbot)
      rw [finrank_euclideanSpace_fin, Fintype.card_bool] at hdim
      omega
    obtain ⟨z, hz, hz0⟩ := exists_mem_ne_zero_of_ne_bot hK
    have hfix (w : E d) (hw : w ∈ K) : (ℝ ∙ z)ᗮ.reflection w = w :=
      reflection_mem_subspace_eq_self
        (mem_orthogonal_singleton_iff_inner_left.mpr (inner_right_of_mem_orthogonal hw hz))
    exact ⟨(ℝ ∙ z)ᗮ.reflection, det_hyperplane hz0, hfix x (subset_span ⟨true, rfl⟩),
      hfix p (subset_span ⟨false, rfl⟩)⟩
  · refine ⟨(ℝ ∙ (x - u))ᗮ.reflection, det_hyperplane (sub_ne_zero.mpr h),
      reflection_sub hn, reflection_mem_subspace_eq_self ?_⟩
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hp, sub_self]

/-- Two reflections move the first vector and then the second, preserving orientation. -/
theorem exists_rotation_pair_of_inner_eq (hd : 3 ≤ d) (x y u v : S d)
    (h : ⟪(x : E d), (y : E d)⟫ = ⟪(u : E d), (v : E d)⟫) :
    ∃ g : G d, g • x = u ∧ g • y = v := by
  obtain ⟨f, hf, hfx, _⟩ := exists_reflection_fixing hd x u 0 (by simp) (by simp)
  have he : ⟪(u : E d), f y⟫ = ⟪(u : E d), (v : E d)⟫ :=
    calc
      _ = ⟪f x, f y⟫ := by rw [hfx]
      _ = _ := (f.inner_map_map x y).trans h
  obtain ⟨k, hk, hky, hku⟩ := exists_reflection_fixing hd (f y) v u (by simp) he
  have hrot : f.trans k ∈ rotationSubgroup d := by
    change LinearMap.det (k.toLinearMap.comp f.toLinearMap) = 1
    rw [LinearMap.det_comp, hf, hk, neg_one_mul, neg_neg]
  refine ⟨⟨f.trans k, hrot⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change k (f x) = u
    rw [hfx, hku]
  · exact hky

theorem exists_rotation_pair (hd : 3 ≤ d) (x y u v : S d)
    (hxy : ⟪(x : E d), (y : E d)⟫ = 0) (huv : ⟪(u : E d), (v : E d)⟫ = 0) :
    ∃ g : G d, g • x = u ∧ g • y = v :=
  exists_rotation_pair_of_inner_eq hd x y u v (hxy.trans huv.symm)

theorem exists_rotation (hd : 3 ≤ d) (x u : S d) : ∃ g : G d, g • x = u := by
  obtain ⟨g, h, _⟩ := exists_rotation_pair_of_inner_eq hd x x u u
    (by simp)
  exact ⟨g, h⟩

end Monge
