import Mathlib

open Filter Topology

namespace Monge

/-- An injective endomorphism whose difference from the identity has compact square
is bounded below, hence has closed range. -/
theorem correction_closedEmbedding {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (D : Y →L[ℝ] Y) (hc : IsCompactOperator ((D - 1).comp (D - 1)))
    (hi : Function.Injective D) : Topology.IsClosedEmbedding D := by
  suffices ∃ C, AntilipschitzWith C D by
    obtain ⟨C, hC⟩ := this
    exact hC.isClosedEmbedding D.uniformContinuous
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! h
  -- Failure of a lower bound produces a unit sequence with images converging to zero.
  have small (ε : ℝ) (hε : 0 < ε) : ∃ u : Y, ‖u‖ = 1 ∧ ‖D u‖ < ε := by
    obtain ⟨x, hx⟩ := h ε hε
    have hx₀ : 0 < ‖x‖ := by
      by_contra! hzero
      have hx' : x = 0 := norm_eq_zero.mp (le_antisymm hzero (norm_nonneg x))
      simp [hx'] at hx
    have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hx₀
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv, inv_mul_cancel₀ hx₀.ne']
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
      calc
        ‖x‖⁻¹ * ‖D x‖ < ‖x‖⁻¹ * (ε * ‖x‖) := mul_lt_mul_of_pos_left hx hinv
        _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hx₀.ne', mul_one]
  obtain ⟨φ, _, hφ_pos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hunorm hubound using fun n ↦ small (φ n) (hφ_pos n)
  have hDu : Tendsto (fun n ↦ D (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hubound n).le) hφ
  let K : Y →L[ℝ] Y := (D - 1).comp (D - 1)
  let E : Y →L[ℝ] Y := 1 - (D - 1)
  have hidentity (x : Y) : x - K x = E (D x) := by
    simp only [K, E, ContinuousLinearMap.comp_apply, sub_apply,
      one_apply_eq_self, map_sub]
    abel
  have herr : Tendsto (fun n ↦ u n - K (u n)) atTop (𝓝 0) := by
    simpa only [hidentity, Function.comp_def, map_zero] using
      E.continuous.continuousAt.tendsto.comp hDu
  -- Compactness gives convergence along a subsequence for K u, and hence for u.
  obtain ⟨s, hs, hKs⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨y, _, ψ, hψ, hψy⟩ :=
    hs.tendsto_subseq (x := fun n ↦ K (u n)) (fun n ↦ hKs ⟨u n, by simp [hunorm], rfl⟩)
  have hu : Tendsto (fun n ↦ u (ψ n)) atTop (𝓝 y) := by
    simpa only [Function.comp_def, zero_add, sub_add_cancel] using
      (herr.comp hψ.tendsto_atTop).add hψy
  have hDy : D y = 0 := tendsto_nhds_unique
    (D.continuous.continuousAt.tendsto.comp hu) (hDu.comp hψ.tendsto_atTop)
  have hy : y = 0 := hi (by simpa only [map_zero] using hDy)
  have hnorm : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 ‖y‖) := by
    simpa only [hunorm] using hu.norm
  have hy_norm : ‖y‖ = 1 := tendsto_nhds_unique hnorm tendsto_const_nhds
  simp [hy] at hy_norm

end Monge