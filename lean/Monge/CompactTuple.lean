import Monge.Basic

open scoped Topology

namespace Monge

/-- Squaring the off-diagonal operator factors through coordinatewise application of
`F.comp F`, followed by a continuous double sum. -/
theorem compactTuple {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V →L[ℝ] V) (K : (Fin d → V) →L[ℝ] (Fin d → V))
    (hK : ∀ u i, K u i = ∑ j ∈ Finset.univ.erase i, F (u j))
    (hc : IsCompactOperator (F.comp F)) : IsCompactOperator (K.comp K) := by
  let P (v : Fin d → V) (i : Fin d) := ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ Finset.univ.erase j, v k
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    dsimp only [P]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun k _ => continuous_apply k
  obtain ⟨C, hC, h0⟩ := hc
  have hD : IsCompact (Set.univ.pi fun _ : Fin d => C) :=
    isCompact_univ_pi fun _ => hC
  have hW : (Set.univ.pi fun _ : Fin d => (F.comp F) ⁻¹' C) ∈ 𝓝 (0 : Fin d → V) :=
    set_pi_mem_nhds Set.finite_univ fun _ _ => h0
  refine ⟨_, hD.image hP, Filter.mem_of_superset hW ?_⟩
  intro u hu
  refine ⟨fun k => F (F (u k)), fun k hk => hu k hk, ?_⟩
  funext i
  simp only [P, ContinuousLinearMap.comp_apply, hK, map_sum]

end Monge
