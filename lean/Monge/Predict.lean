import Monge.PredictAlpha
import Monge.PredictAssemble
import Monge.PredictBeta
import Monge.PredictKernel

/-! A continuous, mass-preserving family with arbitrarily small mean prediction error. -/

open MeasureTheory
noncomputable section
namespace Monge.FrameLaw

variable {d : ℕ} {G : Type} [MetricSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {σ : Measure (S d)}

/-- Any feasible frame density can be split using a circle parameter in a way that
simultaneously preserves the first marginal and makes the full tuple predictable. -/
theorem predictable_of_law (L : FrameLaw d G σ) [NeZero d] [IsProbabilityMeasure σ] :
    L.predictable := by
  intro f hf ε hε
  obtain ⟨n, α, z, hα, hsum, hz, hnear⟩ :=
    Predict.alpha L.tuple L.continuous_tuple L.tuple_norm_le (ε / 2) (half_pos hε)
  let a (j : Fin n) := f * α j
  have ha (j : Fin n) (g : G) : 0 ≤ a j g := mul_nonneg (hf.1 g).le (hα j g)
  have hs (g : G) : ∑ j, a j g = f g := by
    simp only [a, ContinuousMap.mul_apply, ← Finset.mul_sum, hsum, mul_one]
  have hn (j : Fin n) (g : G) (hj : a j g ≠ 0) : dist (L.tuple g) (z j) ≤ ε / 2 := by
    apply hnear j g
    intro he
    exact hj (by simp [a, he])
  let w (j : Fin n) := L.avg 0 (a j)
  have hw (j : Fin n) (x : S d) : (∫ g, a j g ∂L.k 0 x) = w j x :=
    (L.avg_apply 0 (a j) x).symm
  have hw0 (j : Fin n) (x : S d) : 0 ≤ w j x := by
    rw [← hw]
    exact integral_nonneg (ha j)
  have hw1 (x : S d) : ∑ j, w j x = 1 := Predict.weight_sum L f hf a hs x
  let δ := ε / (4 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have heps : ε / 2 + n * (2 * δ) < ε := by
    have he : δ * (4 * ((n : ℝ) + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨k, hk, hkm, hk2⟩ := Predict.kernel δ hδ
  obtain ⟨b, hb, hm, ht, he⟩ := Predict.beta w hw0 hw1 δ k hk hkm hk2
  exact Predict.assemble L f (ε / 2) δ ε heps a ha hs z hz hn w hw hw0 hw1 b hb hm ht he

end Monge.FrameLaw
