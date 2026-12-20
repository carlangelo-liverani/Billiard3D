module

public import Billiard3D.WStep.SideDefs
public import Billiard3D.WStep.DirectionsRef

/-!
# The cuts between the layers (Paper `lem:cut-contribution`, the curves `{c = c_k}`)

* `Table.RefStep.layer_cuts`: the curves `{c = c_k}`, `k ≥ 0`, weigh together at most `C δ^{1-2γ} 𝔓(A^c)`, by
  Paper `lem:level-curves` and `lem:sum-layers`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- The cuts between the layers (proof of Paper `lem:cut-contribution`). Let the step be of type N and let `c_k`
be the sequence of `eq:layers`. Let `J = D'_c`, `f(ζ) = cos φ(Υ(ζ))` and let `ρ₁` be the density Paper
`eq:density1` in a reference chart. Then `∑_k 𝔓({c = c_k}) ≤ C δ^{1-2γ} 𝔓(A^c)`. `C` and the threshold `δ₀`
depend on the table and on the parameters in `P₀` except `δ`. -/
theorem RefStep.layer_cuts (T : Table) (P₀ : Params) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ (ℓ : StdPair) (t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3), P.IsStdPairOf T ℓ →
      T.RefStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R → T.TypeN ℓ.toStdGraph P.δ t i z →
      ∀ c : ℕ → ℝ, IsLayerSeq P.γ P.δ c →
      ∀ (J : Set E2) (f : E2 → ℝ) (ρ₁ : E2 → ℝ≥0∞),
      J = T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dc ℓ.toStdGraph i z →
      f = (fun ζ => T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ (T.Dc ℓ.toStdGraph i z) ζ)) →
      ρ₁ = (fun ζ => ENNReal.ofReal ((T.imPair t R ξ₀ (T.Dc ℓ.toStdGraph i z) ℓ).ρ ζ)) →
      ∑' k, ∫⁻ y in {ζ ∈ J | f ζ = c k}, ρ₁ y ∂μH[1] ≤
        ENNReal.ofReal (C * P.δ ^ (1 - 2 * P.γ) * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) := by
  obtain ⟨C₁, hC₁, hsum⟩ := sum_layers P₀.γ_pos P₀.γ_lt
  have hCcr := T.Ccr_nonneg (c := P₀.toTableConst) P₀.a_pos P₀.b_pos
  obtain ⟨A, hA⟩ : ∃ A, A = 8 * T.Ccr P₀.toTableConst P₀.a P₀.b + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨A * C₁, by positivity, T.δlev P₀, T.δlev_pos P₀, ?_⟩
  intro P hPP hδ ℓ t i z ξ₀ R hℓ h hN c hcl J f ρ₁ hJ hf hρ₁
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hPP
  have hδ' : P.δ ≤ T.δlev P := by
    have : T.δlev P = T.δlev P₀ := by simp only [δlev, e1, e2, e3, e4, e5, e6]
    rw [this]; exact hδ
  obtain ⟨-, -, -, hsm, hle⟩ := (hsum P.δ P.δ_pos (h.st.const.two_δ_le i)).2 c (e5 ▸ hcl)
  have hpos := hcl.pos P.δ_pos
  have hB0 := hℓ.isGen.bdryOn_nonneg (isCurve_Ac (T := T) (i := i) (z := z) hℓ.isGen)
  obtain ⟨B, hB⟩ : ∃ B, B = ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) := ⟨_, rfl⟩
  rw [← hB] at hB0 ⊢
  have hterm : ∀ k, ∫⁻ y in {ζ ∈ J | f ζ = c k}, ρ₁ y ∂μH[1] ≤ ENNReal.ofReal (A * B * c k) := fun k => by
    have k1 := (RefStep.level_curves hℓ hδ' h hN rfl (hpos k)).2.2.2.2
    have hBc : 0 ≤ B * c k := mul_nonneg hB0 (hpos k).le
    rw [hJ, hf, hρ₁]
    refine k1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hB, e1, e2, e3, hA]
    linarith
  refine (tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (hpos k).le)
    (hsm.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e5]
  calc A * B * ∑' k, c k ≤ A * B * (C₁ * P.δ ^ (1 - 2 * P₀.γ)) := by gcongr
    _ = _ := by ring

end Table

end Billiard3D
