module

public import Billiard3D.Steps.ChildrenStandard

/-!
# The children of one side of a step: common definitions (Paper `sec:pieces`)

* `Table.SideStep`: the hypotheses common to the children of one side `D_*` of a step.
* `Table.cwt`, `Table.cwtDir`: the factors of Paper `eq:curve-weight`, `eq:dual`.
* `Table.cutW`: the weight `𝔓(𝒯)` of the cuts, in the reference chart.
* `Params.SameBut`: two sets of parameters that differ at most in `δ`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- `‖DF(x) t̂‖ / |det DF(x)|`, `t̂ = n(x)^⊥`: the factor of Paper `eq:curve-weight`. -/
def cwt (F : E2 → E2) (n : E2 → E2) (x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (‖fderiv ℝ F x (rot90 (n x))‖ / |(fderiv ℝ F x).det|)

/-- `|⟨DF(x) t̂, u^⊥⟩| / |det DF(x)|`: the factor of Paper `eq:dual`. -/
def cwtDir (F : E2 → E2) (n : E2 → E2) (u x : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (|⟪fderiv ℝ F x (rot90 (n x)), rot90 u⟫| / |(fderiv ℝ F x).det|)

lemma cwtDir_le_cwt {F n : E2 → E2} {u : E2} (hu : ‖u‖ = 1) (x : E2) : cwtDir F n u x ≤ cwt F n x := by
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
  simpa [hu] using abs_real_inner_le_norm (fderiv ℝ F x (rot90 (n x))) (rot90 u)

/-- The hypotheses common to the children of one side `D_*` of a step. -/
structure SideStep (T : Table) (P : Params) (ℓ₀ : StdPair) (s : ℝ) (ℓ : StdPair) (t : ℝ) (i : Fin T.k)
    (z : Fin 3 → ℤ) (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒟 : T.CutData P)
    (𝒮 : Set (Set E2)) : Prop where
  hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z
  hc : T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c
  hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ
  h₀ : P.IsInitialPairOf T ℓ₀
  hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph
  hd : T.Descends P ℓ₀ s ℓ
  hℓ : P.IsStdPairOf T ℓ
  ref : T.RefStep P ℓ t i z Ds ξ₀ R
  hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮

/-- The parameters `P` and `P'` differ at most in `δ`. -/
def _root_.Billiard3D.Params.SameBut (P P' : Params) : Prop :=
  P.toTableConst = P'.toTableConst ∧ P.a = P'.a ∧ P.b = P'.b ∧ P.Z = P'.Z ∧ P.γ = P'.γ ∧ P.c = P'.c

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-- The weight `𝔓(𝒯)` of the cuts `𝒯 = J_* ∖ ⋃ 𝒮`, in the reference chart, with the density `ρ_1`. -/
def cutW (T : Table) (ℓ : StdPair) (t : ℝ) (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3)
    (𝒮 : Set (Set E2)) : ℝ≥0∞ :=
  ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' Ds \ ⋃₀ 𝒮, ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1]

end Table

end Billiard3D
