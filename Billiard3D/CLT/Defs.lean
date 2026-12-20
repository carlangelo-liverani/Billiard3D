module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Billiard3D.Decay.Decay
public import Billiard3D.Decay.SourceFamily

/-!
# The Central Limit Theorem: definitions (Paper `sec:CLT`)

* `Table.SameNext`: two states have the same next obstacle, in the lift;
* `Table.DynHolderOn`: adapted Hölder functions (formerly called dynamically Hölder, hence the name); `Table.DynHolderM` on `𝓜`, `Table.DynHolder s`
  on `Σ_♭`;
* `Table.Setup`: the conclusions of the previous sections, for one choice of the parameters;
* `Table.corr`, `Table.sigma2`, `Table.covM`: the correlations and the covariance.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable (T : Table)

/-- `x` and `y` have the same next obstacle, in the lift `ℝ³`. -/
def SameNext (x y : E3 × E3) : Prop :=
  ∃ i v, T.IsCol x i v (T.tau1 x) ∧ T.IsCol y i v (T.tau1 y)

/-- The points of `Σ_♭` whose last contact is not tangent: `Φ_s(𝓜⁺)`. -/
def SigPos (s : ℝ) : Set (E3 × E3) := flow0 s '' T.MPos

/-- Dynamically Hölder functions: Borel, periodic (functions on the torus), bounded by `F` on `S`, and
Hölder with exponent `α` and constant `F` on the couples of points of `S₀` with the same next
obstacle. -/
structure DynHolderOn (S S₀ : Set (E3 × E3)) (α F : ℝ) (f : E3 × E3 → ℝ) : Prop where
  meas : Measurable f
  periodic : ∀ v x, f (tshift v x) = f x
  bdd : ∀ x ∈ S, |f x| ≤ F
  holder : ∀ x ∈ S₀, ∀ y ∈ S₀, T.SameNext x y → |f x - f y| ≤ F * ‖x - y‖ ^ α

/-- **Paper `sec:CLT`** Dynamically Hölder functions on `𝓜`; the Hölder condition is on the states whose
contact is not tangent. -/
abbrev DynHolderM (α F : ℝ) (f : E3 × E3 → ℝ) : Prop := T.DynHolderOn T.M T.MPos α F f

/-- **Paper `sec:CLT`** Dynamically Hölder functions on `Σ_♭`. -/
abbrev DynHolder (s α F : ℝ) (f : E3 × E3 → ℝ) : Prop :=
  T.DynHolderOn (T.Sigma s) (T.SigPos s) α F f

/-- The results of the previous sections that the proof of the Central Limit Theorem uses, for one
choice of the parameters. See `Table.exists_setup`. -/
structure Setup (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ) : Prop where
  hor : T.FiniteHorizon
  adm : T.Adm P
  c_ge : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c
  Z_ge : 2 * P.sf⁻¹ ≤ P.Z
  one_le_k₀ : 1 ≤ k₀
  C₀_pos : 0 < C₀
  B_ge : 2 * C₀ ≤ B
  Nc_ge : k₀ ≤ Nc
  evolves : T.Evolves P w k₀ C₀
  two : T.TwoFamilies P w B Nc
  sources : T.Sources P w B Nc
  regular : ∃ CR > 0, T.RegularB P w B CR

/-- `c_l = μ^♭(g · g∘𝓕_♭^l)`. -/
def corr (s : ℝ) (g : E3 × E3 → ℝ) (l : ℕ) : ℝ :=
  ∫ x, g x * g ((T.Fb s)^[l] x) ∂(T.muFlat s)

/-- `σ² = c_0 + 2 ∑_{l ≥ 1} c_l`. -/
def sigma2 (s : ℝ) (g : E3 × E3 → ℝ) : ℝ := T.corr s g 0 + 2 * ∑' l : ℕ, T.corr s g (l + 1)

/-- **Paper `eq:CLT-cov`** The covariance `Σ_f = ∫ f⊗f dμ + ∑_{k ≥ 1} ∫ (f⊗f∘𝓕^k + f∘𝓕^k⊗f) dμ`. -/
def covM {d : ℕ} (f : E3 × E3 → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ x, f x i * f x j ∂T.mu +
    ∑' k : ℕ, (∫ x, f x i * f (T.F^[k + 1] x) j ∂T.mu + ∫ x, f (T.F^[k + 1] x) i * f x j ∂T.mu)

/-- The functions of the past, Paper `eq:CLT-past`: `a` is Borel, `|a| ≤ 1` and
`|a x - a y| ≤ ∑_{i<k} |f(𝓕_♭^i x) - f(𝓕_♭^i y)|`. -/
structure PastLip (s : ℝ) (f : E3 × E3 → ℝ) (k : ℕ) (a : E3 × E3 → ℝ) : Prop where
  meas : Measurable a
  abs_le : ∀ x, |a x| ≤ 1
  lip : ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s, |a x - a y| ≤
    ∑ i ∈ Finset.range k, |f ((T.Fb s)^[i] x) - f ((T.Fb s)^[i] y)|

/-- `z ∈ Σ_♭` is a nonsingular periodic point of period `q`: `𝓕_♭^q z = z` in the torus, and the orbit has
no tangent contact. The last contact of `z` is then not tangent. -/
structure IsPer (s : ℝ) (q : ℕ) (z : E3 × E3) : Prop where
  one_le : 1 ≤ q
  mem : z ∈ T.RegF s q
  per : ∃ w, (T.Fb s)^[q] z = tshift w z

/-- The tube `𝒯_L(ρ)`: the points whose orbit stays, for the times `0,…,L`, within `ρ` of the orbit of
(a translate of) `z`. -/
def tubeF (s : ℝ) (z : E3 × E3) (L : ℕ) (ρ : ℝ) : Set (E3 × E3) :=
  {y ∈ T.Sigma s | ∃ v, ∀ i ≤ L, ‖(T.Fb s)^[i] y - tshift v ((T.Fb s)^[i] z)‖ < ρ}

end Table

end Billiard3D
