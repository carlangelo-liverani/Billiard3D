module

public import Billiard3D.Decay.DecayEqui
public import Billiard3D.Equidistribution.ProofE

/-!
# Equidistribution from mixing (Paper Appendix `app:E`)

The mixing of the billiard map (Paper `rem:mixing`) enters as the hypothesis `Table.Mixing`.
Paper `thm:E`: mixing gives
`(c_E,ε)`-equidistribution for every `c_E ∈ (0,1)` and every `ε > 0`. With `decay_equi` this gives
`thm:decay` under mixing only.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- **Paper `thm:E`** If the billiard map is mixing, `(c_E,ε)`-equidistribution holds for every
`c_E ∈ (0,1)` and every `ε > 0`. -/
theorem equi_of_mixing (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
    2 * P.sf⁻¹ ≤ P.Z → T.Mixing →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ B : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B →
    T.Evolves P w k₀ C₀ → ∀ cE : ℝ, 0 < cE → cE < 1 → ∀ ε : ℝ, 0 < ε → T.Equi P w B cE ε := by
  obtain ⟨δ₀, hδ₀, h⟩ := Table.equi_of_mixing_aux T P₀
  exact ⟨δ₀, hδ₀, fun P hP hδ hT hc _ hmix w k₀ C₀ B hk₀ hC₀ hB hev =>
    h P hP hδ hT hc hmix w k₀ C₀ B hk₀ hC₀ (by linarith) hev⟩

/-- **Paper `ass:EN`** (part 2 of 2: it holds) If the billiard map is mixing, Paper `ass:EN` holds, whatever
the positive function `ε'` is: by Paper `thm:E` with `c_E = 1/2`. -/
theorem assumption_of_mixing (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
    2 * P.sf⁻¹ ≤ P.Z → T.Mixing →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ B : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B → T.Evolves P w k₀ C₀ →
    ∀ ε' : ℝ → ℝ, (∀ cE, 0 < ε' cE) → T.EquiAssumption P w B ε' := by
  obtain ⟨δ₀, hδ₀, h⟩ := equi_of_mixing T P₀
  exact ⟨δ₀, hδ₀, fun P hP hδ hT hc hZ hmix w k₀ C₀ B hk₀ hC₀ hB hev ε' hε' =>
    ⟨1 / 2, by norm_num, by norm_num, ε' (1 / 2), hε' _, le_rfl,
      h P hP hδ hT hc hZ hmix w k₀ C₀ B hk₀ hC₀ hB hev (1 / 2) (by norm_num) (by norm_num) _ (hε' _)⟩⟩

/-- Parametrised form of Paper `thm:main` (used by `exp_mixing`), with mixing (Paper `rem:mixing`)
as the hypothesis `T.Mixing`: the billiard map is exponentially mixing on the Hölder functions, if it is mixing, `δ` is small, and the conditions on
`𝔠`, `Z`, `B` of Paper `sec:decay` hold. -/
theorem decay_of_mixing (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → 2 * P.sf⁻¹ ≤ P.Z → T.Mixing →
      ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
          |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
            C * F * G * θ ^ n := by
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := sources T c ha
  intro P₀ h1 h2
  obtain ⟨δ₁, hδ₁, hs⟩ := h P₀ h1 h2
  obtain ⟨δ₂, hδ₂, h2f⟩ := two_families T P₀
  obtain ⟨δ₃, hδ₃, hE⟩ := equi_of_mixing T P₀
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun P hP hδ hT hc hZ hmix α hα hα1 => ?_⟩
  have hδ1 : P.δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδ2 : P.δ ≤ δ₂ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : P.δ ≤ δ₃ := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hev, hsrc⟩ := hs P hP hδ1 hT hc hZ
  have hB : 2 * C₀ ≤ 2 * C₀ := le_rfl
  have hEq := hE P hP hδ3 hT hc hZ hmix w k₀ C₀ (2 * C₀) hk₀ hC₀ hB hev (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨ε', hε', h2f⟩ := h2f P hP hδ2 hT hc w k₀ C₀ (2 * C₀) (1 / 2) hk₀ hC₀ hB
    (by norm_num) (by norm_num) hev
  obtain ⟨N₀, hN₀⟩ := h2f ε' hε' le_rfl (hEq ε' hε')
  exact Table.decay hT (hN₀ (max N₀ k₀) (le_max_left _ _)) (hsrc (2 * C₀) _ hB (le_max_right _ _)) hα hα1

end Billiard3D

namespace Billiard3D

/-- **Paper `thm:main`**, with mixing (Paper `rem:mixing`) as the hypothesis `T.Mixing`: for a table
with finite horizon, if the billiard map is mixing then it is exponentially mixing on Hölder functions:
for every `α ∈ (0,1]` there are `C > 0` and `θ ∈ (0,1)` with
`|∫ f∘Fⁿ g dμ - ∫ f dμ ∫ g dμ| ≤ C F G θⁿ` when `f`, `g` are `α`-Hölder with constants `F`, `G`.
No parameter is left: the cone, `δ`, `Z`, `𝔠` are fixed here. -/
theorem exp_mixing (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
          |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
            C * F * G * θ ^ n := by
  obtain ⟨c, hc⟩ := Table.exists_isConst hT
  have ha : 0 < c.χ ^ (c.M+1) * c.aplus := mul_pos (pow_pos c.χ_pos _) c.aplus_pos
  have hb : 0 < 3/16 * c.τmin := by have := c.τmin_pos; positivity
  set a := c.χ ^ (c.M+1) * c.aplus
  set b := 3/16 * c.τmin
  set Z := max (T.Zflat c a b (1/4)) (max (2 * c.sf⁻¹) ((1 + √(1 - 4*a*b))/(2*b)))
  have hZ0 : 0 ≤ Z := le_trans (by have := c.sf_pos; positivity) ((le_max_left _ _).trans (le_max_right _ _))
  set cc := 2 * |T.cflat c a b Z (1/4)| + 1
  set δ := min (b/8) (T.δstd c a b Z (1/4))
  have hδ : 0 < δ := lt_min (by positivity) (Table.δstd_pos ha hb hZ0)
  have hcc : 2 * T.cflat c a b Z (1/4) ≤ cc := by
    have := le_abs_self (T.cflat c a b Z (1/4)); have := abs_nonneg (T.cflat c a b Z (1/4)); linarith
  let P₀ : Params := Params.mk c a b δ Z (1/4) cc ha le_rfl hb le_rfl hδ (min_le_left _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨δ₀, hδ₀, h⟩ := decay_of_mixing T c ha P₀ rfl rfl
  have hδ' : 0 < min δ δ₀ := lt_min hδ hδ₀
  let P : Params := Params.mk c a b (min δ δ₀) Z (1/4) cc ha le_rfl hb le_rfl hδ'
    ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num) (by norm_num) (by positivity)
  intro α hα hα1
  exact h P ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (min_le_right _ _)
    ⟨hc, le_max_left _ _, by show T.cflat c a b Z (1/4) ≤ cc; linarith [le_abs_self (T.cflat c a b Z (1/4)), abs_nonneg (T.cflat c a b Z (1/4))],
      (min_le_left _ _).trans (min_le_right _ _)⟩
    hcc ((le_max_left _ _).trans (le_max_right _ _)) hmix α hα hα1

end Billiard3D
