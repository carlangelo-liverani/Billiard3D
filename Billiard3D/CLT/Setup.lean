module

public import Billiard3D.CLT.Defs
public import Billiard3D.Equidistribution.EquiMix

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- For a table with finite horizon and mixing billiard map, the results of the previous sections
hold for some parameters, with any given exponent `γ ∈ (0,1/2)`. -/
theorem exists_setup (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {γ : ℝ} (h0 : 0 < γ)
    (h1 : γ < 1 / 2) : ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.γ = γ ∧ T.Setup P w k₀ C₀ B Nc := by
  -- the constants, as in `exp_mixing`
  obtain ⟨c, hc⟩ := Table.exists_isConst hT
  have ha : 0 < c.χ ^ (c.M + 1) * c.aplus := mul_pos (pow_pos c.χ_pos _) c.aplus_pos
  have hb : 0 < 3 / 16 * c.τmin := by have := c.τmin_pos; positivity
  set a := c.χ ^ (c.M + 1) * c.aplus
  set b := 3 / 16 * c.τmin
  set Z := max (T.Zflat c a b γ) (max (2 * c.sf⁻¹) ((1 + √(1 - 4 * a * b)) / (2 * b)))
  have hZ0 : 0 ≤ Z :=
    le_trans (by have := c.sf_pos; positivity) ((le_max_left _ _).trans (le_max_right _ _))
  set cc := 2 * |T.cflat c a b Z γ| + 1
  set δ := min (b / 8) (T.δstd c a b Z γ)
  have hδ : 0 < δ := lt_min (by positivity) (Table.δstd_pos ha hb hZ0)
  have hcc : 2 * T.cflat c a b Z γ ≤ cc := by
    have := le_abs_self (T.cflat c a b Z γ); linarith
  have hcc' : T.cflat c a b Z γ ≤ cc := by
    have := le_abs_self (T.cflat c a b Z γ); have := abs_nonneg (T.cflat c a b Z γ); linarith
  let P₀ : Params := Params.mk c a b δ Z γ cc ha le_rfl hb le_rfl hδ (min_le_left _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) h0 h1 (by positivity)
  -- the smallness of `δ`, as in `decay_of_mixing`
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := sources T c ha
  obtain ⟨δ₁, hδ₁, hs⟩ := h P₀ rfl rfl
  obtain ⟨δ₂, hδ₂, h2f⟩ := two_families T P₀
  obtain ⟨δ₃, hδ₃, hE⟩ := equi_of_mixing T P₀
  have hδ' : 0 < min δ (min δ₁ (min δ₂ δ₃)) := lt_min hδ (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  let P : Params := Params.mk c a b (min δ (min δ₁ (min δ₂ δ₃))) Z γ cc ha le_rfl hb le_rfl hδ'
    ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) h0 h1 (by positivity)
  have hP : P.SameBut P₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hδm : P.δ ≤ min δ₁ (min δ₂ δ₃) := min_le_right _ _
  have hδ1 : P.δ ≤ δ₁ := hδm.trans (min_le_left _ _)
  have hδ2 : P.δ ≤ δ₂ := hδm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : P.δ ≤ δ₃ := hδm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hA : T.Adm P := ⟨hc, le_max_left _ _, hcc', (min_le_left _ _).trans (min_le_right _ _)⟩
  have hZ : 2 * P.sf⁻¹ ≤ P.Z := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨hev, hsrc⟩ := hs P hP hδ1 hA hcc hZ
  have hB : 2 * C₀ ≤ 2 * C₀ := le_rfl
  have hEq := hE P hP hδ3 hA hcc hZ hmix w k₀ C₀ (2 * C₀) hk₀ hC₀ hB hev (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨ε', hε', h2f⟩ := h2f P hP hδ2 hA hcc w k₀ C₀ (2 * C₀) (1 / 2) hk₀ hC₀ hB
    (by norm_num) (by norm_num) hev
  obtain ⟨N₀, hN₀⟩ := h2f ε' hε' le_rfl (hEq ε' hε')
  obtain ⟨CR, hCR, hreg⟩ := regular T P w hk₀ hC₀ hB
  exact ⟨P, w, k₀, C₀, 2 * C₀, max N₀ k₀, rfl,
    { hor := hT
      adm := hA
      c_ge := hcc
      Z_ge := hZ
      one_le_k₀ := hk₀
      C₀_pos := hC₀
      B_ge := hB
      Nc_ge := le_max_right _ _
      evolves := hev
      two := hN₀ _ (le_max_left _ _)
      sources := hsrc _ _ hB (le_max_right _ _)
      regular := ⟨CR, hCR, (hreg P ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hA hcc hev).2⟩ }⟩

end Table

end Billiard3D
