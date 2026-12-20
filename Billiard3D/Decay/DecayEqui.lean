module

public import Billiard3D.Decay.Enters
public import Billiard3D.Decay.Sources
public import Billiard3D.Decay.TwoFamilies

/-!
# Two families and decay of correlations, from equidistribution

Paper `prop:two-families` and `thm:decay` under the hypothesis `Table.Equi` (Paper `def:E`), with
`c_E ≤ 1` arbitrary and `ε` small.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- A standard family is standard after `k₀` collisions or more, for the measures of `𝒰_0`. -/
lemma Table.map_mem_cls_zero {T : Table} {P : Params} {w : WParams} {k₀ : ℕ} {C₀ B : ℝ}
    (hT : T.Adm P) (hev : T.Evolves P w k₀ C₀) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀) (hB : 2 * C₀ ≤ B)
    (Nc : ℕ) {j : ℕ} (hj : k₀ ≤ j) {ν : Measure (E3 × E3)} (hν : ν ∈ T.cls P w B Nc 0) :
    Measure.map (T.Fb P.sf)^[j] ν ∈ T.cls P w B Nc 0 := by
  obtain ⟨h1, h2, 𝒢, h3, h4, h5⟩ := hν
  obtain ⟨𝒜, rfl, hE⟩ := hev 𝒢 h3.toIsGenFamily h4
  rw [zero_mul, Function.iterate_zero, Measure.map_id] at h5
  obtain ⟨k1, k2⟩ := hT.iterate_Fb_ae h2 j
  refine ⟨(Measure.isProbabilityMeasure_map_iff k1).2 h1, k2, 𝒜 j,
    hE.isStdFamily hk₀ hC₀ hB h3 hj, hE.pairs j, ?_⟩
  rw [zero_mul, Function.iterate_zero, Measure.map_id, hE.meas j, h5]

/-- **Paper `prop:two-families`** If `δ` is small, `𝔠 ≥ 2𝔠_♭`, and `(c_E,ε)`-equidistribution holds
with `ε` small, depending on `c_E`, then for `N_c` large the images of two measures of `𝒰_r` get
close exponentially fast, on the Hölder functions: see `Table.TwoFamilies`. The hypothesis
`Table.Evolves` is the conclusion of Paper `lem:counts`. -/
theorem two_families (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ B cE : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B → 0 < cE → cE ≤ 1 →
    T.Evolves P w k₀ C₀ → ∃ ε' > 0, ∀ ε, 0 < ε → ε ≤ ε' → T.Equi P w B cE ε →
    ∃ N₀ : ℕ, ∀ Nc ≥ N₀, T.TwoFamilies P w B Nc := by
  obtain ⟨δ₀, hδ₀, h⟩ := T.exists_enters P₀
  obtain ⟨K, hK, hpos⟩ := Table.exists_pos_le_xf T P₀.toTableConst P₀.a_pos P₀.b_pos
  refine ⟨δ₀, hδ₀, fun P hP hδ hT hc w k₀ C₀ B cE hk₀ hC₀ hB hcE hcE1 hev => ?_⟩
  obtain ⟨ε', hε', h⟩ := h P hP hδ hT w k₀ C₀ B cE hk₀ hC₀ hB hcE hcE1 hev
  refine ⟨ε', hε', fun ε hε hεε' hEqui => ?_⟩
  obtain ⟨bc, hok, p, hp, hp2, n₀, h⟩ := h ε hε hεε' hEqui
  obtain ⟨CR, hCR, hreg⟩ := Table.regular T P₀ w hk₀ hC₀ hB
  obtain ⟨hcl, hreg⟩ := hreg P hP hT hc hev
  have hKP : T.PosLe P K := fun ℓ hℓ => hpos P ℓ hP.1 hP.2.1 hP.2.2.1 hT hℓ
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) P.th_lt_one
  refine ⟨max (max n₀ n₁) k₀, fun Nc hN => ?_⟩
  have hN0 : n₀ ≤ Nc := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1 : n₁ ≤ Nc := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN2 : k₀ ≤ Nc := (le_max_right _ _).trans hN
  obtain ⟨r₀, hEnt⟩ := h Nc hN0 CR K hreg hCR hKP hK
  have S : T.SchemeHyp P w bc.A (2 * bc.K₀ * bc.K₀) (bc.H P) P.th (1 / 256) B CR K Nc
      (T.Built P w bc (Nc - 1)) :=
    { paired := fun _ hX => hX.paired hT hok
      adm := hT
      reg := hreg
      CR_pos := hCR
      posLe := hKP
      one_le_K := hK
      one_le_A := hok.one_le_A
      one_le_C := by nlinarith [hok.one_le_K₀]
      one_le_H := hok.one_le_H
      θ_pos := P.th_pos
      θ_le := P.th_lt_one.le
      ε₁_le := le_rfl
      ε₁_nonneg := by norm_num
      one_le_Nc := hk₀.trans hN2
      θ_pow := (pow_le_pow_of_le_one P.th_pos.le P.th_lt_one.le hN1).trans hn₁.le
      map_cls := fun r => (hcl Nc r hN2).2.1
      convex := fun r => (hcl Nc r hN2).2.2 }
  exact S.twoFamilies hp hp2 hEnt fun j hj ν hν =>
    Table.map_mem_cls_zero hT hev hk₀ hC₀ hB Nc (hN2.trans hj) hν

/-- **Paper `thm:decay`** The billiard map is exponentially mixing on the Hölder functions, if `δ` is
small and `(c_E,ε)`-equidistribution (`Table.Equi`, Paper `ass:EN`) holds with `ε ≤ ε'(c_E)`. The
conditions on `𝔠`, `Z`, `B` are those of Paper `sec:decay`, and `Z ≥ 2 s_♭⁻¹`. -/
theorem decay_equi (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → 2 * P.sf⁻¹ ≤ P.Z →
      ∀ B cE : ℝ, 2 * C₀ ≤ B → 0 < cE → cE ≤ 1 →
      ∃ ε' > 0, ∀ ε, 0 < ε → ε ≤ ε' → T.Equi P w B cE ε →
      ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
          |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
            C * F * G * θ ^ n := by
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := sources T c ha
  refine ⟨w, k₀, C₀, hk₀, hC₀, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₁, hδ₁, hs⟩ := h P₀ h1 h2
  obtain ⟨δ₂, hδ₂, h2f⟩ := two_families T P₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT hc hZ B cE hB hcE hcE1 => ?_⟩
  obtain ⟨hev, hsrc⟩ := hs P hP (hδ.trans (min_le_left _ _)) hT hc hZ
  obtain ⟨ε', hε', h2f⟩ := h2f P hP (hδ.trans (min_le_right _ _)) hT hc w k₀ C₀ B cE hk₀ hC₀ hB
    hcE hcE1 hev
  refine ⟨ε', hε', fun ε hε hεε' hEqui α hα hα1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h2f ε hε hεε' hEqui
  exact Table.decay hT (hN₀ (max N₀ k₀) (le_max_left _ _)) (hsrc B _ hB (le_max_right _ _)) hα hα1

/-- **Paper `ass:EN`** (part 1 of 2: the statement) There are `c_E ∈ (0,1]` and `ε ∈ (0,ε'(c_E)]` such that
`(c_E,ε)`-equidistribution holds. The function `ε'` is the one of `decay_of_assumption`; the second part is
`assumption_of_mixing`: the assumption holds if the billiard map is mixing. -/
def Table.EquiAssumption (T : Table) (P : Params) (w : WParams) (B : ℝ) (ε' : ℝ → ℝ) : Prop :=
  ∃ cE, 0 < cE ∧ cE ≤ 1 ∧ ∃ ε, 0 < ε ∧ ε ≤ ε' cE ∧ T.Equi P w B cE ε

/-- A check of the definitions, not used in the proofs. Paper `thm:decay` in the form of the paper: there is a positive function `ε'` of `c_E` such that Paper
`ass:EN` (`Table.EquiAssumption`) for this function gives the exponential mixing. -/
theorem decay_of_assumption (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → 2 * P.sf⁻¹ ≤ P.Z →
      ∀ B : ℝ, 2 * C₀ ≤ B → ∃ ε' : ℝ → ℝ, (∀ cE, 0 < ε' cE) ∧ (T.EquiAssumption P w B ε' →
      ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
          |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
            C * F * G * θ ^ n) := by
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := decay_equi T c ha
  refine ⟨w, k₀, C₀, hk₀, hC₀, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := h P₀ h1 h2
  refine ⟨δ₀, hδ₀, fun P hP hδ hT hc hZ B hB => ?_⟩
  have h := fun (cE : ℝ) (hcE : 0 < cE ∧ cE ≤ 1) => h P hP hδ hT hc hZ B cE hB hcE.1 hcE.2
  classical
  refine ⟨fun cE => if hcE : 0 < cE ∧ cE ≤ 1 then (h cE hcE).choose else 1, fun cE => ?_, ?_⟩
  · dsimp only
    split_ifs with hcE
    · exact (h cE hcE).choose_spec.1
    · exact one_pos
  · rintro ⟨cE, h0, h1, ε, hε, hεε', hEqui⟩
    have hcE : 0 < cE ∧ cE ≤ 1 := ⟨h0, h1⟩
    dsimp only at hεε'
    rw [dite_eq_left hcE] at hεε'
    exact (h cE hcE).choose_spec.2 ε hε hεε' hEqui

end Billiard3D
