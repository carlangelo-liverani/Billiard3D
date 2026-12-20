module

public import Billiard3D.Steps.ChildrenStandardCore

/-!
# The children of a standard pair are standard pairs (Paper `cor:children-graphs`,
`prop:children-densities`)

The objects are those of `CuttingRule.lean`: `h : T.RefStep P ℓ t i z Ds ξ₀ R` (the reference chart),
`hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮` (the pieces in `𝓕^u(D_*)`), `ch : T.Charts ℓ t Ds ξ₀ R 𝒮` (the
points `ζ_U` and the rotations), and `ℓ_U = (Table.sideColl h hδ hS ch).pair U`, for `U ∈ components 𝒮`.

**The values outside the domain.** In Lean `G_U` is a function on `ℝ²`, with arbitrary values outside
`U`, while `G_U ∈ 𝒞²(closure U)` in Paper `eq:sp_manif` is expressed as: `G_U` is `𝒞²` near each point of
`closure U` (`Params.IsGraph.contDiff`). So the statements are: there is `ℓ'` with the same domain,
centre and rotation as `ℓ_U` and the same `G`, `ρ` on `U` (`StdPair.SameOn`), which is a standard pair.
`ℓ_U` and `ℓ'` have the same leaf, measure and boundary functionals (`StdPair.SameOn.meas_eq`,
`bdry_eq`, `Coll.withPairs_W`, …).

* `Table.δstd`: the threshold for `δ`; it depends only on the table, `a`, `b`, `Z`, `γ`.
* `Table.children_graphs_cutting` (Paper `cor:children-graphs`), `Table.children_densities` (Paper
  `prop:children-densities`), `Table.children_gen` (the same for generalized standard pairs).
* `Table.children_family_FT`, `Table.children_family_N`, `Table.children_family`: `Φ_t ℓ` is a family of
  standard pairs, with `∑ p_U = 1`.
* `Table.children_boundary` (the boundary of the children), `Table.cuts_tang`, `Table.cuts_straight`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## Collections with the same pairs -/

namespace StdPair.SameOn

variable {ℓ ℓ' : StdPair} (h : ℓ.SameOn ℓ')
include h

lemma pairW_eq (w : WParams) : w.pairW ℓ' = w.pairW ℓ := by
  simp only [WParams.pairW, h.bdry_eq, h.dirBdry_eq]

end StdPair.SameOn

namespace Coll

/-- The collection with the same indices and weights as `𝒢`, and with pairs `f i`. -/
def withPairs (𝒢 : Coll) (f : 𝒢.ι → StdPair) : Coll where
  ι := 𝒢.ι
  p := 𝒢.p
  pair := f
  p_pos := 𝒢.p_pos

variable {𝒢 : Coll} {f : 𝒢.ι → StdPair} (h : ∀ i, (𝒢.pair i).SameOn (f i))
include h

lemma withPairs_W (w : WParams) : (𝒢.withPairs f).W w = 𝒢.W w :=
  tsum_congr fun i => by
    show _ * ENNReal.ofReal (w.pairW (f i)) = _
    rw [(h i).pairW_eq w]; rfl

lemma withPairs_bdry : (𝒢.withPairs f).bdry = 𝒢.bdry :=
  tsum_congr fun i => by
    show _ * ENNReal.ofReal (f i).bdry = _
    rw [(h i).bdry_eq]; rfl

lemma withPairs_meas (ho : ∀ i, IsOpen (𝒢.pair i).D) : (𝒢.withPairs f).meas = 𝒢.meas := by
  rw [meas, meas]
  congr 1
  funext i
  show _ • (f i).meas = _
  rw [(h i).meas_eq (ho i)]; rfl

end Coll

/-- If the measure of a collection of generalized standard pairs is a probability measure, then the
collection is a family: `∑ p_i = 1`. -/
lemma Coll.isGenFamily_of_meas {P : Params} {𝒢 : Coll} (h : ∀ i, P.IsGenStdPair (𝒢.pair i))
    (h1 : 𝒢.meas univ = 1) : P.IsGenFamily 𝒢 := by
  refine ⟨h, Coll.mass_eq_one_iff.1 ?_⟩
  rw [← h1, Coll.meas, Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun i => ?_
  have := (h i).isProbabilityMeasure_meas
  rw [smul_apply, measure_univ, smul_eq_mul]

namespace Table

/-- The threshold for `δ` in Paper `cor:children-graphs`, `prop:children-densities`. It depends only on the
table, on `a, b`, on `Z` and on `γ`; it does not depend on the offset `𝔞`. -/
def δstd (T : Table) (c : TableConst) (a b Z γ : ℝ) : ℝ := min (T.δsq c a b) (T.δch c a b Z γ)

lemma δstd_pos {T : Table} {c : TableConst} {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ : 0 ≤ Z) :
    0 < T.δstd c a b Z γ := lt_min (T.δsq_pos ha hb) (T.δch_pos ha hb hZ)

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

section Main

variable {ℓ₀ : StdPair} {s : ℝ}

/-- **Paper `cor:children-graphs`** Let `Z ≥ Z_♭ = T.Zflat c a b γ` and `δ ≤ T.δstd c a b Z γ`, a positive
threshold that depends only on the table, on the cone, on `Z` and on `γ`. Let `ℓ` be a generalized
standard pair, descendant of a ready initial-standard pair `ℓ₀`, `t` an admissible step for `ℓ`, and let
`ℓ_U = ((U,G_U), p_U⁻¹ρ_U)` be one of the pairs of `def:cutting-rule` (`Table.sideColl`: any type of step,
any data `𝒟`, any `ζ_U ∈ U`). Then `(U,G_U) ∈ Γ`: there is a pair `ℓ'` with the same domain, centre and
rotation as `ℓ_U`, with the same function and density on the domain, and with `(D',G')` in the class
`Γ` of Paper `eq:sp_manif` for the table `T`. (`G'` is `𝒞²` near the closure of the domain; `G_U` itself has
arbitrary values outside the domain.) -/
theorem children_graphs_cutting (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮) (U : components 𝒮) :
    0 < T.δstd P.toTableConst P.a P.b P.Z P.γ ∧
    ∃ ℓ', ((sideColl h (hδ.trans (min_le_left _ _)) hS ch).pair U).SameOn ℓ' ∧
      ℓ'.toStdGraph ∈ P.ΓOf T := by
  refine ⟨T.δstd_pos P.a_pos P.b_pos P.Z_pos.le, ?_⟩
  have hδ1 := hδ.trans (min_le_left _ _)
  obtain ⟨b, b', n, u, r, hb, hu, hp⟩ := hS.Ups_eq_piece h U.2
  obtain ⟨q1, q2, q3⟩ := hp _ (ch.base_mem U)
  obtain ⟨o, hVD, -⟩ := Ups_component h hδ1 hS U
  obtain ⟨-, δ', k1, k2⟩ := (pieces_cutting h hδ1 hS).2.2.2 U U.2
  obtain ⟨V, hV⟩ : ∃ V, V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U := ⟨_, rfl⟩
  have hbV : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ V := hV ▸ mem_image_of_mem _ (ch.base_mem U)
  have hsize : ∃ δ' < P.δ, ∀ ξ ∈ V, ‖T.imPos ℓ.toStdGraph t ξ -
      T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U))‖ ≤ δ' := by
    refine ⟨δ', k1, fun ξ hξ => ?_⟩
    rw [hV] at hξ
    obtain ⟨ζ, hζ, rfl⟩ := hξ
    exact k2 _ (ch.base_mem U) _ hζ
  obtain ⟨-, -, WU, e1, e2, e3, e4, -, -, e7⟩ := children_graphs h.st.const hZ
    (hδ.trans (min_le_right _ _)) h₀ hr₀ hd h.st.gen h.st.step h.st.star hb
    (fun _ hξ => h.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hξ) (inv_pos.2 (P.νe_pos P.a_pos))
    (fun _ hξ _ hξ' => h.expansion_bound hξ hξ') (h.st.isBounded_Fu R ξ₀) hu q1 q2 (hV.trans q3)
    (ch.rot_eq U) hsize
  rw [hV] at e1 hbV
  refine ⟨{ toStdGraph := WU, ρ := ((sideColl h hδ1 hS ch).pair U).ρ }, ⟨e1, e3, e4, ?_, fun _ _ => rfl⟩,
    e7⟩
  intro ζ hζ
  have hζ' : ζ ∈ T.Fu ℓ.toStdGraph t (ch.rot U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) ''
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) := hζ
  exact (e2 (e1 ▸ hζ')).trans
    (h.st.G_eventuallyEq o hVD hbV (ch.rot_eq U) hζ').eq_of_nhds.symm

/-- The estimate of Paper `prop:children-densities` for a **generalized** standard pair `ℓ`: if `ℓ'`
coincides with `ℓ_U` on the domain and its graph is in `Γ`, then `ℓ'` is a generalized standard pair and
`𝔞(ℓ') ≤ ν_*^γ 𝔞(ℓ) + (C₁ + C₂)(1+Z)`, with `C₁, C₂` the constants of `lem:jacobian`, `lem:logcos`. -/
theorem children_gen_of_graph (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮)
    (ch : T.Charts ℓ t Ds ξ₀ R 𝒮) (U : components 𝒮) {ℓ' : StdPair}
    (hsame : ((sideColl h hδ hS ch).pair U).SameOn ℓ') (hΓ : ℓ'.toStdGraph ∈ P.ΓOf T) :
    P.IsGenStdPairOf T ℓ' ∧ P.logHolder ℓ' ≤ ENNReal.ofReal (P.νs P.a ^ P.γ * P.lc ℓ +
      (T.Cjac P.toTableConst P.b + P.Clog P.b) * (1 + P.Z)) := by
  obtain ⟨-, ⟨o', -, -⟩, -, -, ⟨hpos, hint⟩, -, -⟩ := sideColl_props h hδ hS ch U rfl
  obtain ⟨o, hVD, -⟩ := Ups_component h hδ hS U
  have hc := (pieces_cutting h hδ hS).2
  have hUJ := hc.1.subset U U.2
  obtain ⟨-, δ', k1, k2⟩ := hc.2.2 U U.2
  obtain ⟨-, S, hSm, hUS⟩ := isConnected_of_mem_components U.2
  have hbV : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U :=
    mem_image_of_mem _ (ch.base_mem U)
  have hD := hVD hbV
  have hC₂ := Clog_nonneg (c := P.toTableConst) P.b_pos
  have hC : 0 ≤ P.νs P.a ^ P.γ * P.lc ℓ + (T.Cjac P.toTableConst P.b + P.Clog P.b) * (1 + P.Z) := by
    have h1 := Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ
    have h2 := Params.IsGenStdPair.lc_nonneg P ℓ
    have h3 := T.Cjac_pos (c := P.toTableConst) P.b_pos
    have h4 := P.Z_pos
    positivity
  have hph := (h.st.childOn_props o hVD hbV (ch.rot_eq U) rfl).2.2.1
  have key : P.logHolder ℓ' ≤ ENNReal.ofReal (P.νs P.a ^ P.γ * P.lc ℓ +
      (T.Cjac P.toTableConst P.b + P.Clog P.b) * (1 + P.Z)) := by
    refine (StdGraph.holderSemi_le_iff hC).2 fun ζ hζ ζ' hζ' => ?_
    rw [hsame.D_eq] at hζ hζ'
    have hposeq : ∀ x ∈ T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U,
        ∀ y ∈ ((sideColl h hδ hS ch).pair U).D, y = T.Fu ℓ.toStdGraph t (ch.rot U)
          (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) x → ℓ'.pos y = T.imPos ℓ.toStdGraph t x := by
      rintro x hx y hy rfl
      have e1 := (hsame.phase_eq o' hy).trans (hph _ hy)
      rw [h.st.Ups_Fu hD (ch.rot_eq U) (hVD hx)] at e1
      exact congrArg Prod.fst e1
    rw [hsame.ρ_eq hζ, hsame.ρ_eq hζ']
    have kζ := hζ
    have kζ' := hζ'
    obtain ⟨ξ, hξ, e⟩ : ∃ ξ ∈ T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U, T.Fu ℓ.toStdGraph t (ch.rot U)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) ξ = ζ := hζ
    obtain ⟨ξ', hξ', e'⟩ : ∃ ξ ∈ T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U, T.Fu ℓ.toStdGraph t (ch.rot U)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) ξ = ζ' := hζ'
    rw [hposeq ξ hξ ζ kζ e.symm, hposeq ξ' hξ' ζ' kζ' e'.symm, Real.norm_eq_abs, ← e, ← e']
    have hFS : ∀ x ∈ T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U, T.Fu ℓ.toStdGraph t R ξ₀ x ∈ S := by
      rintro _ ⟨y, hy, rfl⟩
      rw [StarStep.Fu_Ups (hUJ hy)]; exact hUS hy
    refine h.st.log_density_child o hVD hbV (ch.rot_eq U) hξ hξ' rfl ?_ hC₂ fun hcb =>
      logcos_piece h hδ hS hcb hSm (hVD hξ) (hVD hξ') (hFS ξ hξ) (hFS ξ' hξ')
    obtain ⟨y, hy, rfl⟩ := hξ
    obtain ⟨y', hy', rfl⟩ := hξ'
    linarith [k2 y' hy' y hy, h.st.const.two_δ_le i, P.δ_pos]
  refine ⟨⟨⟨hΓ.1, fun ζ hζ => ?_, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top key⟩, hΓ.2⟩, key⟩
  · rw [hsame.D_eq] at hζ
    rw [hsame.ρ_eq hζ]; exact hpos ζ hζ
  · rw [hsame.D_eq, ← hint]
    exact setIntegral_congr_fun o'.measurableSet fun ζ hζ => hsame.ρ_eq hζ

/-- The children of a generalized standard pair `ℓ`, descendant of a ready initial-standard pair, are
generalized standard pairs, and `𝔞(ℓ_U) ≤ ν_*^γ 𝔞(ℓ) + C(1+Z)`, with `C` depending only on the table and
on `b`. -/
theorem children_gen (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮) (U : components 𝒮) :
    ∃ ℓ', ((sideColl h (hδ.trans (min_le_left _ _)) hS ch).pair U).SameOn ℓ' ∧
      P.IsGenStdPairOf T ℓ' ∧ P.lc ℓ' ≤ P.νs P.a ^ P.γ * P.lc ℓ +
        (T.Cjac P.toTableConst P.b + P.Clog P.b) * (1 + P.Z) := by
  obtain ⟨-, ℓ', h1, h2⟩ := children_graphs_cutting hZ hδ h₀ hr₀ hd h hS ch U
  obtain ⟨h3, h4⟩ := children_gen_of_graph (hδ.trans (min_le_left _ _)) h hS ch U h1 h2
  refine ⟨ℓ', h1, h3, ENNReal.toReal_le_of_le_ofReal ?_ h4⟩
  have k1 := Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ
  have k2 := Params.IsGenStdPair.lc_nonneg P ℓ
  have k3 := T.Cjac_pos (c := P.toTableConst) P.b_pos
  have k4 := P.Z_pos
  have k5 := Clog_nonneg (c := P.toTableConst) P.b_pos
  positivity

/-- **Paper `prop:children-densities`** Let `Z ≥ Z_♭ = T.Zflat c a b γ`, `𝔞 ≥ 𝔞_♭ = T.cflat c a b Z γ = C(1+Z)`,
where `C = T.Cdens c a b γ > 0` depends only on the table, on the cone and on `γ`, and let
`δ ≤ T.δstd c a b Z γ`, a positive threshold that depends only on the table, on the cone, on `Z` and `γ`
(not on `𝔞`). Let `ℓ` be a standard pair, descendant of a ready initial-standard pair `ℓ₀`, and `t` an
admissible step for `ℓ`. Then the pairs `ℓ_U` of `def:cutting-rule` are standard pairs of the table `T`.
As in `Table.children_graphs_cutting`, `ℓ_U` is replaced by a pair which coincides with it on the domain.
(`P.c` is the paper's `𝔞`.) -/
theorem children_densities (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hc : T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsStdPairOf T ℓ) (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮) (U : components 𝒮) :
    (0 < T.Cdens P.toTableConst P.a P.b P.γ ∧ 0 < T.δstd P.toTableConst P.a P.b P.Z P.γ) ∧
    ∃ ℓ', ((sideColl h (hδ.trans (min_le_left _ _)) hS ch).pair U).SameOn ℓ' ∧
      P.IsStdPairOf T ℓ' := by
  obtain ⟨p1, ℓ', h1, h2⟩ := children_graphs_cutting hZ hδ h₀ hr₀ hd h hS ch U
  obtain ⟨h3, h4⟩ := children_gen_of_graph (hδ.trans (min_le_left _ _)) h hS ch U h1 h2
  refine ⟨⟨T.Cdens_pos P.a_pos P.b_pos P.γ_pos, p1⟩, ℓ', h1, ⟨⟨h3.toIsGenStdPair, h4.trans ?_⟩,
    h3.inConfig⟩⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have k1 := mul_le_mul_of_nonneg_left hℓ.toIsStdPair.lc_le
    (Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ)
  have k2 := cflat_spec (T := T) (c := P.toTableConst) P.a_pos P.γ_pos hc
  linarith

/-! ## The family `Φ_t ℓ` -/

/-- If the pairs of `𝒢` coincide, on their domains, with standard pairs, and `μ_𝒢 = (Φ_t)_* μ_ℓ`, then
these standard pairs, with the weights of `𝒢`, are a family. -/
private lemma family_aux {𝒢 : Coll} (hℓ : P.IsStdPairOf T ℓ)
    (hp : ∀ j, IsOpen (𝒢.pair j).D ∧ T.IsChild P ℓ t (𝒢.pair j) ∧
      ∃ ℓ', (𝒢.pair j).SameOn ℓ' ∧ P.IsStdPairOf T ℓ')
    (ha : AEMeasurable (T.flow t) ℓ.meas) (hm : 𝒢.meas = Measure.map (T.flow t) ℓ.meas) :
    ∃ f : 𝒢.ι → StdPair, (∀ j, (𝒢.pair j).SameOn (f j)) ∧
      (∀ j, P.IsStdPairOf T (f j) ∧ T.IsChild P ℓ t (f j)) ∧ P.IsGenFamily (𝒢.withPairs f) ∧
      (𝒢.withPairs f).meas = Measure.map (T.flow t) ℓ.meas := by
  choose f h1 h2 using fun j => (hp j).2.2
  have e := (Coll.withPairs_meas h1 fun j => (hp j).1).trans hm
  refine ⟨f, h1, fun j => ⟨h2 j, ?_⟩, ?_, e⟩
  · obtain ⟨k1, -, i', z', Ds', k3, k4, k5⟩ := (hp j).2.1
    refine ⟨k1, fun ξ hξ => (h2 j).graph.contDiffAt_of_mem hξ, i', z', Ds', k3, k4, ?_⟩
    rw [(h1 j).leaf_eq (hp j).1]; exact k5
  · refine Coll.isGenFamily_of_meas (fun j => (h2 j).toIsGenStdPair) ?_
    have := hℓ.toIsGenStdPair.isProbabilityMeasure_meas
    rw [e, Measure.map_apply_of_aemeasurable ha MeasurableSet.univ, preimage_univ, measure_univ]

/-- The family `Φ_t ℓ = {(p_U, ℓ_U)}`, steps of type F or T: up to the values of `G_U` outside the domains,
the collection of `def:cutting-rule` is a (countable) family of standard pairs of the table, children of
`ℓ`, with `∑_U p_U = 1` (`Params.IsGenFamily`) and `μ_{Φ_t ℓ} = (Φ_t)_* μ_ℓ`. -/
theorem children_family_FT (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hc : T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsStdPairOf T ℓ) (h : T.RefStep P ℓ t i z ℓ.D ξ₀ R)
    (hS : T.IsPieces P ℓ t i z ℓ.D ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t ℓ.D ξ₀ R 𝒮) {𝒢 : Coll}
    (h𝒢 : 𝒢 = sideColl h (hδ.trans (min_le_left _ _)) hS ch) :
    ∃ f : 𝒢.ι → StdPair, (∀ j, (𝒢.pair j).SameOn (f j)) ∧
      (∀ j, P.IsStdPairOf T (f j) ∧ T.IsChild P ℓ t (f j)) ∧ P.IsGenFamily (𝒢.withPairs f) ∧
      (𝒢.withPairs f).meas = Measure.map (T.flow t) ℓ.meas := by
  subst h𝒢
  refine family_aux hℓ (fun U => ?_) ?_ (cutting_meas_FT h _ hS ch)
  · obtain ⟨-, ⟨o, -, -⟩, -, -, -, k, -⟩ := sideColl_props h (hδ.trans (min_le_left _ _)) hS ch U rfl
    exact ⟨o, k, (children_densities hZ hc hδ h₀ hr₀ hd hℓ h hS ch U).2⟩
  · have := h.st.aemeasurable_flow
    rwa [h.st.meas_restrict_D] at this

/-- The family `Φ_t ℓ = {(p_U, ℓ_U)}`, steps of type N: it is the union of the collections coming from
`D_c` and from `D_f`. See `Table.children_family_FT`. -/
theorem children_family_N (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hc : T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsStdPairOf T ℓ) {𝒮c 𝒮m : Set (Set E2)}
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (h1 : T.RefStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R)
    (h2 : T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R)
    (hSc : T.IsPieces P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮c)
    (hSm : T.IsPieces P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮m)
    (chc : T.Charts ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮c)
    (chm : T.Charts ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮m) {𝒢 : Coll}
    (h𝒢 : 𝒢 = (sideColl h1 (hδ.trans (min_le_left _ _)) hSc chc).union
      (sideColl h2 (hδ.trans (min_le_left _ _)) hSm chm)) :
    ∃ f : 𝒢.ι → StdPair, (∀ j, (𝒢.pair j).SameOn (f j)) ∧
      (∀ j, P.IsStdPairOf T (f j) ∧ T.IsChild P ℓ t (f j)) ∧ P.IsGenFamily (𝒢.withPairs f) ∧
      (𝒢.withPairs f).meas = Measure.map (T.flow t) ℓ.meas := by
  subst h𝒢
  have hδ1 := hδ.trans (min_le_left _ _)
  refine family_aux hℓ ?_ ?_ (cutting_meas_N hN h1 h2 _ hSc hSm chc chm)
  · rintro ⟨_ | _, U⟩
    · obtain ⟨-, ⟨o, -, -⟩, -, -, -, k, -⟩ := sideColl_props h2 hδ1 hSm chm U rfl
      exact ⟨o, k, (children_densities hZ hc hδ h₀ hr₀ hd hℓ h2 hSm chm U).2⟩
    · obtain ⟨-, ⟨o, -, -⟩, -, -, -, k, -⟩ := sideColl_props h1 hδ1 hSc chc U rfl
      exact ⟨o, k, (children_densities hZ hc hδ h₀ hr₀ hd hℓ h1 hSc chc U).2⟩
  · rw [meas_split h1.st h2.st hN (hδ1.trans ((min_le_right _ _).trans (min_le_left _ _)))]
    exact h1.st.aemeasurable_flow.add_measure h2.st.aemeasurable_flow

/-- For each admissible step `t` of a standard pair `ℓ` (descendant of a ready initial-standard pair) and
each choice `𝒟` of the data of the cutting rule, the image `(Φ_t)_* μ_ℓ` is the measure of a family of
standard pairs, children of `ℓ`. -/
theorem children_family (hP : T.IsConst P.toTableConst)
    (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hc : T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hδ : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsStdPairOf T ℓ)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z) (𝒟 : T.CutData P) :
    ∃ 𝒢 : Coll, P.IsGenFamily 𝒢 ∧ (∀ j, P.IsStdPairOf T (𝒢.pair j) ∧ T.IsChild P ℓ t (𝒢.pair j)) ∧
      𝒢.meas = Measure.map (T.flow t) ℓ.meas := by
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδ2 : P.δ ≤ T.δgr P.toTableConst P.a P.b := (hδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ3 := hδ1.trans T.δsq_le_ref
  have h0 := hℓ.graph.zero_mem
  have star : ∀ {Ds}, T.IsStar ℓ.toStdGraph P.δ t i z Ds → T.StarStep P ℓ t i z Ds := fun hD =>
    ⟨hP, hℓ.isGen, hδ2, hs, hD⟩
  by_cases hN : T.TypeN ℓ.toStdGraph P.δ t i z
  · have k1 := star (.inl ⟨hN, .inl rfl⟩)
    have k2 := star (.inl ⟨hN, .inr rfl⟩)
    obtain ⟨R, r1⟩ := k1.exists_refStep hδ3 h0
    have r2 : T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) 0 R := ⟨k2, hδ3, h0, r1.rot⟩
    obtain ⟨𝒮c, s1⟩ := exists_isPieces k1 0 R 𝒟
    obtain ⟨𝒮m, s2⟩ := exists_isPieces k2 0 R 𝒟
    obtain ⟨c1⟩ := exists_charts r1 hδ1 s1
    obtain ⟨c2⟩ := exists_charts r2 hδ1 s2
    obtain ⟨f, -, f2, f3, f4⟩ := children_family_N hZ hc hδ h₀ hr₀ hd hℓ hN r1 r2 s1 s2 c1 c2 rfl
    exact ⟨_, f3, f2, f4⟩
  · have hFT : T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z := by
      have := T.types_cases ℓ.toStdGraph P.δ t i z
      tauto
    have k1 := star (.inr ⟨hFT, rfl⟩)
    obtain ⟨R, r1⟩ := k1.exists_refStep hδ3 h0
    obtain ⟨𝒮', s1⟩ := exists_isPieces k1 0 R 𝒟
    obtain ⟨c1⟩ := exists_charts r1 hδ1 s1
    obtain ⟨f, -, f2, f3, f4⟩ := children_family_FT hZ hc hδ h₀ hr₀ hd hℓ r1 s1 c1 rfl
    exact ⟨_, f3, f2, f4⟩

end Main

/-! ## The boundary of the children (Paper `sec:pieces`) -/

section Boundary

/-- The extension of `F = 𝓕^u_G` (in any chart) from `D_*` to the points of `closure D_*` at which it has a
limit: Paper `sec:pieces`, *Extension to the boundary*. -/
def Fext (T : Table) (W : StdGraph) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ : E2) (Ds : Set E2) : E2 → E2 :=
  extendFrom Ds (T.Fu W t R ξ₀)

/-- The map `F` extends continuously from `D_*` to `D_* ∪ K`, if `K ⊂ closure D_*` and `h < 0` on `K` when
the points of `D_*` collide. The chart is based at any point. -/
lemma StarStep.Fext_props (h : T.StarStep P ℓ t i z Ds) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ : E2) {K : Set E2}
    (hKs : K ⊆ closure Ds) (hK : T.NegOn ℓ.toStdGraph t i z Ds K) :
    ContinuousOn (T.Fext ℓ.toStdGraph t R ξ₀ Ds) (Ds ∪ K) ∧
      EqOn (T.Fext ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀) Ds := by
  obtain ⟨Φ, h1, h2⟩ := h.exists_im_ext hKs hK
  obtain ⟨g, hg⟩ : ∃ g : E2 → E2, g = fun ξ => projE (R.symm ((Φ ξ).1 - T.imPos ℓ.toStdGraph t ξ₀)) :=
    ⟨_, rfl⟩
  have hgc : ∀ x ∈ Ds ∪ K, ContinuousAt g x := fun x hx => by
    have k := ((h2 x hx).self_of_nhds.1).continuousAt
    rw [hg]
    exact projE.continuous.continuousAt.comp
      (R.symm.continuous.continuousAt.comp (k.fst.sub continuousAt_const))
  have hgD : EqOn g (T.Fu ℓ.toStdGraph t R ξ₀) Ds := fun ξ hξ => by
    rw [hg]
    show projE (R.symm ((Φ ξ).1 - _)) = _
    rw [h1 ξ hξ]; rfl
  have e : EqOn (T.Fext ℓ.toStdGraph t R ξ₀ Ds) g (Ds ∪ K) := fun x hx => by
    refine extendFrom_eq (hx.elim (fun k => subset_closure k) fun k => hKs k) ?_
    refine ((hgc x hx).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hgD hy
  exact ⟨fun x hx => ((hgc x hx).continuousWithinAt).congr (fun y hy => e hy) (e hx),
    fun x hx => (e (.inl hx)).trans (hgD hx)⟩

/-- **Paper `sec:pieces` (part 2 of 3: the set `∂_*`)** The set `∂_*`: `∂D ∩ {h < 0}` if `D_* = D_c`, `∂D_f` if `D_* = D_f` (type N), `∂D` in
types F and T. -/
def IsBdStar (T : Table) (W : StdGraph) (δ t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds bd : Set E2) : Prop :=
  (T.TypeN W δ t i z ∧ Ds = T.Dc W i z ∧ bd = frontier W.D ∩ {x | T.hAt W i z x < 0}) ∨
  (T.TypeN W δ t i z ∧ Ds = T.Dm W i z ∧ bd = frontier (T.Dm W i z)) ∨
  ((T.TypeF W t ∨ T.TypeT W δ t i z) ∧ Ds = W.D ∧ bd = frontier W.D)

/-- The points of `closure D_* ∖ D_*`, with `h < 0` if the points of `D_*` collide, are in `∂_*`. -/
lemma StarStep.mem_bdStar (h : T.StarStep P ℓ t i z Ds) {bd : Set E2}
    (hbd : T.IsBdStar ℓ.toStdGraph P.δ t i z Ds bd) {x : E2} (hx : x ∈ closure Ds) (hxD : x ∉ Ds)
    (hneg : (∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) → T.hAt ℓ.toStdGraph i z x < 0) : x ∈ bd := by
  rcases hbd with ⟨hN, hDs, rfl⟩ | ⟨-, hDs, rfl⟩ | ⟨-, hDs, rfl⟩
  · have hh : T.hAt ℓ.toStdGraph i z x < 0 := by
      obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
      refine hneg ⟨y, hy, ?_⟩
      have hm := hy
      rw [hDs, (one_obstacle_b h.const h.gen h.small₀ h.step hN.1).1] at hm
      exact hm.2
    refine ⟨?_, hh⟩
    rw [h.gen.graph.isOpen.frontier_eq]
    refine ⟨closure_mono h.subset hx, fun k => hxD ?_⟩
    rw [hDs]
    exact ⟨k, hh⟩
  · rw [← hDs, h.isOpen.frontier_eq]
    exact ⟨hx, hxD⟩
  · rw [← hDs, h.isOpen.frontier_eq]
    exact ⟨hx, hxD⟩

/-- The children are the connected components of `J_* ∖ 𝒯_*`, that is, of the union of the pieces. -/
lemma IsCutting.component_eq {A : Set E2} {𝒮 : Set (Set E2)} (h : IsCutting A 𝒮) {S : Set E2}
    (hS : S ∈ 𝒮) {ζ : E2} (hζ : ζ ∈ S) :
    connectedComponentIn S ζ = connectedComponentIn (⋃₀ 𝒮) ζ := by
  refine Subset.antisymm (connectedComponentIn_mono ζ (subset_sUnion_of_mem hS)) ?_
  have hζ' : ζ ∈ ⋃₀ 𝒮 := ⟨S, hS, hζ⟩
  have hsub : connectedComponentIn (⋃₀ 𝒮) ζ ⊆ S := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := ⋃₀ (𝒮 \ {S}))
      (h.isOpen S hS) (isOpen_sUnion fun S' hS' => h.isOpen S' hS'.1) ?_ ?_
      ⟨ζ, mem_connectedComponentIn hζ', hζ⟩
    · refine disjoint_sUnion_right.2 fun S' hS' => ?_
      exact h.disjoint hS hS'.1 fun e => hS'.2 e.symm
    · refine (connectedComponentIn_subset _ _).trans ?_
      rintro x ⟨S', hS', hx⟩
      by_cases e : S' = S
      · exact .inl (e ▸ hx)
      · exact .inr ⟨S', ⟨hS', e⟩, hx⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hζ') hsub

/-- **Paper `sec:pieces` (part 3 of 3: the children and their boundary; the weights `P_U^{old}`,
`P_U^{new}` are written out in `Table.SideStep.children_weight`)** Let `δ ≤ T.δsq c a b` (a threshold that depends only on the table and the
cone), `J_* = F(D_*)`, with `F = 𝓕^u_G` in the reference chart, and let `𝒯_* = J_* ∖ ⋃ 𝒮` be the union of the
cuts (`Table.cuts_tang`, `Table.cuts_straight`). For each child `U ⊂ J_*`, that is, each connected
component `U` of `J_* ∖ 𝒯_*`, let `σ_U = ∂_* ∩ closure Υ(U)`. Then `F` has a continuous extension
(`Table.Fext`) to `D_* ∪ closure Υ(U) ⊃ σ_U`, and `∂U ⊂ F(σ_U) ∪ (∂U ∩ 𝒯_*)`. -/
theorem children_boundary (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) {bd : Set E2}
    (hbd : T.IsBdStar ℓ.toStdGraph P.δ t i z Ds bd) {J 𝒯 : Set E2}
    (hJ : J = T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) (h𝒯 : 𝒯 = J \ ⋃₀ 𝒮) {U : Set E2} {ζ₀ : E2}
    (hζ₀ : ζ₀ ∈ J \ 𝒯) (hU : U = connectedComponentIn (J \ 𝒯) ζ₀) {V : Set E2}
    (hV : V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) :
    U ∈ components 𝒮 ∧
    (ContinuousOn (T.Fext ℓ.toStdGraph t R ξ₀ Ds) (Ds ∪ closure V) ∧
      EqOn (T.Fext ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀) Ds) ∧
    frontier U ⊆ T.Fext ℓ.toStdGraph t R ξ₀ Ds '' (bd ∩ closure V) ∪ (frontier U ∩ 𝒯) := by
  have hc := (pieces_cutting h hδ hS).1.1
  rw [← hJ] at hc
  have hJ𝒯 : J \ 𝒯 = ⋃₀ 𝒮 := by
    rw [h𝒯, sdiff_sdiff_right_self]
    exact inter_eq_right.2 (sUnion_subset fun S hS => hc.subset S hS)
  rw [hJ𝒯] at hζ₀ hU
  obtain ⟨S, hSm, hζS⟩ := hζ₀
  rw [← IsCutting.component_eq hc hSm hζS] at hU
  have hUc : U ∈ components 𝒮 := ⟨S, hSm, ζ₀, hζS, hU⟩
  obtain ⟨b, b', n, u, r, hb, -, hp⟩ := hS.Ups_eq_piece h hUc
  have hVs : V ⊆ slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b' := by
    rw [hV]; rintro _ ⟨ζ, hζ, rfl⟩; exact (hp ζ hζ).1
  have hVD : V ⊆ Ds := hVs.trans hb.sub
  have hneg := hb.negOn h.st hVs
  have hF := h.st.Fext_props R ξ₀ (closure_mono hVD) hneg
  refine ⟨hUc, hF, fun ζ hζ => ?_⟩
  have hUo : IsOpen U := hU ▸ (hc.isOpen S hSm).connectedComponentIn
  have hUS : U ⊆ S := hU ▸ connectedComponentIn_subset _ _
  have hUJ : U ⊆ J := hUS.trans (hc.subset S hSm)
  -- `closure U ⊂ F(closure V)`
  have hcl : closure U ⊆ T.Fext ℓ.toStdGraph t R ξ₀ Ds '' closure V := by
    refine closure_minimal (fun y hy => ?_)
      ((h.st.isCompact_closure hVD).image_of_continuousOn (hF.1.mono subset_union_right)).isClosed
    have hyV : T.Ups ℓ.toStdGraph t R ξ₀ Ds y ∈ V := hV ▸ mem_image_of_mem _ hy
    refine ⟨_, subset_closure hyV, ?_⟩
    rw [hF.2 (hVD hyV), StarStep.Fu_Ups (hJ ▸ hUJ hy)]
  have hζU : ζ ∉ U := fun k => hζ.2 (by rwa [hUo.interior_eq])
  obtain ⟨x, hx, rfl⟩ := hcl hζ.1
  by_cases hxD : x ∈ Ds
  · -- `x ∈ D_*`: then `ζ ∈ J_*`, and `ζ` is not in a piece
    refine .inr ⟨hζ, ?_⟩
    rw [h𝒯]
    refine ⟨by rw [hF.2 hxD, hJ]; exact ⟨x, hxD, rfl⟩, ?_⟩
    rintro ⟨S', hS', hxS'⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hζ.1 S' (hc.isOpen S' hS') hxS'
    have e : S = S' := by
      by_contra hne
      exact disjoint_left.1 (hc.disjoint hSm hS' hne) (hUS hy2) hy1
    subst e
    refine hζU ?_
    rw [hU]
    exact mem_component_of_mem_closure hζS hxS' (hU ▸ hζ.1)
  · exact .inl ⟨x, ⟨h.st.mem_bdStar hbd (closure_mono hVD hx) hxD (fun k => hneg k x hx), hx⟩, rfl⟩

/-! ### The cuts -/

private lemma not_cell {w b x : ℝ} (hw : 0 < w) {j k : ℤ} (hj : x = b + j * w)
    (hk : b + k * w < x ∧ x < b + (k + 1) * w) : False := by
  have h1 : (k : ℝ) < j := lt_of_mul_lt_mul_right (by linarith [hk.1]) hw.le
  have h2 : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith [hk.2]) hw.le
  have h3 : k < j := by exact_mod_cast h1
  have h4 : j < k + 1 := by exact_mod_cast h2
  omega

/-- The cuts of the straight grid in `A` (`A = J`, types F, T; `A = D'_f`, type N): the points of `A` on the
lines of the grid. -/
theorem cuts_straight {A : Set E2} {a : E2} {l : ℝ} (hl : 0 < l) :
    A \ ⋃₀ straightPieces a l A =
      {ζ ∈ A | (∃ j : ℤ, ζ 0 = a 0 + j * l) ∨ ∃ j : ℤ, ζ 1 = a 1 + j * l} := by
  ext ζ
  constructor
  · rintro ⟨hA, hn⟩
    refine ⟨hA, ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨j, hj⟩ := (cell_or hl (a 0) (ζ 0)).resolve_left hcon.1
    obtain ⟨j', hj'⟩ := (cell_or hl (a 1) (ζ 1)).resolve_left hcon.2
    have hm : ζ ∈ gridSq a l (j, j') ∩ A := ⟨⟨hj, hj'⟩, hA⟩
    exact hn ⟨_, ⟨⟨ζ, hm⟩, _, rfl⟩, hm⟩
  · rintro ⟨hA, hl'⟩
    refine ⟨hA, ?_⟩
    rintro ⟨_, ⟨-, m, rfl⟩, hm, -⟩
    rcases hl' with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact not_cell hl hj hm.1
    · exact not_cell hl hj hm.2

/-- The cuts in `A = D'_c`, type N: the level curves `{c = c_k}` and the lines of the straight grid. -/
theorem cuts_tang {A : Set E2} {f : E2 → ℝ} {c : ℕ → ℝ} (hc : StrictAnti c)
    (hc0 : Tendsto c atTop (𝓝 0)) (hf : ∀ ζ ∈ A, 0 < f ζ) {a : E2} {l : ℝ} (hl : 0 < l) :
    A \ ⋃₀ tangPieces A f c a l = {ζ ∈ A | (∃ k, f ζ = c k) ∨
      ((∃ j : ℤ, ζ 0 = a 0 + j * l) ∨ ∃ j : ℤ, ζ 1 = a 1 + j * l)} := by
  ext ζ
  constructor
  · rintro ⟨hA, hn⟩
    refine ⟨hA, ?_⟩
    rcases layer_or (c := c) hc0 hA (hf ζ hA) with h | h | ⟨k, h⟩
    · have k : ζ ∈ topLayer A f c \ ⋃₀ straightPieces a l (topLayer A f c) :=
        ⟨h, fun ⟨S, hS, hm⟩ => hn ⟨S, .inr hS, hm⟩⟩
      rw [cuts_straight hl] at k
      exact .inr k.2
    · exact .inl h
    · have k : ζ ∈ layer A f c k \ ⋃₀ straightPieces a l (layer A f c k) := by
        refine ⟨h, ?_⟩
        rintro ⟨S, ⟨hS, m, rfl⟩, hm⟩
        exact hn ⟨_, .inl ⟨hS, k, m, rfl⟩, hm⟩
      rw [cuts_straight hl] at k
      exact .inr k.2
  · rintro ⟨hA, hcut⟩
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS, hm⟩
    obtain ⟨m, hQ, hlev⟩ : ∃ m, ζ ∈ gridSq a l m ∧ ∀ k, f ζ ≠ c k := by
      rcases hS with ⟨-, k, m, rfl⟩ | ⟨-, m, rfl⟩
      · refine ⟨m, hm.1, fun k' e => ?_⟩
        have e1 := hm.2.2.1
        have e2 := hm.2.2.2
        rw [e] at e1 e2
        have := hc.lt_iff_gt.1 e1
        have := hc.lt_iff_gt.1 e2
        omega
      · refine ⟨m, hm.1, fun k' e => ?_⟩
        have e1 := hm.2.2
        rw [e] at e1
        exact absurd (hc.lt_iff_gt.1 e1) (Nat.not_lt_zero _)
    rcases hcut with ⟨k, e⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hlev k e
    · exact not_cell hl hj hQ.1
    · exact not_cell hl hj hQ.2

end Boundary

end Table

end Billiard3D
