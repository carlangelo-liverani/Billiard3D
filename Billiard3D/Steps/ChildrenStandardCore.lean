module

public import Billiard3D.Steps.CuttingRule
public import Billiard3D.Steps.ChildrenGraphs
public import Billiard3D.Steps.DensityInvariance

/-!
# Pieces, blocks and distortion (for Paper `cor:children-graphs`, `lem:logcos`,
`prop:children-densities`)

It connects the cutting rule (`CuttingRule.lean`) with the description of the pieces used in
`ChildrenGraphs.lean`, and contains the estimate of the density of one child.

* `Table.IsPieces.exists_block`: each piece of Paper `def:cutting-rule` is `F(D_{b,b'}) ∩ Q`, with `F = 𝓕^u_G`
  in the reference chart, `D_{b,b'} ⊂ D_*` a block (`Table.IsBlock`) and `Q` a convex open set bounded by
  at most four lines.
* `Table.IsPieces.Ups_eq_piece`: for a connected component `U` of a piece, `Υ(U)` is the set `Table.piece`
  of `ChildrenGraphs.lean`.
* `Table.logcos_piece`: Paper `lem:logcos`.
* `StdPair.SameOn`: two pairs which differ only by the values of `G` and `ρ` outside `D`.
* `Table.StarStep.log_density_child`: the log-Hölder estimate in the proof of the paper
  `prop:children-densities`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## The squares as intersections of half planes -/

lemma gridSq_eq_halfPlanes (a : E2) (l : ℝ) (m : ℤ × ℤ) :
    ∃ (u : Fin 4 → E2) (r : Fin 4 → ℝ), (∀ j, u j ≠ 0) ∧ gridSq a l m = halfPlanes u r := by
  have hs : ∀ i : Fin 2, (EuclideanSpace.single i (1 : ℝ) : E2) ≠ 0 := fun i h => by
    have := congrArg norm h
    simp at this
  refine ⟨![-EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, -EuclideanSpace.single 1 1,
      EuclideanSpace.single 1 1], ![-(a 0 + m.1 * l), a 0 + (m.1 + 1) * l, -(a 1 + m.2 * l),
      a 1 + (m.2 + 1) * l], fun j => ?_, ?_⟩
  · fin_cases j
    exacts [neg_ne_zero.2 (hs 0), hs 0, neg_ne_zero.2 (hs 1), hs 1]
  · ext ζ
    have e0 : ⟪ζ, (EuclideanSpace.single 0 1 : E2)⟫ = ζ 0 := by
      simp [EuclideanSpace.inner_single_right]
    have e1 : ⟪ζ, (EuclideanSpace.single 1 1 : E2)⟫ = ζ 1 := by
      simp [EuclideanSpace.inner_single_right]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩ j
      fin_cases j
      · show ⟪ζ, -(EuclideanSpace.single 0 1 : E2)⟫ < -(a 0 + m.1 * l)
        rw [inner_neg_right, e0]; linarith
      · show ⟪ζ, (EuclideanSpace.single 0 1 : E2)⟫ < a 0 + (m.1 + 1) * l
        rw [e0]; exact h2
      · show ⟪ζ, -(EuclideanSpace.single 1 1 : E2)⟫ < -(a 1 + m.2 * l)
        rw [inner_neg_right, e1]; linarith
      · show ⟪ζ, (EuclideanSpace.single 1 1 : E2)⟫ < a 1 + (m.2 + 1) * l
        rw [e1]; exact h4
    · intro h
      have h1 : ⟪ζ, -(EuclideanSpace.single 0 1 : E2)⟫ < -(a 0 + m.1 * l) := h 0
      have h2 : ⟪ζ, (EuclideanSpace.single 0 1 : E2)⟫ < a 0 + (m.1 + 1) * l := h 1
      have h3 : ⟪ζ, -(EuclideanSpace.single 1 1 : E2)⟫ < -(a 1 + m.2 * l) := h 2
      have h4 : ⟪ζ, (EuclideanSpace.single 1 1 : E2)⟫ < a 1 + (m.2 + 1) * l := h 3
      rw [inner_neg_right, e0] at h1
      rw [e0] at h2
      rw [inner_neg_right, e1] at h3
      rw [e1] at h4
      exact ⟨⟨by linarith, h2⟩, by linarith, h4⟩

/-! ## Pairs that coincide on their domain -/

/-- The pairs `ℓ`, `ℓ'` have the same domain `D` and the same chart (centre and rotation), and `G = G'`,
`ρ = ρ'` on `D`. They are the same pair: the values of `G`, `ρ` outside `D` have no meaning. -/
structure StdPair.SameOn (ℓ ℓ' : StdPair) : Prop where
  D_eq : ℓ'.D = ℓ.D
  center_eq : ℓ'.center = ℓ.center
  rot_eq : ℓ'.rot = ℓ.rot
  G_eq : EqOn ℓ'.G ℓ.G ℓ.D
  ρ_eq : EqOn ℓ'.ρ ℓ.ρ ℓ.D

namespace StdPair.SameOn

variable {ℓ ℓ' : StdPair} (h : ℓ.SameOn ℓ')
include h

/-- The density on `closure D` is the same; hence all the functionals of the boundary are the same. -/
lemma ρbar_eq : ℓ'.ρbar = ℓ.ρbar := by
  funext x
  rw [ρbar, ρbar, extendFrom, extendFrom, h.D_eq, limUnder, limUnder,
    map_congr (show ℓ'.ρ =ᶠ[𝓝[ℓ.D] x] ℓ.ρ by
      filter_upwards [self_mem_nhdsWithin] with y hy using h.ρ_eq hy)]

lemma bdry_eq : ℓ'.bdry = ℓ.bdry := by rw [bdry, bdry, bdryOn, bdryOn, h.ρbar_eq, h.D_eq]

lemma dirBdry_eq (u : E2) : ℓ'.dirBdry u = ℓ.dirBdry u := by
  rw [dirBdry, dirBdry, dirBdryOn, dirBdryOn, h.ρbar_eq, h.D_eq]

variable (ho : IsOpen ℓ.D)
include ho

lemma phase_eq {ξ : E2} (hξ : ξ ∈ ℓ.D) : ℓ'.phase ξ = ℓ.phase ξ := by
  have e : ℓ'.G =ᶠ[𝓝 ξ] ℓ.G := by filter_upwards [ho.mem_nhds hξ] with y hy using h.G_eq hy
  exact Prod.ext (StdGraph.pos_congr e h.center_eq h.rot_eq) (StdGraph.vel_congr e h.rot_eq)

lemma leaf_eq : ℓ'.leaf = ℓ.leaf := by
  rw [StdGraph.leaf, StdGraph.leaf, h.D_eq]
  exact image_congr fun ξ hξ => h.phase_eq ho hξ

lemma meas_eq : ℓ'.meas = ℓ.meas := by
  have e : (volume.restrict ℓ'.D).withDensity (fun z => ENNReal.ofReal (ℓ'.ρ z)) =
      (volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z) := by
    rw [h.D_eq]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    rw [h.ρ_eq hz]
  rw [meas, meas, e]
  refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using h.phase_eq ho hz

end StdPair.SameOn

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-! ## The pieces are images of blocks -/

/-- A subset of `𝓕^u(D_*)` given by a condition on `Υ(ζ)`. -/
lemma RefStep.sep_image (h : T.RefStep P ℓ t i z Ds ξ₀ R) (p : E2 → Prop) :
    {ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds | p (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)} =
      T.Fu ℓ.toStdGraph t R ξ₀ '' {ξ ∈ Ds | p ξ} := by
  ext ζ
  constructor
  · rintro ⟨hζ, hp⟩
    exact ⟨_, ⟨StarStep.Ups_mem hζ, hp⟩, StarStep.Fu_Ups hζ⟩
  · rintro ⟨ξ, ⟨hξ, hp⟩, rfl⟩
    refine ⟨⟨ξ, hξ, rfl⟩, ?_⟩
    rw [h.Ups_Fu hξ]; exact hp

/-- Paper, proof of `cor:children-graphs`: in all the types, a piece is `F(D_{b,b'}) ∩ Q`, for a convex open
set `Q` bounded by at most four lines and some `b, b'` with `D_{b,b'} ⊂ D_*` (`Table.IsBlock`). Here
`F = 𝓕^u_G` in the reference chart. -/
theorem IsPieces.exists_block (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮)
    (h : T.RefStep P ℓ t i z Ds ξ₀ R) {S : Set E2} (hm : S ∈ 𝒮) :
    ∃ (b b' : EReal) (n : ℕ) (u : Fin n → E2) (r : Fin n → ℝ), n ≤ 4 ∧
      T.IsBlock ℓ.toStdGraph P.δ t i z Ds b b' ∧ (∀ j, u j ≠ 0) ∧
      S = T.Fu ℓ.toStdGraph t R ξ₀ '' slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b' ∩ halfPlanes u r := by
  rcases hS with ⟨hN, hDs, rfl⟩ | ⟨hty, rfl⟩
  · have hpos := 𝒟.layers.pos P.δ_pos
    have hneg : ∀ k, ((-(T.radius i * 𝒟.c k) ^ 2 : ℝ) : EReal) < 0 := fun k => by
      have : 0 < (T.radius i * 𝒟.c k) ^ 2 := by have := T.radius_pos i; have := hpos k; positivity
      exact_mod_cast (by linarith : -(T.radius i * 𝒟.c k) ^ 2 < 0)
    rcases hm with ⟨-, k, m, rfl⟩ | ⟨-, m, rfl⟩
    · obtain ⟨u, r, hu, e⟩ := gridSq_eq_halfPlanes 𝒟.a (l₀ P.δ) m
      refine ⟨((-(T.radius i * 𝒟.c k) ^ 2 : ℝ) : EReal), ((-(T.radius i * 𝒟.c (k + 1)) ^ 2 : ℝ) : EReal),
        4, u, r, le_rfl, hDs ▸ isBlock_Dc hN (hneg _), hu, ?_⟩
      rw [slab_cos_eq (hpos (k + 1)) (hpos k), ← e, ← hDs, ← h.sep_image, inter_comm]
      rfl
    · obtain ⟨u, r, hu, e⟩ := gridSq_eq_halfPlanes 𝒟.a (l₀ P.δ) m
      refine ⟨⊥, ((-(T.radius i * 𝒟.c 0) ^ 2 : ℝ) : EReal), 4, u, r, le_rfl,
        hDs ▸ isBlock_Dc hN (hneg _), hu, ?_⟩
      rw [slab_cos_eq_bot (hpos 0), ← e, ← hDs, ← h.sep_image, inter_comm]
      rfl
  · obtain ⟨-, m, rfl⟩ := hm
    obtain ⟨u, r, hu, e⟩ := gridSq_eq_halfPlanes 𝒟.a (l₀ P.δ) m
    rcases hty with ⟨hN, hDs⟩ | ⟨hFT, hDs⟩
    · refine ⟨0, ⊤, 4, u, r, le_rfl, ?_, hu, ?_⟩
      · subst hDs; exact isBlock_Dm h.st hN
      · rw [← e, inter_comm, hDs]
        congr 2
        ext ξ; simp [slab, Dm]
    · refine ⟨⊥, ⊤, 4, u, r, le_rfl, hDs ▸ isBlock_univ hFT, hu, ?_⟩
      rw [← e, inter_comm, hDs, slab_bot_top]

/-- Let `U` be a connected component of a piece. Then `Υ(U)` is a connected component of
`D_{b,b'} ∩ F⁻¹(Q)`, with `b, b', Q` as in `Table.IsPieces.exists_block`. -/
theorem IsPieces.Ups_eq_piece (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮)
    (h : T.RefStep P ℓ t i z Ds ξ₀ R) {U : Set E2} (hU : U ∈ components 𝒮) :
    ∃ (b b' : EReal) (n : ℕ) (u : Fin n → E2) (r : Fin n → ℝ),
      T.IsBlock ℓ.toStdGraph P.δ t i z Ds b b' ∧ (∀ j, u j ≠ 0) ∧ ∀ ζ ∈ U,
        T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b' ∧
        T.Fu ℓ.toStdGraph t R ξ₀ (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) ∈ halfPlanes u r ∧
        T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U = T.piece ℓ.toStdGraph i z b b' (T.Fu ℓ.toStdGraph t R ξ₀) u r
          (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := by
  obtain ⟨S, hSm, ζ₁, -, rfl⟩ := hU
  obtain ⟨b, b', n, u, r, -, hb, hu, e⟩ := hS.exists_block h hSm
  refine ⟨b, b', n, u, r, hb, hu, fun ζ hζ => ?_⟩
  have hζS : ζ ∈ S := connectedComponentIn_subset _ _ hζ
  rw [connectedComponentIn_eq hζ]
  rw [e] at hζS
  obtain ⟨⟨ξ, hξ, rfl⟩, hQ⟩ := hζS
  have hξD := hb.sub hξ
  rw [h.Ups_Fu hξD]
  refine ⟨hξ, hQ, ?_⟩
  have hdiff := (StarStep.isOpen h.st)
  have hso : IsOpen (slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b') := by
    have hc : ContinuousOn (fun x => ((T.hAt ℓ.toStdGraph i z x : ℝ) : EReal)) ℓ.D :=
      continuous_coe_real_ereal.comp_continuousOn (continuousOn_hAt h.st.gen)
    exact hc.isOpen_inter_preimage h.st.gen.graph.isOpen (isOpen_Ioo (a := b) (b := b'))
  have k := image_component hso (fun x hx => h.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) (hb.sub hx))
    (inv_pos.2 (P.νe_pos P.a_pos))
    (fun x hx y hy => h.expansion_bound (hb.sub hx) (hb.sub hy)) hξ hQ
  rw [e, ← k, image_image]
  have hp : T.piece ℓ.toStdGraph i z b b' (T.Fu ℓ.toStdGraph t R ξ₀) u r ξ ⊆ Ds :=
    piece_subset.trans hb.sub
  show (fun x => _) '' T.piece ℓ.toStdGraph i z b b' (T.Fu ℓ.toStdGraph t R ξ₀) u r ξ = _
  refine (image_congr fun x hx => h.Ups_Fu (hp hx)).trans ?_
  exact image_id' _

/-! ## Paper `lem:logcos` -/

/-- If the points of `D_*` collide, then the values of `cos φ` at two points with images in the same
piece satisfy the hypothesis of `Table.logcos`. -/
lemma IsPieces.cos_cases (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮)
    (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) {S : Set E2}
    (hm : S ∈ 𝒮) {ξ ξ' : E2} (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds)
    (hS1 : T.Fu ℓ.toStdGraph t R ξ₀ ξ ∈ S) (hS2 : T.Fu ℓ.toStdGraph t R ξ₀ ξ' ∈ S) :
    T.TypeT ℓ.toStdGraph P.δ t i z ∨
      (𝒟.c 0 < T.cosAt ℓ.toStdGraph i z ξ ∧ 𝒟.c 0 < T.cosAt ℓ.toStdGraph i z ξ') ∨
      ∃ k, T.cosAt ℓ.toStdGraph i z ξ ∈ Ioo (𝒟.c (k + 1)) (𝒟.c k) ∧
        T.cosAt ℓ.toStdGraph i z ξ' ∈ Ioo (𝒟.c (k + 1)) (𝒟.c k) := by
  have e := h.Ups_Fu hξ
  have e' := h.Ups_Fu hξ'
  rcases hS with ⟨hN, hDs, rfl⟩ | ⟨⟨hN, hDs⟩ | ⟨hFT, hDs⟩, rfl⟩
  · rcases hm with ⟨-, k, m, rfl⟩ | ⟨-, m, rfl⟩
    · refine .inr (.inr ⟨k, ?_, ?_⟩)
      · have k1 := hS1.2.2; simp only [e] at k1; exact k1
      · have k1 := hS2.2.2; simp only [e'] at k1; exact k1
    · refine .inr (.inl ⟨?_, ?_⟩)
      · have k1 := hS1.2.2; simp only [e] at k1; exact k1
      · have k1 := hS2.2.2; simp only [e'] at k1; exact k1
  · subst hDs
    exact absurd ((isBlock_Dm h.st hN).neg hN hcb) (by simp)
  · rcases hFT with hF | hT
    · obtain ⟨x, hx, hc⟩ := hcb
      exact absurd hc (hF x (hDs ▸ hx))
    · exact .inl hT

/-- **Paper `lem:logcos`** Let `δ ≤ T.δsq c a b` (a threshold that depends only on the table and the cone),
let `𝒮` be the family of the pieces of `def:cutting-rule` in `𝓕^u(D_*)` (`Table.IsPieces`, all types, any
data `𝒟 = (c_k, a)`), and let `ξ, ξ' ∈ D_*` have images in the same piece `S`. If the points
of `D_*` collide, then `|ln cos φ(ξ) - ln cos φ(ξ')| ≤ C d^γ`, `d = ‖q(t,ξ)-q(t,ξ')‖`, where `C = c.Clog b`
depends only on the table and on `b` (not on `γ, δ`). -/
theorem logcos_piece (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) {S : Set E2}
    (hm : S ∈ 𝒮) {ξ ξ' : E2} (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds)
    (hS1 : T.Fu ℓ.toStdGraph t R ξ₀ ξ ∈ S) (hS2 : T.Fu ℓ.toStdGraph t R ξ₀ ξ' ∈ S) :
    |Real.log (T.cosAt ℓ.toStdGraph i z ξ) - Real.log (T.cosAt ℓ.toStdGraph i z ξ')| ≤
      P.Clog P.b * ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖ ^ P.γ := by
  obtain ⟨δ', h1, h2⟩ := (pieces_cutting h hδ hS).1.2.2 S hm
  have k := h2 _ hS2 _ hS1
  rw [h.Ups_Fu hξ, h.Ups_Fu hξ'] at k
  exact logcos h.st hcb hξ hξ' rfl (by linarith [P.δ_pos]) 𝒟.layers
    (hS.cos_cases h hcb hm hξ hξ' hS1 hS2)

/-! ## The density of a child -/

/-- The constant `C` of Paper `prop:children-densities`, `𝔞_♭ = C (1+Z)`; it depends only on the table, on
`a, b` and on `γ` (through `ν_*^γ`). -/
def Cdens (T : Table) (c : TableConst) (a b γ : ℝ) : ℝ :=
  (T.Cjac c b + c.Clog b) / (1 - c.νs a ^ γ)

/-- `𝔞_♭ = C (1+Z)` of Paper `prop:children-densities`. -/
def cflat (T : Table) (c : TableConst) (a b Z γ : ℝ) : ℝ := T.Cdens c a b γ * (1 + Z)

section Const

variable {c : TableConst} {a b Z γ : ℝ}

lemma νs_rpow_lt_one (ha : 0 < a) (hγ : 0 < γ) : c.νs a ^ γ < 1 :=
  Real.rpow_lt_one (c.νs_pos ha).le (c.νs_lt_one ha) hγ

lemma Cjac_pos (hb : 0 < b) : 0 < T.Cjac c b := by
  have h1 : 4 + 3 * c.τmax ≤ T.Cfac c b := T.Cfac_ge hb
  have h2 := c.τmax_pos
  have h3 := T.Cgap_nonneg (c := c) hb
  have h4 := T.Creg_nonneg (c := c) hb
  have h5 := inv_pos.2 hb
  unfold Cjac
  exact mul_pos (by linarith) (by linarith)

lemma Clog_nonneg (hb : 0 < b) : 0 ≤ c.Clog b := by
  have := (c.Y_nonneg hb).1
  have := c.κ_pos
  unfold TableConst.Clog
  positivity

lemma Cdens_pos (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) : 0 < T.Cdens c a b γ :=
  div_pos (add_pos_of_pos_of_nonneg (T.Cjac_pos hb) (Clog_nonneg hb))
    (sub_pos.2 (νs_rpow_lt_one ha hγ))

lemma cflat_pos (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hZ : 0 ≤ Z) : 0 < T.cflat c a b Z γ :=
  mul_pos (T.Cdens_pos ha hb hγ) (by linarith)

/-- If `A ≥ 𝔞_♭`, then `ν_*^γ A + (C_1+C_2)(1+Z) ≤ A`. -/
lemma cflat_spec (ha : 0 < a) (hγ : 0 < γ) {A : ℝ} (hA : T.cflat c a b Z γ ≤ A) :
    c.νs a ^ γ * A + (T.Cjac c b + c.Clog b) * (1 + Z) ≤ A := by
  have h1 := sub_pos.2 (νs_rpow_lt_one (c := c) ha hγ)
  rw [cflat, Cdens, div_mul_eq_mul_div, div_le_iff₀ h1] at hA
  linarith

end Const

namespace StarStep

/-- `|det DΥ(F(ξ))| = |det DF(ξ)|⁻¹`, and `det DF(ξ) ≠ 0`. -/
lemma abs_det_Ups (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
    {ξ : E2} (hξ : ξ ∈ Ds) : 0 < |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ∧
      |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ ξ)).det| =
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|⁻¹ := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  have hζ : T.Fu ℓ.toStdGraph t R ξ₀ ξ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds := ⟨ξ, hξ, rfl⟩
  have h1 := ((hY _ hζ).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((h.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) (Ups_mem hζ)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h3 := (h2.comp _ h1).congr_of_eventuallyEq
    (show (fun x => x) =ᶠ[𝓝 (T.Fu ℓ.toStdGraph t R ξ₀ ξ)] _ by
      filter_upwards [hopen.mem_nhds hζ] with x hx using (Fu_Ups hx).symm)
  have h4 := congrArg ContinuousLinearMap.det (h3.unique (hasFDerivAt_id _))
  rw [h.Ups_Fu hξ₀ hR hξ] at h4
  have h5 : (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det *
      (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ ξ)).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans (h4.trans LinearMap.det_id)
  have h6 := congrArg abs h5
  rw [abs_mul, abs_one] at h6
  have h7 : |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ≠ 0 := fun k => by
    rw [k, zero_mul] at h6; exact zero_ne_one h6
  exact ⟨lt_of_le_of_ne (abs_nonneg _) h7.symm, eq_inv_of_mul_eq_one_right h6⟩

/-- The estimate in the proof of Paper `prop:children-densities`. Let `V ⊂ D_*` be open, `ξ₀ ∈ V`, and let
`ρ_U` be the density of the child on `V` (`Table.childOn`), in the chart based at `ξ₀`. For `ξ, ξ' ∈ V`
with `d = ‖q(t,ξ)-q(t,ξ')‖ ≤ 1`, if `ln cos φ` varies at most by `C₂ d^γ` (when the points of `D_*`
collide), then `ln ρ_U` varies, between the images of `ξ, ξ'`, at most by
`(ν_*^γ 𝔞(ℓ) + (C₁ + C₂)(1+Z)) d^γ`, with `C₁` the constant of `lem:jacobian`. -/
theorem log_density_child (h : T.StarStep P ℓ t i z Ds) {V : Set E2} (hV : IsOpen V) (hVD : V ⊆ Ds)
    (hξ₀ : ξ₀ ∈ V) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {ξ ξ' : E2} (hξ : ξ ∈ V) (hξ' : ξ' ∈ V)
    {d : ℝ} (hd : d = ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖) (hd1 : d ≤ 1) {C₂ : ℝ}
    (hC₂ : 0 ≤ C₂) (hcos : (∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) →
      |Real.log (T.cosAt ℓ.toStdGraph i z ξ) - Real.log (T.cosAt ℓ.toStdGraph i z ξ')| ≤
        C₂ * d ^ P.γ) :
    |Real.log ((T.childOn t R ξ₀ V ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ ξ)) -
      Real.log ((T.childOn t R ξ₀ V ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ ξ'))| ≤
      (P.νs P.a ^ P.γ * P.lc ℓ + (T.Cjac P.toTableConst P.b + C₂) * (1 + P.Z)) * d ^ P.γ := by
  have hD := hVD hξ₀
  have hp := h.massOn_pos hV hVD hξ₀
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hdγ := Real.rpow_nonneg hd0 P.γ
  have hZ := P.Z_pos
  -- `ln ρ_U = - ln p + ln ρ - ln |det DF|`
  have key : ∀ x ∈ V, Real.log ((T.childOn t R ξ₀ V ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ x)) =
      -Real.log (massOn ℓ V) + (Real.log (ℓ.ρ x) -
        Real.log |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|) := fun x hx => by
    obtain ⟨p1, p2⟩ := h.abs_det_Ups hD hR (hVD hx)
    have e : (T.childOn t R ξ₀ V ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ x) = (massOn ℓ V)⁻¹ *
        (ℓ.ρ x * |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|⁻¹) := by
      show (massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ V ℓ).ρ _ = _
      rw [h.ρ_eq hV hVD hξ₀ hR ⟨x, hx, rfl⟩]
      show _ * (ℓ.ρ _ * _) = _
      rw [h.Ups_Fu hD hR (hVD hx), p2]
    have hρ := h.gen.ρ_pos x (h.subset (hVD hx))
    rw [e, Real.log_mul (inv_pos.2 hp).ne' (mul_pos hρ (inv_pos.2 p1)).ne', Real.log_inv,
      Real.log_mul hρ.ne' (inv_pos.2 p1).ne', Real.log_inv]
    ring
  -- the first factor
  have k1 : |Real.log (ℓ.ρ ξ) - Real.log (ℓ.ρ ξ')| ≤ P.νs P.a ^ P.γ * P.lc ℓ * d ^ P.γ := by
    refine (h.gen.abs_log_sub_le (h.subset (hVD hξ)) (h.subset (hVD hξ'))).trans ?_
    obtain ⟨⟨n0, -⟩, n2⟩ := separation_star h.const h.gen h.small₀ h.step h.star
    have k := Real.rpow_le_rpow (norm_nonneg _) (n2 ξ' (hVD hξ') ξ (hVD hξ)) P.γ_pos.le
    rw [Real.mul_rpow n0.le (norm_nonneg _), ← hd] at k
    refine (mul_le_mul_of_nonneg_left k (Params.IsGenStdPair.lc_nonneg P ℓ)).trans (le_of_eq ?_)
    ring
  -- the second factor
  have k2 : |Real.log (|(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|) -
      Real.log (|(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ').det|)| ≤
      (T.Cjac P.toTableConst P.b + C₂) * (1 + P.Z) * d ^ P.γ := by
    have hC : 0 ≤ C₂ * P.Z * d ^ P.γ := by positivity
    by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
    · have j := ((h.chartStep hD hR).jacobian (hVD hξ) (hVD hξ') hd hd1 (.inl ⟨hcb, rfl⟩)).2
      have c1 := (h.colPt_all hcb ξ (hVD hξ)).cos_pos
      have c2 := (h.colPt_all hcb ξ' (hVD hξ')).cos_pos
      have e1 := (h.abs_det_Ups hD hR (hVD hξ)).1
      have e2 := (h.abs_det_Ups hD hR (hVD hξ')).1
      rw [Real.log_mul c1.ne' e1.ne', Real.log_mul c2.ne' e2.ne'] at j
      have k := hcos hcb
      rw [abs_le] at j k ⊢
      constructor <;> linarith [j.1, j.2, k.1, k.2]
    · have hno : ∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t := fun x hx hc => hcb ⟨x, hx, hc⟩
      have j := ((h.chartStep hD hR).jacobian (hVD hξ) (hVD hξ') hd hd1 (.inr ⟨hno, rfl⟩)).2
      refine j.trans ?_
      have : 0 ≤ C₂ * d ^ P.γ := by positivity
      linarith
  rw [key ξ hξ, key ξ' hξ']
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

end StarStep

end Table

end Billiard3D
