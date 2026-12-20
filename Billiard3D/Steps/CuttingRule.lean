module

public import Billiard3D.Steps.CuttingGrid
public import Billiard3D.Steps.RefChart
public import Billiard3D.Steps.ChildPair
public import Billiard3D.Steps.Layers
public import Billiard3D.Steps.TangencyCut
public import Billiard3D.StandardPairs.StandardFamily

/-!
# The cutting rule (Paper `def:cutting-rule`)

* `Table.CutData T P`: the data of the cutting rule: the layers `c_k` (`IsLayerSeq`) and the offset `a`
  of the straight grid.
* `Table.δsq`: the threshold for `δ`; it depends only on the table, `a` and `b`.
* `Table.IsPieces`: `𝒮` is the family of the pieces contained in `𝓕^u(D_*)`.
* `Table.pieces_cutting`: the pieces are countably many, open, pairwise disjoint, they cover
  `𝓕^u(D_*)` up to a null set; the positions in a piece have distance at most `δ' < δ`.
* `Table.Charts`, `Table.sideColl`: the base points `ζ_U ∈ U` and the collection `{(p_U, ℓ_U)}` over the
  connected components `U` of the pieces.
* `Table.exists_cutData`, `Table.exists_isPieces`, `Table.exists_charts`: all these data exist.
* `Table.sideColl_props`, `Table.sideColl_meas`, `Table.cutting_meas_FT`, `Table.cutting_meas_N`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- The threshold for `δ` in the cutting rule: the reference chart (`δref`), the geometry near tangency
(`δtg`) and `2 (1 + C_ref) δ^{1/2} ≤ 1`, which gives the size of the pieces. -/
def δsq (T : Table) (c : TableConst) (a b : ℝ) : ℝ :=
  min (T.δref c a b) (min (T.δtg c b) ((2 * (1 + T.Cref c b))⁻¹ ^ 2))

lemma δsq_pos {T : Table} {c : TableConst} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < T.δsq c a b := by
  have := T.Cref_nonneg (c := c) hb
  exact lt_min (T.δref_pos ha hb) (lt_min (T.δtg_pos hb) (by positivity))

lemma δsq_le_ref {T : Table} {c : TableConst} {a b : ℝ} : T.δsq c a b ≤ T.δref c a b := min_le_left _ _

/-- `C_ref δ^{1/2} ≤ 1/2`. -/
lemma small_sq' {T : Table} {P : Params} (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b) :
    T.Cref P.toTableConst P.b * √P.δ ≤ 1 / 2 := by
  have h1 := T.Cref_nonneg (c := P.toTableConst) P.b_pos
  have h0 : 0 < 2 * (1 + T.Cref P.toTableConst P.b) := by positivity
  have h2 := Real.sqrt_le_sqrt (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.sqrt_sq (inv_pos.2 h0).le] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  rw [mul_inv_cancel₀ h0.ne'] at h3
  linarith [Real.sqrt_nonneg P.δ]

/-- The side `l₀ = δ/(2√2)` of the squares of the straight grid. -/
def l₀ (δ : ℝ) : ℝ := δ / (2 * √2)

lemma l₀_pos {δ : ℝ} (hδ : 0 < δ) : 0 < l₀ δ := by unfold l₀; positivity

lemma sqrt_two_mul_l₀ (δ : ℝ) : √2 * l₀ δ = δ / 2 := by
  have : √2 ≠ 0 := by positivity
  unfold l₀
  field_simp

/-- The data of the cutting rule of Paper `sec:tang_boundary`: the sequence `c_k` of `eq:layers` and the offset
`a ∈ [0,l₀)²` of the straight grid. -/
structure CutData (T : Table) (P : Params) where
  /-- the layers `c_k` -/
  c : ℕ → ℝ
  /-- the offset of the straight grid -/
  a : E2
  layers : IsLayerSeq P.γ P.δ c
  ha : ∀ i, a i ∈ Ico 0 (l₀ P.δ)

/-- **Paper `def:cutting-rule` (part 1 of 5: the definition of the pieces)** The pieces contained in `𝓕^u(D_*)`,
in the reference chart based at `ξ₀` with rotation `R`. On the side `D_* = D_c` of a step of type N:
`Q ∩ 𝕃_k`, `k ≥ -1`, with `𝕃_k` the layers of `c(ζ) = cos φ(Υ(ζ))`. On the side `D_* = D_f` of a step of type N:
`Q ∩ D'_f`. For a step of type F or T, `D_* = D`: `Q ∩ J`. Here `Q` is a square of the straight grid, and only
nonempty sets are kept. -/
def IsPieces (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds : Set E2)
    (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒟 : T.CutData P) (𝒮 : Set (Set E2)) : Prop :=
  (T.TypeN ℓ.toStdGraph P.δ t i z ∧ Ds = T.Dc ℓ.toStdGraph i z ∧
    𝒮 = tangPieces (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
      (fun ζ => T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) 𝒟.c 𝒟.a (l₀ P.δ)) ∨
  ((T.TypeN ℓ.toStdGraph P.δ t i z ∧ Ds = T.Dm ℓ.toStdGraph i z ∨
      (T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z) ∧ Ds = ℓ.D) ∧
    𝒮 = straightPieces 𝒟.a (l₀ P.δ) (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds))

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

lemma continuousOn_cosAt (hℓ : P.IsGenStdPairOf T ℓ) : ContinuousOn (T.cosAt ℓ.toStdGraph i z) ℓ.D :=
  ((continuousOn_hAt hℓ).neg.sqrt).const_mul (T.radius i)⁻¹

namespace RefStep

variable (h : T.RefStep P ℓ t i z Ds ξ₀ R)
include h

/-- The level curves `{c(ζ) = b}` in the image of `D_c` are Lebesgue null. -/
lemma volume_cos_level (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hδ : P.δ ≤ T.δtg P.toTableConst P.b)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) (b : ℝ) :
    volume {ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds |
      T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) = b} = 0 := by
  have hnt := ((types h.st.const h.st.gen h.st.small₀ h.st.step).2 hN).1
  have h0 : volume (T.Strata ℓ.toStdGraph i z (-(T.radius i * b) ^ 2) ∩ Ds) = 0 :=
    measure_mono_null inter_subset_left
      ((singularity h.st.const h.st.gen hnt hδ).2.1.2.2.2 _).curveCovered.volume_eq_zero
  have hd : DifferentiableOn ℝ (T.Fu ℓ.toStdGraph t R ξ₀)
      (T.Strata ℓ.toStdGraph i z (-(T.radius i * b) ^ 2) ∩ Ds) := fun x hx =>
    ((h.st.contDiffAt_Fu hx.2).differentiableAt one_ne_zero).differentiableWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd h0)
  rintro ζ ⟨hζ, hb⟩
  have hm := StarStep.Ups_mem hζ
  refine ⟨_, ⟨⟨h.st.subset hm, ?_⟩, hm⟩, StarStep.Fu_Ups hζ⟩
  have hneg : T.hAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) < 0 := by
    rw [hDs] at hm ⊢; exact hm.2
  rw [← hb, cosAt, mul_tanCos (T.radius_pos i), Real.sq_sqrt (neg_nonneg.2 (show tanH _ _ _ ≤ 0 from hneg.le)),
    neg_neg]
  rfl

/-- **Paper `txt:5.4` (part 5 of 5: the size of the squares of the grid)** Positions in a
subset of a square of the straight grid: the diagonal is `δ/2` and, by `eq:proj`,
the distance of the positions is at most `2δ/3`. -/
lemma straight_size (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b) {a ζ ζ' : E2} {m : ℤ × ℤ}
    (hζ : ζ ∈ gridSq a (l₀ P.δ) m ∩ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hζ' : ζ' ∈ gridSq a (l₀ P.δ) m ∩ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ‖T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ') -
      T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)‖ ≤ 2 / 3 * P.δ := by
  have k1 := h.chartStep.proj_bound (StarStep.Ups_mem hζ.2) (StarStep.Ups_mem hζ'.2)
  rw [StarStep.Fu_Ups hζ.2, StarStep.Fu_Ups hζ'.2] at k1
  have k2 := (norm_sub_le_of_mem_gridSq hζ.1 hζ'.1).trans_eq (sqrt_two_mul_l₀ _)
  have k3 := small_sq' hδ
  have k4 : T.Cref P.toTableConst P.b ^ 2 * P.δ ≤ 1 / 4 := by
    have e0 : 0 ≤ T.Cref P.toTableConst P.b * √P.δ :=
      mul_nonneg (T.Cref_nonneg P.b_pos) (Real.sqrt_nonneg _)
    have : (T.Cref P.toTableConst P.b * √P.δ) ^ 2 = T.Cref P.toTableConst P.b ^ 2 * P.δ := by
      rw [mul_pow, Real.sq_sqrt P.δ_pos.le]
    nlinarith
  have k5 : 3 / 4 ≤ (1 - T.Cref P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have k6 := mul_le_mul_of_nonneg_right k5 (norm_nonneg
    (T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ') -
      T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)))
  linarith

end RefStep

/-- **Paper `def:cutting-rule` (part 2 of 5: the pieces are countably many, nonempty, open, pairwise
disjoint, and cover the image up to a null set; their size)** Let `δ ≤ T.δsq c a b` (a threshold that
depends only on the table and the cone) and let `𝒮` be the family of the pieces in `J_* = 𝓕^u(D_*)`.
Then `𝒮` is countable, its elements are nonempty open pairwise disjoint subsets of `J_*` that cover
`J_*` up to a Lebesgue null set and, for each piece `S`, there is `δ' < δ` such that
`‖q(t,Υ(ζ')) - q(t,Υ(ζ))‖ ≤ δ'` for all `ζ, ζ' ∈ S`. The same holds for the connected components of the
pieces. -/
theorem pieces_cutting (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) :
    (IsCutting (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) 𝒮 ∧ 𝒮.Countable ∧
      ∀ S ∈ 𝒮, ∃ δ' < P.δ, ∀ ζ ∈ S, ∀ ζ' ∈ S,
        ‖T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ') -
          T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)‖ ≤ δ') ∧
    (IsCutting (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) (components 𝒮) ∧ (components 𝒮).Countable ∧
      ∀ U ∈ components 𝒮, IsConnected U ∧ ∃ δ' < P.δ, ∀ ζ ∈ U, ∀ ζ' ∈ U,
        ‖T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ') -
          T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)‖ ≤ δ') := by
  have hδ0 := P.δ_pos
  have hl := l₀_pos hδ0
  have hopen := h.diffeo.2.1
  have key : IsCutting (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) 𝒮 ∧
      ∀ S ∈ 𝒮, ∃ δ' < P.δ, ∀ ζ ∈ S, ∀ ζ' ∈ S,
        ‖T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ') -
          T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)‖ ≤ δ' := by
    rcases hS with ⟨hN, hDs, rfl⟩ | ⟨-, rfl⟩
    · have hL := 𝒟.layers
      have hcont : ContinuousOn (fun ζ => T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))
          (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :=
        (continuousOn_cosAt h.st.gen).comp
          (fun ζ hζ => (h.diffeo.2.2 ζ hζ).continuousAt.continuousWithinAt)
          fun ζ hζ => h.st.subset (StarStep.Ups_mem hζ)
      have hlim : Tendsto 𝒟.c atTop (𝓝 0) := by
        obtain ⟨C, -, hs⟩ := sum_layers P.γ_pos P.γ_lt
        exact ((hs P.δ hδ0 (by linarith [h.st.const.two_δ_le i])).2 𝒟.c hL).2.1
      refine ⟨isCutting_tang hopen hcont (fun ζ hζ => (colPt h.st.const h.st.gen h.st.small₀
          h.st.step hN.1 (hDs ▸ StarStep.Ups_mem hζ)).cos_pos) hL.strictAnti hlim
        (fun k => h.volume_cos_level hN (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) hDs _)
        𝒟.a hl, ?_⟩
      rintro S (⟨-, k, m, rfl⟩ | ⟨-, m, rfl⟩) <;>
      exact ⟨2 / 3 * P.δ, by linarith, fun ζ hζ ζ' hζ' =>
        h.straight_size hδ ⟨hζ.1, hζ.2.1⟩ ⟨hζ'.1, hζ'.2.1⟩⟩
    · refine ⟨isCutting_straight hopen hl _, ?_⟩
      rintro S ⟨-, m, rfl⟩
      exact ⟨2 / 3 * P.δ, by linarith, fun ζ hζ ζ' hζ' => h.straight_size hδ hζ hζ'⟩
  obtain ⟨k1, k2⟩ := key
  refine ⟨⟨k1, k1.countable, k2⟩, k1.components, k1.components.countable, fun U hU => ?_⟩
  obtain ⟨hc, S, hS', hsub⟩ := isConnected_of_mem_components hU
  obtain ⟨δ', h1, h2⟩ := k2 S hS'
  exact ⟨hc, δ', h1, fun ζ hζ ζ' hζ' => h2 ζ (hsub hζ) ζ' (hsub hζ')⟩

/-! ## The collection of the children -/

namespace RefStep

variable (h : T.RefStep P ℓ t i z Ds ξ₀ R) {U : Set E2}
include h

lemma Ups_image_eq (hU : U ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U = Ds ∩ T.Fu ℓ.toStdGraph t R ξ₀ ⁻¹' U := by
  ext ξ
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨StarStep.Ups_mem (hU hζ), ?_⟩
    rw [mem_preimage, StarStep.Fu_Ups (hU hζ)]; exact hζ
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, h.Ups_Fu h1⟩

lemma isOpen_Ups_image (hU : U ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) (ho : IsOpen U) :
    IsOpen (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) := by
  rw [h.Ups_image_eq hU]
  exact ContinuousOn.isOpen_inter_preimage
    (fun x hx => (h.st.contDiffAt_Fu hx).continuousAt.continuousWithinAt) h.st.isOpen ho

/-- If `𝒰` covers `𝓕^u(D_*)` up to a null set, then the sets `Υ(U)` cover `D_*` up to a null set. -/
lemma volume_Ups {𝒰 : Set (Set E2)} (hc : IsCutting (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) 𝒰) :
    volume (Ds \ ⋃ U : 𝒰, T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) = 0 := by
  have hd : DifferentiableOn ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds \ ⋃₀ 𝒰) := fun x hx =>
    ((h.diffeo.2.2 x hx.1).differentiableAt one_ne_zero).differentiableWithinAt
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hc.null)
  rintro ξ ⟨h1, h2⟩
  refine ⟨_, ⟨⟨ξ, h1, rfl⟩, ?_⟩, h.Ups_Fu h1⟩
  rintro ⟨U, hU, hm⟩
  exact h2 (mem_iUnion.2 ⟨⟨U, hU⟩, _, hm, h.Ups_Fu h1⟩)

end RefStep

variable (T) in
/-- The choice, for each connected component `U` of the pieces, of a point `ζ_U ∈ U` and of a rotation
`R_U` with `R_U e₃ = p(t,Υ(ζ_U))`: the chart based at `ξ_U = Υ(ζ_U)`. -/
structure Charts (ℓ : StdPair) (t : ℝ) (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒮 : Set (Set E2)) where
  /-- the point `ζ_U` -/
  base : components 𝒮 → E2
  /-- the rotation `R_U` -/
  rot : components 𝒮 → (E3 ≃ₗᵢ[ℝ] E3)
  base_mem : ∀ U : components 𝒮, base U ∈ (U : Set E2)
  rot_eq : ∀ U : components 𝒮, rot U e3 = T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds (base U))

/-- A check of the definitions, not used in the proofs. The data of the cutting rule exist. -/
lemma exists_cutData (T : Table) (P : Params) : Nonempty (T.CutData P) := by
  obtain ⟨c, hc, -⟩ := existsUnique_isLayerSeq (γ := P.γ) (δ := P.δ) (by linarith [P.γ_lt]) P.δ_pos
  exact ⟨{ c := c, a := 0, layers := hc, ha := fun _ => ⟨le_rfl, l₀_pos P.δ_pos⟩ }⟩

/-- A check of the definitions, not used in the proofs. For each admissible step and each choice of the data, the family of the pieces exists. -/
theorem exists_isPieces (h : T.StarStep P ℓ t i z Ds) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3)
    (𝒟 : T.CutData P) : ∃ 𝒮, T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮 := by
  rcases h.star with ⟨hN, rfl | rfl⟩ | h1
  · exact ⟨_, Or.inl ⟨hN, rfl, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨Or.inl ⟨hN, rfl⟩, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨Or.inr h1, rfl⟩⟩

/-- A choice of the charts exists. -/
theorem exists_charts (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) : Nonempty (T.Charts ℓ t Ds ξ₀ R 𝒮) := by
  have hc := (pieces_cutting h hδ hS).2.1
  choose x hx using fun U : components 𝒮 => hc.nonempty U U.2
  have hR : ∀ U : components 𝒮, ∃ Q : E3 ≃ₗᵢ[ℝ] E3,
      Q e3 = T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds (x U)) := fun U =>
    exists_rot (norm_flow_snd (h.st.gen.mem_Omega h.st.step.not_colNow
      (h.st.subset (StarStep.Ups_mem (hc.subset U U.2 (hx U))))) h.st.t_nonneg)
  choose Q hQ using hR
  exact ⟨⟨x, Q, hx, hQ⟩⟩

section Coll

variable (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
  (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)

include h hδ hS in
/-- The sets `Υ(U)`, `U` a connected component of a piece. -/
lemma Ups_component (U : components 𝒮) : IsOpen (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) ∧
    T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U ⊆ Ds ∧ IsConnected (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) := by
  have hc := (pieces_cutting h hδ hS).2
  have hU := hc.1.subset U U.2
  refine ⟨h.isOpen_Ups_image hU (hc.1.isOpen U U.2), ?_, (hc.2.2 U U.2).1.image _ fun ζ hζ =>
    (h.diffeo.2.2 ζ (hU hζ)).continuousAt.continuousWithinAt⟩
  rw [h.Ups_image_eq hU]; exact inter_subset_left

/-- The part of `Φ_t ℓ = {(p_U, ℓ_U)}` given by the pieces in `𝓕^u(D_*)`: `U` runs over the connected
components of the pieces, `p_U = ∫_{Υ(U)} ρ` and `ℓ_U = ((U,G_U), p_U⁻¹ρ_U)` is written in the chart
based at `Υ(ζ_U)`. -/
def sideColl : Coll where
  ι := components 𝒮
  countable := (pieces_cutting h hδ hS).2.2.1.to_subtype
  p := fun U => massOn ℓ (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
  pair := fun U => T.childOn t (ch.rot U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U))
    (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) ℓ
  p_pos := fun U => h.st.massOn_pos (Ups_component h hδ hS U).1 (Ups_component h hδ hS U).2.1
    (mem_image_of_mem _ (ch.base_mem U))

/-- **Paper `def:cutting-rule` (part 3 of 5: the pairs `ℓ_U`; they are children of `ℓ`)** For each connected
component `U` of a piece, `p_U = ∫_{Υ(U)} ρ` and `ℓ_U` has an open connected domain containing `0`,
`G_U ∈ 𝒞²`, `G_U(0) = 0`, `∇G_U(0) = 0`; its leaf is `𝔾_1(U) = Φ_t(𝔾(Υ(U)))`, with `𝔾_1` the image graph
in the reference chart; its density is positive with integral one; `ℓ_U` is a child of `ℓ`; and the size
condition of `eq:sp_manif` holds: `sup ‖𝐆_U - q_{G_U}‖ < δ`. (The other properties of a standard pair
are not claimed here.) -/
theorem sideColl_props (U : components 𝒮) {ℓ' : StdPair} (hℓ' : ℓ' = (sideColl h hδ hS ch).pair U) :
    (sideColl h hδ hS ch).p U = ∫ ξ in T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U, ℓ.ρ ξ ∧
    (IsOpen ℓ'.D ∧ IsConnected ℓ'.D ∧ 0 ∈ ℓ'.D) ∧
    ((∀ ζ ∈ ℓ'.D, ContDiffAt ℝ 2 ℓ'.G ζ) ∧ ℓ'.G 0 = 0 ∧ ∇ ℓ'.G 0 = 0) ∧
    (ℓ'.leaf = T.flow t '' (ℓ.phase '' (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)) ∧
      ℓ'.leaf = (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).phase '' U) ∧
    ((∀ ζ ∈ ℓ'.D, 0 < ℓ'.ρ ζ) ∧ ∫ ζ in ℓ'.D, ℓ'.ρ ζ = 1) ∧ T.IsChild P ℓ t ℓ' ∧
    ∃ δ' < P.δ, ∀ ζ ∈ ℓ'.D, ‖ℓ'.pos ζ - ℓ'.center‖ ≤ δ' ∧ ∀ ζ' ∈ ℓ'.D, ‖ℓ'.pos ζ' - ℓ'.pos ζ‖ ≤ δ' := by
  obtain ⟨o, s, c⟩ := Ups_component h hδ hS U
  have hc := (pieces_cutting h hδ hS).2
  have hU := hc.1.subset U U.2
  have hb : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U :=
    mem_image_of_mem _ (ch.base_mem U)
  obtain ⟨⟨-, k2, k3, k4⟩, k5, k6, k7, k8, k9, k10⟩ :=
    h.st.childOn_props o s hb (ch.rot_eq U) (hℓ'.trans rfl)
  have himg : T.flow t '' (ℓ.phase '' (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)) =
      (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).phase '' U := by
    rw [image_image, image_image]
    exact image_congr fun ζ hζ => (h.imGraph_phase (hU hζ)).symm
  obtain ⟨-, δ', hδ', hd⟩ := hc.2.2 U U.2
  -- the positions of `ℓ_U` are positions `q(t,Υ(ζ))`, `ζ ∈ U`
  have hpos : ∀ ζ ∈ ℓ'.D, ∃ x ∈ (U : Set E2),
      ℓ'.pos ζ = T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x) := fun ζ hζ => by
    have hm : ℓ'.phase ζ ∈ ℓ'.leaf := ⟨ζ, hζ, rfl⟩
    rw [k7] at hm
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, e⟩ := hm
    exact ⟨x, hx, (congrArg Prod.fst e).symm⟩
  have hcen : ℓ'.center = T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) := by
    rw [hℓ']; rfl
  refine ⟨rfl, ⟨k2, k4 c, k3⟩, k5, ⟨k7, k7.trans himg⟩, ⟨k8, k9⟩, k10, δ', hδ', fun ζ hζ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := hpos ζ hζ
    rw [e, hcen]
    exact hd _ (ch.base_mem U) _ hx
  · intro ζ' hζ'
    obtain ⟨x, hx, e⟩ := hpos ζ hζ
    obtain ⟨x', hx', e'⟩ := hpos ζ' hζ'
    rw [e, e']
    exact hd _ hx _ hx'

/-- The decomposition of the image measure on one side: `(Φ_t)_*(μ_ℓ|_{𝔾(D_*)}) = ∑_U p_U μ_{ℓ_U}`. -/
theorem sideColl_meas : (sideColl h hδ hS ch).meas =
    Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) := by
  have hc := (pieces_cutting h hδ hS).2
  have : Countable (components 𝒮) := hc.2.1.to_subtype
  refine (h.st.meas_decomp (fun U => (Ups_component h hδ hS U).1)
    (fun U => (Ups_component h hδ hS U).2.1) (fun U U' hne => ?_) (h.volume_Ups hc.1)
    (fun U => mem_image_of_mem _ (ch.base_mem U)) ch.rot_eq).symm
  refine disjoint_left.2 ?_
  rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', e⟩
  have h1 := hc.1.subset U U.2 hζ
  have h2 := hc.1.subset U' U'.2 hζ'
  have e1 : ζ' = ζ := by rw [← StarStep.Fu_Ups h1, ← StarStep.Fu_Ups h2, e]
  subst e1
  exact disjoint_left.1 (hc.1.disjoint U.2 U'.2 fun e => hne (Subtype.ext e)) hζ hζ'

end Coll

/-- **Paper `def:cutting-rule` (part 4 of 5: `(Φ_t)_*μ_ℓ = ∑_U p_U μ_{ℓ_U}`, steps of type F or T)** -/
theorem cutting_meas_FT (h : T.RefStep P ℓ t i z ℓ.D ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (hS : T.IsPieces P ℓ t i z ℓ.D ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t ℓ.D ξ₀ R 𝒮) :
    (sideColl h hδ hS ch).meas = Measure.map (T.flow t) ℓ.meas := by
  rw [sideColl_meas, h.st.meas_restrict_D]

/-- In a step of type N, `μ_ℓ` is the sum of its restrictions to `𝔾(D_c)` and to `𝔾(D_f)`. -/
lemma meas_split (hc : T.StarStep P ℓ t i z (T.Dc ℓ.toStdGraph i z))
    (hm : T.StarStep P ℓ t i z (T.Dm ℓ.toStdGraph i z)) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) :
    ℓ.meas = ℓ.meas.restrict (ℓ.phase '' T.Dc ℓ.toStdGraph i z) +
      ℓ.meas.restrict (ℓ.phase '' T.Dm ℓ.toStdGraph i z) := by
  have hnt := ((types hc.const hc.gen hc.small₀ hc.step).2 hN).1
  have h0 := (volume_S₀ hc.const hc.gen hnt hδ).1
  have hD : MeasurableSet ℓ.D := hc.gen.graph.isOpen.measurableSet
  have e := meas_restrict_iUnion hc.gen hD subset_rfl
    (V := fun b : Bool => cond b (T.Dc ℓ.toStdGraph i z) (T.Dm ℓ.toStdGraph i z))
    (by rintro (_ | _); exacts [hm.isOpen, hc.isOpen])
    (by rintro (_ | _); exacts [hm.subset, hc.subset])
    (measure_mono_null (fun ξ hξ => ?_) h0)
  · have e2 : ℓ.meas.restrict (ℓ.phase '' ℓ.D) = ℓ.meas := by
      have hc1 : ContinuousOn ℓ.phase ℓ.D := hc.gen.graph.continuousOn_phase.mono subset_closure
      have hm1 : MeasurableSet (ℓ.phase '' ℓ.D) :=
        hD.image_of_continuousOn_injOn hc1 ℓ.phase_injective.injOn
      rw [StdPair.meas, Measure.restrict_map_of_aemeasurable hc.gen.aemeasurable_phase hm1,
        ℓ.phase_injective.preimage_image, restrict_withDensity hD, Measure.restrict_restrict hD,
        inter_self]
    rw [e2] at e
    conv_lhs => rw [e]
    have e3 : (⋃ b : Bool, ℓ.phase '' cond b (T.Dc ℓ.toStdGraph i z) (T.Dm ℓ.toStdGraph i z)) =
        ℓ.phase '' T.Dc ℓ.toStdGraph i z ∪ ℓ.phase '' T.Dm ℓ.toStdGraph i z := by
      rw [union_eq_iUnion]
      exact iUnion_congr fun b => by cases b <;> rfl
    rw [e3]
    refine Measure.restrict_union ((disjoint_image_iff ℓ.phase_injective).2 ?_) ?_
    · exact disjoint_left.2 fun x h1 h2 => lt_asymm h1.2 h2.2
    · exact hm.isOpen.measurableSet.image_of_continuousOn_injOn hm.continuousOn_phase
        ℓ.phase_injective.injOn
  · refine ⟨hξ.1, ?_⟩
    have h1 : ∀ b : Bool, ξ ∉ cond b (T.Dc ℓ.toStdGraph i z) (T.Dm ℓ.toStdGraph i z) := fun b hb =>
      hξ.2 (mem_iUnion.2 ⟨b, hb⟩)
    exact le_antisymm (not_lt.1 fun k => h1 false ⟨hξ.1, k⟩) (not_lt.1 fun k => h1 true ⟨hξ.1, k⟩)

/-- The measure of a union of two collections. -/
lemma meas_union (𝒢 𝒢' : Coll) : (𝒢.union 𝒢').meas = 𝒢.meas + 𝒢'.meas := by
  ext s hs
  have e : ∀ 𝒢' : Coll, 𝒢'.meas s = 𝒢'.sum fun ℓ => ℓ.meas s := fun 𝒢' => by
    rw [Coll.meas, Measure.sum_apply _ hs]; rfl
  rw [add_apply, e, e, e, Coll.sum_union]

/-- **Paper `def:cutting-rule` (part 5 of 5: `(Φ_t)_*μ_ℓ = ∑_U p_U μ_{ℓ_U}`, steps of type N)** The collection
`Φ_t ℓ` is the union of the two collections of the children coming from `D_c` and from `D_f`. The two
sides are cut with the same data `𝒟`, in the same reference chart; each has its own inverse `Υ`. -/
theorem cutting_meas_N {𝒮c 𝒮m : Set (Set E2)} (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hc : T.RefStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R)
    (hm : T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R)
    (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
    (hSc : T.IsPieces P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮c)
    (hSm : T.IsPieces P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮m)
    (chc : T.Charts ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮c)
    (chm : T.Charts ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮m) :
    ((sideColl hc hδ hSc chc).union (sideColl hm hδ hSm chm)).meas =
      Measure.map (T.flow t) ℓ.meas := by
  have e := meas_split hc.st hm.st hN (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a1 := hc.st.aemeasurable_flow
  have a2 := hm.st.aemeasurable_flow
  rw [meas_union, sideColl_meas, sideColl_meas]
  conv_rhs => rw [e]
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (a1.add_measure a2) hs, add_apply, add_apply,
    Measure.map_apply_of_aemeasurable a1 hs, Measure.map_apply_of_aemeasurable a2 hs]

end Table

end Billiard3D

end
