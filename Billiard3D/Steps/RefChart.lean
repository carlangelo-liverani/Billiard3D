module

public import Billiard3D.Setting.TangencyGeometry
public import Billiard3D.Steps.CollisionPoint
public import Billiard3D.Steps.ImageGraph

/-!
# The reference chart (Paper `sec:tang_boundary`, first paragraph)

The results of Paper `sec:graph` (`ImageGraph.lean`) are for a chart based at a point of `D_*`. The
reference chart of Paper `sec:tang_boundary` is based at `0 ∈ D`, which in a step of type N may belong
to `D_c`, to `D_f` or to `{h = 0}`, whatever `D_*` is. Here the base point `ξ₀` is any point of `D`.

* `Table.Cref`, `Table.δref`: the constant and the threshold; they depend only on the table, `a`, `b`.
* `Table.norm_imVel_sub_le_ref`: in type N, `‖p(t,ξ) - p(t,ξ₀)‖ ≤ C δ^{1/2}` for all `ξ, ξ₀ ∈ D`.
* `Table.RefStep P ℓ t i z Ds ξ₀ R`: the hypotheses: `Table.StarStep`, `δ ≤ T.δref c a b`, `ξ₀ ∈ D`,
  `R e₃ = p(t,ξ₀)`.
* `Table.ref_chart`: the results of `sec:graph` in this chart, except `0 ∈ D_1`, `G_1(0) = 0`,
  `∇G_1(0) = 0`.

The proofs are those of `ImageGraph.lean`: the base point enters only through the bound of the momenta in
`Table.ChartStep`, which holds for `RefStep` (`RefStep.chartStep`) and, if `ξ₀ ∈ D_*`, with the threshold of
`Table.StarStep` (`StarStep.chartStep`).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## Constants -/

namespace Table

/-- `‖p(t,ξ) - p(t,ξ₀)‖ ≤ C_ref δ^{1/2}` for `ξ, ξ₀ ∈ D`. -/
def Cref (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  T.Cp c b + (2 * b⁻¹ + 4 * T.rmin⁻¹ * √(c.Cg b))

/-- The threshold for `δ` for a chart based at any point of `D`. -/
def δref (T : Table) (c : TableConst) (a b : ℝ) : ℝ :=
  min (T.δgr c a b) ((1 - c.νs a) / (T.Cref c b ^ 2 + 1))

variable {T : Table} {c : TableConst} {a b : ℝ}

lemma Cp_le_Cref (hb : 0 < b) : T.Cp c b ≤ T.Cref c b := by
  have := T.rmin_pos
  unfold Cref
  exact le_add_of_nonneg_right (by positivity)

lemma Cref_nonneg (hb : 0 < b) : 0 ≤ T.Cref c b := (Cp_nonneg hb).trans (Cp_le_Cref hb)

lemma δref_pos (ha : 0 < a) (hb : 0 < b) : 0 < T.δref c a b := by
  have := c.νs_lt_one ha
  exact lt_min (T.δgr_pos ha hb) (div_pos (by linarith) (by positivity))

/-! ## The momenta of the image -/

variable {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2} {ξ ξ' : E2}

/-- In a step of type N, `‖p(t,ξ) - p(ξ)‖ ≤ 2κ (C_g δ)^{1/2}` on `D`: a point which does not collide
(in particular a point with `h = 0`) keeps its momentum, and a collision changes it by
`2 cos φ`. -/
lemma norm_imVel_sub_vel_le (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hξ : ξ ∈ ℓ.D) :
    ‖T.imVel ℓ.toStdGraph t ξ - ℓ.vel ξ‖ ≤ 2 * (T.rmin⁻¹ * (√(P.Cg P.b) * √P.δ)) := by
  have hm := T.rmin_pos
  by_cases hc : T.ColBy (ℓ.phase ξ) t
  · have hD : ξ ∈ T.Dc ℓ.toStdGraph i z := by
      rw [(one_obstacle_b hP hℓ hδ hs hN.1).1]; exact ⟨hξ, hc⟩
    have g := colPt hP hℓ hδ hs hN.1 hD
    have h1 := ((types hP hℓ hδ hs).2 hN).1.tanCos_le hD
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by linarith [P.one_le_Cg P.b_pos])] at h1
    have e : T.imVel ℓ.toStdGraph t ξ - ℓ.vel ξ =
        (2 * T.cosAt ℓ.toStdGraph i z ξ) • T.nAt ℓ.toStdGraph i z ξ := by
      rw [g.imVel_eq, reflOp_apply, ← g.cos_eq]; module
    rw [e, norm_smul, g.norm_n, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [g.cos_pos])]
    have h2 := inv_anti₀ hm (T.rmin_le i)
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    exact mul_le_mul_of_nonneg_left h3 zero_le_two
  · have e : T.imVel ℓ.toStdGraph t ξ = ℓ.vel ξ := by
      rw [imVel, flow_eq_flow0 hc]; rfl
    rw [e, sub_self, norm_zero]
    positivity

/-- Paper, first paragraph of `sec:tang_boundary`: in a step of type N,
`‖p(t,ξ) - p(t,ξ₀)‖ ≤ C δ^{1/2}` for **all** `ξ, ξ₀ ∈ D`, on both sides of the tangency and on
`{h = 0}`, for `δ ≤ c.δ₀ b`. -/
theorem norm_imVel_sub_le_ref (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hξ : ξ ∈ ℓ.D) (hξ' : ξ' ∈ ℓ.D) :
    ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ'‖ ≤
      T.Cref P.toTableConst P.b * √P.δ := by
  have hb := inv_pos.2 P.b_pos
  have hδ0 := P.δ_pos
  have h1 := norm_imVel_sub_vel_le hP hℓ hδ hs hN hξ
  have h2 := norm_imVel_sub_vel_le hP hℓ hδ hs hN hξ'
  have h3 := (norm_vel_sub_le_inv P.a_pos.le hℓ.graph hξ hξ').trans
    (mul_le_mul_of_nonneg_left (hℓ.graph.norm_pos_sub_lt hξ hξ').le hb.le)
  have h4 : P.δ ≤ √P.δ := Real.le_sqrt_of_sq_le (by nlinarith [hP.two_δ_le i])
  have h5 := mul_le_mul_of_nonneg_left h4 hb.le
  have h6 := mul_nonneg (T.Cp_nonneg (c := P.toTableConst) P.b_pos) (Real.sqrt_nonneg P.δ)
  have e : T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ' =
      (T.imVel ℓ.toStdGraph t ξ - ℓ.vel ξ) + (ℓ.vel ξ - ℓ.vel ξ') -
        (T.imVel ℓ.toStdGraph t ξ' - ℓ.vel ξ') := by abel
  have h7 := norm_sub_le ((T.imVel ℓ.toStdGraph t ξ - ℓ.vel ξ) + (ℓ.vel ξ - ℓ.vel ξ'))
    (T.imVel ℓ.toStdGraph t ξ' - ℓ.vel ξ')
  have h8 := norm_add_le (T.imVel ℓ.toStdGraph t ξ - ℓ.vel ξ) (ℓ.vel ξ - ℓ.vel ξ')
  rw [e, Cref]
  linarith

/-! ## Charts with a base point near the image -/

/-- The setting of Paper `sec:graph`, with a chart based at any point `ξ₀` (also outside `D_*`) such that
`‖p(t,ξ) - p(t,ξ₀)‖ ≤ K δ^{1/2}` on `D_*`, and `K² δ ≤ 1 - ν_*`. -/
structure ChartStep (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (K : ℝ) : Prop where
  st : T.StarStep P ℓ t i z Ds
  rot : R e3 = T.imVel ℓ.toStdGraph t ξ₀
  near : ∀ ξ ∈ Ds, ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ₀‖ ≤ K * √P.δ
  small : K ^ 2 * P.δ ≤ 1 - P.νs P.a

/-- If `ξ₀ ∈ D_*` the bound holds with `K = C_p`. -/
lemma StarStep.chartStep {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) :
    T.ChartStep P ℓ t i z Ds ξ₀ R (T.Cp P.toTableConst P.b) :=
  ⟨h, hR, fun _ hξ => h.norm_imVel_sub_le hξ hξ₀, T.small_gr P.δ_pos h.small⟩

namespace ChartStep

variable {K : ℝ} {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ ζ' : E2} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
include h

lemma near' (hξ : ξ ∈ Ds) : ‖T.imVel ℓ.toStdGraph t ξ - R e3‖ ≤ K * √P.δ := h.rot ▸ h.near ξ hξ

lemma near_sq (hξ : ξ ∈ Ds) : ‖T.imVel ℓ.toStdGraph t ξ - R e3‖ ^ 2 ≤ 1 - P.νs P.a := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.near' hξ) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt P.δ_pos.le]
  exact h.small

lemma half_le_inner (hξ : ξ ∈ Ds) : 1 / 2 ≤ ⟪R e3, T.imVel ℓ.toStdGraph t ξ⟫ := by
  have h1 := @norm_sub_sq_real _ _ _ (T.imVel ℓ.toStdGraph t ξ) (R e3)
  rw [h.st.norm_imVel hξ, R.norm_map, norm_e3, real_inner_comm] at h1
  have h2 := h.near_sq hξ
  have h3 := P.νs_pos P.a_pos
  linarith

/-- `eq:proj`, with the constant `K²`. -/
lemma proj_bound (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (1 - K ^ 2 * P.δ) ^ (1 / 2 : ℝ) *
        ‖T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = K * √P.δ := ⟨_, rfl⟩
  have e : T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ = projE (R.symm Δ) := by
    rw [Fu, Fu, ← map_sub, ← map_sub, hΔ, sub_sub_sub_cancel_right]
  have hm := (abs_fl_le_fm_iff _ _).1 (h.st.monotone_image _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    _ ⟨_, ⟨ξ', hξ', rfl⟩, rfl⟩)
  change ⟪T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ, T.imVel ℓ.toStdGraph t ξ⟫ ≤ 0 ∧
    0 ≤ ⟪T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ, T.imVel ℓ.toStdGraph t ξ'⟫ at hm
  rw [← hΔ] at hm
  have key : ∀ ζ ∈ Ds, |⟪Δ, T.imVel ℓ.toStdGraph t ζ - T.imVel ℓ.toStdGraph t ξ₀⟫| ≤ ‖Δ‖ * η :=
    fun ζ hζ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hη ▸ h.near ζ hζ) (norm_nonneg _))
  have k1 := abs_le.1 (key ξ hξ)
  have k2 := abs_le.1 (key ξ' hξ')
  rw [inner_sub_right] at k1 k2
  have e2 : (R.symm Δ) 2 = ⟪Δ, T.imVel ℓ.toStdGraph t ξ₀⟫ := by
    rw [← inner_e3, ← R.inner_map_map, h.rot, R.apply_symm_apply, real_inner_comm]
  have k3 : ((R.symm Δ) 2) ^ 2 ≤ (‖Δ‖ * η) ^ 2 := by
    rw [e2]
    exact sq_le_sq' (by linarith) (by linarith)
  have e3' : K ^ 2 * P.δ = η ^ 2 := by
    rw [hη, mul_pow, Real.sq_sqrt P.δ_pos.le]
  have h1 : 0 ≤ 1 - η ^ 2 := by
    have := h.small
    rw [e3'] at this
    linarith [P.νs_pos P.a_pos]
  rw [e, ← hΔ, e3', ← Real.sqrt_eq_rpow]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt h1, norm_sq_projE, LinearIsometryEquiv.norm_map]
  linarith

/-- `lem:expansion`. -/
lemma expansion_bound (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ := by
  have hν := P.νs_pos P.a_pos
  have hνe := P.νe_pos P.a_pos
  have h1 := h.proj_bound hξ hξ'
  have h2 := (separation_star h.st.const h.st.gen h.st.small₀ h.st.step h.st.star).2 ξ hξ ξ' hξ'
  have h3 := (ℓ.norm_sub_le_norm_pos_sub ξ ξ').trans h2
  have h4 : P.νe P.a ≤ (1 - K ^ 2 * P.δ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith [h.small])
  have h5 : P.νe P.a * P.νe P.a = P.νs P.a := Real.mul_self_sqrt hν.le
  rw [← h5] at h3
  rw [inv_mul_le_iff₀ hνe]
  refine h3.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans h1) hνe.le

/-- `𝓕^u_G` is injective on `D_*`, `D_1` is open and `Υ` is `𝒞¹` on `D_1`. -/
lemma diffeo : InjOn (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧ IsOpen (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) ∧
    ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, ContDiffAt ℝ 1 (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ :=
  inverse_of_expanding h.st.isOpen (fun _ hξ => h.st.contDiffAt_Fu hξ) (inv_pos.2 (P.νe_pos P.a_pos))
    fun _ hξ _ hξ' => h.expansion_bound hξ hξ'

lemma Ups_Fu (hξ : ξ ∈ Ds) :
    T.Ups ℓ.toStdGraph t R ξ₀ Ds (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = ξ :=
  (h.diffeo).1 (StarStep.Ups_mem (mem_image_of_mem _ hξ)) hξ (StarStep.Fu_Ups (mem_image_of_mem _ hξ))

/-- `Υ` is Lipschitz on `D_1` with constant `ν`. -/
lemma Ups_lip (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hζ' : ζ' ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ‖T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ - T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  have := h.expansion_bound (StarStep.Ups_mem hζ') (StarStep.Ups_mem hζ)
  rwa [StarStep.Fu_Ups hζ, StarStep.Fu_Ups hζ', inv_mul_le_iff₀ (P.νe_pos P.a_pos)] at this

/-- `G_1` is `𝒞¹` on `D_1`. -/
lemma contDiffAt_imGraph_one (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ContDiffAt ℝ 1 (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ :=
  (h.st.contDiffAt_Fs (StarStep.Ups_mem hζ)).comp ζ ((h.diffeo).2.2 ζ hζ)

/-- The momenta of the image have a positive component along `p_{G_1}`. -/
lemma symm_imVel_pos (hξ : ξ ∈ Ds) : 0 < (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 := by
  have e : (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 =
      ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ := by
    rw [← inner_e3, ← R.inner_map_map, h.rot, R.apply_symm_apply]
  rw [e, ← h.rot]
  linarith [h.half_le_inner hξ]

/-- The tangent vectors of the graph of `G_1` are orthogonal to the momenta (Paper `eq:contact`):
with `R⁻¹ p(t,Υ(ζ)) = (w, s)`, `w = -s ∇G_1(ζ)`. -/
lemma projE_symm_imVel (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    projE (R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))) =
      -((R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))) 2 •
        ∇ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = T.imGraph ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  obtain ⟨Y, hYY⟩ : ∃ Y, Y = T.Ups ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  have hpos : ∀ x ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, W₁.pos x = T.imPos ℓ.toStdGraph t (Y x) :=
    fun x hx => by rw [hW₁, hYY]; exact StarStep.imGraph_pos hx
  have hrot : W₁.rot = R := by rw [hW₁]; rfl
  have hY' : ContDiffAt ℝ 1 Y ζ := hYY ▸ hY ζ hζ
  have hG : HasFDerivAt W₁.G (innerSL ℝ (∇ W₁.G ζ)) ζ := by
    rw [hW₁]
    exact ((h.contDiffAt_imGraph_one hζ).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  have hmemY : ∀ x ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, Y x ∈ Ds := fun x hx => hYY ▸ StarStep.Ups_mem hx
  rw [← hW₁, ← hYY]
  obtain ⟨p, hp⟩ : ∃ p, p = T.imVel ℓ.toStdGraph t (Y ζ) := ⟨_, rfl⟩
  rw [← hp]
  -- `⟪R(v, ⟪∇G₁,v⟫), p⟫ = 0`
  have key : ∀ v : E2, ⟪R (inclE v + ⟪∇ W₁.G ζ, v⟫ • e3), p⟫ = 0 := fun v => by
    have hl : HasDerivAt (fun s : ℝ => ζ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
    have e0 : ζ + (0 : ℝ) • v = ζ := by simp
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), ζ + s • v ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds :=
      (show Tendsto (fun s : ℝ => ζ + s • v) (𝓝 0) (𝓝 ζ) by
        simpa using hl.continuousAt.tendsto).eventually (hopen.mem_nhds hζ)
    have hΦ : DifferentiableAt ℝ (fun x => T.flow t (ℓ.phase (Y x))) (ζ + (0 : ℝ) • v) := by
      rw [e0]
      exact ((h.st.contDiffAt_im (hmemY ζ hζ)).comp ζ hY').differentiableAt one_ne_zero
    have hγ := hΦ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have h1 := inner_fst_eq_zero_of_monotone h.st.monotone_image hγ
      (hmem.mono fun s hs => ⟨_, ⟨_, hmemY _ hs, rfl⟩, rfl⟩)
    have hpos' : HasFDerivAt W₁.pos (W₁.dpos ζ) (ζ + (0 : ℝ) • v) := by
      rw [e0]
      have h2 := (inclE.toContinuousLinearMap.hasFDerivAt (x := ζ)).add (hG.smul_const e3)
      exact (((W₁.rot : E3 →L[ℝ] E3).hasFDerivAt).comp ζ h2).const_add W₁.center
    have h3 := (hpos'.comp_hasDerivAt (0 : ℝ) hl).congr_of_eventuallyEq
      (f₁ := fun s : ℝ => T.imPos ℓ.toStdGraph t (Y (ζ + s • v)))
      (hmem.mono fun s hs => (hpos _ hs).symm)
    have h4 := h3.unique (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hγ)
    rw [← hrot, ← StdGraph.dpos_apply, h4, hp]
    simpa [e0, imVel] using h1
  refine ext_inner_left ℝ fun v => ?_
  have h1 := key v
  have h2 : ⟪inclE v, R.symm p⟫ = ⟪v, projE (R.symm p)⟫ := by
    rw [real_inner_comm, real_inner_comm (projE _), StdGraph.inner_projE]
  rw [← R.symm.inner_map_map, R.symm_apply_apply, inner_add_left, real_inner_smul_left, inner_e3,
    h2] at h1
  rw [inner_neg_right, real_inner_smul_right, real_inner_comm (∇ W₁.G ζ) v] at *
  linarith

/-- `𝐏_1 = p(t, Υ(·))` on `D_1`: `p(t,Υ)` is the unit normal of the graph of `G_1`. -/
lemma imGraph_vel (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).vel ζ =
      T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := by
  have h1 := h.projE_symm_imVel hζ
  have h2 := h.symm_imVel_pos (StarStep.Ups_mem hζ)
  have h3 := h.st.norm_imVel (StarStep.Ups_mem hζ)
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = T.imGraph ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  have hrot : W₁.rot = R := by rw [hW₁]; rfl
  obtain ⟨p, hp⟩ : ∃ p, p = T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := ⟨_, rfl⟩
  rw [← hp] at h1 h2 h3 ⊢
  rw [← hW₁] at h1 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = (R.symm p) 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  have e : R.symm p = s • (inclE (-∇ W₁.G ζ) + (1 : ℝ) • e3) := by
    conv_lhs => rw [← inclE_projE_add (R.symm p), h1, ← hs]
    rw [map_neg, map_smul, map_neg]
    module
  have h4 : s ^ 2 * (‖∇ W₁.G ζ‖ ^ 2 + 1) = 1 := by
    have := congrArg (fun v => ‖v‖ ^ 2) e
    simp only [LinearIsometryEquiv.norm_map, h3, norm_smul, mul_pow, norm_sq_inclE_add, norm_neg,
      Real.norm_eq_abs, sq_abs] at this
    linarith
  have h5 : s = W₁.N ζ := by
    have h6 := W₁.N_sq ζ
    have h7 := W₁.N_pos ζ
    have h8 : s ^ 2 = W₁.N ζ ^ 2 :=
      mul_right_cancel₀ (by positivity : ‖∇ W₁.G ζ‖ ^ 2 + 1 ≠ 0) (h4.trans h6.symm)
    exact (pow_left_inj₀ h2.le h7.le two_ne_zero).1 h8
  rw [StdGraph.vel, StdGraph.varpi, ← h5, ← e, hrot, R.apply_symm_apply]

/-- `𝔾_1 = Φ_t ∘ 𝔾 ∘ Υ` on `D_1`. -/
lemma imGraph_phase (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).phase ζ =
      T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) :=
  Prod.ext (StarStep.imGraph_pos hζ) (h.imGraph_vel hζ)

/-- `G_1` is `𝒞²` on `D_1`, because its normal is `𝒞¹`. -/
lemma contDiffAt_imGraph (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ContDiffAt ℝ 2 (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo
  have hg : ContDiffOn ℝ 1 (∇ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G)
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := by
    have hv : ∀ x ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, ContDiffAt ℝ 1
        (fun x => R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x))) x :=
      fun x hx => R.symm.contDiff.contDiffAt.comp x
        (((h.st.contDiffAt_im (StarStep.Ups_mem hx)).snd).comp x (hY x hx))
    have hf : ContDiffOn ℝ 1 (fun x =>
        -((⟪e3, R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x))⟫)⁻¹ •
          projE (R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x)))))
        (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := fun x hx => by
      refine ContDiffAt.contDiffWithinAt ?_
      refine ((((contDiffAt_const.inner ℝ (hv x hx)).inv ?_)).smul
        (projE.contDiff.contDiffAt.comp x (hv x hx))).neg
      rw [inner_e3]
      exact (h.symm_imVel_pos (StarStep.Ups_mem hx)).ne'
    refine hf.congr fun x hx => ?_
    have h2 := h.symm_imVel_pos (StarStep.Ups_mem hx)
    rw [h.projE_symm_imVel hx, inner_e3, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ h2.ne', one_smul]
  have h2 : ContDiffOn ℝ (1 + 1) (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hopen).2 ⟨fun x hx => ?_, by simp, ?_⟩
    · exact ((h.contDiffAt_imGraph_one hx).differentiableAt
        one_ne_zero).differentiableWithinAt
    · refine ((innerSL ℝ (E := E2)).contDiff.comp_contDiffOn hg).congr fun x _ => ?_
      exact (toDual_gradient (𝕜 := ℝ) (x := x)).symm
  have h3 := h2.contDiffAt (hopen.mem_nhds hζ)
  rwa [one_add_one_eq_two] at h3

end ChartStep

/-! ## The chart based at a point of `D` -/

/-- **Paper `def:chart`** (the maps `𝓕^u_G`, `𝓕^s_G` of the chart are `Table.Fu`, `Table.Fs`.) The
hypotheses for the chart based at `ξ₀`: those of Paper `sec:graph` (`Table.StarStep`), with the
threshold `T.δref c a b` for `δ`, a base point `ξ₀ ∈ D` (not necessarily in `D_*`) and an isometry
`R` with `R e₃ = p(t,ξ₀)`. The paper's reference chart (`sec:tang_boundary`) is `ξ₀ = 0`. -/
structure RefStep (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) : Prop where
  st : T.StarStep P ℓ t i z Ds
  small : P.δ ≤ T.δref P.toTableConst P.a P.b
  base : ξ₀ ∈ ℓ.D
  rot : R e3 = T.imVel ℓ.toStdGraph t ξ₀

/-- A reference chart exists. -/
lemma StarStep.exists_refStep (h : T.StarStep P ℓ t i z Ds)
    (hδ : P.δ ≤ T.δref P.toTableConst P.a P.b) {ξ₀ : E2} (hξ₀ : ξ₀ ∈ ℓ.D) :
    ∃ R, T.RefStep P ℓ t i z Ds ξ₀ R := by
  obtain ⟨R, hR⟩ := exists_rot (norm_flow_snd (h.gen.mem_Omega h.step.not_colNow hξ₀) h.t_nonneg)
  exact ⟨R, h, hδ, hξ₀, hR⟩

namespace RefStep

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ ζ' : E2} (h : T.RefStep P ℓ t i z Ds ξ₀ R)
include h

/-- The only property of the base point that is used: `‖p(t,ξ) - p_{G_1}‖ ≤ C_ref δ^{1/2}` on
`D_*`. -/
lemma near (hξ : ξ ∈ Ds) : ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ₀‖ ≤
    T.Cref P.toTableConst P.b * √P.δ := by
  rcases h.st.star with ⟨hN, -⟩ | ⟨-, e⟩
  · exact norm_imVel_sub_le_ref h.st.const h.st.gen h.st.small₀ h.st.step hN (h.st.subset hξ) h.base
  · exact (h.st.norm_imVel_sub_le hξ (by rw [e]; exact h.base)).trans
      (mul_le_mul_of_nonneg_right (Cp_le_Cref P.b_pos) (Real.sqrt_nonneg _))

/-- `C_ref² δ ≤ 1 - ν_*`. -/
lemma small_ref : T.Cref P.toTableConst P.b ^ 2 * P.δ ≤ 1 - P.νs P.a := by
  have h1 := h.small.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h1
  linarith [P.δ_pos]

/-- A reference chart satisfies the hypotheses of `ChartStep`, with `K = T.Cref c b`. -/
lemma chartStep : T.ChartStep P ℓ t i z Ds ξ₀ R (T.Cref P.toTableConst P.b) :=
  ⟨h.st, h.rot, fun _ hξ => h.near hξ, h.small_ref⟩

/-- `lem:expansion`. -/
lemma expansion_bound (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ :=
  h.chartStep.expansion_bound hξ hξ'

/-- `𝓕^u_G` is injective on `D_*`, `D_1` is open and `Υ` is `𝒞¹` on `D_1`. -/
lemma diffeo : InjOn (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧ IsOpen (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) ∧
    ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, ContDiffAt ℝ 1 (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ :=
  h.chartStep.diffeo

lemma Ups_Fu (hξ : ξ ∈ Ds) :
    T.Ups ℓ.toStdGraph t R ξ₀ Ds (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = ξ := h.chartStep.Ups_Fu hξ

/-- `Υ` is Lipschitz on `D_1` with constant `ν`. -/
lemma Ups_lip (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hζ' : ζ' ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ‖T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ - T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ :=
  h.chartStep.Ups_lip hζ hζ'

/-- `𝔾_1 = Φ_t ∘ 𝔾 ∘ Υ` on `D_1`. -/
lemma imGraph_phase (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).phase ζ =
      T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) := h.chartStep.imGraph_phase hζ

/-- `G_1` is `𝒞²` on `D_1`. -/
lemma contDiffAt_imGraph (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ContDiffAt ℝ 2 (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ := h.chartStep.contDiffAt_imGraph hζ

lemma Ups_image : T.Ups ℓ.toStdGraph t R ξ₀ Ds '' (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) = Ds := by
  ext ξ
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact StarStep.Ups_mem hζ
  · exact fun hξ => ⟨_, ⟨ξ, hξ, rfl⟩, h.Ups_Fu hξ⟩

lemma hasFDerivWithinAt_Ups : ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds,
    HasFDerivWithinAt (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ)
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) ζ := fun ζ hζ =>
  (((h.diffeo).2.2 ζ hζ).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

/-- `det DΥ ≠ 0` on `D_1`. -/
lemma det_Ups_ne_zero (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det ≠ 0 := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo
  have h1 := ((hY ζ hζ).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((h.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) (StarStep.Ups_mem hζ)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun x => x) ((fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) ∘L fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ) ζ := by
    refine (h2.comp ζ h1).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hζ] with x hx using (StarStep.Fu_Ups hx).symm
  have h4 := congrArg ContinuousLinearMap.det (h3.unique (hasFDerivAt_id ζ))
  intro h5
  rw [show (ContinuousLinearMap.id ℝ E2).det = 1 from LinearMap.det_id,
    show (_ ∘L fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det = _ from LinearMap.det_comp _ _] at h4
  rw [show LinearMap.det _ = (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det from rfl, h5,
    mul_zero] at h4
  exact zero_ne_one h4

/-- The density `ρ_1` is positive on `D_1`. -/
lemma imPair_ρ_pos (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    0 < (T.imPair t R ξ₀ Ds ℓ).ρ ζ :=
  mul_pos (h.st.gen.ρ_pos _ (h.st.subset (StarStep.Ups_mem hζ))) (abs_pos.2 (h.det_Ups_ne_zero hζ))

lemma continuousOn_imPair_ρ :
    ContinuousOn (T.imPair t R ξ₀ Ds ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo
  have hY' : ContDiffOn ℝ 1 (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :=
    fun ζ hζ => (hY ζ hζ).contDiffWithinAt
  refine ContinuousOn.mul ?_ (ContinuousOn.abs ?_)
  · exact h.st.gen.continuousOn_ρ.comp hY'.continuousOn fun ζ hζ => h.st.subset (StarStep.Ups_mem hζ)
  · exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (hY'.continuousOn_fderiv_of_isOpen hopen le_rfl)

lemma aemeasurable_Ups : AEMeasurable (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
    ((volume.restrict (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)).withDensity
      fun ζ => ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ ζ)) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo
  exact (ContinuousOn.aemeasurable (fun ζ hζ => (hY ζ hζ).continuousAt.continuousWithinAt)
    hopen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- The change of variables `ξ = Υ(ζ)`: the image under `Υ` of `ρ_1 dζ` on `D_1` is `ρ dξ` on
`D_*`. -/
lemma map_Ups : Measure.map (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
    ((volume.restrict (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)).withDensity
      fun ζ => ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ ζ)) =
    (volume.restrict Ds).withDensity fun z => ENNReal.ofReal (ℓ.ρ z) := by
  have hY := h.aemeasurable_Ups
  have hopen := (h.diffeo).2.1
  have hY' : AEMeasurable (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (volume.restrict (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)) :=
    ContinuousOn.aemeasurable (fun ζ hζ => ((h.diffeo).2.2 ζ
      hζ).continuousAt.continuousWithinAt) hopen.measurableSet
  ext s hs
  have hn := hY'.nullMeasurableSet_preimage hs
  rw [Measure.map_apply_of_aemeasurable hY hs, withDensity_apply₀ _ hn, withDensity_apply _ hs,
    ← lintegral_indicator₀ hn, ← lintegral_indicator hs]
  conv_rhs => rw [← h.Ups_image]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hopen.measurableSet
    (h.hasFDerivWithinAt_Ups) StarStep.Ups_injOn]
  refine setLIntegral_congr_fun hopen.measurableSet fun ζ hζ => ?_
  by_cases hm : T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ s
  · rw [indicator_of_mem (show ζ ∈ _ ⁻¹' s from hm), indicator_of_mem hm, ← ENNReal.ofReal_mul
      (abs_nonneg _), mul_comm]
    rfl
  · rw [indicator_of_notMem (show ζ ∉ _ ⁻¹' s from hm), indicator_of_notMem hm, mul_zero]

/-- The image under `Φ_t` of `μ_ℓ` restricted to `𝔾(D_*)` is the measure of the image pair. -/
lemma map_flow_meas : Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) =
    (T.imPair t R ξ₀ Ds ℓ).meas := by
  obtain ⟨g, hg, hgΦ⟩ := h.st.exists_map
  have hopen := (h.diffeo).2.1
  have hgp := hg.comp_aemeasurable h.st.aemeasurable_phase
  have e1 : T.flow t =ᵐ[ℓ.meas.restrict (ℓ.phase '' Ds)] g := by
    filter_upwards [ae_restrict_mem h.st.measurableSet_leaf]
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hgΦ ξ hξ).1
  rw [Measure.map_congr e1, h.st.meas_restrict,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.st.aemeasurable_phase,
    ← h.map_Ups]
  rw [← h.map_Ups] at hgp
  rw [AEMeasurable.map_map_of_aemeasurable hgp (h.aemeasurable_Ups), StdPair.meas]
  refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [ae_restrict_mem hopen.measurableSet] with ζ hζ
  exact (hgΦ _ (StarStep.Ups_mem hζ)).1.symm.trans (h.imGraph_phase hζ).symm

end RefStep

/-- **Paper `txt:5.4` (part 1 of 5: the reference chart)** Let `δ ≤ T.δref c a b`,
a positive threshold that depends only on the table, `a` and `b`; `ℓ` a generalized standard pair,
`t` an admissible step, `D_*` as in the paper, and let the chart be based at **any** `ξ₀ ∈ D`
(`Table.RefStep`), in particular at `ξ₀ = 0`. Then, with `F = 𝓕^u_G`, `D_1 = F(D_*)`, `Υ`, `G_1`,
`ρ_1` as in Paper `sec:graph`:
* `‖F(ξ')-F(ξ)‖ ≥ ν⁻¹ ‖ξ'-ξ‖` on `D_*` (**Paper `lem:expansion`**, here for any base point), with the same `ν ∈ (0,1)`, and
  `‖F(ξ')-F(ξ)‖ ≥ (1-Cδ)^{1/2} ‖q(t,ξ')-q(t,ξ)‖`
  (**Paper `eq:proj`**);
* `F` is a `𝒞¹` diffeomorphism of `D_*` onto the open set `D_1`, with inverse `Υ`, and
  `‖Υ(ζ)-Υ(ζ')‖ ≤ ν ‖ζ-ζ'‖`;
* `G_1 ∈ 𝒞²(D_1)`, `𝔾_1 = Φ_t ∘ 𝔾 ∘ Υ` on `D_1`;
* `ρ_1 > 0` is continuous on `D_1` and `(Φ_t)_*(μ_ℓ|_{𝔾(D_*)}) = μ_{ℓ_1}` (`eq:immage_sp`,
  `eq:density1`).
What is lost, if `ξ₀ ∉ D_*`, is `0 ∈ D_1`, `G_1(0) = 0` and `∇G_1(0) = 0`. -/
theorem ref_chart {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (h : T.RefStep P ℓ t i z Ds ξ₀ R) {ℓ₁ : StdPair}
    {F Y : E2 → E2} (hℓ₁ : ℓ₁ = T.imPair t R ξ₀ Ds ℓ) (hF : F = T.Fu ℓ.toStdGraph t R ξ₀)
    (hY : Y = T.Ups ℓ.toStdGraph t R ξ₀ Ds) :
    (0 < T.δref P.toTableConst P.a P.b ∧ 0 < P.νe P.a ∧ P.νe P.a < 1) ∧
    (∀ ξ ∈ Ds, ∀ ξ' ∈ Ds, (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤ ‖F ξ' - F ξ‖ ∧
      (1 - T.Cref P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) *
        ‖T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ‖ ≤ ‖F ξ' - F ξ‖) ∧
    (ℓ₁.D = F '' Ds ∧ IsOpen ℓ₁.D ∧ InjOn F Ds ∧ ContDiffOn ℝ 1 F Ds ∧ ContDiffOn ℝ 1 Y ℓ₁.D ∧
      MapsTo Y ℓ₁.D Ds ∧ (∀ ξ ∈ Ds, Y (F ξ) = ξ) ∧ (∀ ζ ∈ ℓ₁.D, F (Y ζ) = ζ) ∧
      ∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖) ∧
    (ContDiffOn ℝ 2 ℓ₁.G ℓ₁.D ∧ ∀ ζ ∈ ℓ₁.D, ℓ₁.phase ζ = T.flow t (ℓ.phase (Y ζ))) ∧
    (∀ ζ ∈ ℓ₁.D, 0 < ℓ₁.ρ ζ) ∧ ContinuousOn ℓ₁.ρ ℓ₁.D ∧
    Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) = ℓ₁.meas := by
  subst hℓ₁ hF hY
  obtain ⟨hinj, hopen, hY⟩ := h.diffeo
  exact ⟨⟨δref_pos P.a_pos P.b_pos, P.νe_pos P.a_pos, P.νe_lt_one P.a_pos⟩,
    fun ξ hξ ξ' hξ' => ⟨h.expansion_bound hξ hξ', h.chartStep.proj_bound hξ hξ'⟩,
    ⟨rfl, hopen, hinj, fun ξ hξ => (h.st.contDiffAt_Fu hξ).contDiffWithinAt,
      fun ζ hζ => (hY ζ hζ).contDiffWithinAt, fun ζ hζ => StarStep.Ups_mem hζ,
      fun ξ hξ => h.Ups_Fu hξ, fun ζ hζ => StarStep.Fu_Ups hζ, fun ζ hζ ζ' hζ' => h.Ups_lip hζ hζ'⟩,
    ⟨fun ζ hζ => (h.contDiffAt_imGraph hζ).contDiffWithinAt, fun ζ hζ => h.imGraph_phase hζ⟩,
    fun ζ hζ => h.imPair_ρ_pos hζ, h.continuousOn_imPair_ρ, h.map_flow_meas⟩

end Table

end Billiard3D

end
