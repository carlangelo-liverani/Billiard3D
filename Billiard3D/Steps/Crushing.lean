module

public import Billiard3D.Steps.CollisionPoint
public import Billiard3D.Steps.CrushingCore
public import Billiard3D.Steps.CurveImage
public import Billiard3D.Steps.ImageGraph
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The image of a curve: the crushing law (Paper `sec:crushing`)

`ℓ` is a (generalized) standard pair of the table `T`, `t` an admissible step for `ℓ` with the obstacle
`(i,z)`, of radius `r = κ⁻¹`, `D_* = Ds`, and `F = 𝓕^u_G = T.Fu ℓ t R ξ₀` in the chart based at a point
`ξ₀ ∈ D_*`.

* `Table.crushing`: the second bounds of `eq:crushing-all` and `eq:crushing` (Paper `lem:crushing`).
* `Table.curve_weight`: Paper `eq:curve-weight`, for Borel subsets of countable unions of Lipschitz
  curves.
* `Table.crushing_curve`: the two together.

Constants, depending only on the table and on the cone `(a,b)`: `ν = c.νe a`, `T.Ccr c a b` and the
threshold `T.δcr c a b` for `δ`.

Proof of `eq:crushing` (`crush_core` in `CrushingCore.lean`). It is the proof of the paper in dual form: one
shows `|⟪n̂,v⟫| ≤ (ν |⟪t̂,ς̂⟫| + C cos φ) ‖DF v‖` for all `v`, where `n̂ ⟂ t̂`. Write
`v' = D𝐆 v = β (Id+τB)⁻¹ b̂ + α (Id+τB)⁻¹ η̂`. By `eq:key-eta`, `|α| ≤ C cos φ ‖δq(t)‖`; the component of
`δq(t)` along `b̂` gives `|β| (1 + s⟪b̂,Θ₀b̂⟫) ≤ ‖δq(t)‖ + C|α|`. The inverse of `Id + sΘ` is
not needed.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Constants -/

/-- A bound for the constant of Paper `eq:key-eta`. -/
def TableConst.Kcr (c : TableConst) (b : ℝ) : ℝ := 6 + c.κ⁻¹ * ((c.τmin / 4)⁻¹ + b⁻¹)

/-- The constant of Paper `eq:crushing`; it depends only on the table, `a` and `b`. -/
def Table.Ccr (T : Table) (c : TableConst) (a b : ℝ) : ℝ :=
  (c.νe a)⁻¹ *
    (3 * c.κ⁻¹ * b⁻¹ + 2 * c.Kcr b * (c.τmax * (b⁻¹ + 4 * T.rmin⁻¹) * 2 + 1))

/-- The threshold for `δ` in Paper `lem:crushing`; it depends only on the table, `a` and `b`. -/
def Table.δcr (T : Table) (c : TableConst) (a b : ℝ) : ℝ :=
  min (min (T.δgr c a b) (T.δtg c b)) ((1 - c.νs a) * b / 16)

section Const

variable {T : Table} {c : TableConst} {a b : ℝ}

lemma TableConst.Kcr_nonneg (hb : 0 < b) : 0 ≤ c.Kcr b := by
  have := c.κ_pos
  have := c.τmin_pos
  unfold Kcr; positivity

lemma Table.Ccr_nonneg (ha : 0 < a) (hb : 0 < b) : 0 ≤ T.Ccr c a b := by
  have := c.κ_pos
  have := c.τmax_pos
  have := T.rmin_pos
  have := c.Kcr_nonneg hb
  have := c.νe_pos ha
  unfold Ccr; positivity

lemma Table.δcr_pos (ha : 0 < a) (hb : 0 < b) : 0 < T.δcr c a b := by
  have := c.νs_lt_one ha
  refine lt_min (lt_min (T.δgr_pos ha hb) (T.δtg_pos hb)) ?_
  have : 0 < 1 - c.νs a := by linarith
  positivity

lemma TableConst.νe_mul_self (ha : 0 < a) : c.νe a * c.νe a = c.νs a :=
  Real.mul_self_sqrt (c.νs_pos ha).le

end Const

/-- If `K ‖f y - f x‖ ≤ ‖g y - g x‖` near `x`, the same holds for the differentials. -/
lemma norm_fderiv_le_of_norm_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G} {x : E} {K : ℝ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (h : ∀ᶠ y in 𝓝 x, K * ‖f y - f x‖ ≤ ‖g y - g x‖) (v : E) : K * ‖f' v‖ ≤ ‖g' v‖ := by
  have h1 := ((hf.hasLineDerivAt v).tendsto_slope_zero).norm.const_mul K
  have h2 := ((hg.hasLineDerivAt v).tendsto_slope_zero).norm
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually h] with t ht
  rw [norm_smul, norm_smul]
  calc K * (‖t⁻¹‖ * ‖f (x + t • v) - f x‖) = ‖t⁻¹‖ * (K * ‖f (x + t • v) - f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (norm_nonneg _)

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3}

/-! ## The general bound -/

section General

variable (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
  (hξ : ξ ∈ Ds)
include h hξ₀ hR hξ

/-- `‖D𝓕^u_G v‖ ≥ ν⁻¹ ‖v‖`. -/
lemma StarStep.le_norm_fderiv_Fu (v : E2) :
    (P.νe P.a)⁻¹ * ‖v‖ ≤ ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v‖ := by
  refine le_norm_fderiv
    ((h.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hξ).differentiableAt one_ne_zero).hasFDerivAt ?_ v
  filter_upwards [h.isOpen.mem_nhds hξ] with y hy using h.expansion_bound hξ₀ hR hξ hy

/-- The differential of the inverse: `det DΥ(𝓕(ξ)) · det D𝓕(ξ) = 1`. -/
lemma StarStep.det_mul_det : (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (T.Fu ℓ.toStdGraph t R ξ₀ ξ)).det * (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det = 1 := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  have h1 := ((hY _ (mem_image_of_mem _ hξ)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((h.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hξ).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun x => x) (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (T.Fu ℓ.toStdGraph t R ξ₀ ξ) ∘L fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ) ξ := by
    refine (h1.comp ξ h2).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hξ] with x hx using (h.Ups_Fu hξ₀ hR hx).symm
  have h4 := congrArg ContinuousLinearMap.det (h3.unique (hasFDerivAt_id ξ))
  rw [show (ContinuousLinearMap.id ℝ E2).det = 1 from LinearMap.det_id] at h4
  rw [← h4]
  exact (LinearMap.det_comp _ _).symm

lemma StarStep.det_Fu_ne_zero : (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det ≠ 0 :=
  right_ne_zero_of_mul_eq_one (h.det_mul_det hξ₀ hR hξ)

/-- Paper `eq:crushing-all`. -/
lemma StarStep.crushing_all {u : E2} (hu : ‖u‖ = 1) :
    ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u‖ ≤
      P.νe P.a * |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| := by
  refine norm_le_mul_abs_det _ hu fun v => ?_
  have hν := P.νe_pos P.a_pos
  have h1 := h.le_norm_fderiv_Fu hξ₀ hR hξ v
  rw [inv_mul_le_iff₀ hν] at h1
  refine le_trans ?_ h1
  simpa [norm_rot90, hu] using abs_real_inner_le_norm (rot90 u) v

/-- The expansion of `𝓕^u_G` is that of `q(t,·)`, up to a factor `ν`. -/
lemma StarStep.norm_D_imPos_le {L : E2 →L[ℝ] E3}
    (hL : HasFDerivAt (fun ζ => T.imPos ℓ.toStdGraph t ζ) L ξ) (v : E2) :
    P.νe P.a * ‖L v‖ ≤ ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v‖ := by
  have hK : P.νe P.a ≤ (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith [T.small_gr P.δ_pos h.small])
  refine (mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans ?_
  refine norm_fderiv_le_of_norm_le hL
    ((h.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hξ).differentiableAt one_ne_zero).hasFDerivAt ?_ v
  filter_upwards [h.isOpen.mem_nhds hξ] with y hy using h.proj_bound hξ₀ hR hξ hy

end General

/-! ## The colliding side near a tangency -/

/-- `‖D𝐆(ξ) v‖ ≤ ν⁻¹ ‖v‖` and `≤ 2 ‖v‖` for `δ` small. -/
lemma norm_dpos_le (hℓ : P.IsGenStdPairOf T ℓ) (hδ : P.δ ≤ (1 - P.νs P.a) * P.b / 16)
    (hξ : ξ ∈ ℓ.D) (v : E2) :
    ‖ℓ.dpos ξ v‖ ≤ (P.νe P.a)⁻¹ * ‖v‖ ∧ ‖ℓ.dpos ξ v‖ ≤ 2 * ‖v‖ := by
  have hb := P.b_pos
  have hs := hℓ.graph.smallLeaf P.a_pos.le
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  have hq := P.νe_pos P.a_pos
  have hqq := P.νe_mul_self P.a_pos
  set g := ‖∇ ℓ.G ξ‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  have h1 : g ≤ (1 - P.νs P.a) / 4 := by
    have e1 := hs.norm_grad_sub_le hs.zero_mem hξ
    rw [hs.grad_zero, sub_zero, sub_zero] at e1
    have e2 := (hℓ.graph.norm_lt hξ).le.trans hδ
    calc g ≤ 4 * P.b⁻¹ * ‖ξ‖ := e1
      _ ≤ 4 * P.b⁻¹ * ((1 - P.νs P.a) * P.b / 16) := by gcongr
      _ = _ := by field_simp; norm_num
  have h2 : g ^ 2 ≤ 1 - P.νs P.a := by nlinarith
  have h3 : ‖ℓ.dpos ξ v‖ ^ 2 ≤ (1 + g ^ 2) * ‖v‖ ^ 2 := by
    rw [ℓ.norm_sq_dpos]
    have := abs_real_inner_le_norm (∇ ℓ.G ξ) v
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs, mul_pow] at this
    linarith
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ hq]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    have e : (1 + g ^ 2) * P.νs P.a ≤ 1 := by nlinarith
    calc (‖ℓ.dpos ξ v‖ * P.νe P.a) ^ 2 = ‖ℓ.dpos ξ v‖ ^ 2 * P.νs P.a := by rw [← hqq]; ring
      _ ≤ (1 + g ^ 2) * ‖v‖ ^ 2 * P.νs P.a := mul_le_mul_of_nonneg_right h3 hν.le
      _ = (1 + g ^ 2) * P.νs P.a * ‖v‖ ^ 2 := by ring
      _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right e (sq_nonneg _)
      _ = _ := one_mul _
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg ‖v‖]

/-- The impact vector at a collision: `w = κ⁻¹ (m + κ⁻¹ cos φ B_G η)`, with `η = n + cos φ p`,
`m = (Id + τ B_G) η` (Paper, proof of `lem:crushing`). -/
lemma ColPt.impactW_eq' {c : TableConst} {W : StdGraph} (h : T.ColPt c W t i z ξ) {η : E3}
    (hη : η = T.nAt W i z ξ + T.cosAt W i z ξ • W.vel ξ) :
    T.impactW W i z ξ = T.radius i • ((η + T.tauAt W i z ξ • W.B ξ η) +
      (T.radius i * T.cosAt W i z ξ) • W.B ξ η) := by
  have hr := (T.radius_pos i).ne'
  have hpp : ⟪W.vel ξ, W.vel ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, W.norm_vel]; norm_num
  have e1 : (W.phase ξ).1 - T.ctr i z =
      T.radius i • T.nAt W i z ξ - T.tauAt W i z ξ • W.vel ξ := by
    rw [nAt, smul_smul, mul_inv_cancel₀ hr, one_smul, qAt, tanPoint]
    change _ = W.pos ξ + T.tauAt W i z ξ • W.vel ξ - T.ctr i z - T.tauAt W i z ξ • W.vel ξ
    change W.pos ξ - _ = _
    abel
  have e2 : tanS (T.ctr i z) (W.phase ξ) = -(T.tauAt W i z ξ + T.radius i * T.cosAt W i z ξ) := by
    rw [tanS, e1, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    change T.radius i * ⟪T.nAt W i z ξ, W.vel ξ⟫ - T.tauAt W i z ξ * ⟪W.vel ξ, W.vel ξ⟫ = _
    rw [hpp, real_inner_comm, ← h.cos_eq]; ring
  have e3 : tanPerp (T.ctr i z) (W.phase ξ) = T.radius i • η := by
    rw [tanPerp, e2, e1, hη]
    change _ - _ • W.vel ξ = _
    module
  rw [Table.impactW_eq, e2, e3, map_smul]
  module

section Crush

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
  (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
  (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
include hP hℓ hδ hs hN

lemma starStep_Dc : T.StarStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) :=
  ⟨hP, hℓ, (hδ.trans (min_le_left _ _)).trans (min_le_left _ _), hs, .inl ⟨hN, .inl rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The dual form of Paper `eq:crushing`, for the variation `D_ξ q(t,ξ) v` of the position at the time `t`:
`N` is any number with `ν ‖D_ξ q(t,ξ) v‖ ≤ N`. The chart enters only in this bound. -/
lemma crushing_dual_of_le (hξ : ξ ∈ T.Dc ℓ.toStdGraph i z) {u : E2} (hu : ‖u‖ = 1) (v : E2) {N : ℝ}
    (hNv : ∀ L : E2 →L[ℝ] E3, HasFDerivAt (T.imPos ℓ.toStdGraph t) L ξ → P.νe P.a * ‖L v‖ ≤ N) :
    |⟪rot90 u, v⟫| ≤ (P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z ξ⟫| +
      T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z ξ) * N := by
  have hS := starStep_Dc hP hℓ hδ hs hN
  have hδ₀ := hS.small₀
  have hcol : ∀ ζ ∈ T.Dc ℓ.toStdGraph i z, T.ColPt P.toTableConst ℓ.toStdGraph t i z ζ :=
    fun ζ hζ => colPt hP hℓ hδ₀ hs hN.1 hζ
  have hC := hcol ξ hξ
  have hξD : ξ ∈ ℓ.D := hξ.1
  have hG := hℓ.graph.contDiffAt_of_mem hξD
  have ha := P.a_pos
  have hb := P.b_pos
  have hb' := inv_pos.2 hb
  have hr := T.radius_pos i
  have hr' := inv_pos.2 hr
  have hκ := P.κ_pos
  have hτ := P.τmin_pos
  have hrκ := hP.radius_le i
  have hrm := T.rmin_pos
  obtain ⟨L, hL, hLv⟩ := ColPt.hasFDerivAt_im hS.isOpen hξ hcol hG
  have hU := hNv ((ContinuousLinearMap.fst ℝ E3 E3).comp L) hL.fst
  rw [show ((ContinuousLinearMap.fst ℝ E3 E3).comp L) v = (L v).1 from rfl, hLv v] at hU
  -- notation
  set c := T.cosAt ℓ.toStdGraph i z ξ with hc
  set n := T.nAt ℓ.toStdGraph i z ξ with hn
  set p := ℓ.vel ξ with hp
  set τ := T.tauAt ℓ.toStdGraph i z ξ with hτdef
  set r := T.radius i with hrdef
  set q := P.νe P.a with hq
  have hcpn : -⟪p, n⟫ = c := hC.cos_eq
  have hc0 : 0 < c := hC.cos_pos
  have hq0 : 0 < q := P.νe_pos ha
  have hq1 : q < 1 := P.νe_lt_one ha
  have hqq : q * q = P.νs P.a := P.νe_mul_self ha
  -- `cos² φ ≤ 3/4`
  have hc34 : c ^ 2 ≤ 3 / 4 := by
    have h1 := ((types hP hℓ hδ₀ hs).2 hN).1.tanCos_le hξ
    have h2 : P.Cg P.b * P.δ ≤ 3 / 4 * r ^ 2 := by
      have e1 : P.δ ≤ T.δtg P.toTableConst P.b := (hδ.trans (min_le_left _ _)).trans (min_le_right _ _)
      have e2 : 0 < P.Cg P.b := one_pos.trans_le (P.one_le_Cg hb)
      rw [Table.δtg, le_div_iff₀ e2] at e1
      have e3 := pow_le_pow_left₀ hrm.le (T.rmin_le i) 2
      linarith
    have h3 : 0 ≤ P.Cg P.b * P.δ := by
      have := P.one_le_Cg hb
      have := P.δ_pos
      positivity
    have h4 : c ^ 2 ≤ r⁻¹ ^ 2 * (P.Cg P.b * P.δ) := by
      have := pow_le_pow_left₀ hc0.le h1 2
      rwa [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt h3] at this
    calc c ^ 2 ≤ r⁻¹ ^ 2 * (3 / 4 * r ^ 2) := h4.trans (by gcongr)
      _ = 3 / 4 := by field_simp
  -- the operator `B_G`
  have hBs := StdGraph.B_symm hG
  have hBa : ∀ w, ⟪w, p⟫ = 0 → P.a * ‖w‖ ^ 2 ≤ ⟪w, ℓ.B ξ w⟫ := fun w hw => by
    obtain ⟨v, rfl⟩ : ∃ v, ℓ.dpos ξ v = w := ⟨_, StdGraph.dpos_projE hw⟩
    have h1 := (hℓ.graph.fderiv_mem_infCone hξD v).2
    rw [(StdGraph.hasFDerivAt_phase hG).fderiv, ContinuousLinearMap.prod_apply, ← ℓ.B_dpos] at h1
    change P.a * ‖ℓ.dpos ξ v‖ ^ 2 + P.b * ‖ℓ.B ξ (ℓ.dpos ξ v)‖ ^ 2 ≤ _ at h1
    have : 0 ≤ P.b * ‖ℓ.B ξ (ℓ.dpos ξ v)‖ ^ 2 := by positivity
    linarith
  have hBM := hℓ.graph.norm_B_apply_le ha.le hξD
  have hdp := fun w => norm_dpos_le hℓ (hδ.trans (min_le_right _ _)) hξD w
  set t' := ℓ.dpos ξ u with ht'
  have ht1 : 1 ≤ ‖t'‖ := hu ▸ ℓ.norm_le_norm_dpos ξ u
  have ht2 : ‖t'‖ ≤ 2 := by have := (hdp u).2; rwa [hu, mul_one] at this
  -- the core estimate
  have hcore := crush_core (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (κ := r⁻¹) (τ := τ) (s := t - τ)
    (s₀ := P.τmin / 4) (S := P.τmax) (a := P.a) (M := P.b⁻¹) (L := 2) (n := n) (p := p) (t' := t')
    (v' := ℓ.dpos ξ v) (d := |⟪rot90 u, v⟫|) hr' hC.tau_nonneg (by linarith) hC.le_s hC.s_le ha.le
    hb'.le hC.norm_n (ℓ.norm_vel ξ) (by rw [hcpn]; exact hc0) (by rw [hcpn]; exact hc34) hBs
    (ℓ.B_vel ξ) hBa hBM (ℓ.inner_dpos_vel ξ u) (ℓ.inner_dpos_vel ξ v) ht1 ht2 fun l => by
      rw [ht', ← map_smul, ← map_sub]
      refine le_trans ?_ (ℓ.norm_le_norm_dpos ξ _)
      have e1 : ⟪rot90 u, v⟫ = ⟪rot90 u, v - l • u⟫ := by
        rw [inner_sub_right, real_inner_smul_right, inner_rot90_self]; ring
      rw [e1]
      simpa [norm_rot90, hu] using abs_real_inner_le_norm (rot90 u) (v - l • u)
  rw [hcpn, add_sub_cancel] at hcore
  set U := ‖(dPhiOne r⁻¹ n p τ t (ℓ.dpos ξ v, ℓ.B ξ (ℓ.dpos ξ v))).1‖ with hUdef
  set η := n + c • p with hη
  set m := η + τ • ℓ.B ξ η with hm
  change |⟪rot90 u, v⟫| ≤ ((1 + t * P.a)⁻¹ * (|⟪m, t'⟫| / ‖m‖) +
    2 * keyK r⁻¹ (P.τmin / 4) P.b⁻¹ * (P.τmax * (P.b⁻¹ + 4 * r⁻¹) * 2 + 1) * c) * U at hcore
  have hU0 : 0 ≤ U := norm_nonneg _
  -- `‖η‖ ≤ ‖m‖`, `m ≠ 0`
  have hηm : ‖η‖ ≤ ‖m‖ := (resolvent_bounds hC.tau_nonneg (hℓ.graph.B_nonneg' ha.le hξD η)).1
  have hη0 : 0 < ‖η‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have e1 : ‖n‖ = c := by
      have : n = -(c • p) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg, norm_smul, ℓ.norm_vel ξ, mul_one, Real.norm_eq_abs, abs_of_pos hc0]
    rw [hC.norm_n] at e1
    rw [← e1] at hc34; norm_num at hc34
  have hm0 : 0 < ‖m‖ := hη0.trans_le hηm
  -- the direction
  set w := |⟪u, T.unitNormal ℓ.toStdGraph i z ξ⟫| with hw
  have hw0 : 0 ≤ w := abs_nonneg _
  have hw1 : w ≤ 1 := by
    have h1 := abs_real_inner_le_norm u (T.unitNormal ℓ.toStdGraph i z ξ)
    have h2 : ‖T.unitNormal ℓ.toStdGraph i z ξ‖ ≤ 1 := by
      rw [unitNormal, norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
    rw [hu, one_mul] at h1
    exact h1.trans h2
  have hY : |⟪m, t'⟫| / ‖m‖ ≤ q⁻¹ * w + q⁻¹ * (r * P.b⁻¹ * c) + 2 * (r * P.b⁻¹ * c) := by
    have e0 := hC.impactW_eq' (η := η) rfl
    have eB : ‖ℓ.B ξ η‖ ≤ P.b⁻¹ * ‖m‖ := (hBM η).trans (by gcongr)
    -- `⟪ς_G, u⟫ = κ⁻¹ (⟪m,t'⟫ + κ⁻¹ cos φ ⟪Bη,t'⟫)`
    have e1 : ⟪T.varsigma ℓ.toStdGraph i z ξ, u⟫ = r * (⟪m, t'⟫ + r * c * ⟪ℓ.B ξ η, t'⟫) := by
      rw [← inner_impactW_dpos, e0, real_inner_smul_left, inner_add_left,
        real_inner_smul_left (ℓ.B ξ η) _ (r * c)]
    -- `‖ς_G‖ ≤ ν⁻¹ ‖w‖`
    have e2 : ‖T.varsigma ℓ.toStdGraph i z ξ‖ ≤ q⁻¹ * (r * (‖m‖ + r * c * (P.b⁻¹ * ‖m‖))) := by
      have f1 : ‖T.impactW ℓ.toStdGraph i z ξ‖ ≤ r * (‖m‖ + r * c * (P.b⁻¹ * ‖m‖)) := by
        rw [e0, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) hr.le
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
      rcases (norm_nonneg (T.varsigma ℓ.toStdGraph i z ξ)).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      refine le_of_mul_le_mul_right ?_ h0
      calc ‖T.varsigma ℓ.toStdGraph i z ξ‖ * ‖T.varsigma ℓ.toStdGraph i z ξ‖
          = ⟪T.impactW ℓ.toStdGraph i z ξ, ℓ.dpos ξ (T.varsigma ℓ.toStdGraph i z ξ)⟫ := by
            rw [inner_impactW_dpos, real_inner_self_eq_norm_mul_norm]
        _ ≤ ‖T.impactW ℓ.toStdGraph i z ξ‖ * ‖ℓ.dpos ξ (T.varsigma ℓ.toStdGraph i z ξ)‖ :=
            real_inner_le_norm _ _
        _ ≤ (r * (‖m‖ + r * c * (P.b⁻¹ * ‖m‖))) * (q⁻¹ * ‖T.varsigma ℓ.toStdGraph i z ξ‖) := by
            gcongr
            exact (hdp _).1
        _ = _ := by ring
    -- `ς_G = ‖ς_G‖ ς̂_G`
    have e3 : |⟪T.varsigma ℓ.toStdGraph i z ξ, u⟫| = ‖T.varsigma ℓ.toStdGraph i z ξ‖ * w := by
      have f1 := (gradient_hAt (T := T) (i := i) (z := z) hG).2
      have f2 : T.varsigma ℓ.toStdGraph i z ξ =
          ‖T.varsigma ℓ.toStdGraph i z ξ‖ • T.unitNormal ℓ.toStdGraph i z ξ := by
        rw [unitNormal, f1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          smul_smul, smul_smul]
        rcases eq_or_ne (T.varsigma ℓ.toStdGraph i z ξ) 0 with h0 | h0
        · rw [h0]; simp
        · have := norm_ne_zero_iff.2 h0
          rw [show ‖T.varsigma ℓ.toStdGraph i z ξ‖ * (2 * ‖T.varsigma ℓ.toStdGraph i z ξ‖)⁻¹ * 2 = 1 by
            field_simp, one_smul]
      conv_lhs => rw [f2]
      rw [real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg _), real_inner_comm, hw]
    have e4 : |⟪ℓ.B ξ η, t'⟫| ≤ P.b⁻¹ * ‖m‖ * 2 :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have e5 : r * |⟪m, t'⟫| ≤ q⁻¹ * (r * (‖m‖ + r * c * (P.b⁻¹ * ‖m‖))) * w +
        r * (r * c * (P.b⁻¹ * ‖m‖ * 2)) := by
      have f1 : r * ⟪m, t'⟫ = ⟪T.varsigma ℓ.toStdGraph i z ξ, u⟫ - r * (r * c * ⟪ℓ.B ξ η, t'⟫) := by
        rw [e1]; ring
      calc r * |⟪m, t'⟫| = |r * ⟪m, t'⟫| := by rw [abs_mul, abs_of_pos hr]
        _ ≤ |⟪T.varsigma ℓ.toStdGraph i z ξ, u⟫| + |r * (r * c * ⟪ℓ.B ξ η, t'⟫)| := by
            rw [f1]; exact abs_sub _ _
        _ ≤ _ := by
            refine add_le_add ?_ ?_
            · rw [e3]; exact mul_le_mul_of_nonneg_right e2 hw0
            · rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : 0 < r * c)]
              gcongr
    rw [div_le_iff₀ hm0]
    refine le_of_mul_le_mul_left (e5.trans ?_) hr
    have f2 : 0 ≤ q⁻¹ * (r * (r * c * (P.b⁻¹ * ‖m‖))) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hw1 f2]
  -- the constants
  have hνt : (1 + t * P.a)⁻¹ ≤ q ^ 4 := by
    have e1 : q ^ 4 = (1 + 1 / 2 * P.τmin * P.a)⁻¹ := by
      rw [show q ^ 4 = (q * q) ^ 2 by ring, hqq, TableConst.νs, inv_pow, Real.sq_sqrt (by positivity)]
    have e2 : P.τmin / 2 ≤ t := by linarith [hC.le_tau, hC.le_s]
    rw [e1]
    refine inv_anti₀ (by positivity) ?_
    have := mul_le_mul_of_nonneg_right e2 ha.le
    linarith
  have hKK : keyK r⁻¹ (P.τmin / 4) P.b⁻¹ ≤ P.Kcr P.b := by
    have e1 : keyK r⁻¹ (P.τmin / 4) P.b⁻¹ = 6 + r * ((P.τmin / 4)⁻¹ + P.b⁻¹) := by
      rw [keyK]; field_simp; ring
    rw [e1, TableConst.Kcr]
    gcongr
  have hK0 : 0 ≤ P.Kcr P.b := P.Kcr_nonneg hb
  have hri : r⁻¹ ≤ T.rmin⁻¹ := inv_anti₀ hrm (T.rmin_le i)
  set C₂ := 2 * P.Kcr P.b * (P.τmax * (P.b⁻¹ + 4 * T.rmin⁻¹) * 2 + 1) with hC₂
  have hC1 : 2 * keyK r⁻¹ (P.τmin / 4) P.b⁻¹ * (P.τmax * (P.b⁻¹ + 4 * r⁻¹) * 2 + 1) ≤ C₂ := by
    have := P.τmax_pos
    rw [hC₂]
    gcongr
  set G := r * P.b⁻¹ * c with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hG1 : G ≤ P.κ⁻¹ * P.b⁻¹ * c := by rw [hGdef]; gcongr
  have hmain : (1 + t * P.a)⁻¹ * (|⟪m, t'⟫| / ‖m‖) ≤ q ^ 2 * w + 3 * G := by
    have e0 : 0 ≤ |⟪m, t'⟫| / ‖m‖ := by positivity
    have e1 : q ^ 4 * q⁻¹ = q ^ 3 := by field_simp
    calc (1 + t * P.a)⁻¹ * (|⟪m, t'⟫| / ‖m‖) ≤ q ^ 4 * (q⁻¹ * w + q⁻¹ * G + 2 * G) :=
          mul_le_mul hνt hY e0 (by positivity)
      _ = q ^ 3 * w + (q ^ 3 * G + 2 * (q ^ 4 * G)) := by rw [← e1]; ring
      _ ≤ q ^ 2 * w + (1 * G + 2 * (1 * G)) := by
          have f2 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1.le (by norm_num)
          have f3 : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
          have f4 : q ^ 4 ≤ 1 := pow_le_one₀ hq0.le hq1.le
          gcongr
      _ = _ := by ring
  have hU' : U ≤ q⁻¹ * N := by
    rw [inv_mul_eq_div, le_div_iff₀ hq0, mul_comm]; exact hU
  have hCcr : T.Ccr P.toTableConst P.a P.b = q⁻¹ * (3 * P.κ⁻¹ * P.b⁻¹ + C₂) := rfl
  have hC20 : 0 ≤ C₂ := by
    have := P.τmax_pos
    rw [hC₂]; positivity
  have hfin : (q ^ 2 * w + 3 * G + C₂ * c) ≤ q ^ 2 * w + (3 * P.κ⁻¹ * P.b⁻¹ + C₂) * c := by
    linarith
  calc |⟪rot90 u, v⟫| ≤ (q ^ 2 * w + (3 * P.κ⁻¹ * P.b⁻¹ + C₂) * c) * U := by
        refine hcore.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hfin) hU0)
        exact add_le_add hmain (mul_le_mul_of_nonneg_right hC1 hc0.le)
    _ ≤ (q ^ 2 * w + (3 * P.κ⁻¹ * P.b⁻¹ + C₂) * c) *
          (q⁻¹ * N) := by gcongr
    _ = _ := by rw [hCcr]; field_simp

/-- The dual form of Paper `eq:crushing`, in a chart based at a point of `D_c`. -/
lemma crushing_dual (hξ₀ : ξ₀ ∈ T.Dc ℓ.toStdGraph i z) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
    (hξ : ξ ∈ T.Dc ℓ.toStdGraph i z) {u : E2} (hu : ‖u‖ = 1) (v : E2) :
    |⟪rot90 u, v⟫| ≤ (P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z ξ⟫| +
      T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z ξ) *
        ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v‖ :=
  crushing_dual_of_le hP hℓ hδ hs hN hξ hu v fun _ hL =>
    (starStep_Dc hP hℓ hδ hs hN).norm_D_imPos_le hξ₀ hR hξ hL v

end Crush

/-! ## The crushing law -/

section Law

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
  (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
  (hD : T.IsStar ℓ.toStdGraph P.δ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
  (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
include hP hℓ hδ hs hD hξ₀ hR

/-- The crushing law (second bounds of Paper `lem:crushing`) in a chart based at a point of `D_*`. The
statement of the paper, with the bounds of the inverse and in every chart, is `Table.crushing_law`, in
`WStep/DirectionsRef.lean`. Let `ℓ` be a (generalized) standard pair of the table `T`,
`t` an admissible step for `ℓ` with the obstacle `(i,z)`, `D_* = Ds`, and `𝓕^u_G = T.Fu ℓ t R ξ₀` in the
chart based at a point `ξ₀ ∈ D_*`. Let `δ ≤ T.δcr c a b`, a positive threshold depending only on the
table and on the cone. The constants `ν = c.νe a ∈ (0,1)` (that of Paper `lem:expansion`) and
`C = T.Ccr c a b` also depend only on the table and on the cone. For all `ξ ∈ D_*` and all unit
vectors `t̂`:

* `D𝓕^u_G(ξ)` is invertible and `‖D𝓕^u_G(ξ) t̂‖ / |det D𝓕^u_G(ξ)| ≤ ν` (Paper `eq:crushing-all`);
* if the step is of type N and `ξ ∈ D_c`, then `‖D𝓕^u_G(ξ) t̂‖ / |det D𝓕^u_G(ξ)| ≤
  ν |⟪t̂,ς̂_G(ξ)⟫| + C cos φ(ξ)` (Paper `eq:crushing`), where `cos φ(ξ) = T.cosAt ℓ i z ξ`
  is `-⟪p,n⟫` at the collision. -/
theorem crushing :
    0 < T.δcr P.toTableConst P.a P.b ∧ (0 < P.νe P.a ∧ P.νe P.a < 1) ∧
    ∀ ξ ∈ Ds, ∀ u : E2, ‖u‖ = 1 →
      ((fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det ≠ 0 ∧
        ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u‖ /
          |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ≤ P.νe P.a) ∧
      (T.TypeN ℓ.toStdGraph P.δ t i z → ξ ∈ T.Dc ℓ.toStdGraph i z →
        -⟪ℓ.vel ξ, T.nAt ℓ.toStdGraph i z ξ⟫ = T.cosAt ℓ.toStdGraph i z ξ ∧
        ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u‖ /
          |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ≤
            P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z ξ⟫| +
              T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z ξ) := by
  have hS : T.StarStep P ℓ t i z Ds :=
    ⟨hP, hℓ, (hδ.trans (min_le_left _ _)).trans (min_le_left _ _), hs, hD⟩
  refine ⟨T.δcr_pos P.a_pos P.b_pos, ⟨P.νe_pos P.a_pos, P.νe_lt_one P.a_pos⟩, fun ξ hξ u hu => ?_⟩
  have hd := hS.det_Fu_ne_zero hξ₀ hR hξ
  have hd' := abs_pos.2 hd
  refine ⟨⟨hd, (div_le_iff₀ hd').2 (hS.crushing_all hξ₀ hR hξ hu)⟩, fun hN hξc => ?_⟩
  refine ⟨(colPt hP hℓ hS.small₀ hs hN.1 hξc).cos_eq, (div_le_iff₀ hd').2 ?_⟩
  have hDs : Ds = T.Dc ℓ.toStdGraph i z := by
    have htc := T.types_cases ℓ.toStdGraph P.δ t i z
    rcases hD with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact h
    · rw [h] at hξ; exact absurd hξ.2 (not_lt.2 hξc.2.le)
    · tauto
  subst hDs
  exact norm_le_mul_abs_det _ hu fun v => crushing_dual hP hℓ hδ hs hN hξ₀ hR hξ hu v

/-! ## The weight of a curve -/

/-- **Paper `eq:curve-weight`** Let `σ ⊂ D_*` be a Borel subset of a countable union of Lipschitz curves,
with unit normal `n` (`IsUnitNormal`), hence unit tangent `t̂ = n^⊥`, and let `ρ ≥ 0` be Borel on
`D_*`. Then, with `Υ` the inverse of `𝓕^u_G`,

`∫_{𝓕^u_G(σ)} ρ∘Υ |det DΥ| dℋ¹ = ∫_σ ρ ‖D𝓕^u_G t̂‖ / |det D𝓕^u_G| dℋ¹`. -/
theorem curve_weight {σ : Set E2} (hσ : MeasurableSet σ) (hσD : σ ⊆ Ds) (hσc : CurveCovered σ)
    {n : E2 → E2} (hn : IsUnitNormal σ n) {ρ : E2 → ℝ≥0∞} (hρ : Measurable (Ds.indicator ρ)) :
    ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ, ρ (T.Ups ℓ.toStdGraph t R ξ₀ Ds y) *
        ENNReal.ofReal |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) y).det| ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal (‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x (rot90 (n x))‖ /
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|) ∂μH[1] := by
  classical
  have hS : T.StarStep P ℓ t i z Ds :=
    ⟨hP, hℓ, (hδ.trans (min_le_left _ _)).trans (min_le_left _ _), hs, hD⟩
  obtain ⟨hinj, hopen, hY⟩ := hS.diffeo hξ₀ hR
  set F := T.Fu ℓ.toStdGraph t R ξ₀ with hF
  set Y := T.Ups ℓ.toStdGraph t R ξ₀ Ds with hYdef
  set J := F '' Ds with hJ
  have hFc : ∀ x ∈ Ds, ContDiffAt ℝ 1 F x := fun x hx => hS.contDiffAt_Fu hx
  -- a Borel extension of the new density
  set g : E2 → ℝ≥0∞ := J.indicator fun y => ρ (Y y) * ENNReal.ofReal |(fderiv ℝ Y y).det| with hg
  have hgm : Measurable g := by
    have h1 : Measurable (J.piecewise Y fun _ => 0) :=
      ContinuousOn.measurable_piecewise (fun y hy => (hY y hy).continuousAt.continuousWithinAt)
        continuousOn_const hopen.measurableSet
    have h2 : Measurable fun y => |(fderiv ℝ Y y).det| :=
      continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Y))
    have h3 : g = J.indicator fun y =>
        Ds.indicator ρ (J.piecewise Y (fun _ => 0) y) * ENNReal.ofReal |(fderiv ℝ Y y).det| := by
      refine indicator_congr fun y hy => ?_
      rw [piecewise_eq_of_mem _ _ _ hy, indicator_of_mem (StarStep.Ups_mem hy)]
    rw [h3]
    exact ((hρ.comp h1).mul h2.ennreal_ofReal).indicator hopen.measurableSet
  have himm : MeasurableSet (F '' σ) :=
    hσ.image_of_continuousOn_injOn (fun x hx => (hFc x (hσD hx)).continuousAt.continuousWithinAt)
      (hinj.mono hσD)
  have e1 : ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ Y y).det| ∂μH[1] =
      ∫⁻ y in F '' σ, g y ∂μH[1] :=
    setLIntegral_congr_fun himm fun y hy => by rw [hg, indicator_of_mem (image_mono hσD hy)]
  rw [e1, lintegral_image_normal hS.isOpen hFc hinj hσ hσD hσc hn hgm]
  refine setLIntegral_congr_fun hσ fun x hx => ?_
  have hxD := hσD hx
  have h1 : (fderiv ℝ Y (F x)).det * (fderiv ℝ F x).det = 1 := hS.det_mul_det hξ₀ hR hxD
  have h2 : |(fderiv ℝ Y (F x)).det| = |(fderiv ℝ F x).det|⁻¹ := by
    rw [← abs_inv]; congr 1; exact eq_inv_of_mul_eq_one_left h1
  change g (F x) * _ = _
  rw [hg, indicator_of_mem (mem_image_of_mem F hxD), show Y (F x) = x from hS.Ups_Fu hξ₀ hR hxD, h2,
    mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv,
    mul_comm _ |_|⁻¹]

/-- The crushing law for the weight of a curve `σ ⊂ D_*`, with the new density `ρ_1` of the paper
`eq:density1`: `𝔓_1(𝓕^u_G(σ)) ≤ ν 𝔓(σ)` and, for a step of type N and `σ ⊂ D_c`,
`𝔓_1(𝓕^u_G(σ)) ≤ ∫_σ ρ (ν |⟪t̂,ς̂_G⟫| + C cos φ) dℋ¹`, with `t̂ = n^⊥` the unit tangent of `σ`. -/
theorem crushing_curve {σ : Set E2} (hσ : MeasurableSet σ) (hσD : σ ⊆ Ds) (hσc : CurveCovered σ)
    {n : E2 → E2} (hn : IsUnitNormal σ n) :
    ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ, ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] ≤
        ENNReal.ofReal (P.νe P.a) * ∫⁻ x in σ, ENNReal.ofReal (ℓ.ρ x) ∂μH[1] ∧
    (T.TypeN ℓ.toStdGraph P.δ t i z → σ ⊆ T.Dc ℓ.toStdGraph i z →
      ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ, ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] ≤
        ∫⁻ x in σ, ENNReal.ofReal (ℓ.ρ x *
          (P.νe P.a * |⟪rot90 (n x), T.unitNormal ℓ.toStdGraph i z x⟫| +
            T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z x)) ∂μH[1]) := by
  classical
  have hS : T.StarStep P ℓ t i z Ds :=
    ⟨hP, hℓ, (hδ.trans (min_le_left _ _)).trans (min_le_left _ _), hs, hD⟩
  obtain ⟨-, ⟨hν, -⟩, hlaw⟩ := crushing hP hℓ hδ hs hD hξ₀ hR
  have hpos : ∀ x ∈ Ds, 0 < ℓ.ρ x := fun x hx => hℓ.ρ_pos x (hS.subset hx)
  have hρm : Measurable (Ds.indicator fun x => ENNReal.ofReal (ℓ.ρ x)) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
      (hℓ.continuousOn_ρ.mono hS.subset)) continuousOn_const hS.isOpen.measurableSet
  have hw := curve_weight hP hℓ hδ hs hD hξ₀ hR hσ hσD hσc hn hρm
  have himm : MeasurableSet (T.Fu ℓ.toStdGraph t R ξ₀ '' σ) :=
    hσ.image_of_continuousOn_injOn
      (fun x hx => (hS.contDiffAt_Fu (hσD hx)).continuousAt.continuousWithinAt)
      ((hS.diffeo hξ₀ hR).1.mono hσD)
  have e1 : ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ,
        ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] =
      ∫⁻ x in σ, ENNReal.ofReal (ℓ.ρ x) *
        ENNReal.ofReal (‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x (rot90 (n x))‖ /
          |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|) ∂μH[1] := by
    rw [← hw]
    refine setLIntegral_congr_fun himm fun y hy => ?_
    rw [← ENNReal.ofReal_mul (hpos _ (StarStep.Ups_mem (image_mono hσD hy))).le]
    rfl
  have hun : ∀ x, ‖rot90 (n x)‖ = 1 := fun x => (norm_rot90 _).trans (hn.norm_eq_one x)
  rw [e1]
  refine ⟨?_, fun hN hσc' => ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hσ fun x hx => ?_
    rw [mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hlaw x (hσD hx) _ (hun x)).1.2) _
  · refine setLIntegral_mono' hσ fun x hx => ?_
    rw [← ENNReal.ofReal_mul (hpos x (hσD hx)).le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((hlaw x (hσD hx) _ (hun x)).2 hN (hσc' hx)).2 (hpos x (hσD hx)).le)

end Law

end Table

end Billiard3D
