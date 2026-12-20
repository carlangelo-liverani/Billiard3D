module

public import Billiard3D.WStep.DirectionsCore
public import Billiard3D.Steps.Crushing
public import Billiard3D.Steps.ImageExtension
public import Billiard3D.Steps.JacobianCore

/-!
# The colliding side: the stretched direction (Paper `sec:aligned`)

Setting as in `Crushing.lean`, but the chart is based at any `ξ₀ ∈ ℝ²`. The base point enters only through
the bound `‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_*`, `p_{G_1} = p(t,ξ₀)`, with `K² δ ≤ 1 - ν_*`: this is
`Table.ChartStep`. If `ξ₀ ∈ D_*` it holds with `K = T.Cp c b` (`StarStep.chartStep`).

* `Table.uStr`: the stretched direction `û(ξ) = π η̂₊(ξ) / ‖π η̂₊(ξ)‖`.
* `Table.StarStep.fderiv_col`, `Table.StarStep.fderiv_free`: the differential of `𝓕^u_G` (Paper
  `eq:DF-factors`).
* `Table.u_const`: Paper `lem:u-const`.

The directional weights are in `DirectionsAligned.lean`, Paper `lem:free-directions` in
`DirectionsInverse.lean`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {K : ℝ}

/-! ## The chart -/

/-- The setting of Paper `sec:graph`, with a chart based at any point `ξ₀` (also outside `D_*`) such that
`‖p(t,ξ) - p(t,ξ₀)‖ ≤ K δ^{1/2}` on `D_*`, and `K² δ ≤ 1 - ν_*`. -/
structure ChartStep (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (K : ℝ) : Prop where
  st : T.StarStep P ℓ t i z Ds
  rot : R e3 = T.imVel ℓ.toStdGraph t ξ₀
  near : ∀ ξ ∈ Ds, ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ₀‖ ≤ K * √P.δ
  small : K ^ 2 * P.δ ≤ 1 - P.νs P.a

/-- If `ξ₀ ∈ D_*` the bound holds with `K = C_p`. -/
lemma StarStep.chartStep (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) :
    T.ChartStep P ℓ t i z Ds ξ₀ R (T.Cp P.toTableConst P.b) :=
  ⟨h, hR, fun _ hξ => h.norm_imVel_sub_le hξ hξ₀, T.small_gr P.δ_pos h.small⟩

namespace ChartStep

variable (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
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

/-- Paper `lem:expansion`, in this chart. -/
lemma expansion_bound (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ := ⟨_, rfl⟩
  have e : T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ = projE (R.symm Δ) := by
    rw [Fu, Fu, ← map_sub, ← map_sub, hΔ, sub_sub_sub_cancel_right]
  have hm := (abs_fl_le_fm_iff _ _).1 (h.st.monotone_image _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    _ ⟨_, ⟨ξ', hξ', rfl⟩, rfl⟩)
  change ⟪T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ, T.imVel ℓ.toStdGraph t ξ⟫ ≤ 0 ∧
    0 ≤ ⟪T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ, T.imVel ℓ.toStdGraph t ξ'⟫ at hm
  rw [← hΔ] at hm
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  have hνe := P.νe_pos P.a_pos
  have key : ∀ ζ ∈ Ds, |⟪Δ, T.imVel ℓ.toStdGraph t ζ - R e3⟫| ≤ ‖Δ‖ * √(1 - P.νs P.a) :=
    fun ζ hζ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (h.near_sq hζ)) (norm_nonneg _))
  have k1 := abs_le.1 (key ξ hξ)
  have k2 := abs_le.1 (key ξ' hξ')
  rw [inner_sub_right] at k1 k2
  have k3 : ((R.symm Δ) 2) ^ 2 ≤ ‖Δ‖ ^ 2 * (1 - P.νs P.a) := by
    have : (‖Δ‖ * √(1 - P.νs P.a)) ^ 2 = ‖Δ‖ ^ 2 * (1 - P.νs P.a) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [← this, symm_two, real_inner_comm]
    exact sq_le_sq' (by linarith) (by linarith)
  have k4 : P.νe P.a * ‖Δ‖ ≤ ‖projE (R.symm Δ)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, sq, P.νe_mul_self P.a_pos, norm_sq_projE, LinearIsometryEquiv.norm_map]
    linarith
  have h2 := (separation_star h.st.const h.st.gen h.st.small₀ h.st.step h.st.star).2 ξ hξ ξ' hξ'
  have h3 := (ℓ.norm_sub_le_norm_pos_sub ξ ξ').trans h2
  rw [← hΔ, ← P.νe_mul_self P.a_pos, mul_assoc] at h3
  rw [e, inv_mul_le_iff₀ hνe]
  exact h3.trans (mul_le_mul_of_nonneg_left k4 hνe.le)

lemma hasFDerivAt_Fu (hξ : ξ ∈ Ds) : HasFDerivAt (T.Fu ℓ.toStdGraph t R ξ₀)
    (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ) ξ :=
  ((h.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hξ).differentiableAt one_ne_zero).hasFDerivAt

/-- `‖D𝓕^u_G v‖ ≥ ν⁻¹ ‖v‖`. -/
lemma le_norm_fderiv_Fu (hξ : ξ ∈ Ds) (v : E2) :
    (P.νe P.a)⁻¹ * ‖v‖ ≤ ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v‖ := by
  refine le_norm_fderiv (h.hasFDerivAt_Fu hξ) ?_ v
  filter_upwards [h.st.isOpen.mem_nhds hξ] with y hy using h.expansion_bound hξ hy

lemma norm_le_fderiv_Fu (hξ : ξ ∈ Ds) (v : E2) :
    ‖v‖ ≤ P.νe P.a * ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v‖ := by
  rw [← inv_mul_le_iff₀ (P.νe_pos P.a_pos)]; exact h.le_norm_fderiv_Fu hξ v

lemma det_ne_zero (hξ : ξ ∈ Ds) : (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det ≠ 0 :=
  det_ne_zero_of_le (inv_pos.2 (P.νe_pos P.a_pos)) (h.le_norm_fderiv_Fu hξ)

end ChartStep

/-! ## The differential -/

lemma fderiv_Fu_apply {W : StdGraph} {L : E2 →L[ℝ] E3 × E3}
    (hL : HasFDerivAt (fun ζ => T.flow t (W.phase ζ)) L ξ) (v : E2) :
    fderiv ℝ (T.Fu W t R ξ₀) ξ v = projE (R.symm (L v).1) := by
  have k1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := T.flow t (W.phase ξ))).comp ξ hL
  have k2 := k1.sub_const (T.imPos W t ξ₀)
  have h1 : HasFDerivAt (T.Fu W t R ξ₀)
      (projE ∘L (R.symm : E3 →L[ℝ] E3) ∘L ContinuousLinearMap.fst ℝ E3 E3 ∘L L) ξ :=
    projE.hasFDerivAt.comp ξ ((R.symm : E3 →L[ℝ] E3).hasFDerivAt.comp ξ k2)
  rw [h1.fderiv]; rfl

lemma inner_B_dpos (h : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (v : E2) :
    ⟪ℓ.B ξ (ℓ.dpos ξ v), ℓ.vel ξ⟫ = 0 := by
  rw [StdGraph.B_symm (h.gen.graph.contDiffAt_of_mem (h.subset hξ)), ℓ.B_vel, inner_zero_right]

/-- `D𝓕^u_G v = π U` with `U = (Id + sΘ) y ∈ p₊^⊥`, `y = 𝓡 (Id + τB_G) D𝐆 v` (Paper `eq:DF-factors`). -/
lemma StarStep.fderiv_col (h : T.StarStep P ℓ t i z Ds)
    (hcol : ∀ ζ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ζ) (hξ : ξ ∈ Ds) (v : E2) :
    ∃ U y : E3, U = y + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ y ∧
      reflOp (T.nAt ℓ.toStdGraph i z ξ) y =
        ℓ.dpos ξ v + T.tauAt ℓ.toStdGraph i z ξ • ℓ.B ξ (ℓ.dpos ξ v) ∧
      ⟪U, T.imVel ℓ.toStdGraph t ξ⟫ = 0 ∧
      fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v = projE (R.symm U) := by
  have c1 := hcol ξ hξ
  have hW := h.gen.graph
  have hu := isUnit_one_add_smul (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) c1.tau_nonneg
    (hW.B_nonneg' P.a_pos.le c1.mem)
  obtain ⟨L, hL, hLv⟩ := ColPt.hasFDerivAt_im h.isOpen hξ hcol (hW.contDiffAt_of_mem c1.mem)
  refine ⟨(L v).1, reflOp (T.nAt ℓ.toStdGraph i z ξ)
    (ℓ.dpos ξ v + T.tauAt ℓ.toStdGraph i z ξ • ℓ.B ξ (ℓ.dpos ξ v)), ?_,
    reflOp_reflOp c1.norm_n _, ?_, fderiv_Fu_apply hL v⟩
  · rw [hLv]
    have k := dPhiOne_fst c1.norm_n (ℓ.norm_vel ξ) c1.inner_neg.ne (T.radius i)⁻¹
      (T.tauAt ℓ.toStdGraph i z ξ) t hu (ℓ.dpos ξ v)
    rw [ContinuousLinearMap.coe_coe] at k
    exact k
  · rw [hLv, c1.imVel_eq]
    refine (dPhiOne_contact c1.norm_n c1.inner_neg.ne _ _ _ (ℓ.inner_dpos_vel ξ v) ?_).1
    exact inner_B_dpos h hξ v

/-- `D𝓕^u_G v = π U` with `U = (Id + tB_G) D𝐆 v ∈ p^⊥`, if there are no collisions. -/
lemma StarStep.fderiv_free (h : T.StarStep P ℓ t i z Ds)
    (hno : ∀ ζ ∈ Ds, ¬ T.ColBy (ℓ.phase ζ) t) (hξ : ξ ∈ Ds) (v : E2) :
    ∃ U : E3, U = ℓ.dpos ξ v + t • ℓ.B ξ (ℓ.dpos ξ v) ∧ ⟪U, T.imVel ℓ.toStdGraph t ξ⟫ = 0 ∧
      fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v = projE (R.symm U) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_im_free h.isOpen hξ
    (fun ζ hζ => flow_eq_flow0 (hno ζ hζ)) (h.gen.graph.contDiffAt_of_mem (h.subset hξ))
  have e : T.imVel ℓ.toStdGraph t ξ = ℓ.vel ξ := by rw [imVel, flow_eq_flow0 (hno ξ hξ)]; rfl
  refine ⟨(L v).1, by rw [hLv], ?_, fderiv_Fu_apply hL v⟩
  rw [hLv, e, inner_add_left, real_inner_smul_left, ℓ.inner_dpos_vel, inner_B_dpos h hξ]; ring

/-! ## The stretched direction -/

/-- `η̂₊ = -η₊ / sin φ` at the collision of `𝔾(ξ)`; `sin φ = ‖η₊‖`. -/
def etaHat (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (ξ : E2) : E3 :=
  -(‖T.etaAt W i z ξ‖⁻¹ • T.etaAt W i z ξ)

/-- The stretched direction `û(ξ) = π η̂₊(ξ) / ‖π η̂₊(ξ)‖`, `π v` the first two coordinates of `R⁻¹ v`. -/
def uStr (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ : E2) : E2 :=
  ‖projE (R.symm (T.etaHat W i z ξ))‖⁻¹ • projE (R.symm (T.etaHat W i z ξ))

/-- `cos φ ≤ C_c δ^{1/2}` on `D_c`, in a step of type N. -/
def Ccos (T : Table) (c : TableConst) (b : ℝ) : ℝ := T.rmin⁻¹ * √(c.Cg b)

/-- The constant of Paper `lem:u-const`; it depends only on the table, on the cone and on `K`. -/
def Cu (T : Table) (c : TableConst) (b K : ℝ) : ℝ :=
  4 * (8 * T.Ccos c b * (K + T.Ccos c b) + 16 * T.rmin⁻¹ * lipS b⁻¹ c.R₀)

lemma Ccos_nonneg {c : TableConst} {b : ℝ} : 0 ≤ T.Ccos c b := by
  have := T.rmin_pos
  unfold Ccos; positivity

/-- What is known at a colliding point in a step of type N. -/
structure NearPt (T : Table) (P : Params) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (ξ : E2) :
    Prop where
  cos_pos : 0 < T.cosAt W i z ξ
  cos_le : T.cosAt W i z ξ ≤ T.Ccos P.toTableConst P.b * √P.δ
  norm_eta : 1 / 2 ≤ ‖T.etaAt W i z ξ‖
  perp : tanPerp (T.ctr i z) (W.phase ξ) =
    T.radius i • (T.nAt W i z ξ + T.cosAt W i z ξ • W.vel ξ)
  norm_perp : ‖T.nAt W i z ξ + T.cosAt W i z ξ • W.vel ξ‖ = ‖T.etaAt W i z ξ‖
  perp_ge : T.rmin / 2 ≤ ‖tanPerp (T.ctr i z) (W.phase ξ)‖

section TypeN

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ) (hδ₀ : P.δ ≤ P.δ₀ P.b)
  (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
  (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
include hP hℓ hδ₀ hδ hs hN

lemma nearPt (hξ : ξ ∈ T.Dc ℓ.toStdGraph i z) : T.NearPt P ℓ.toStdGraph i z ξ := by
  have hC := colPt hP hℓ hδ₀ hs hN.1 hξ
  have hNT := ((types hP hℓ hδ₀ hs).2 hN).1
  have hr := T.radius_pos i
  have hrm := T.rmin_pos
  have hcg := P.one_le_Cg P.b_pos
  have hd := P.δ_pos
  obtain ⟨c, hc⟩ : ∃ c, c = T.cosAt ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ hC.cos_pos
  have h1 : c ≤ (T.radius i)⁻¹ * (√(P.Cg P.b) * √P.δ) := by
    have := hNT.tanCos_le hξ
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by linarith)] at this
    rw [hc]; exact this
  have h2 : c ≤ T.Ccos P.toTableConst P.b * √P.δ := by
    refine h1.trans ?_
    rw [Ccos, mul_assoc]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hrm (T.rmin_le i)) (by positivity)
  have h3 : P.Cg P.b * P.δ ≤ 3 / 4 * T.rmin ^ 2 := by
    have e1 := hδ
    rw [Table.δtg, le_div_iff₀ (by linarith)] at e1
    linarith
  have h4 : c ^ 2 ≤ 3 / 4 := by
    have e := pow_le_pow_left₀ hc0.le h2 2
    rw [Ccos, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hd.le] at e
    calc c ^ 2 ≤ T.rmin⁻¹ ^ 2 * (P.Cg P.b * P.δ) := by linarith
      _ ≤ T.rmin⁻¹ ^ 2 * (3 / 4 * T.rmin ^ 2) := by gcongr
      _ = 3 / 4 := by field_simp
  have h5 : ‖T.etaAt ℓ.toStdGraph i z ξ‖ ^ 2 = 1 - c ^ 2 := by
    rw [etaAt, norm_etaOut_sq hC.norm_n (ℓ.norm_vel ξ), hC.cos_eq, hc]
  have h6 : 1 / 2 ≤ ‖T.etaAt ℓ.toStdGraph i z ξ‖ :=
    abs_le_of_sq_le_sq' (by rw [h5]; linarith) (norm_nonneg _) |>.2
  have h7 : ‖T.nAt ℓ.toStdGraph i z ξ + T.cosAt ℓ.toStdGraph i z ξ • ℓ.vel ξ‖ =
      ‖T.etaAt ℓ.toStdGraph i z ξ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h5, norm_add_sq_real, real_inner_smul_right,
      norm_smul, hC.norm_n, ℓ.norm_vel, real_inner_comm, ← hc, Real.norm_eq_abs, mul_one, sq_abs,
      show ⟪ℓ.vel ξ, T.nAt ℓ.toStdGraph i z ξ⟫ = -c by rw [hc, ← hC.cos_eq]; ring]
    ring
  refine ⟨hC.cos_pos, hc ▸ h2, h6, ?_, h7, ?_⟩
  · have hpp : ⟪ℓ.vel ξ, ℓ.vel ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ℓ.norm_vel]; norm_num
    have e1 : (ℓ.phase ξ).1 - T.ctr i z =
        T.radius i • T.nAt ℓ.toStdGraph i z ξ - T.tauAt ℓ.toStdGraph i z ξ • ℓ.vel ξ := by
      rw [nAt, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, qAt, tanPoint]
      change _ = ℓ.pos ξ + T.tauAt ℓ.toStdGraph i z ξ • ℓ.vel ξ - T.ctr i z -
        T.tauAt ℓ.toStdGraph i z ξ • ℓ.vel ξ
      change ℓ.pos ξ - _ = _
      abel
    have e2 : tanS (T.ctr i z) (ℓ.phase ξ) =
        -(T.tauAt ℓ.toStdGraph i z ξ + T.radius i * T.cosAt ℓ.toStdGraph i z ξ) := by
      rw [tanS, e1, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      change T.radius i * ⟪T.nAt ℓ.toStdGraph i z ξ, ℓ.vel ξ⟫ -
        T.tauAt ℓ.toStdGraph i z ξ * ⟪ℓ.vel ξ, ℓ.vel ξ⟫ = _
      rw [hpp, real_inner_comm, ← hC.cos_eq]; ring
    rw [tanPerp, e2, e1]
    change _ - _ • ℓ.vel ξ = _
    module
  · exact (div_le_div_of_nonneg_right (T.rmin_le i) zero_le_two).trans (qperp_ge hδ hNT hξ.1)

/-- The variation of `q_⊥/‖q_⊥‖` on `D_c`: at most `16 r_min⁻¹ L δ`, `L` the Lipschitz constant of
`⟪q,p⟫`. -/
lemma norm_perpHat_sub_le (hξ : ξ ∈ T.Dc ℓ.toStdGraph i z) (hξ' : ξ' ∈ T.Dc ℓ.toStdGraph i z) :
    ‖‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖⁻¹ • tanPerp (T.ctr i z) (ℓ.phase ξ) -
      ‖tanPerp (T.ctr i z) (ℓ.phase ξ')‖⁻¹ • tanPerp (T.ctr i z) (ℓ.phase ξ')‖ ≤
      16 * T.rmin⁻¹ * lipS P.b⁻¹ P.R₀ * P.δ := by
  have hC := colPt hP hℓ hδ₀ hs hN.1 hξ
  have n1 := nearPt hP hℓ hδ₀ hδ hs hN hξ
  have n2 := nearPt hP hℓ hδ₀ hδ hs hN hξ'
  have hrm := T.rmin_pos
  have hb := inv_pos.2 P.b_pos
  have hR := P.R₀_pos
  have hmeets : T.Meets P.toTableConst ℓ.toStdGraph i z := by
    obtain ⟨H, a1, -, -, -⟩ := hC.hit
    refine ⟨ξ, hξ.1, T.tauAt ℓ.toStdGraph i z ξ, hC.tau_nonneg, hC.tau_le, ?_⟩
    have := H.on_sphere; rw [a1] at this; exact this.le
  have hv := norm_vel_sub_le_inv P.a_pos.le hℓ.graph hξ.1 hξ'.1
  have hq := hmeets.norm_le hP hℓ.graph hξ'.1
  have hS := abs_tanS_sub_le (c := T.ctr i z) (y := ℓ.phase ξ) (y' := ℓ.phase ξ')
    (ℓ.norm_vel ξ) hq hv
  have hS' := abs_tanS_le (c := T.ctr i z) (y := ℓ.phase ξ') (ℓ.norm_vel ξ') hq
  have hd := hℓ.graph.norm_pos_sub_lt hξ.1 hξ'.1
  change |_| ≤ _ * ‖ℓ.pos ξ - ℓ.pos ξ'‖ at hS
  obtain ⟨d, hdd⟩ : ∃ d, d = ‖ℓ.pos ξ - ℓ.pos ξ'‖ := ⟨_, rfl⟩
  rw [← hdd] at hv hS hd
  have hd0 : 0 ≤ d := hdd ▸ norm_nonneg _
  have hdiff : ‖tanPerp (T.ctr i z) (ℓ.phase ξ) - tanPerp (T.ctr i z) (ℓ.phase ξ')‖ ≤
      2 * lipS P.b⁻¹ P.R₀ * d := by
    have e : tanPerp (T.ctr i z) (ℓ.phase ξ) - tanPerp (T.ctr i z) (ℓ.phase ξ') =
        (ℓ.pos ξ - ℓ.pos ξ') - (tanS (T.ctr i z) (ℓ.phase ξ) - tanS (T.ctr i z) (ℓ.phase ξ')) •
          ℓ.vel ξ - tanS (T.ctr i z) (ℓ.phase ξ') • (ℓ.vel ξ - ℓ.vel ξ') := by
      rw [tanPerp, tanPerp]
      change ℓ.pos ξ - _ - _ • ℓ.vel ξ - (ℓ.pos ξ' - _ - _ • ℓ.vel ξ') = _
      module
    rw [e]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, ℓ.norm_vel, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, ← hdd]
    have := mul_le_mul hS' hv (norm_nonneg _) hR.le
    have e2 : lipS P.b⁻¹ P.R₀ = 1 + P.R₀ * P.b⁻¹ := rfl
    rw [e2] at hS ⊢
    linarith
  have p1 : 0 < ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ := by linarith [n1.perp_ge]
  have p2 : 0 < ‖tanPerp (T.ctr i z) (ℓ.phase ξ')‖ := by linarith [n2.perp_ge]
  refine (norm_unit_sub_le (norm_pos_iff.1 p1) (norm_pos_iff.1 p2)).trans ?_
  rw [div_le_iff₀ p1]
  have hl := P.lipS_nonneg P.b_pos
  calc 2 * ‖tanPerp (T.ctr i z) (ℓ.phase ξ) - tanPerp (T.ctr i z) (ℓ.phase ξ')‖
      ≤ 2 * (2 * lipS P.b⁻¹ P.R₀ * (2 * P.δ)) := by
        refine mul_le_mul_of_nonneg_left (hdiff.trans ?_) zero_le_two
        exact mul_le_mul_of_nonneg_left hd.le (by positivity)
    _ = 16 * T.rmin⁻¹ * lipS P.b⁻¹ P.R₀ * P.δ * (T.rmin / 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left n1.perp_ge (by have := P.δ_pos; positivity)

end TypeN

/-- `π η̂₊` is close to `-π q_⊥/‖q_⊥‖`, and `‖π η̂₊‖ ≥ 1/2`. -/
lemma ChartStep.norm_proj_etaHat_add_le (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) (hξ : ξ ∈ Ds) :
    ‖projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ)) +
      projE (R.symm (‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖⁻¹ • tanPerp (T.ctr i z) (ℓ.phase ξ)))‖ ≤
      4 * T.Ccos P.toTableConst P.b * (K + T.Ccos P.toTableConst P.b) * P.δ ∧
    1 / 2 ≤ ‖projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ))‖ ∧ ‖T.etaHat ℓ.toStdGraph i z ξ‖ = 1 ∧
    ⟪T.etaHat ℓ.toStdGraph i z ξ, T.imVel ℓ.toStdGraph t ξ⟫ = 0 := by
  have hξc : ξ ∈ T.Dc ℓ.toStdGraph i z := hDs ▸ hξ
  have hC := colPt h.st.const h.st.gen h.st.small₀ h.st.step hN.1 hξc
  have g := nearPt h.st.const h.st.gen h.st.small₀ hδ h.st.step hN hξc
  have hr := T.radius_pos i
  obtain ⟨c, hc⟩ : ∃ c, c = T.cosAt ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T.nAt ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = T.imVel ℓ.toStdGraph t ξ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = T.etaAt ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  have c0 := g.cos_pos
  have c1 := g.cos_le
  have s0 := g.norm_eta
  have hperp := g.perp
  have hnp := g.norm_perp
  rw [← hc] at c0 c1
  rw [← hη] at s0
  rw [← hc, ← hn] at hperp
  rw [← hc, ← hn, ← hη] at hnp
  have sp : 0 < ‖η‖ := by linarith
  have hcpn : ⟪ℓ.vel ξ, n⟫ = -c := by rw [hc, hn, ← hC.cos_eq]; ring
  -- `η₊ = n - cos φ p₊`, `p₊ = p + 2 cos φ n`
  have e1 : η = n - c • q := by
    rw [hη, etaAt, etaOut, hq, hC.imVel_eq, ← hn, hcpn, neg_neg]
  have e2 : q = ℓ.vel ξ + (2 * c) • n := by
    rw [hq, hC.imVel_eq, ← hn, reflOp_apply, hcpn]; module
  have hqn : ‖q‖ = 1 := by rw [hq]; exact h.st.norm_imVel hξ
  have hn1 : ‖n‖ = 1 := by rw [hn]; exact hC.norm_n
  have hηq : ⟪η, q⟫ = 0 := by
    have : ⟪n, q⟫ = c := by
      rw [e2, inner_add_right, real_inner_smul_right, real_inner_comm, hcpn,
        real_inner_self_eq_norm_sq, hn1]; ring
    rw [e1, inner_sub_left, real_inner_smul_left, this, real_inner_self_eq_norm_sq, hqn]; ring
  have hE : T.etaHat ℓ.toStdGraph i z ξ = -(‖η‖⁻¹ • η) := by rw [hη]; rfl
  have f1 : ‖T.etaHat ℓ.toStdGraph i z ξ‖ = 1 := by
    rw [hE, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ sp.ne']
  have f2 : ⟪T.etaHat ℓ.toStdGraph i z ξ, T.imVel ℓ.toStdGraph t ξ⟫ = 0 := by
    rw [hE, inner_neg_left, real_inner_smul_left, ← hq, hηq, mul_zero, neg_zero]
  refine ⟨?_, ?_, f1, f2⟩
  · have e3 : T.etaHat ℓ.toStdGraph i z ξ +
        ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖⁻¹ • tanPerp (T.ctr i z) (ℓ.phase ξ) =
        (‖η‖⁻¹ * c) • (ℓ.vel ξ + q) := by
      rw [hE, hperp, norm_smul, hnp, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv,
        show (T.radius i)⁻¹ * ‖η‖⁻¹ * T.radius i = ‖η‖⁻¹ by field_simp]
      nth_rewrite 2 [e1]
      module
    rw [← map_add, ← map_add, e3, map_smul, map_smul, norm_smul, map_add, map_add,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have k1 : ‖projE (R.symm q)‖ ≤ K * √P.δ := (norm_proj_le_sub R q).trans (hq ▸ h.near' hξ)
    have k2 : ‖projE (R.symm (ℓ.vel ξ))‖ ≤ K * √P.δ + 2 * c := by
      have : ℓ.vel ξ = q - (2 * c) • n := by rw [e2]; abel
      rw [this, map_sub, map_sub]
      refine (norm_sub_le _ _).trans (add_le_add k1 ?_)
      refine (norm_projE_le _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_smul, hn1, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have k3 : ‖η‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ sp two_pos]; linarith
    have k4 := (norm_add_le (projE (R.symm (ℓ.vel ξ))) (projE (R.symm q))).trans (add_le_add k2 k1)
    obtain ⟨C, hCC⟩ : ∃ C, C = T.Ccos P.toTableConst P.b := ⟨_, rfl⟩
    rw [← hCC] at c1 ⊢
    have hs := Real.sqrt_nonneg P.δ
    have hs2 : √P.δ * √P.δ = P.δ := Real.mul_self_sqrt P.δ_pos.le
    have hC0 : 0 ≤ C := hCC ▸ Ccos_nonneg
    have k5 : ‖projE (R.symm (ℓ.vel ξ)) + projE (R.symm q)‖ ≤ 2 * (K + C) * √P.δ := by linarith
    calc ‖η‖⁻¹ * c * ‖projE (R.symm (ℓ.vel ξ)) + projE (R.symm q)‖
        ≤ 2 * (C * √P.δ) * (2 * (K + C) * √P.δ) := by gcongr
      _ = 4 * C * (K + C) * (√P.δ * √P.δ) := by ring
      _ = _ := by rw [hs2]
  · have := half_norm_le_proj f2 (h.st.norm_imVel hξ) (h.half_le_inner hξ)
    rwa [f1, mul_one] at this

/-- **Paper `lem:u-const` (partial: the bound `‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_c` is the hypothesis
`ChartStep.near`; it is proved for a base point in `D_c`, `StarStep.chartStep`)** (**Paper `eq:u-const`
(partial: as `lem:u-const`)**) In a step of type N, for `δ` small (`ChartStep` and `δ ≤ T.δtg c b`),
`‖û(ξ) - û(ξ')‖ ≤ C δ` for all `ξ, ξ' ∈ D_c`, with `C = T.Cu c b K`. Moreover `û` is a unit vector. -/
theorem u_const (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖T.uStr ℓ.toStdGraph i z R ξ‖ = 1 ∧
    ‖T.uStr ℓ.toStdGraph i z R ξ - T.uStr ℓ.toStdGraph i z R ξ'‖ ≤
      T.Cu P.toTableConst P.b K * P.δ := by
  obtain ⟨a1, a2, -, -⟩ := h.norm_proj_etaHat_add_le hδ hN hDs hξ
  obtain ⟨b1, b2, -, -⟩ := h.norm_proj_etaHat_add_le hδ hN hDs hξ'
  have hq := norm_perpHat_sub_le h.st.const h.st.gen h.st.small₀ hδ h.st.step hN (hDs ▸ hξ)
    (hDs ▸ hξ')
  obtain ⟨v, hv⟩ : ∃ v, v = projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ)) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v, v = projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ')) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖⁻¹ •
    tanPerp (T.ctr i z) (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w, w = ‖tanPerp (T.ctr i z) (ℓ.phase ξ')‖⁻¹ •
    tanPerp (T.ctr i z) (ℓ.phase ξ') := ⟨_, rfl⟩
  rw [← hw, ← hv] at a1
  rw [← hw', ← hv'] at b1
  rw [← hw, ← hw'] at hq
  rw [← hv] at a2
  rw [← hv'] at b2
  have v0 : 0 < ‖v‖ := by linarith
  have v0' : 0 < ‖v'‖ := by linarith
  have k1 : ‖projE (R.symm w) - projE (R.symm w')‖ ≤ ‖w - w'‖ := by
    rw [← map_sub, ← map_sub]
    exact (norm_projE_le _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  have k2 : ‖v - v'‖ ≤ 8 * T.Ccos P.toTableConst P.b * (K + T.Ccos P.toTableConst P.b) * P.δ +
      16 * T.rmin⁻¹ * lipS P.b⁻¹ P.R₀ * P.δ := by
    have e : v - v' = (v + projE (R.symm w)) - (v' + projE (R.symm w')) -
        (projE (R.symm w) - projE (R.symm w')) := by abel
    rw [e]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    linarith
  rw [uStr, uStr, ← hv, ← hv']
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ v0.ne'], ?_⟩
  refine (norm_unit_sub_le (norm_pos_iff.1 v0) (norm_pos_iff.1 v0')).trans ?_
  rw [div_le_iff₀ v0, Cu]
  have k3 := mul_le_mul_of_nonneg_left a2 (norm_nonneg (v - v'))
  have k4 : 0 ≤ (8 * T.Ccos P.toTableConst P.b * (K + T.Ccos P.toTableConst P.b) +
      16 * T.rmin⁻¹ * lipS P.b⁻¹ P.R₀) * P.δ := by linarith [norm_nonneg (v - v')]
  have k5 := mul_le_mul_of_nonneg_left a2 k4
  linarith

end Table

end Billiard3D
