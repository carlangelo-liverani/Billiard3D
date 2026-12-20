module

public import Billiard3D.Steps.GraphInvariance
public import Billiard3D.Steps.JacobianCore
public import Billiard3D.Steps.Layers

/-!
# Density invariance: the Jacobian (Paper `sec:density-inv`)

* `Table.jacobian_collision`, `Table.jacobian_free`: the formulas for `J` in Paper `lem:jacobian`;
* `Table.jacobian`: Paper `lem:jacobian`;
* `Table.logcos`: Paper `lem:logcos`, for two points in the same layer.

`prop:children-densities` is not here (it needs the cutting rule).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology

noncomputable section

namespace Billiard3D

/-! ## Constants -/

/-- A bound of `Θ₀`. -/
def Table.Lth (T : Table) (b : ℝ) : ℝ := b⁻¹ + 4 * T.rmin⁻¹

/-- The lower bound of the last factor of `J`. -/
def Table.mtan (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  min 1 (2 * c.κ * (c.τmin / 4) / (1 + c.τmax * T.Lth b) ^ 2)

/-- The sum of the constants of the five factors. -/
def Table.Cfac (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  4 + 3 * (c.τmax + b⁻¹) + 3 * (c.τmax + T.Lth b) +
    (1 + 2 * T.rmin⁻¹ * (1 + c.τmax * (2 + c.τmax + T.Lth b))) / T.mtan c b

/-- The constant of Paper `lem:jacobian`; it depends only on the table and on `b`. -/
def Table.Cjac (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  T.Cfac c b * (1 + (b⁻¹ + T.Cgap c b + T.Creg c b))

/-- The constant of Paper `lem:logcos`; it depends only on the table and on `b`. -/
def TableConst.Clog (c : TableConst) (b : ℝ) : ℝ := (1 + c.Yc b) * (1 + 2 * c.κ⁻¹)

section Const

variable {T : Table} {c : TableConst} {b : ℝ}

lemma Table.Lth_nonneg (hb : 0 < b) : 0 ≤ T.Lth b := by
  have := T.rmin_pos
  unfold Lth; positivity

lemma Table.mtan_pos (hb : 0 < b) : 0 < T.mtan c b := by
  have h1 := T.Lth_nonneg hb
  have h2 := c.τmax_pos
  have h3 := c.τmin_pos
  have h4 := c.κ_pos
  exact lt_min one_pos (by positivity)

lemma Table.Cfac_ge (hb : 0 < b) : 4 + 3 * c.τmax ≤ T.Cfac c b := by
  have h1 := T.Lth_nonneg hb
  have h2 := c.τmax_pos
  have h3 := T.mtan_pos (c := c) hb
  have h4 := T.rmin_pos
  have h5 := inv_pos.2 hb
  have : 0 ≤ (1 + 2 * T.rmin⁻¹ * (1 + c.τmax * (2 + c.τmax + T.Lth b))) / T.mtan c b := by
    positivity
  unfold Cfac; linarith

end Const

namespace Table

section Step

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2}

/-! ## The determinant of `D𝓕^u_G` -/

/-- If `δq(t) = M δq`, `M p = p(t)` and `δq(t) ⊥ p(t)`, then
`|det D𝓕^u_G| = N⁻¹ |⟪p(t),p_{G_1}⟫| |det M|`. Here `N⁻¹ = (1+‖∇G‖²)^{1/2}` and
`⟪p(t),p_{G_1}⟫` is the third component of `R⁻¹p(t)`. -/
lemma abs_det_fderiv_Fu {W : StdGraph} {L : E2 →L[ℝ] E3 × E3}
    (hL : HasFDerivAt (fun ζ => T.flow t (W.phase ζ)) L ξ) {M : E3 →ₗ[ℝ] E3}
    (hM : ∀ v, (L v).1 = M (W.dpos ξ v)) (hMp : M (W.vel ξ) = T.imVel W t ξ)
    (horth : ∀ v, ⟪(L v).1, T.imVel W t ξ⟫ = 0) (hone : ‖T.imVel W t ξ‖ = 1) :
    |(fderiv ℝ (T.Fu W t R ξ₀) ξ).det| =
      (W.N ξ)⁻¹ * |(R.symm (T.imVel W t ξ)) 2| * |LinearMap.det M| := by
  -- the differential
  have h1 : HasFDerivAt (T.Fu W t R ξ₀)
      (projE ∘L (R.symm : E3 →L[ℝ] E3) ∘L ContinuousLinearMap.fst ℝ E3 E3 ∘L L) ξ := by
    have k1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := T.flow t (W.phase ξ))).comp ξ hL
    have k2 := k1.sub_const (T.imPos W t ξ₀)
    exact (projE.hasFDerivAt.comp ξ ((R.symm : E3 →L[ℝ] E3).hasFDerivAt.comp ξ k2))
  obtain ⟨A, hA⟩ : ∃ A : E2 →ₗ[ℝ] E3, A = R.symm.toLinearMap ∘ₗ M ∘ₗ (W.dpos ξ : E2 →ₗ[ℝ] E3) :=
    ⟨_, rfl⟩
  have hAv : ∀ v, A v = R.symm (L v).1 := fun v => by rw [hA, hM]; rfl
  have e1 : (fderiv ℝ (T.Fu W t R ξ₀) ξ).det = LinearMap.det ((projE : E3 →ₗ[ℝ] E2) ∘ₗ A) := by
    rw [h1.fderiv]
    refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
    rw [LinearMap.comp_apply, hAv]; rfl
  have e2 := det_frameOp (A := A) (u := R.symm (T.imVel W t ξ))
    (fun v => by rw [hAv, R.symm.inner_map_map]; exact horth v)
    (by rw [LinearIsometryEquiv.norm_map, hone])
  -- the frame of `G`
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : E2 →ₗ[ℝ] E3, A₀ = W.rot.symm.toLinearMap ∘ₗ (W.dpos ξ : E2 →ₗ[ℝ] E3) :=
    ⟨_, rfl⟩
  have hA₀v : ∀ v, A₀ v = W.rot.symm (W.dpos ξ v) := fun v => by rw [hA₀]; rfl
  have hvp : W.varpi ξ = W.rot.symm (W.vel ξ) := by
    rw [StdGraph.vel, LinearIsometryEquiv.symm_apply_apply]
  have e3' := det_frameOp (A := A₀) (u := W.varpi ξ)
    (fun v => by rw [hA₀v, hvp, W.rot.symm.inner_map_map]; exact W.inner_dpos_vel ξ v)
    (W.norm_varpi ξ)
  have e4 : (projE : E3 →ₗ[ℝ] E2) ∘ₗ A₀ = LinearMap.id := LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, hA₀v, StdGraph.dpos_apply, LinearIsometryEquiv.symm_apply_apply]
    simp
  have e5 : (W.varpi ξ) 2 = W.N ξ := by
    rw [← W.inner_rot_e3_vel, StdGraph.vel, W.rot.inner_map_map, inner_e3]
  rw [e4, LinearMap.det_id, e5] at e3'
  -- the composition
  have e6 : frameOp A (R.symm (T.imVel W t ξ)) =
      R.symm.toLinearMap ∘ₗ M ∘ₗ W.rot.toLinearMap ∘ₗ frameOp A₀ (W.varpi ξ) :=
    LinearMap.ext fun y => by
      have : W.rot (frameOp A₀ (W.varpi ξ) y) = W.dpos ξ (projE y) + y 2 • W.vel ξ := by
        rw [frameOp_apply, map_add, map_smul, hA₀v, LinearIsometryEquiv.apply_symm_apply]; rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        show W.rot.toLinearMap (frameOp A₀ (W.varpi ξ) y) = _ from this, map_add, map_smul, hMp,
        map_add, map_smul, frameOp_apply, hAv, hM]
      rfl
  have i1 : |LinearMap.det (R.symm.toLinearMap : E3 →ₗ[ℝ] E3)| = 1 :=
    abs_det_isometry fun v => R.symm.norm_map v
  have i2 : |LinearMap.det (W.rot.toLinearMap : E3 →ₗ[ℝ] E3)| = 1 :=
    abs_det_isometry fun v => W.rot.norm_map v
  have hN := W.N_pos ξ
  have e7 : |LinearMap.det (frameOp A₀ (W.varpi ξ))| = (W.N ξ)⁻¹ := by
    have := congrArg abs e3'
    rw [abs_one, abs_mul, abs_of_pos hN] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [e1, e2, e6, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp]
  simp only [abs_mul]
  rw [i1, i2, e7]
  ring

/-- The formula for `J` in Paper `lem:jacobian`, collision:
`J = cos φ |det D𝓕^u_G| = (1+‖∇G‖²)^{1/2} ⟪p₊,p_{G_1}⟫ det(Id+τB_G) det(Id+sΘ₀)
(cos φ + 2κs⟪η₊,v⟫)`, `v = (Id+sΘ₀)⁻¹η₊`, `p_{G_1} = p(t,ξ₀)`. -/
theorem jacobian_collision {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) (hξ : ξ ∈ Ds) :
    T.cosAt ℓ.toStdGraph i z ξ * |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| =
      (ℓ.N ξ)⁻¹ * ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ *
        |LinearMap.det (1 + T.tauAt ℓ.toStdGraph i z ξ • (ℓ.B ξ : E3 →ₗ[ℝ] E3))| *
        |LinearMap.det (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT0 ℓ.toStdGraph i z ξ)| *
        tangFac (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)
          (t - T.tauAt ℓ.toStdGraph i z ξ) (T.curvX ℓ.toStdGraph i z ξ) := by
  have hcol := h.st.colPt_all hcb
  have c1 := hcol ξ hξ
  have hα := P.a_pos.le
  have hr := inv_pos.2 (T.radius_pos i)
  have hW := h.st.gen.graph
  have hB0 := hW.B_nonneg' hα c1.mem
  have hu := isUnit_one_add_smul (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) c1.tau_nonneg hB0
  obtain ⟨x1, x2, x3⟩ := c1.curvX_props hα hW
  have hk : 0 < -⟪ℓ.vel ξ, T.nAt ℓ.toStdGraph i z ξ⟫ := by rw [c1.cos_eq]; exact c1.cos_pos
  have hT0 := thetaZero_nonneg (X := T.curvX ℓ.toStdGraph i z ξ) c1.norm_n (ℓ.norm_vel ξ) hr.le hk x2
  have hu0 := isUnit_one_add_smul c1.s_nonneg hT0
  obtain ⟨L, hL, hLv⟩ := ColPt.hasFDerivAt_im h.st.isOpen hξ hcol (hW.contDiffAt_of_mem c1.mem)
  have hX0 : T.curvX ℓ.toStdGraph i z ξ (ℓ.vel ξ) = 0 := Uop_apply_of_eq_zero (ℓ.B_vel ξ)
  obtain ⟨M, hM⟩ : ∃ M : E3 →ₗ[ℝ] E3, M =
      (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ) *
        (reflOp (T.nAt ℓ.toStdGraph i z ξ) *
          (1 + T.tauAt ℓ.toStdGraph i z ξ • (ℓ.B ξ : E3 →ₗ[ℝ] E3))) := ⟨_, rfl⟩
  have hBv : (1 + T.tauAt ℓ.toStdGraph i z ξ • (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (ℓ.vel ξ) = ℓ.vel ξ := by
    rw [show (1 + T.tauAt ℓ.toStdGraph i z ξ • (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (ℓ.vel ξ) =
      ℓ.vel ξ + T.tauAt ℓ.toStdGraph i z ξ • ℓ.B ξ (ℓ.vel ξ) from rfl, ℓ.B_vel, smul_zero, add_zero]
  have hTp : T.curvT ℓ.toStdGraph i z ξ (reflOp (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)) = 0 := by
    rw [curvT, thetaOp_eq_Kop c1.norm_n (ℓ.norm_vel ξ) c1.inner_neg.ne]
    exact Kop_apply_pout c1.norm_n c1.inner_neg.ne _ hX0
  have key := abs_det_fderiv_Fu (R := R) (ξ₀ := ξ₀) hL (M := M) (fun v => by
      rw [hLv, hM]
      have k := dPhiOne_fst c1.norm_n (ℓ.norm_vel ξ) c1.inner_neg.ne (T.radius i)⁻¹
        (T.tauAt ℓ.toStdGraph i z ξ) t hu (ℓ.dpos ξ v)
      rw [ContinuousLinearMap.coe_coe] at k
      exact k)
    (by
      rw [hM, mul_apply_eq_comp, mul_apply_eq_comp, hBv, c1.imVel_eq]
      rw [show (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ)
        (reflOp (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)) =
          reflOp (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ) + (t - T.tauAt ℓ.toStdGraph i z ξ) •
            T.curvT ℓ.toStdGraph i z ξ (reflOp (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)) from rfl,
        hTp, smul_zero, add_zero])
    (fun v => by
      rw [hLv, c1.imVel_eq]
      refine (dPhiOne_contact c1.norm_n c1.inner_neg.ne _ _ _ (ℓ.inner_dpos_vel ξ v) ?_).1
      change ⟪ℓ.B ξ (ℓ.dpos ξ v), ℓ.vel ξ⟫ = 0
      rw [StdGraph.B_symm (hW.contDiffAt_of_mem c1.mem), ℓ.B_vel, inner_zero_right])
    (h.st.norm_imVel hξ)
  have eu : (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 =
      ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ := by
    rw [← inner_e3, ← R.inner_map_map, h.rot, R.apply_symm_apply]
  have hupos := h.symm_imVel_pos hξ
  have hdM : |LinearMap.det M| =
      |LinearMap.det (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ)| *
        |LinearMap.det (1 + T.tauAt ℓ.toStdGraph i z ξ • (ℓ.B ξ : E3 →ₗ[ℝ] E3))| := by
    rw [hM, map_mul, map_mul, abs_mul, abs_mul,
      abs_det_isometry (A := reflOp (T.nAt ℓ.toStdGraph i z ξ)) (norm_reflOp c1.norm_n), one_mul]
  have hcd := cos_mul_det (X := T.curvX ℓ.toStdGraph i z ξ) hk.ne' hu0
  have hf : 0 < tangFac (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)
      (t - T.tauAt ℓ.toStdGraph i z ξ) (T.curvX ℓ.toStdGraph i z ξ) := by
    refine lt_of_lt_of_le ?_ (tangFac_ge (S := t - T.tauAt ℓ.toStdGraph i z ξ)
      (Λ := P.b⁻¹ + 4 * (T.radius i)⁻¹) hr le_rfl (by linarith [P.τmin_pos] : 0 < P.τmin / 4) c1.le_s
      le_rfl c1.norm_n (ℓ.norm_vel ξ) hk x2 (by have := inv_pos.2 P.b_pos; positivity)
      (norm_thetaZero_le c1.norm_n (ℓ.norm_vel ξ) hr.le x3))
    have := inv_pos.2 P.b_pos
    have := c1.s_nonneg
    have := P.τmin_pos
    exact lt_min one_pos (by positivity)
  have hcd' : T.cosAt ℓ.toStdGraph i z ξ *
      |LinearMap.det (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ)| =
      |LinearMap.det (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT0 ℓ.toStdGraph i z ξ)| *
        tangFac (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)
          (t - T.tauAt ℓ.toStdGraph i z ξ) (T.curvX ℓ.toStdGraph i z ξ) := by
    have := congrArg abs hcd
    rw [abs_mul, abs_mul, abs_of_pos hf, abs_of_pos hk, c1.cos_eq] at this
    exact this
  rw [key, abs_of_pos hupos, eu, hdM]
  calc _ = (ℓ.N ξ)⁻¹ * ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ *
        |LinearMap.det (1 + T.tauAt ℓ.toStdGraph i z ξ • (ℓ.B ξ : E3 →ₗ[ℝ] E3))| *
        (T.cosAt ℓ.toStdGraph i z ξ *
          |LinearMap.det (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ)|) := by
        ring
    _ = _ := by rw [hcd']; ring

/-- The formula for `J` in Paper `lem:jacobian`, no collision:
`J = |det D𝓕^u_G| = (1+‖∇G‖²)^{1/2} ⟪p,p_{G_1}⟫ det(Id+tB_G)`. -/
theorem jacobian_free {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hno : ∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t)
    (hξ : ξ ∈ Ds) :
    T.imVel ℓ.toStdGraph t ξ = ℓ.vel ξ ∧
    |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| =
      (ℓ.N ξ)⁻¹ * ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ *
        |LinearMap.det (1 + t • (ℓ.B ξ : E3 →ₗ[ℝ] E3))| := by
  have hW := h.st.gen.graph
  have hfl : ∀ ξ ∈ Ds, T.flow t (ℓ.phase ξ) = flow0 t (ℓ.phase ξ) := fun ξ hξ =>
    flow_eq_flow0 (hno ξ hξ)
  have hG := hW.contDiffAt_of_mem (h.st.subset hξ)
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_im_free h.st.isOpen hξ hfl hG
  have hv : T.imVel ℓ.toStdGraph t ξ = ℓ.vel ξ := by rw [imVel, hfl ξ hξ]; rfl
  refine ⟨hv, ?_⟩
  have key := abs_det_fderiv_Fu (R := R) (ξ₀ := ξ₀) hL (M := 1 + t • (ℓ.B ξ : E3 →ₗ[ℝ] E3))
    (fun v => by rw [hLv]; rfl)
    (by
      rw [hv, show (1 + t • (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (ℓ.vel ξ) = ℓ.vel ξ + t • ℓ.B ξ (ℓ.vel ξ) from rfl,
        ℓ.B_vel, smul_zero, add_zero])
    (fun v => by
      rw [hLv, hv]
      change ⟪ℓ.dpos ξ v + t • ℓ.B ξ (ℓ.dpos ξ v), ℓ.vel ξ⟫ = 0
      rw [inner_add_left, ℓ.inner_dpos_vel, real_inner_smul_left, StdGraph.B_symm hG, ℓ.B_vel,
        inner_zero_right, mul_zero, add_zero])
    (h.st.norm_imVel hξ)
  have eu : (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 =
      ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ := by
    rw [← inner_e3, ← R.inner_map_map, h.rot, R.apply_symm_apply]
  rw [key, abs_of_pos (h.symm_imVel_pos hξ), eu]

/-! ## The variation of the factors -/

/-- `⟪p(t,ξ₀), p(t,ξ)⟫ ≥ 1/2`. -/
lemma ChartStep.inner_imVel_ge {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hξ : ξ ∈ Ds) :
    1 / 2 ≤ ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ := h.rot ▸ h.half_le_inner hξ

lemma ChartStep.norm_base {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) :
    ‖T.imVel ℓ.toStdGraph t ξ₀‖ = 1 := by rw [← h.rot, R.norm_map, norm_e3]

/-- The variations of the first two factors. -/
lemma ChartStep.log_fac12 {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds)
    {e : ℝ} (h1 : ‖ℓ.vel ξ - ℓ.vel ξ'‖ ≤ e)
    (h2 : ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ'‖ ≤ e) :
    |Real.log (ℓ.N ξ)⁻¹ - Real.log (ℓ.N ξ')⁻¹| ≤ 2 * e ∧
    |Real.log ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ -
      Real.log ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ'⟫| ≤ 2 * e := by
  have n1 := (h.st.gen.graph.smallLeaf P.a_pos.le).N_gt (h.st.subset hξ)
  have n2 := (h.st.gen.graph.smallLeaf P.a_pos.le).N_gt (h.st.subset hξ')
  constructor
  · rw [Real.log_inv, Real.log_inv, ← neg_sub', abs_neg]
    refine (abs_log_sub_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) (by linarith)).trans ?_
    have : |ℓ.N ξ - ℓ.N ξ'| ≤ e := by
      rw [← ℓ.inner_rot_e3_vel, ← ℓ.inner_rot_e3_vel, ← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_e3, one_mul]
      exact h1
    linarith
  · refine (abs_log_sub_le (by norm_num : (0 : ℝ) < 1 / 2) (h.inner_imVel_ge hξ)
      (h.inner_imVel_ge hξ')).trans ?_
    have : |⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ -
        ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ'⟫| ≤ e := by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [h.norm_base, one_mul]
      exact h2
    linarith

/-- `‖σY w - σ'Y'w‖ ≤ (S e + M e) ‖w‖`. -/
lemma norm_smul_sub_le {σ σ' S M e g : ℝ} {Y Y' : E3 →ₗ[ℝ] E3} (hσ : 0 ≤ σ) (hσS : σ ≤ S)
    (hg : |σ - σ'| ≤ g) (hge : g ≤ e) (h1 : ∀ w, ‖Y w - Y' w‖ ≤ e * ‖w‖)
    (h2 : ∀ w, ‖Y' w‖ ≤ M * ‖w‖) (w : E3) : ‖σ • Y w - σ' • Y' w‖ ≤ ((S + M) * e) * ‖w‖ := by
  have e1 : σ • Y w - σ' • Y' w = σ • (Y w - Y' w) + (σ - σ') • Y' w := by module
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hσ]
  have a1 := mul_le_mul hσS (h1 w) (norm_nonneg _) (hσ.trans hσS)
  have a2 := mul_le_mul (hg.trans hge) (h2 w) (norm_nonneg _)
    ((abs_nonneg _).trans (hg.trans hge))
  linarith

private lemma abs_add5 {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ : ℝ} (h1 : |a₁ - b₁| ≤ c₁)
    (h2 : |a₂ - b₂| ≤ c₂) (h3 : |a₃ - b₃| ≤ c₃) (h4 : |a₄ - b₄| ≤ c₄) (h5 : |a₅ - b₅| ≤ c₅) :
    |(a₁ + a₂ + a₃ + a₄ + a₅) - (b₁ + b₂ + b₃ + b₄ + b₅)| ≤ c₁ + c₂ + c₃ + c₄ + c₅ := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

private lemma abs_add3 {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ} (h1 : |a₁ - b₁| ≤ c₁)
    (h2 : |a₂ - b₂| ≤ c₂) (h3 : |a₃ - b₃| ≤ c₃) :
    |(a₁ + a₂ + a₃) - (b₁ + b₂ + b₃)| ≤ c₁ + c₂ + c₃ := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- `jacobian`, in the charts of `ChartStep`. -/
theorem ChartStep.jacobian {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) {d : ℝ}
    (hd : d = ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖) (hd1 : d ≤ 1) {J : E2 → ℝ}
    (hJ : ((∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) ∧ J = fun ξ => T.cosAt ℓ.toStdGraph i z ξ *
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|) ∨
      ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧ J = fun ξ =>
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|)) :
    0 < J ξ ∧ |Real.log (J ξ) - Real.log (J ξ')| ≤
      T.Cjac P.toTableConst P.b * (1 + P.Z) * d ^ P.γ := by
  have hα := P.a_pos.le
  have hb := inv_pos.2 P.b_pos
  have hτ := P.τmin_pos
  have hτM := P.τmax_pos
  have hrm := T.rmin_pos
  have hZ := P.Z_pos
  have hW := h.st.gen.graph
  have hsep := h.st.sep hξ hξ'
  rw [← hd] at hsep
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hg0 := T.Cgap_nonneg (c := P.toTableConst) P.b_pos
  have hr0 := T.Creg_nonneg (c := P.toTableConst) P.b_pos
  have hgd := mul_nonneg hg0 hd0
  have hrd := mul_nonneg hr0 hd0
  have hbd := mul_nonneg hb.le hd0
  have hL0 := T.Lth_nonneg P.b_pos
  -- the common bound `e` of the variations
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖ℓ.B ξ - ℓ.B ξ'‖ := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ norm_nonneg _
  obtain ⟨e, he⟩ : ∃ e, e = β + (P.b⁻¹ * d + T.Cgap P.toTableConst P.b * d +
    T.Creg P.toTableConst P.b * d) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hdγ : d ≤ d ^ P.γ := by
    conv_lhs => rw [← Real.rpow_one d]
    rcases hd0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow one_ne_zero, Real.zero_rpow P.γ_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h0 hd1 (by linarith [P.γ_lt])
  have hdγ0 := Real.rpow_nonneg hd0 P.γ
  have heb : e ≤ (1 + (P.b⁻¹ + T.Cgap P.toTableConst P.b + T.Creg P.toTableConst P.b)) *
      ((1 + P.Z) * d ^ P.γ) := by
    obtain ⟨b1, -⟩ := BG_contr h.st hξ hξ'
    have b2 := b1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hsep P.γ_pos.le) P.Z_pos.le)
    rw [← hβ] at b2
    obtain ⟨G, hG⟩ : ∃ G, G = P.b⁻¹ + T.Cgap P.toTableConst P.b + T.Creg P.toTableConst P.b :=
      ⟨_, rfl⟩
    have hG0 : 0 ≤ G := by rw [hG]; positivity
    have b3 := mul_le_mul_of_nonneg_left hdγ hG0
    have e1 : e = β + G * d := by rw [he, hG]; ring
    rw [← hG, e1]
    have : 0 ≤ (1 + G * P.Z) * d ^ P.γ := by positivity
    linarith
  have hC4 := T.Cfac_ge (c := P.toTableConst) P.b_pos
  have hfin : ∀ {x : ℝ}, x ≤ T.Cfac P.toTableConst P.b * e →
      x ≤ T.Cjac P.toTableConst P.b * (1 + P.Z) * d ^ P.γ := fun {x} hx => by
    refine hx.trans ?_
    have := mul_le_mul_of_nonneg_left heb (by linarith : 0 ≤ T.Cfac P.toTableConst P.b)
    rw [Cjac]
    linarith
  have v1 : ‖ℓ.vel ξ - ℓ.vel ξ'‖ ≤ e := by
    have := (norm_vel_sub_le_inv hα hW (h.st.subset hξ) (h.st.subset hξ')).trans
      (mul_le_mul_of_nonneg_left hsep hb.le)
    rw [he]; linarith
  have B0 := hW.B_nonneg' hα (h.st.subset hξ)
  have B0' := hW.B_nonneg' hα (h.st.subset hξ')
  have BB : ∀ w, ‖(ℓ.B ξ : E3 →ₗ[ℝ] E3) w - (ℓ.B ξ' : E3 →ₗ[ℝ] E3) w‖ ≤ e * ‖w‖ := fun w => by
    have k := (ℓ.B ξ - ℓ.B ξ').le_opNorm w
    rw [← hβ] at k
    refine k.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [he]; linarith
  have Bb' := hW.norm_B_apply_le hα (h.st.subset hξ')
  have npos : ∀ ζ, 0 < (ℓ.N ζ)⁻¹ := fun ζ => inv_pos.2 (ℓ.N_pos ζ)
  have ipos : ∀ ζ ∈ Ds, 0 < ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ζ⟫ := fun ζ hζ => by
    linarith [h.inner_imVel_ge hζ]
  rcases hJ with ⟨hcb, rfl⟩ | ⟨hno, rfl⟩
  · -- collision
    have hcol := h.st.colPt_all hcb
    have c1 := hcol ξ hξ
    have c1' := hcol ξ' hξ'
    have hr := inv_pos.2 (T.radius_pos i)
    have hrr : (T.radius i)⁻¹ ≤ T.rmin⁻¹ := inv_anti₀ hrm (T.rmin_le i)
    have hrk : P.κ ≤ (T.radius i)⁻¹ := by
      have := inv_anti₀ (T.radius_pos i) (h.st.const.radius_le i)
      rwa [inv_inv] at this
    obtain ⟨g1, g2, g3, g4, g5⟩ := c1.gaps h.st.const hα hW c1' hd.symm hsep
    have le_e : T.Cgap P.toTableConst P.b * d ≤ e := by rw [he]; linarith
    obtain ⟨l1, l2⟩ := h.log_fac12 hξ hξ' v1 (g4.trans le_e)
    obtain ⟨-, x2, x3⟩ := c1.curvX_props hα hW
    obtain ⟨-, x2', x3'⟩ := c1'.curvX_props hα hW
    have hk : 0 < -⟪ℓ.vel ξ, T.nAt ℓ.toStdGraph i z ξ⟫ := by rw [c1.cos_eq]; exact c1.cos_pos
    have hk' : 0 < -⟪ℓ.vel ξ', T.nAt ℓ.toStdGraph i z ξ'⟫ := by rw [c1'.cos_eq]; exact c1'.cos_pos
    have T0 := thetaZero_nonneg (X := T.curvX ℓ.toStdGraph i z ξ) c1.norm_n (ℓ.norm_vel ξ) hr.le hk x2
    have T0' := thetaZero_nonneg (X := T.curvX ℓ.toStdGraph i z ξ') c1'.norm_n (ℓ.norm_vel ξ') hr.le
      hk' x2'
    have hΛ : ∀ {w : E3} {a : ℝ}, a ≤ (P.b⁻¹ + 4 * (T.radius i)⁻¹) * ‖w‖ → a ≤ T.Lth P.b * ‖w‖ :=
      fun {w a} ha => ha.trans (mul_le_mul_of_nonneg_right (by rw [Lth]; linarith) (norm_nonneg _))
    have Tb := fun w => hΛ (norm_thetaZero_le c1.norm_n (ℓ.norm_vel ξ) hr.le x3 w)
    have Tb' := fun w => hΛ (norm_thetaZero_le c1'.norm_n (ℓ.norm_vel ξ') hr.le x3' w)
    have TT : ∀ w, ‖T.curvT0 ℓ.toStdGraph i z ξ w - T.curvT0 ℓ.toStdGraph i z ξ' w‖ ≤ e * ‖w‖ :=
      fun w => by
        have k1 := c1.opN_curvX_sub_le hα hW h.st.const c1' hd.symm hsep
        have k2 := c1.opN_curvT0_sub_le hα hW h.st.const c1' hd.symm hsep
        rw [← hβ] at k1
        refine (norm_apply_le_opN (T.curvT0 ℓ.toStdGraph i z ξ - T.curvT0 ℓ.toStdGraph i z ξ')
          w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have e1 : T.Creg P.toTableConst P.b * d =
            P.b⁻¹ * P.b⁻¹ * (T.Cgap P.toTableConst P.b * d) +
              (8 * P.b⁻¹ + 8 * T.rmin⁻¹) * (T.Cgap P.toTableConst P.b * d) := by rw [Creg]; ring
        rw [he, e1]
        linarith
    have gs : |t - T.tauAt ℓ.toStdGraph i z ξ - (t - T.tauAt ℓ.toStdGraph i z ξ')| ≤
        T.Cgap P.toTableConst P.b * d := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact g1
    obtain ⟨p3, p3', l3⟩ := abs_log_det_sub_le (Y := (ℓ.B ξ : E3 →ₗ[ℝ] E3))
      (Y' := (ℓ.B ξ' : E3 →ₗ[ℝ] E3)) c1.tau_nonneg c1'.tau_nonneg B0 B0'
      (by positivity : 0 ≤ (P.τmax + P.b⁻¹) * e)
      (norm_smul_sub_le c1.tau_nonneg c1.tau_le g1 le_e BB Bb')
    obtain ⟨p4, p4', l4⟩ := abs_log_det_sub_le (Y := T.curvT0 ℓ.toStdGraph i z ξ)
      (Y' := T.curvT0 ℓ.toStdGraph i z ξ') c1.s_nonneg c1'.s_nonneg T0 T0'
      (by positivity : 0 ≤ (P.τmax + T.Lth P.b) * e)
      (norm_smul_sub_le c1.s_nonneg c1.s_le gs le_e TT Tb')
    have hm := T.mtan_pos (c := P.toTableConst) P.b_pos
    have f1 : T.mtan P.toTableConst P.b ≤ _ := tangFac_ge P.κ_pos hrk
      (by linarith : 0 < P.τmin / 4) c1.le_s c1.s_le c1.norm_n (ℓ.norm_vel ξ) hk x2 hL0 Tb
    have f1' : T.mtan P.toTableConst P.b ≤ _ := tangFac_ge P.κ_pos hrk
      (by linarith : 0 < P.τmin / 4) c1'.le_s c1'.s_le c1'.norm_n (ℓ.norm_vel ξ') hk' x2' hL0 Tb'
    have l5 := abs_log_sub_le hm f1 f1'
    have f2 := abs_tangFac_sub_le hL0 hr.le c1.s_nonneg c1'.s_nonneg c1'.s_le c1.s_le c1.norm_n
      (ℓ.norm_vel ξ) c1'.norm_n (ℓ.norm_vel ξ') hk hk' x2 x2' Tb'
      (by rw [c1.cos_eq, c1'.cos_eq]; exact g2.trans le_e) (gs.trans le_e) (g5.trans le_e) TT
    have f3 := f2.trans (mul_le_mul_of_nonneg_right (by
        have := mul_le_mul_of_nonneg_right hrr
          (by positivity : 0 ≤ 1 + P.τmax * (2 + P.τmax + T.Lth P.b))
        linarith : _ ≤ 1 + 2 * T.rmin⁻¹ * (1 + P.τmax * (2 + P.τmax + T.Lth P.b))) he0)
    have l5' := l5.trans (div_le_div_of_nonneg_right f3 hm.le)
    have q5 := hm.trans_le f1
    have q5' := hm.trans_le f1'
    simp only [jacobian_collision h hcb hξ, jacobian_collision h hcb hξ']
    have q1 := npos ξ
    have q1' := npos ξ'
    have q2 := ipos ξ hξ
    have q2' := ipos ξ' hξ'
    refine ⟨by positivity, hfin ?_⟩
    rw [Real.log_mul (by positivity) q5.ne', Real.log_mul (by positivity) p4.ne',
      Real.log_mul (by positivity) p3.ne', Real.log_mul q1.ne' q2.ne',
      Real.log_mul (by positivity) q5'.ne', Real.log_mul (by positivity) p4'.ne',
      Real.log_mul (by positivity) p3'.ne', Real.log_mul q1'.ne' q2'.ne']
    refine (abs_add5 l1 l2 l3 l4 l5').trans (le_of_eq ?_)
    rw [Cfac]
    ring
  · -- no collision
    obtain ⟨j1, j2⟩ := jacobian_free h hno hξ
    obtain ⟨j1', j2'⟩ := jacobian_free h hno hξ'
    obtain ⟨l1, l2⟩ := h.log_fac12 hξ hξ' v1 (by rw [j1, j1']; exact v1)
    have ht := h.st.t_nonneg
    obtain ⟨p3, p3', l3⟩ := abs_log_det_sub_le (Y := (ℓ.B ξ : E3 →ₗ[ℝ] E3))
      (Y' := (ℓ.B ξ' : E3 →ₗ[ℝ] E3)) ht ht B0 B0' (by positivity : 0 ≤ P.τmax * e) (fun w => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_assoc]
        exact mul_le_mul h.st.step.t_le (BB w) (norm_nonneg _) hτM.le)
    have q1 := npos ξ
    have q1' := npos ξ'
    have q2 := ipos ξ hξ
    have q2' := ipos ξ' hξ'
    simp only [j2, j2']
    refine ⟨by positivity, hfin ?_⟩
    rw [Real.log_mul (by positivity) p3.ne', Real.log_mul q1.ne' q2.ne',
      Real.log_mul (by positivity) p3'.ne', Real.log_mul q1'.ne' q2'.ne']
    refine (abs_add3 l1 l2 l3).trans ?_
    have := mul_le_mul_of_nonneg_right hC4 he0
    linarith

/-- **Paper `lem:jacobian`** Let `δ ≤ T.δref c a b` (a threshold which depends only on the table and on
the cone; it is in `T.RefStep P ℓ t i z Ds ξ₀ R`), and let `𝓕^u_G` be written in the chart based at
any `ξ₀ ∈ D`. Let `J = cos φ |det D𝓕^u_G|` if the points of `D_*` collide, and `J = |det D𝓕^u_G|`
otherwise. For all `ξ, ξ' ∈ D_*` with `d = ‖q(t,ξ)-q(t,ξ')‖ ≤ 1`, `J > 0` and
`|ln J(ξ) - ln J(ξ')| ≤ C (1+Z) d^γ`, where `C = T.Cjac c b` depends only on the table and on `b`. -/
theorem jacobian (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) {d : ℝ}
    (hd : d = ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖) (hd1 : d ≤ 1) {J : E2 → ℝ}
    (hJ : ((∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) ∧ J = fun ξ => T.cosAt ℓ.toStdGraph i z ξ *
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|) ∨
      ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧ J = fun ξ =>
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|)) :
    0 < J ξ ∧ |Real.log (J ξ) - Real.log (J ξ')| ≤
      T.Cjac P.toTableConst P.b * (1 + P.Z) * d ^ P.γ :=
  h.chartStep.jacobian hξ hξ' hd hd1 hJ

end Step

/-! ## Paper `lem:logcos` -/

section Logcos

/-- `|ln x - ln y| ≤ q` if `x, y ≥ m` and `|x - y| ≤ q m`. -/
private lemma abs_log_sub_le' {m x y q : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y)
    (h : |x - y| ≤ q * m) : |Real.log x - Real.log y| ≤ q :=
  (abs_log_sub_le hm hx hy).trans ((div_le_iff₀ hm).2 h)

/-- `a ≤ A^{1-γ} B^γ` if `0 ≤ a ≤ A, B`. -/
private lemma le_rpow_mul_rpow {a A B γ : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hB : a ≤ B) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) : a ≤ A ^ (1 - γ) * B ^ γ := by
  have e : a = a ^ (1 - γ) * a ^ γ := by
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hγ0.ne', mul_zero]
    · rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]
  conv_lhs => rw [e]
  exact mul_le_mul (Real.rpow_le_rpow ha hA (by linarith)) (Real.rpow_le_rpow ha hB hγ0.le)
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg (ha.trans hA) _)

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2}

/-- In type T, `cos φ ≥ κ δ^{1/2}` (Paper `lem:types`). -/
lemma cosAt_ge_of_typeT (h : T.StarStep P ℓ t i z Ds) (hT : T.TypeT ℓ.toStdGraph P.δ t i z)
    (hξ : ξ ∈ Ds) : P.κ * √P.δ ≤ T.cosAt ℓ.toStdGraph i z ξ := by
  have hD := h.subset hξ
  obtain ⟨h1, h2⟩ := (types h.const h.gen h.small₀ h.step).1 hT
  obtain ⟨hc, k⟩ := h2 ξ hD
  obtain ⟨hc', k', -⟩ := (one_obstacle_b h.const h.gen h.small₀ h.step hT.1).2 ξ (by rw [h1]; exact hD)
  have k2 : -⟪ℓ.vel ξ, (Table.hit hc).normal⟫ = T.cosAt ℓ.toStdGraph i z ξ := k'
  rw [k2, ← Real.sqrt_eq_rpow] at k
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) k
  have := inv_anti₀ (T.radius_pos i) (h.const.radius_le i)
  rwa [inv_inv] at this

/-- **Paper `lem:logcos` (partial: that the images of `ξ, ξ'` are in the same piece of
`def:cutting-rule` is replaced by its consequences `hd2`, `hpiece`)** Let the points of `D_*`
collide and `ξ, ξ' ∈ D_*`, with `d = ‖q(t,ξ)-q(t,ξ')‖ < 2δ`. Let `t` be of type T, or let the two
values of `cos φ` be in the same layer: both `> c_0` (`𝕃_{-1}`) or both in `(c_{k+1}, c_k)` (`𝕃_k`),
with `c_k` as in `eq:layers`. Then `|ln cos φ(ξ) - ln cos φ(ξ')| ≤ C d^γ`, where `C = c.Clog b` depends
only on the table and on `b`. -/
theorem logcos (h : T.StarStep P ℓ t i z Ds) (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) (hξ : ξ ∈ Ds)
    (hξ' : ξ' ∈ Ds) {d : ℝ} (hd : d = ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖)
    (hd2 : d < 2 * P.δ) {c : ℕ → ℝ} (hc : IsLayerSeq P.γ P.δ c)
    (hpiece : T.TypeT ℓ.toStdGraph P.δ t i z ∨
      (c 0 < T.cosAt ℓ.toStdGraph i z ξ ∧ c 0 < T.cosAt ℓ.toStdGraph i z ξ') ∨
      ∃ k, T.cosAt ℓ.toStdGraph i z ξ ∈ Ioo (c (k + 1)) (c k) ∧
        T.cosAt ℓ.toStdGraph i z ξ' ∈ Ioo (c (k + 1)) (c k)) :
    |Real.log (T.cosAt ℓ.toStdGraph i z ξ) - Real.log (T.cosAt ℓ.toStdGraph i z ξ')| ≤
      P.Clog P.b * d ^ P.γ := by
  have hγ := P.γ_pos
  have hγ2 := P.γ_lt
  have hδ := P.δ_pos
  have hδ1 := h.const.two_δ_le i
  have hκ := P.κ_pos
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hY := (P.Y_nonneg P.b_pos).1
  have hcol := h.colPt_all hcb
  have g := ((hcol ξ hξ).lip h.const P.a_pos.le h.gen.graph (hcol ξ' hξ') (h.sep hξ hξ')).2.2.1
  rw [← hd] at g
  obtain ⟨x, hx⟩ : ∃ x, x = T.cosAt ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = T.cosAt ℓ.toStdGraph i z ξ' := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = P.Yc P.b := ⟨_, rfl⟩
  rw [← hYd] at hY
  have hdγ := Real.rpow_nonneg hd0 P.γ
  have hκ' := inv_pos.2 hκ
  -- `d ≤ (2δ)^{1-γ} d^γ`
  have hdd : d ≤ (2 * P.δ) ^ (1 - P.γ) * d ^ P.γ :=
    le_rpow_mul_rpow hd0 hd2.le le_rfl hγ (by linarith)
  have hC : ∀ {q : ℝ}, q ≤ Y * d ^ P.γ ∨ q ≤ 2 * P.κ⁻¹ * Y * d ^ P.γ ∨ q ≤ (1 + Y) * d ^ P.γ →
      q ≤ P.Clog P.b * d ^ P.γ := by
    intro q hq
    have e : P.Clog P.b * d ^ P.γ = d ^ P.γ + Y * d ^ P.γ + 2 * P.κ⁻¹ * d ^ P.γ +
        2 * P.κ⁻¹ * Y * d ^ P.γ := by rw [TableConst.Clog, hYd]; ring
    have a1 : 0 ≤ Y * d ^ P.γ := by positivity
    have a2 : 0 ≤ 2 * P.κ⁻¹ * d ^ P.γ := by positivity
    have a3 : 0 ≤ 2 * P.κ⁻¹ * Y * d ^ P.γ := by positivity
    rw [e]
    rcases hq with hq | hq | hq <;> linarith
  have hT1 := cosAt_ge_of_typeT (ξ := ξ) h
  have hT2 := cosAt_ge_of_typeT (ξ := ξ') h
  rw [← hx] at g hT1 hpiece ⊢
  rw [← hy] at g hT2 hpiece ⊢
  rw [← hYd] at g
  rcases hpiece with hT | ⟨k1, k2⟩ | ⟨k, k1, k2⟩
  · -- type T
    have hs := Real.sqrt_pos.2 hδ
    refine hC (.inr (.inl (abs_log_sub_le' (m := P.κ * √P.δ) (by positivity) (hT1 hT hξ)
      (hT2 hT hξ') ?_)))
    have e1 : (2 * P.δ) ^ (1 - P.γ) ≤ 2 * √P.δ := by
      refine (Real.rpow_le_rpow_of_exponent_ge (by linarith) hδ1
        (by linarith : 1 / 2 ≤ 1 - P.γ)).trans ?_
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hδ.le]; linarith
    have e2 := hdd.trans (mul_le_mul_of_nonneg_right e1 hdγ)
    refine g.trans ((mul_le_mul_of_nonneg_left e2 hY).trans (le_of_eq ?_))
    field_simp
  · -- `𝕃_{-1}`
    have hc0 := hc.pos hδ 0
    refine hC (.inl (abs_log_sub_le' hc0 k1.le k2.le ?_))
    have e1 : (2 * P.δ) ^ (1 - P.γ) ≤ c 0 := hc.1.ge
    refine g.trans ?_
    have e2 := mul_le_mul_of_nonneg_left (hdd.trans (mul_le_mul_of_nonneg_right e1 hdγ)) hY
    linarith
  · -- `𝕃_k`
    have hck := hc.pos hδ (k + 1)
    refine hC (.inr (.inr (abs_log_sub_le' hck k1.1.le k2.1.le ?_)))
    have hw : |x - y| ≤ c k - c (k + 1) := by
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    have e1 := le_rpow_mul_rpow (abs_nonneg _) hw g hγ (by linarith)
    -- `w_k^{1-γ} = c_{k+1}`
    have e2 : (c k - c (k + 1)) ^ (1 - P.γ) ≤ c (k + 1) := (hc.width_rpow (by linarith) k).le
    have e3 : (Y * d) ^ P.γ ≤ (1 + Y) * d ^ P.γ := by
      rw [Real.mul_rpow hY hd0]
      refine mul_le_mul_of_nonneg_right ?_ hdγ
      refine (Real.rpow_le_rpow hY (by linarith : Y ≤ 1 + Y) hγ.le).trans ?_
      conv_rhs => rw [← Real.rpow_one (1 + Y)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine e1.trans ((mul_le_mul e2 e3 (by positivity) hck.le).trans (le_of_eq (mul_comm _ _)))

end Logcos

end Table

end Billiard3D

end
