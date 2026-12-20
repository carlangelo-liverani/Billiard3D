module

public import Mathlib.Analysis.Matrix.PosDef
public import Billiard3D.Steps.GraphInvariance
public import Billiard3D.Steps.JacobianCore

/-!
# Two fronts after a collision (Paper `lem:two-fronts`)

`Table.two_fronts` is the statement of the paper. The parts are proved in `GraphInvariance.lean`
(`norm_resolvent_eta_le`), `CurvatureCore.lean` (`X_bil_of`, `curv_core`) and `JacobianCore.lean` (the
determinants). In the notation of Paper `eq:Theta`, `X = Uop τ B`, `Θ₀ = thetaZero κ n p X`,
`Θ = thetaOp κ n p X`, `η₊ = etaOut n p`, `p₊ = reflOp n p`, `cos φ = -⟪p,n⟫`, and `κ` is the inverse of the
radius of the sphere.

The matrices are `3 × 3`, as in the paper. Since `Bp = 0` and `Θp₊ = 0`, the determinants of `Id + τB` and
`Id + sΘ` are those of their restrictions to `p^⊥` and `p₊^⊥`.
-/

@[expose] public section

open RealInnerProductSpace Set

noncomputable section

namespace Billiard3D

/-- The norm of the operator `A` on the plane `p^⊥`. -/
def perpN (p : E3) (A : E3 →ₗ[ℝ] E3) : ℝ :=
  ‖(LinearMap.toContinuousLinearMap A).comp (ℝ ∙ p)ᗮ.subtypeL‖

lemma perpN_nonneg (p : E3) (A : E3 →ₗ[ℝ] E3) : 0 ≤ perpN p A :=
  ContinuousLinearMap.opNorm_nonneg _

lemma norm_le_perpN {p : E3} (A : E3 →ₗ[ℝ] E3) {w : E3} (hw : ⟪w, p⟫ = 0) : ‖A w‖ ≤ perpN p A * ‖w‖ :=
  ((LinearMap.toContinuousLinearMap A).comp (ℝ ∙ p)ᗮ.subtypeL).le_opNorm
    ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hw⟩

lemma perpN_le {p : E3} {A : E3 →ₗ[ℝ] E3} {C : ℝ} (hC : 0 ≤ C) (h : ∀ w, ‖A w‖ ≤ C * ‖w‖) : perpN p A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun w => h w

/-- A symmetric matrix `Id + σY`, `Y ≥ 0`, `σ ≥ 0`, has positive determinant. -/
lemma det_one_add_pos {σ : ℝ} (hσ : 0 ≤ σ) {Y : E3 →ₗ[ℝ] E3} (hs : ∀ u v, ⟪Y u, v⟫ = ⟪u, Y v⟫)
    (h0 : ∀ w, 0 ≤ ⟪w, Y w⟫) : 0 < LinearMap.det (1 + σ • Y) := by
  have hne : LinearMap.det (1 + σ • Y) ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).1 (isUnit_one_add_smul hσ h0)).ne_zero
  have e : ∀ w, (1 + σ • Y) w = w + σ • Y w := fun _ => rfl
  have hp : (1 + σ • Y).IsPositive := by
    refine ⟨fun u v => ?_, fun w => ?_⟩
    · rw [e, e, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hs]
    · rw [e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
      have := mul_nonneg hσ (h0 w)
      simp only [RCLike.re_to_real]
      positivity
  have hd := ((LinearMap.posSemidef_toMatrix_iff (EuclideanSpace.basisFun (Fin 3) ℝ)).2 hp).det_nonneg
  rw [LinearMap.det_toMatrix] at hd
  exact lt_of_le_of_ne hd hne.symm

/-- The data of one collision in Paper `lem:two-fronts`: the normal `n`, the velocity `p` with
`cos φ = -⟪p,n⟫ > 0`, the time `τ ∈ [0, τmax]` of the collision, the time `s ∈ [τmin/8, τmax]` after it, and
the curvature `B ≥ 0`, symmetric with `Bp = 0` and `‖B‖ ≤ C_B`. -/
structure FrontHit (c : TableConst) (CB : ℝ) (n p : E3) (τ s : ℝ) (B : E3 →ₗ[ℝ] E3) : Prop where
  norm_n : ‖n‖ = 1
  norm_p : ‖p‖ = 1
  cos_pos : 0 < -⟪p, n⟫
  τ_mem : τ ∈ Icc 0 c.τmax
  s_mem : s ∈ Icc (c.τmin / 8) c.τmax
  symm : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫
  nonneg : ∀ w, 0 ≤ ⟪w, B w⟫
  B_p : B p = 0
  bound : opN B ≤ CB

/-- The quantity `Δ` before Paper `lem:two-fronts`. -/
def frontGap (n p : E3) (τ s : ℝ) (n' p' : E3) (τ' s' : ℝ) : ℝ :=
  |τ - τ'| + |s - s'| + |(-⟪p, n⟫) - (-⟪p', n'⟫)| + ‖n - n'‖ + ‖p - p'‖ +
    ‖reflOp n p - reflOp n' p'‖ + ‖etaOut n p - etaOut n' p'‖

/-- `J₀ = cos φ det(Id + sΘ) det(Id + τB)`. -/
def frontJac (κ : ℝ) (n p : E3) (τ s : ℝ) (B : E3 →ₗ[ℝ] E3) : ℝ :=
  -⟪p, n⟫ * LinearMap.det (1 + s • thetaOp κ n p (Uop τ B)) * LinearMap.det (1 + τ • B)

namespace FrontHit

variable {c : TableConst} {CB κ : ℝ} {n p n' p' : E3} {τ s τ' s' : ℝ} {B B' : E3 →ₗ[ℝ] E3}

lemma unit (h : FrontHit c CB n p τ s B) : IsUnit (1 + τ • B) := isUnit_one_add_smul h.τ_mem.1 h.nonneg

lemma CB_nonneg (h : FrontHit c CB n p τ s B) : 0 ≤ CB := (opN_nonneg B).trans h.bound

lemma s_pos (h : FrontHit c CB n p τ s B) : 0 < s :=
  (by linarith [c.τmin_pos] : 0 < c.τmin / 8).trans_le h.s_mem.1

lemma B_le (h : FrontHit c CB n p τ s B) (w : E3) : ‖B w‖ ≤ CB * ‖w‖ :=
  (norm_apply_le_opN B w).trans (mul_le_mul_of_nonneg_right h.bound (norm_nonneg _))

lemma X_symm (h : FrontHit c CB n p τ s B) (u v : E3) : ⟪Uop τ B u, v⟫ = ⟪u, Uop τ B v⟫ :=
  Uop_symm h.unit h.symm u v

lemma X_nonneg (h : FrontHit c CB n p τ s B) (w : E3) : 0 ≤ ⟪w, Uop τ B w⟫ :=
  Uop_nonneg h.τ_mem.1 h.unit h.nonneg w

lemma X_le (h : FrontHit c CB n p τ s B) (w : E3) : ‖Uop τ B w‖ ≤ CB * ‖w‖ :=
  norm_Uop_le h.τ_mem.1 h.unit h.nonneg h.CB_nonneg h.B_le w

lemma cos_le (h : FrontHit c CB n p τ s B) : -⟪p, n⟫ ≤ 1 := by
  linarith [(abs_le.1 (abs_cos_le h.norm_n h.norm_p)).1]

/-- `‖(Id+τB)⁻¹‖ ≤ 1`. -/
lemma perpN_le_one (h : FrontHit c CB n p τ s B) : perpN p (Ring.inverse (1 + τ • B)) ≤ 1 := by
  refine perpN_le zero_le_one fun w => ?_
  have k := (resolvent_bounds h.τ_mem.1 (h.nonneg (Ring.inverse (1 + τ • B) w))).1
  rwa [resolvent_eq h.unit, ← one_mul ‖w‖] at k

/-- The gap of `X`: `‖X - X'‖ ≤ ω ‖B - B'‖ + C Δ`, as a bilinear form. -/
lemma X_gap (h : FrontHit c CB n p τ s B) (h' : FrontHit c CB n' p' τ' s' B') {g : ℝ} (gτ : |τ - τ'| ≤ g)
    (gp : ‖p - p'‖ ≤ g) (a e : E3) :
    |⟪Uop τ B a, e⟫ - ⟪a, Uop τ' B' e⟫| ≤
      (perpN p (Ring.inverse (1 + τ • B)) * opN (B - B') + (CB + CB * CB) * g) * (‖a‖ * ‖e‖) := by
  have hCB := h.CB_nonneg
  refine (X_bil_of h.norm_p h.τ_mem.1 h'.τ_mem.1 (perpN_nonneg p (Ring.inverse (1 + τ • B))) h.unit h'.unit
    h.symm h.B_p h.nonneg (fun w hw => ?_) h'.symm h'.B_p h'.nonneg hCB hCB h.B_le h'.B_le
    (opN_nonneg (B - B')) (fun w => norm_apply_le_opN (B - B') w) gp a e).trans ?_
  · have k1 : ⟪w + τ • B w, p⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left, h.symm, h.B_p, inner_zero_right, hw]; ring
    have k2 := norm_le_perpN (Ring.inverse (1 + τ • B)) k1
    have k3 : Ring.inverse (1 + τ • B) (w + τ • B w) = w := by
      rw [show w + τ • B w = (1 + τ • B) w from rfl, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ h.unit,
        one_apply_eq_self]
    rwa [k3] at k2
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_sub_comm] at gτ
    have := mul_le_mul_of_nonneg_right gτ (mul_nonneg hCB hCB)
    linarith

/-- `J₀ = det(Id+τB) det(Id+sΘ₀) (cos φ + 2κs⟪η₊,v⟫)`, with positive factors. -/
lemma frontJac_eq (h : FrontHit c CB n p τ s B) (hκ : 0 < κ) :
    0 < LinearMap.det (1 + τ • B) ∧ 0 < LinearMap.det (1 + s • thetaZero κ n p (Uop τ B)) ∧
    frontJac κ n p τ s B = |LinearMap.det (1 + τ • B)| *
      |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))| * tangFac κ n p s (Uop τ B) := by
  have hT := thetaZero_nonneg h.norm_n h.norm_p hκ.le h.cos_pos h.X_nonneg
  have d1 := det_one_add_pos h.τ_mem.1 h.symm h.nonneg
  have d2 := det_one_add_pos h.s_pos.le (thetaZero_symm (n := n) (p := p) κ h.X_symm) hT
  refine ⟨d1, d2, ?_⟩
  rw [abs_of_pos d1, abs_of_pos d2, frontJac,
    cos_mul_det h.cos_pos.ne' (isUnit_one_add_smul h.s_pos.le hT)]
  ring

/-- The logarithms of the three factors of `J₀` are bounded. -/
lemma log_frontJac (h : FrontHit c CB n p τ s B) (hκ : 0 < κ) {μ : ℝ}
    (hμ : μ = min 1 (2 * κ * (c.τmin / 8) / (1 + c.τmax * (CB + 4 * κ)) ^ 2)) :
    0 < μ ∧ μ ≤ tangFac κ n p s (Uop τ B) ∧ 0 < frontJac κ n p τ s B ∧
    Real.log (frontJac κ n p τ s B) = Real.log |LinearMap.det (1 + τ • B)| +
      Real.log |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))| +
      Real.log (tangFac κ n p s (Uop τ B)) ∧
    |Real.log (frontJac κ n p τ s B)| ≤
      3 * (c.τmax * CB) + 3 * (c.τmax * (CB + 4 * κ)) + |Real.log μ| + 2 * κ * c.τmax := by
  have hCB := h.CB_nonneg
  have hS := c.τmax_pos
  have hσ₀ : 0 < c.τmin / 8 := by linarith [c.τmin_pos]
  have hs := h.s_pos
  have hT := thetaZero_nonneg h.norm_n h.norm_p hκ.le h.cos_pos h.X_nonneg
  have hTΛ : ∀ w, ‖thetaZero κ n p (Uop τ B) w‖ ≤ (CB + 4 * κ) * ‖w‖ :=
    norm_thetaZero_le h.norm_n h.norm_p hκ.le h.X_le
  have hΛ : 0 ≤ CB + 4 * κ := by positivity
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  have t1 := tangFac_ge hκ le_rfl hσ₀ h.s_mem.1 h.s_mem.2 h.norm_n h.norm_p h.cos_pos h.X_nonneg hΛ hTΛ
  rw [← hμ] at t1
  have t0 := hμ0.trans_le t1
  obtain ⟨d1, d2, e⟩ := h.frontJac_eq hκ
  have t2 : tangFac κ n p s (Uop τ B) ≤ 1 + 2 * κ * c.τmax := by
    have hη := norm_etaOut_le h.norm_n h.norm_p
    have k1 := (resolvent_bounds hs.le (hT (Ring.inverse (1 + s • thetaZero κ n p (Uop τ B)) (etaOut n p)))).1
    rw [resolvent_eq (isUnit_one_add_smul hs.le hT)] at k1
    have k2 := (real_inner_le_norm (etaOut n p)
      (Ring.inverse (1 + s • thetaZero κ n p (Uop τ B)) (etaOut n p))).trans
      (mul_le_mul hη (k1.trans hη) (norm_nonneg _) zero_le_one)
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * κ * s)
    have k4 := mul_le_mul_of_nonneg_left h.s_mem.2 (by positivity : 0 ≤ 2 * κ)
    rw [tangFac]
    linarith [h.cos_le]
  have z0 : ∀ w : E3, 0 ≤ ⟪w, (0 : E3 →ₗ[ℝ] E3) w⟫ := fun w => by simp
  have l1 := (abs_log_det_sub_le (Y' := 0) (σ' := 0) (ε := c.τmax * CB) h.τ_mem.1 le_rfl h.nonneg z0
    (by positivity) fun w => by
      rw [LinearMap.zero_apply, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.τ_mem.1,
        mul_assoc]
      exact mul_le_mul h.τ_mem.2 (h.B_le w) (norm_nonneg _) hS.le).2.2
  have l2 := (abs_log_det_sub_le (Y' := 0) (σ' := 0) (ε := c.τmax * (CB + 4 * κ)) hs.le le_rfl hT z0
    (by positivity) fun w => by
      rw [LinearMap.zero_apply, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_assoc]
      exact mul_le_mul h.s_mem.2 (hTΛ w) (norm_nonneg _) hS.le).2.2
  simp only [smul_zero, add_zero, map_one, abs_one, Real.log_one, sub_zero] at l1 l2
  have l3 : |Real.log (tangFac κ n p s (Uop τ B))| ≤ |Real.log μ| + 2 * κ * c.τmax := by
    have k1 := Real.log_le_log hμ0 t1
    have k2 := Real.log_le_sub_one_of_pos t0
    have k3 : 0 ≤ 2 * κ * c.τmax := by positivity
    have k4 := neg_abs_le (Real.log μ)
    have k5 := abs_nonneg (Real.log μ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : Real.log (frontJac κ n p τ s B) = Real.log |LinearMap.det (1 + τ • B)| +
      Real.log |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))| +
      Real.log (tangFac κ n p s (Uop τ B)) := by
    rw [e, Real.log_mul (mul_pos (abs_pos.2 d1.ne') (abs_pos.2 d2.ne')).ne' t0.ne',
      Real.log_mul (abs_pos.2 d1.ne').ne' (abs_pos.2 d2.ne').ne']
  refine ⟨hμ0, t1, ?_, e2, ?_⟩
  · rw [e]; exact mul_pos (mul_pos (abs_pos.2 d1.ne') (abs_pos.2 d2.ne')) t0
  · rw [e2]
    have := abs_add_three (Real.log |LinearMap.det (1 + τ • B)|)
      (Real.log |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))|) (Real.log (tangFac κ n p s (Uop τ B)))
    linarith

/-- The gap of `ln J₀`. -/
lemma log_frontJac_gap (hκ : 0 < κ) (hCB : 0 ≤ CB) : ∃ C, 0 ≤ C ∧ ∀ (n p n' p' : E3) (τ s τ' s' g : ℝ)
    (B B' : E3 →ₗ[ℝ] E3), FrontHit c CB n p τ s B → FrontHit c CB n' p' τ' s' B' → |τ - τ'| ≤ g →
      |s - s'| ≤ g → |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ g → ‖n - n'‖ ≤ g → ‖p - p'‖ ≤ g →
      ‖reflOp n p - reflOp n' p'‖ ≤ g → ‖etaOut n p - etaOut n' p'‖ ≤ g →
      |Real.log (frontJac κ n p τ s B) - Real.log (frontJac κ n' p' τ' s' B')| ≤
        C * (opN (B - B') + g) := by
  have hS := c.τmax_pos
  obtain ⟨S, hSd⟩ : ∃ S, S = c.τmax := ⟨_, rfl⟩
  rw [← hSd] at hS
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = CB + 4 * κ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (2 * κ * (c.τmin / 8) / (1 + c.τmax * (CB + 4 * κ)) ^ 2) := ⟨_, rfl⟩
  have hσ₀ : 0 < c.τmin / 8 := by linarith [c.τmin_pos]
  have hμ0 : 0 < μ := by
    have := c.τmax_pos
    rw [hμ]; exact lt_min one_pos (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + (CB + CB * CB) + (8 * CB + 8 * κ) := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; linarith [(by positivity : 0 ≤ (CB + CB * CB) + (8 * CB + 8 * κ))]
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + 2 * κ * (1 + S * (2 + S + Λ))) * Q / μ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨3 * (CB + S) + 3 * (S * Q + Λ) + A, by positivity, ?_⟩
  intro n p n' p' τ s τ' s' g B B' h h' gτ gs gc gn gp gpp gη
  obtain ⟨H, hH⟩ : ∃ H, H = opN (B - B') := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ opN_nonneg _
  have hg0 : 0 ≤ g := (abs_nonneg _).trans gτ
  have hT := thetaZero_nonneg h.norm_n h.norm_p hκ.le h.cos_pos h.X_nonneg
  have hT' := thetaZero_nonneg h'.norm_n h'.norm_p hκ.le h'.cos_pos h'.X_nonneg
  have hT'Λ : ∀ w, ‖thetaZero κ n' p' (Uop τ' B') w‖ ≤ Λ * ‖w‖ :=
    hΛ ▸ norm_thetaZero_le h'.norm_n h'.norm_p hκ.le h'.X_le
  have hTT : ∀ w, ‖thetaZero κ n p (Uop τ B) w - thetaZero κ n' p' (Uop τ' B') w‖ ≤
      Q * (H + g) * ‖w‖ := fun w => by
    refine norm_le_of_inner_le (by positivity) fun u => ?_
    rw [inner_sub_left, thetaZero_symm κ h'.X_symm]
    refine (thetaZero_bil hκ.le h.norm_n h.norm_p h'.norm_n h'.norm_p hCB h'.X_symm h'.X_le
      (h.X_gap h' gτ gp) gc gn gpp w u).trans ?_
    rw [mul_assoc _ ‖w‖]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have k1 := mul_le_mul_of_nonneg_right h.perpN_le_one hH0
    have k2 : 0 ≤ ((CB + CB * CB) + (8 * CB + 8 * κ)) * H := by positivity
    rw [← hH, hQ]
    linarith
  have l1 := (abs_log_det_sub_le (ε := (CB + S) * (H + g)) h.τ_mem.1 h'.τ_mem.1 h.nonneg h'.nonneg
    (by positivity) fun w => by
      have e : τ • B w - τ' • B' w = (τ - τ') • B w + τ' • (B - B') w := by
        rw [LinearMap.sub_apply]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h'.τ_mem.1]
      have h1 := mul_le_mul gτ (h.B_le w) (norm_nonneg _) hg0
      have h2 := mul_le_mul (hSd ▸ h'.τ_mem.2) (hH ▸ norm_apply_le_opN (B - B') w) (norm_nonneg _) hS.le
      have h3 : 0 ≤ (CB * H + S * g) * ‖w‖ := by positivity
      linarith).2.2
  have l2 := (abs_log_det_sub_le (ε := (S * Q + Λ) * (H + g)) h.s_pos.le h'.s_pos.le hT hT'
    (by positivity) fun w => by
      obtain ⟨X, hX⟩ : ∃ X, X = thetaZero κ n p (Uop τ B) w := ⟨_, rfl⟩
      obtain ⟨X', hX'⟩ : ∃ X', X' = thetaZero κ n' p' (Uop τ' B') w := ⟨_, rfl⟩
      have h1 := hTT w
      have h2 := hT'Λ w
      rw [← hX, ← hX'] at h1 ⊢
      rw [← hX'] at h2
      have e : s • X - s' • X' = s • (X - X') + (s - s') • X' := by module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.s_pos]
      have h3 := mul_le_mul (hSd ▸ h.s_mem.2) h1 (norm_nonneg _) hS.le
      have h4 := mul_le_mul gs h2 (norm_nonneg _) hg0
      have h5 : 0 ≤ Λ * H * ‖w‖ := by positivity
      linarith).2.2
  obtain ⟨-, t1, -, e1, -⟩ := h.log_frontJac hκ hμ
  obtain ⟨-, t2, -, e2, -⟩ := h'.log_frontJac hκ hμ
  have hgQ : g ≤ Q * (H + g) := by
    have := mul_le_mul_of_nonneg_right hQ1 (add_nonneg hH0 hg0)
    linarith
  have t3 := abs_tangFac_sub_le (e := Q * (H + g)) hΛ0 hκ.le h.s_pos.le h'.s_pos.le (hSd ▸ h'.s_mem.2)
    (hSd ▸ h.s_mem.2) h.norm_n h.norm_p h'.norm_n h'.norm_p h.cos_pos h'.cos_pos h.X_nonneg h'.X_nonneg hT'Λ
    (gc.trans hgQ) (gs.trans hgQ) (gη.trans hgQ) hTT
  have l3 := (abs_log_sub_le hμ0 t1 t2).trans (div_le_div_of_nonneg_right t3 hμ0.le)
  have e3 : (1 + 2 * κ * (1 + S * (2 + S + Λ))) * (Q * (H + g)) / μ = A * (H + g) := by
    rw [hA]; ring
  rw [e3] at l3
  rw [← hH, e1, e2]
  rw [abs_le] at l1 l2 l3 ⊢
  obtain ⟨l1, l1'⟩ := l1
  obtain ⟨l2, l2'⟩ := l2
  obtain ⟨l3, l3'⟩ := l3
  constructor <;> linarith

end FrontHit

/-- Paper `lem:two-fronts` for spheres of curvature `κ`. -/
lemma two_fronts_aux (c : TableConst) {CB κ : ℝ} (hκ : 0 < κ) (hCB : 0 ≤ CB) : ∃ C₀ ≥ 0, ∀ C ≥ C₀,
    ∀ (n p n' p' : E3) (τ s τ' s' : ℝ) (B B' : E3 →ₗ[ℝ] E3),
    FrontHit c CB n p τ s B → FrontHit c CB n' p' τ' s' B' →
    ∀ Θ Θ' : E3 →ₗ[ℝ] E3, Θ = thetaOp κ n p (Uop τ B) → Θ' = thetaOp κ n' p' (Uop τ' B') →
    ∀ ω Δ : ℝ, ω = perpN p (Ring.inverse (1 + τ • B)) → Δ = frontGap n p τ s n' p' τ' s' →
      ω ≤ 1 ∧
      (∀ σ ∈ Icc (c.τmin / 8) c.τmax, ‖Ring.inverse (1 + σ • Θ) (etaOut n p)‖ ≤ C * (-⟪p, n⟫)) ∧
      (opN (Uop s Θ - Uop s' Θ') ≤ ω * opN (B - B') + C * Δ ∧
        ‖(Uop s Θ - Uop s' Θ') (etaOut n p)‖ ≤ C * (-⟪p, n⟫ * opN (B - B') + Δ)) ∧
      frontJac κ n p τ s B ∈ Icc (Real.exp (-C)) (Real.exp C) ∧
      |Real.log (frontJac κ n p τ s B) - Real.log (frontJac κ n' p' τ' s' B')| ≤
        C * (opN (B - B') + Δ) := by
  obtain ⟨C₁, hC₁, key⟩ := FrontHit.log_frontJac_gap (c := c) hκ hCB
  have hσ₀ : 0 < c.τmin / 8 := by linarith [c.τmin_pos]
  have hS := c.τmax_pos
  obtain ⟨σ₀, hσ₀d⟩ : ∃ σ₀, σ₀ = c.τmin / 8 := ⟨_, rfl⟩
  rw [← hσ₀d] at hσ₀
  obtain ⟨K, hK⟩ : ∃ K, K = keyK κ σ₀ CB := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; unfold keyK; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = coreC κ σ₀ CB := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD, coreC, ← hK]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (2 * κ * (c.τmin / 8) / (1 + c.τmax * (CB + 4 * κ)) ^ 2) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 3 * (c.τmax * CB) + 3 * (c.τmax * (CB + 4 * κ)) + |Real.log μ| +
    2 * κ * c.τmax := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = CB + CB * CB := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hq : 0 ≤ σ₀⁻¹ * σ₀⁻¹ := by positivity
  refine ⟨C₁ + K + E + E * K + D + σ₀⁻¹ * σ₀⁻¹ + A, by positivity, fun C hC => ?_⟩
  have hEK : 0 ≤ E * K := by positivity
  intro n p n' p' τ s τ' s' B B' h h' Θ Θ' hΘ hΘ' ω Δ hω hΔ
  subst hΘ hΘ'
  -- every gap is at most `Δ`
  have g1 := abs_nonneg (τ - τ')
  have g2 := abs_nonneg (s - s')
  have g3 := abs_nonneg ((-⟪p, n⟫) - (-⟪p', n'⟫))
  have g4 := norm_nonneg (n - n')
  have g5 := norm_nonneg (p - p')
  have g6 := norm_nonneg (reflOp n p - reflOp n' p')
  have g7 := norm_nonneg (etaOut n p - etaOut n' p')
  rw [frontGap] at hΔ
  have gτ : |τ - τ'| ≤ Δ := by linarith
  have gs : |s - s'| ≤ Δ := by linarith
  have gc : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ Δ := by linarith
  have gn : ‖n - n'‖ ≤ Δ := by linarith
  have gp : ‖p - p'‖ ≤ Δ := by linarith
  have gpp : ‖reflOp n p - reflOp n' p'‖ ≤ Δ := by linarith
  have gη : ‖etaOut n p - etaOut n' p'‖ ≤ Δ := by linarith
  have hΔ0 : 0 ≤ Δ := g1.trans gτ
  have hω1 : ω ≤ 1 := hω ▸ h.perpN_le_one
  have hω0 : 0 ≤ ω := hω ▸ perpN_nonneg _ _
  obtain ⟨H, hH⟩ : ∃ H, H = opN (B - B') := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ opN_nonneg _
  have hk0 := h.cos_pos.le
  have hk1 := h.cos_le
  have hX := h.X_gap h' gτ gp
  rw [← hω, ← hH, ← hE] at hX
  have hgs : |s' - s| * (σ₀⁻¹ * σ₀⁻¹) ≤ Δ * (σ₀⁻¹ * σ₀⁻¹) :=
    mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact gs) hq
  obtain ⟨b1, b2⟩ := curv_core hκ hσ₀ (hσ₀d ▸ h.s_mem.1) (hσ₀d ▸ h'.s_mem.1) hCB
    (by positivity : 0 ≤ ω * H + E * Δ) h.norm_n h.norm_p h'.norm_n h'.norm_p h.cos_pos h'.cos_pos h.X_symm
    h'.X_symm h.X_nonneg h'.X_nonneg h.X_le h'.X_le hX gc gn gpp gη
  rw [← hD] at b1
  rw [← hD, ← hK] at b2
  obtain ⟨-, -, j1, -, j2⟩ := h.log_frontJac hκ hμ
  rw [← hA] at j2
  have hC0 : 0 ≤ C := by linarith
  rw [← hH]
  refine ⟨hω1, fun σ hσ => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine (norm_resolvent_eta_le hκ hσ₀ (hσ₀d ▸ hσ.1) hCB h.norm_n h.norm_p h.cos_pos h.X_symm h.X_nonneg
      h.X_le).trans (mul_le_mul_of_nonneg_right ?_ hk0)
    rw [← hK]; linarith
  · refine opN_le (by positivity) fun u => ?_
    rw [LinearMap.sub_apply]
    refine (b1 u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := mul_le_mul_of_nonneg_right (show E + D + σ₀⁻¹ * σ₀⁻¹ ≤ C by linarith) hΔ0
    linarith
  · rw [LinearMap.sub_apply]
    refine b2.trans ?_
    have q1 : ω * H * (K * -⟪p, n⟫) ≤ K * (-⟪p, n⟫ * H) := by
      have := mul_le_mul_of_nonneg_right hω1 (mul_nonneg hH0 (mul_nonneg hK0 hk0))
      linarith
    have q2 : E * Δ * (K * -⟪p, n⟫) ≤ E * K * Δ := by
      have := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ E * Δ * K)
      linarith
    have q3 := mul_le_mul_of_nonneg_right (show K ≤ C by linarith) (mul_nonneg hk0 hH0)
    have q4 := mul_le_mul_of_nonneg_right (show E * K + D + σ₀⁻¹ * σ₀⁻¹ ≤ C by linarith) hΔ0
    linarith
  · rw [← Real.le_log_iff_exp_le j1]
    linarith [(abs_le.1 j2).1]
  · rw [← Real.log_le_iff_le_exp j1]
    linarith [(abs_le.1 j2).2]
  · refine (key n p n' p' τ s τ' s' Δ B B' h h' gτ gs gc gn gp gpp gη).trans ?_
    rw [← hH]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Paper `lem:two-fronts`** (Two fronts; **Paper `eq:two-fronts`**.) Let `C_B ≥ 0`. There is `C`, which
depends only on the table and on `C_B`, such that the following holds for two collisions with spheres of the same
radius (`κ` is its inverse), with data `(n, p, τ, s, B)` and `(n', p', τ', s', B')` as in `FrontHit`; in
particular `‖B‖, ‖B'‖ ≤ C_B`. Let `Θ`, `Θ'` be as in Paper `eq:Theta`, `Δ` the sum of the gaps (`frontGap`), and
`ω` the norm of `(Id + τB)⁻¹` on `p^⊥`, so that `ω ≤ 1`. Then
* `‖(Id + σΘ)⁻¹ η₊‖ ≤ C cos φ` for all `σ ∈ [τmin/8, τmax]`;
* `‖𝐔_s(Θ) - 𝐔_s'(Θ')‖ ≤ ω ‖B - B'‖ + C Δ` and
  `‖(𝐔_s(Θ) - 𝐔_s'(Θ')) η₊‖ ≤ C (cos φ ‖B - B'‖ + Δ)`;
* `J₀ = cos φ det(Id + sΘ) det(Id + τB)` belongs to `[e^{-C}, e^C]`, and
  `|ln J₀ - ln J₀'| ≤ C (‖B - B'‖ + Δ)`. -/
theorem Table.two_fronts (T : Table) (c : TableConst) {CB : ℝ} (hCB : 0 ≤ CB) : ∃ C > 0,
    ∀ (i : Fin T.k) (κ : ℝ), κ = (T.radius i)⁻¹ →
    ∀ (n p n' p' : E3) (τ s τ' s' : ℝ) (B B' : E3 →ₗ[ℝ] E3),
    FrontHit c CB n p τ s B → FrontHit c CB n' p' τ' s' B' →
    ∀ Θ Θ' : E3 →ₗ[ℝ] E3, Θ = thetaOp κ n p (Uop τ B) → Θ' = thetaOp κ n' p' (Uop τ' B') →
    ∀ ω Δ : ℝ, ω = perpN p (Ring.inverse (1 + τ • B)) → Δ = frontGap n p τ s n' p' τ' s' →
      ω ≤ 1 ∧
      (∀ σ ∈ Icc (c.τmin / 8) c.τmax, ‖Ring.inverse (1 + σ • Θ) (etaOut n p)‖ ≤ C * (-⟪p, n⟫)) ∧
      (opN (Uop s Θ - Uop s' Θ') ≤ ω * opN (B - B') + C * Δ ∧
        ‖(Uop s Θ - Uop s' Θ') (etaOut n p)‖ ≤ C * (-⟪p, n⟫ * opN (B - B') + Δ)) ∧
      frontJac κ n p τ s B ∈ Icc (Real.exp (-C)) (Real.exp C) ∧
      |Real.log (frontJac κ n p τ s B) - Real.log (frontJac κ n' p' τ' s' B')| ≤
        C * (opN (B - B') + Δ) := by
  choose C₀ h0 h1 using fun i : Fin T.k => two_fronts_aux c (inv_pos.2 (T.radius_pos i)) hCB
  refine ⟨∑ i, C₀ i + 1, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h0 i],
    fun i κ hκ => ?_⟩
  subst hκ
  exact h1 i _ (by linarith [Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)])

end Billiard3D
