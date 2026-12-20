module

public import Billiard3D.Coupling.NormalMap

/-!
# Linear algebra for the curvatures of two points across one collision

Preparation for `CurvatureGap.lean` (Paper `lem:curv-points`, `lem:curv-gap`).

Two points `x = (q,p)`, `z = (q',p')` collide with the same sphere `S(o,r)`, `r = κ⁻¹`, with
`cos φ ≥ c` at both collisions. Notation of the paper: `n`, `cos φ = -⟪p,n⟫`, `p₊ = 𝓡p`,
`η₊ = n - cos φ p₊`, `X = 𝐔_τ(B)`, `Θ₀ = 𝓡X𝓡 + 2κ cos φ (Id - p₊⊗p₊)`,
`Θ = Θ₀ + (2κ/cos φ) η₊⊗η₊`, `B_t = 𝐔_{s♭}(Θ)` (`NormalMap.lean`); with a prime, at `z`.

The paper estimates products of operators. Here the same quantities are estimated through bilinear forms:
if `u = w + σ Y w` and `u' = w' + σ' Y' w'` (so `w = (Id + σY)⁻¹u`, `w' = (Id + σ'Y')⁻¹u'`) and `Y'` is
symmetric, then (`Uop_bil`)
`⟪(𝐔_σ(Y) - 𝐔_σ'(Y'))u, u'⟫ = ⟪Yw,w'⟫ - ⟪w,Y'w'⟫ + (σ' - σ)⟪Yw,Y'w'⟫`,
which contains both formulas of Paper `eq:Gamma-facts`. The bound Paper `eq:key-eta` enters in the dual
form `|⟪η₊, (Id + σΘ)⁻¹u⟫| ≤ K cos φ ‖u‖` (`key_eta_dual`), obtained by pairing
`u = w + σΘ₀w + (2κσ/cos φ)⟪η₊,w⟫η₊` with `η₊`.

No smallness of `d` with respect to `c` is needed in `curv_points`: the paper uses `C_♭ d ≤ c³`
only to compare `cos φ` with `cos φ'` and `η₊` with `η₊'` in the second bound; this is avoided by
writing `η₊⊗η₊/cos φ - η₊'⊗η₊'/cos φ'` as in `abs_tan_term_le`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Resolvents and bilinear forms -/

/-- For `Y ≥ 0` and `u = w + σYw`: `‖w‖ ≤ ‖u‖` and `σ‖Yw‖ ≤ ‖u‖`. -/
lemma resolvent_bounds {σ : ℝ} {w y : E} (hσ : 0 ≤ σ) (hy : 0 ≤ ⟪w, y⟫) :
    ‖w‖ ≤ ‖w + σ • y‖ ∧ σ * ‖y‖ ≤ ‖w + σ • y‖ := by
  have e : ‖w + σ • y‖ ^ 2 = ‖w‖ ^ 2 + 2 * (σ * ⟪w, y⟫) + (σ * ‖y‖) ^ 2 := by
    rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
  have h := mul_nonneg hσ hy
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [e] <;>
    nlinarith [sq_nonneg ‖w‖, sq_nonneg (σ * ‖y‖)]

/-- `w = (Id + σY)⁻¹ u`. -/
lemma exists_resolvent {σ : ℝ} {Y : E →ₗ[ℝ] E} (h : IsUnit (1 + σ • Y)) (u : E) :
    ∃ w, w + σ • Y w = u := by
  refine ⟨Ring.inverse (1 + σ • Y) u, ?_⟩
  have e : ∀ w, w + σ • Y w = (1 + σ • Y) w := fun _ => rfl
  rw [e, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h, one_apply_eq_self]

/-- `𝐔_σ(Y)` is symmetric if `Y` is. -/
lemma Uop_symm {σ : ℝ} {Y : E →ₗ[ℝ] E} (h : IsUnit (1 + σ • Y)) (hY : ∀ u v, ⟪Y u, v⟫ = ⟪u, Y v⟫)
    (a b : E) : ⟪Uop σ Y a, b⟫ = ⟪a, Uop σ Y b⟫ := by
  obtain ⟨v, rfl⟩ := exists_resolvent h a
  obtain ⟨w, rfl⟩ := exists_resolvent h b
  rw [Uop_apply_add h, Uop_apply_add h]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hY v w,
    hY v (Y w)]

/-- The two formulas of Paper `eq:Gamma-facts`, in terms of bilinear forms. -/
lemma Uop_bil {σ σ' : ℝ} {Y Y' : E →ₗ[ℝ] E} (h : IsUnit (1 + σ • Y)) (h' : IsUnit (1 + σ' • Y'))
    (hY' : ∀ u v, ⟪Y' u, v⟫ = ⟪u, Y' v⟫) (w w' : E) :
    ⟪Uop σ Y (w + σ • Y w) - Uop σ' Y' (w + σ • Y w), w' + σ' • Y' w'⟫ =
      ⟪Y w, w'⟫ - ⟪w, Y' w'⟫ + (σ' - σ) * ⟪Y w, Y' w'⟫ := by
  rw [inner_sub_left, Uop_symm h' hY', Uop_apply_add h, Uop_apply_add h']
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

lemma norm_le_of_inner_le {v : E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, |⟪v, u⟫| ≤ C * ‖u‖) :
    ‖v‖ ≤ C := by
  have h1 := h v
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC
  · rw [sq] at h1; exact le_of_mul_le_mul_right h1 h0

/-! ## The bound `eq:key-eta` -/

/-- Paper `eq:key-eta`, dual form. Let `u = w + σ(Θ₀w + (2κ/k)⟪η,w⟫η)` with `‖η‖² = 1 - k²`, and let
`‖w‖ ≤ ‖u‖`, `‖Θ₀w‖ ≤ M‖w‖`, `σ ≥ σ₀`. Then `|⟪η,w⟫| ≤ (2 + (σ₀⁻¹ + M)/κ) k ‖u‖`. -/
lemma key_eta_dual {κ σ₀ σ k M : ℝ} {u w y η : E} (hκ : 0 < κ) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ)
    (hk : 0 < k) (hM : 0 ≤ M) (hη : ‖η‖ ^ 2 = 1 - k ^ 2)
    (hu : u = w + σ • (y + (2 * κ / k) • (⟪η, w⟫ • η))) (hw : ‖w‖ ≤ ‖u‖) (hy : ‖y‖ ≤ M * ‖w‖) :
    |⟪η, w⟫| ≤ (2 + (σ₀⁻¹ + M) / κ) * k * ‖u‖ := by
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hη1 : ‖η‖ ≤ 1 := by nlinarith [norm_nonneg η]
  have hu0 := norm_nonneg u
  have h1 : 0 ≤ (σ₀⁻¹ + M) / κ * k * ‖u‖ := by positivity
  have h2 : 0 ≤ 2 * k * ‖u‖ := by positivity
  rcases le_total (1 / 2) k with hk2 | hk2
  · have h3 : |⟪η, w⟫| ≤ ‖u‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) hη1).trans hw
    nlinarith
  · have hη2 : 1 / 2 ≤ ‖η‖ ^ 2 := by rw [hη]; nlinarith
    -- pair `u` with `η`
    have e : σ * (2 * κ / k * ‖η‖ ^ 2) * ⟪η, w⟫ = ⟪η, u⟫ - ⟪η, w⟫ - σ * ⟪η, y⟫ := by
      rw [hu]
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have h3 : (1 + σ * (2 * κ / k * ‖η‖ ^ 2)) * |⟪η, w⟫| ≤ (1 + σ * M) * ‖u‖ := by
      have e2 : (1 + σ * (2 * κ / k * ‖η‖ ^ 2)) * |⟪η, w⟫| = |⟪η, u⟫ - σ * ⟪η, y⟫| := by
        rw [← abs_of_pos (by positivity : 0 < 1 + σ * (2 * κ / k * ‖η‖ ^ 2)), ← abs_mul]
        congr 1; linarith
      have a1 : |⟪η, u⟫| ≤ ‖u‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left hu0 hη1)
      have a2 : |⟪η, y⟫| ≤ M * ‖u‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) hη1).trans (hy.trans ?_)
        gcongr
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hσ0]
      nlinarith [mul_le_mul_of_nonneg_left a2 hσ0.le]
    have h4 : σ * (κ / k) * |⟪η, w⟫| ≤ (1 + σ * M) * ‖u‖ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h3
      have e3 : 2 * κ / k * ‖η‖ ^ 2 = κ / k * (2 * ‖η‖ ^ 2) := by ring
      rw [e3]
      have : κ / k ≤ κ / k * (2 * ‖η‖ ^ 2) := le_mul_of_one_le_right (by positivity) (by linarith)
      nlinarith
    have h5 : 1 ≤ σ * σ₀⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hσ₀]; exact hσ
    have h6 : (1 + σ * M) * ‖u‖ ≤ σ * (σ₀⁻¹ + M) * ‖u‖ := by gcongr; linarith
    have h7 : κ / k * |⟪η, w⟫| ≤ (σ₀⁻¹ + M) * ‖u‖ := by
      refine le_of_mul_le_mul_left ?_ hσ0
      linarith
    have h8 : |⟪η, w⟫| ≤ (σ₀⁻¹ + M) / κ * k * ‖u‖ := by
      have e4 : |⟪η, w⟫| = k / κ * (κ / k * |⟪η, w⟫|) := by field_simp
      rw [e4]
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
      ring
    nlinarith

/-! ## The operators `Θ₀`, `Θ` -/

section Theta

variable {n p : E}

lemma norm_etaOut_sq (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) : ‖etaOut n p‖ ^ 2 = 1 - (-⟪p, n⟫) ^ 2 := by
  rw [etaOut, @norm_sub_sq_real, hn, real_inner_smul_right,
    real_inner_comm (reflOp n p) n, inner_reflOp_normal hn, norm_smul, norm_reflOp hn, hp,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma abs_cos_le (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) : |⟪p, n⟫| ≤ 1 := by
  simpa [hn, hp] using abs_real_inner_le_norm p n

lemma thetaOp_apply (κ : ℝ) (X : E →ₗ[ℝ] E) (w : E) : thetaOp κ n p X w =
    thetaZero κ n p X w + (2 * κ / (-⟪p, n⟫)) • (⟪etaOut n p, w⟫ • etaOut n p) := rfl

/-- The bilinear form of `Θ₀`. -/
lemma inner_thetaZero (κ : ℝ) (X : E →ₗ[ℝ] E) (w v : E) : ⟪thetaZero κ n p X w, v⟫ =
    ⟪X (reflOp n w), reflOp n v⟫ +
      2 * κ * (-⟪p, n⟫) * (⟪w, v⟫ - ⟪reflOp n p, w⟫ * ⟪reflOp n p, v⟫) := by
  simp only [thetaZero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    perpOp_apply]
  rw [inner_add_left, inner_reflOp_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left]

lemma thetaZero_symm (κ : ℝ) {X : E →ₗ[ℝ] E} (hX : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫) (w v : E) :
    ⟪thetaZero κ n p X w, v⟫ = ⟪w, thetaZero κ n p X v⟫ := by
  rw [real_inner_comm _ w, inner_thetaZero, inner_thetaZero, hX, real_inner_comm (reflOp n w),
    real_inner_comm w v]
  ring

lemma thetaOp_symm (κ : ℝ) {X : E →ₗ[ℝ] E} (hX : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫) (w v : E) :
    ⟪thetaOp κ n p X w, v⟫ = ⟪w, thetaOp κ n p X v⟫ := by
  rw [thetaOp_apply, thetaOp_apply, inner_add_left, inner_add_right, thetaZero_symm κ hX]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm w]
  ring

/-- `‖Θ₀w‖ ≤ (M + 4κ)‖w‖` if `‖X‖ ≤ M`. -/
lemma norm_thetaZero_le (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) {κ M : ℝ} (hκ : 0 ≤ κ) {X : E →ₗ[ℝ] E}
    (hX : ∀ v, ‖X v‖ ≤ M * ‖v‖) (w : E) : ‖thetaZero κ n p X w‖ ≤ (M + 4 * κ) * ‖w‖ := by
  have h1 := hX (reflOp n w)
  rw [norm_reflOp hn] at h1
  have hP : ‖reflOp n p‖ = 1 := by rw [norm_reflOp hn, hp]
  have h2 : ‖perpOp (reflOp n p) w‖ ≤ 2 * ‖w‖ := by
    rw [perpOp_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hP, mul_one, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (reflOp n p) w
    rw [hP, one_mul] at this
    linarith
  simp only [thetaZero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_reflOp hn, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_neg]
  have h3 : 2 * κ * |⟪p, n⟫| * ‖perpOp (reflOp n p) w‖ ≤ 2 * κ * 1 * (2 * ‖w‖) := by
    gcongr; exact abs_cos_le hn hp
  linarith

end Theta

/-- `|⟪a,x⟫⟪a,y⟫ - ⟪b,x⟫⟪b,y⟫| ≤ 2 ‖a - b‖ ‖x‖ ‖y‖` for unit vectors `a`, `b`. -/
lemma abs_dyad_sub_le {a b x y : E} {δ : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ δ) :
    |⟪a, x⟫ * ⟪a, y⟫ - ⟪b, x⟫ * ⟪b, y⟫| ≤ 2 * δ * (‖x‖ * ‖y‖) := by
  have e : ⟪a, x⟫ * ⟪a, y⟫ - ⟪b, x⟫ * ⟪b, y⟫ = ⟪a, x⟫ * ⟪a - b, y⟫ + ⟪a - b, x⟫ * ⟪b, y⟫ := by
    simp only [inner_sub_left]; ring
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hab
  have k1 : ∀ {v : E} (y : E), ‖v‖ ≤ 1 → |⟪v, y⟫| ≤ ‖y‖ := fun y hv =>
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have k2 : ∀ y : E, |⟪a - b, y⟫| ≤ δ * ‖y‖ := fun y =>
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (k1 x ha) (k2 y) (abs_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (k2 x) (k1 y hb) (abs_nonneg _) (by positivity)
  linarith

/-- The reflections. -/
lemma norm_reflOp_sub_le {n n' : E} {δ : ℝ} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (h : ‖n - n'‖ ≤ δ)
    (w : E) : ‖reflOp n w - reflOp n' w‖ ≤ 4 * δ * ‖w‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  refine norm_le_of_inner_le (by positivity) fun u => ?_
  have e : ⟪reflOp n w - reflOp n' w, u⟫ = -2 * (⟪n, w⟫ * ⟪n, u⟫ - ⟪n', w⟫ * ⟪n', u⟫) := by
    simp only [reflOp_apply, inner_sub_left, real_inner_smul_left, real_inner_comm _ w]; ring
  rw [e, abs_mul]
  have := abs_dyad_sub_le (x := w) (y := u) hn.le hn'.le h
  norm_num
  linarith

/-- The difference of the operators `Θ₀` at the two points. -/
lemma thetaZero_bil {n p n' p' : E} {κ δ L M : ℝ} (hκ : 0 ≤ κ) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1)
    (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1) (hM : 0 ≤ M) {X X' : E →ₗ[ℝ] E}
    (hX's : ∀ u v, ⟪X' u, v⟫ = ⟪u, X' v⟫) (hX' : ∀ v, ‖X' v‖ ≤ M * ‖v‖)
    (hL : ∀ a b, |⟪X a, b⟫ - ⟪a, X' b⟫| ≤ L * (‖a‖ * ‖b‖))
    (hcos : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ δ) (hnn : ‖n - n'‖ ≤ δ)
    (hpp : ‖reflOp n p - reflOp n' p'‖ ≤ δ) (w w' : E) :
    |⟪thetaZero κ n p X w, w'⟫ - ⟪w, thetaZero κ n' p' X' w'⟫| ≤
      (L + (8 * M + 8 * κ) * δ) * (‖w‖ * ‖w'‖) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hnn
  have hP : ‖reflOp n p‖ = 1 := by rw [norm_reflOp hn, hp]
  have hP' : ‖reflOp n' p'‖ = 1 := by rw [norm_reflOp hn', hp']
  have hww := mul_nonneg (norm_nonneg w) (norm_nonneg w')
  obtain ⟨k, hk⟩ : ∃ k, k = -⟪p, n⟫ := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = -⟪p', n'⟫ := ⟨_, rfl⟩
  have hk'1 : |k'| ≤ 1 := by rw [hk', abs_neg]; exact abs_cos_le hn' hp'
  rw [← thetaZero_symm κ hX's, inner_thetaZero, inner_thetaZero, ← hk, ← hk']
  rw [← hk, ← hk'] at hcos
  -- the four contributions
  have h1 := hL (reflOp n w) (reflOp n w')
  rw [norm_reflOp hn, norm_reflOp hn] at h1
  have h2 : |⟪reflOp n w - reflOp n' w, X' (reflOp n w')⟫| ≤ 4 * δ * M * (‖w‖ * ‖w'‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := hX' (reflOp n w')
    rw [norm_reflOp hn] at this
    refine (mul_le_mul (norm_reflOp_sub_le hn hn' hnn w) this (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have h3 : |⟪X' (reflOp n' w), reflOp n w' - reflOp n' w'⟫| ≤ 4 * δ * M * (‖w‖ * ‖w'‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := hX' (reflOp n' w)
    rw [norm_reflOp hn'] at this
    refine (mul_le_mul this (norm_reflOp_sub_le hn hn' hnn w') (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have h4 := abs_dyad_sub_le (x := w) (y := w') hP.le hP'.le hpp
  have h5 : |⟪w, w'⟫ - ⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫| ≤ 2 * (‖w‖ * ‖w'‖) := by
    have a1 := abs_real_inner_le_norm w w'
    have a2 := abs_real_inner_le_norm (reflOp n p) w
    have a3 := abs_real_inner_le_norm (reflOp n p) w'
    rw [hP, one_mul] at a2 a3
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul a2 a3 (abs_nonneg _) (norm_nonneg _)]
  have h6 : |(k - k') * (⟪w, w'⟫ - ⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫)| ≤
      δ * (2 * (‖w‖ * ‖w'‖)) := by
    rw [abs_mul]; exact mul_le_mul hcos h5 (abs_nonneg _) hδ
  have h7 : |k' * (⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫ - ⟪reflOp n' p', w⟫ * ⟪reflOp n' p', w'⟫)| ≤
      1 * (2 * δ * (‖w‖ * ‖w'‖)) := by
    rw [abs_mul]; exact mul_le_mul hk'1 h4 (abs_nonneg _) zero_le_one
  have e : ⟪X (reflOp n w), reflOp n w'⟫ +
        2 * κ * k * (⟪w, w'⟫ - ⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫) -
      (⟪X' (reflOp n' w), reflOp n' w'⟫ +
        2 * κ * k' * (⟪w, w'⟫ - ⟪reflOp n' p', w⟫ * ⟪reflOp n' p', w'⟫)) =
      (⟪X (reflOp n w), reflOp n w'⟫ - ⟪reflOp n w, X' (reflOp n w')⟫) +
      ⟪reflOp n w - reflOp n' w, X' (reflOp n w')⟫ +
      ⟪X' (reflOp n' w), reflOp n w' - reflOp n' w'⟫ +
      2 * κ * ((k - k') * (⟪w, w'⟫ - ⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫) -
        k' * (⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫ -
          ⟪reflOp n' p', w⟫ * ⟪reflOp n' p', w'⟫)) := by
    rw [inner_sub_left, inner_sub_right, hX's (reflOp n' w) (reflOp n w')]
    ring
  rw [e]
  have h8 : |2 * κ * ((k - k') * (⟪w, w'⟫ - ⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫) -
        k' * (⟪reflOp n p, w⟫ * ⟪reflOp n p, w'⟫ - ⟪reflOp n' p', w⟫ * ⟪reflOp n' p', w'⟫))| ≤
      2 * κ * (4 * δ * (‖w‖ * ‖w'‖)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * κ)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    linarith
  refine (abs_add_le _ _).trans ?_
  have h9 := abs_add_three (⟪X (reflOp n w), reflOp n w'⟫ - ⟪reflOp n w, X' (reflOp n w')⟫)
    ⟪reflOp n w - reflOp n' w, X' (reflOp n w')⟫
    ⟪X' (reflOp n' w), reflOp n w' - reflOp n' w'⟫
  linarith

/-- The unbounded term: with `a = ⟪η,w⟫`, `b = ⟪η,w'⟫`, `a' = ⟪η',w⟫`, `b' = ⟪η',w'⟫`,
`ab/k - a'b'/k' = a(b-b')/k + (a-a')b'/k' + ab'(1/k - 1/k')`. The factors `a` and `b'` are the small
ones. -/
lemma abs_tan_term_le {a b a' b' k k' A B' δ Da Db : ℝ} (hk : 0 < k) (hk' : 0 < k')
    (hA : 0 ≤ A) (hB' : 0 ≤ B') (ha : |a| ≤ A * k) (hb' : |b'| ≤ B' * k') (hδ : |k - k'| ≤ δ)
    (hDa : |a - a'| ≤ Da) (hDb : |b - b'| ≤ Db) :
    |a * b / k - a' * b' / k'| ≤ A * Db + Da * B' + A * B' * δ := by
  have e : a * b / k - a' * b' / k' =
      a / k * (b - b') + (a - a') * (b' / k') - a / k * (b' / k') * (k - k') := by
    field_simp; ring
  have h1 : |a / k| ≤ A := by rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]; exact ha
  have h2 : |b' / k'| ≤ B' := by rw [abs_div, abs_of_pos hk', div_le_iff₀ hk']; exact hb'
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul h1 hDb (abs_nonneg _) hA
  · rw [abs_mul]; exact mul_le_mul hDa h2 (abs_nonneg _) ((abs_nonneg _).trans hDa)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hA) hδ (abs_nonneg _) (by positivity)

/-! ## After the collision -/

/-- The constant `K` of `key_eta_dual` for `Θ`. -/
def keyK (κ σ₀ M : ℝ) : ℝ := 2 + (σ₀⁻¹ + (M + 4 * κ)) / κ

/-- The constant in front of the regular gaps in `curv_core`. -/
def coreC (κ σ₀ M : ℝ) : ℝ :=
  (8 * M + 8 * κ) * (1 + keyK κ σ₀ M) + 4 * κ * (keyK κ σ₀ M + keyK κ σ₀ M ^ 2)

/-- Paper `eq:key-eta`: for `u = w + σΘw`, `σ ≥ σ₀`, `|⟪η₊,w⟫| ≤ K cos φ ‖u‖`. -/
lemma key_eta_theta {n p : E} {κ σ₀ σ M : ℝ} (hκ : 0 < κ) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hM : 0 ≤ M)
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hk : 0 < -⟪p, n⟫) {X : E →ₗ[ℝ] E} (hX : ∀ v, ‖X v‖ ≤ M * ‖v‖)
    (h0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n p X w⟫) (w : E) :
    |⟪etaOut n p, w⟫| ≤ keyK κ σ₀ M * (-⟪p, n⟫) * ‖w + σ • thetaOp κ n p X w‖ :=
  key_eta_dual hκ hσ₀ hσ hk (by positivity) (norm_etaOut_sq hn hp)
    (by rw [thetaOp_apply]) (resolvent_bounds (hσ₀.le.trans hσ) (h0 w)).1
    (norm_thetaZero_le hn hp hκ.le hX w)

/-- The bilinear form of `𝐔_σ(Θ) - 𝐔_σ'(Θ')` at `u = w + σΘw`, `u' = w' + σ'Θ'w'`, in terms of bounds
`A cos φ` for `⟪η₊,w⟫` and `K cos φ' ‖u'‖` for `⟪η₊',w'⟫`. -/
lemma core_bil [FiniteDimensional ℝ E] {n p n' p' : E} {κ σ₀ σ σ' δ L M K A Da : ℝ} (hκ : 0 < κ)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ' : σ₀ ≤ σ') (hM : 0 ≤ M) (hL0 : 0 ≤ L) (hK2 : 0 ≤ K)
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1) (hk : 0 < -⟪p, n⟫)
    (hk' : 0 < -⟪p', n'⟫) {X X' : E →ₗ[ℝ] E} (hX's : ∀ u v, ⟪X' u, v⟫ = ⟪u, X' v⟫)
    (hT0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n p X w⟫) (hT'0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n' p' X' w⟫)
    (hX' : ∀ v, ‖X' v‖ ≤ M * ‖v‖)
    (hL : ∀ a b, |⟪X a, b⟫ - ⟪a, X' b⟫| ≤ L * (‖a‖ * ‖b‖))
    (hcos : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ δ) (hnn : ‖n - n'‖ ≤ δ)
    (hpp : ‖reflOp n p - reflOp n' p'‖ ≤ δ) (hηη : ‖etaOut n p - etaOut n' p'‖ ≤ δ) (w w' : E)
    (hb' : |⟪etaOut n' p', w'⟫| ≤ K * (-⟪p', n'⟫) * ‖w' + σ' • thetaOp κ n' p' X' w'‖)
    (hA : 0 ≤ A) (hDa : ‖w‖ ≤ Da) (ha : |⟪etaOut n p, w⟫| ≤ A * (-⟪p, n⟫)) :
    |⟪Uop σ (thetaOp κ n p X) (w + σ • thetaOp κ n p X w) -
        Uop σ' (thetaOp κ n' p' X') (w + σ • thetaOp κ n p X w),
        w' + σ' • thetaOp κ n' p' X' w'⟫| ≤
      ((L + (8 * M + 8 * κ) * δ) * ‖w‖ + 2 * κ * (A * δ + δ * Da * K + A * K * δ) +
        |σ' - σ| * (σ₀⁻¹ * σ₀⁻¹) * ‖w + σ • thetaOp κ n p X w‖) *
        ‖w' + σ' • thetaOp κ n' p' X' w'‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hnn
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hσ'0 : 0 < σ' := hσ₀.trans_le hσ'
  have hT's := thetaOp_symm (n := n') (p := p') κ hX's
  rw [Uop_bil (isUnit_one_add_smul hσ0.le hT0) (isUnit_one_add_smul hσ'0.le hT'0) hT's]
  have r1 := resolvent_bounds hσ0.le (hT0 w)
  have r2 := resolvent_bounds hσ'0.le (hT'0 w')
  obtain ⟨U, hU⟩ : ∃ U, U = ‖w + σ • thetaOp κ n p X w‖ := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = ‖w' + σ' • thetaOp κ n' p' X' w'‖ := ⟨_, rfl⟩
  rw [← hU] at r1 ⊢
  rw [← hU'] at r2 hb' ⊢
  have hU0 : 0 ≤ U := hU ▸ norm_nonneg _
  have hU'0 : 0 ≤ U' := hU' ▸ norm_nonneg _
  -- the time difference
  have t1 : |(σ' - σ) * ⟪thetaOp κ n p X w, thetaOp κ n' p' X' w'⟫| ≤
      |σ' - σ| * (σ₀⁻¹ * σ₀⁻¹) * U * U' := by
    have a1 : ‖thetaOp κ n p X w‖ ≤ σ₀⁻¹ * U := by
      rw [inv_mul_eq_div, le_div_iff₀ hσ₀]
      nlinarith [norm_nonneg (thetaOp κ n p X w), r1.2]
    have a2 : ‖thetaOp κ n' p' X' w'‖ ≤ σ₀⁻¹ * U' := by
      rw [inv_mul_eq_div, le_div_iff₀ hσ₀]
      nlinarith [norm_nonneg (thetaOp κ n' p' X' w'), r2.2]
    rw [abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    refine (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  -- `Θ₀`
  have t2 := thetaZero_bil hκ.le hn hp hn' hp' hM hX's hX' hL hcos hnn hpp w w'
  have t2' : (L + (8 * M + 8 * κ) * δ) * (‖w‖ * ‖w'‖) ≤
      (L + (8 * M + 8 * κ) * δ) * ‖w‖ * U' := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left r2.1 (by positivity)
  -- the unbounded term
  have hd1 : |⟪etaOut n p, w⟫ - ⟪etaOut n' p', w⟫| ≤ δ * Da := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hηη hDa (norm_nonneg _) hδ)
  have hd2 : |⟪etaOut n p, w'⟫ - ⟪etaOut n' p', w'⟫| ≤ δ * U' := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hηη r2.1 (norm_nonneg _) hδ)
  have t3 := abs_tan_term_le (B' := K * U') hk hk' hA (by positivity) ha
    (by linarith [hb']) hcos hd1 hd2
  have e : ⟪thetaOp κ n p X w, w'⟫ - ⟪w, thetaOp κ n' p' X' w'⟫ =
      (⟪thetaZero κ n p X w, w'⟫ - ⟪w, thetaZero κ n' p' X' w'⟫) +
      2 * κ * (⟪etaOut n p, w⟫ * ⟪etaOut n p, w'⟫ / (-⟪p, n⟫) -
        ⟪etaOut n' p', w⟫ * ⟪etaOut n' p', w'⟫ / (-⟪p', n'⟫)) := by
    rw [thetaOp_apply, thetaOp_apply, inner_add_left, inner_add_right]
    simp only [real_inner_smul_left, real_inner_comm _ w]
    ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul (2 * κ), abs_of_pos (by positivity : 0 < 2 * κ)]
  have t4 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 2 * κ)
  linarith

/-- Proof of Paper `lem:two-fronts` (`eq:two-fronts`) (see `Table.two_fronts`), in terms of the gap `L` of `X`: the
comparison after the collision: `𝐔_σ(Θ) - 𝐔_σ'(Θ')`, for `σ, σ' ≥ σ₀`. Here `δ` bounds the
gaps of `cos φ`, `n`, `p₊`, `η₊`, and `L` the gap of `X`. -/
theorem curv_core [FiniteDimensional ℝ E] {n p n' p' : E} {κ σ₀ σ σ' δ L M : ℝ} (hκ : 0 < κ)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ' : σ₀ ≤ σ') (hM : 0 ≤ M) (hL0 : 0 ≤ L) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1) (hk : 0 < -⟪p, n⟫) (hk' : 0 < -⟪p', n'⟫)
    {X X' : E →ₗ[ℝ] E} (hXs : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫) (hX's : ∀ u v, ⟪X' u, v⟫ = ⟪u, X' v⟫)
    (hX0 : ∀ w, 0 ≤ ⟪w, X w⟫) (hX'0 : ∀ w, 0 ≤ ⟪w, X' w⟫)
    (hX : ∀ v, ‖X v‖ ≤ M * ‖v‖) (hX' : ∀ v, ‖X' v‖ ≤ M * ‖v‖)
    (hL : ∀ a b, |⟪X a, b⟫ - ⟪a, X' b⟫| ≤ L * (‖a‖ * ‖b‖))
    (hcos : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ δ) (hnn : ‖n - n'‖ ≤ δ)
    (hpp : ‖reflOp n p - reflOp n' p'‖ ≤ δ) (hηη : ‖etaOut n p - etaOut n' p'‖ ≤ δ) :
    (∀ u, ‖Uop σ (thetaOp κ n p X) u - Uop σ' (thetaOp κ n' p' X') u‖ ≤
      (L + coreC κ σ₀ M * δ + |σ' - σ| * (σ₀⁻¹ * σ₀⁻¹)) * ‖u‖) ∧
    ‖Uop σ (thetaOp κ n p X) (etaOut n p) - Uop σ' (thetaOp κ n' p' X') (etaOut n p)‖ ≤
      L * (keyK κ σ₀ M * (-⟪p, n⟫)) + coreC κ σ₀ M * δ + |σ' - σ| * (σ₀⁻¹ * σ₀⁻¹) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hnn
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hσ'0 : 0 < σ' := hσ₀.trans_le hσ'
  obtain ⟨K, hK⟩ : ∃ K, K = keyK κ σ₀ M := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    rw [hK, keyK]
    have : 0 ≤ (σ₀⁻¹ + (M + 4 * κ)) / κ := by positivity
    linarith
  have hC : coreC κ σ₀ M = (8 * M + 8 * κ) * (1 + K) + 4 * κ * (K + K ^ 2) := by rw [hK, coreC]
  have hC0 : 0 ≤ coreC κ σ₀ M := by rw [hC]; positivity
  have hT0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n p X w⟫ := by
    rw [thetaOp_eq_Kop hn hp (by linarith)]
    exact Kop_nonneg hn (by linarith) hκ.le hX0
  have hT'0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n' p' X' w⟫ := by
    rw [thetaOp_eq_Kop hn' hp' (by linarith)]
    exact Kop_nonneg hn' (by linarith) hκ.le hX'0
  have kη := fun w => key_eta_theta hκ hσ₀ hσ hM hn hp hk hX hT0 w
  have kη' := fun w => key_eta_theta hκ hσ₀ hσ' hM hn' hp' hk' hX' hT'0 w
  rw [← hK] at kη kη' ⊢
  have hTs := thetaOp_symm (n := n) (p := p) κ hXs
  have hη1 : ‖etaOut n p‖ ≤ 1 := norm_etaOut_le hn hp
  have hk1 : -⟪p, n⟫ ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  have hκK : 0 ≤ κ * K * δ := by positivity
  have hκK2 : 0 ≤ κ * K ^ 2 * δ := by positivity
  have hMK : 0 ≤ (8 * M + 8 * κ) * K * δ := by positivity
  have hM8 : 0 ≤ (8 * M + 8 * κ) * δ := by positivity
  constructor
  · intro u
    obtain ⟨w, rfl⟩ := exists_resolvent (isUnit_one_add_smul hσ0.le hT0) u
    refine norm_le_of_inner_le (by positivity) fun u' => ?_
    obtain ⟨w', rfl⟩ := exists_resolvent (isUnit_one_add_smul hσ'0.le hT'0) u'
    have r1 := (resolvent_bounds hσ0.le (hT0 w)).1
    refine (core_bil hκ hσ₀ hσ hσ' hM hL0 (by linarith) hn hp hn' hp' hk hk' hX's hT0 hT'0 hX' hL hcos hnn
      hpp hηη w w' (kη' w') (A := K * ‖w + σ • thetaOp κ n p X w‖) (by positivity) r1
      (by linarith [kη w])).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨U, hU⟩ : ∃ U, U = ‖w + σ • thetaOp κ n p X w‖ := ⟨_, rfl⟩
    rw [← hU] at r1 ⊢
    have hU0 : 0 ≤ U := hU ▸ norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ L + (8 * M + 8 * κ) * δ)
    have h2 := mul_nonneg hMK hU0
    have h3 := mul_nonneg hκK2 hU0
    rw [hC]
    nlinarith
  · obtain ⟨w, hw⟩ := exists_resolvent (isUnit_one_add_smul hσ0.le hT0) (etaOut n p)
    refine norm_le_of_inner_le (by positivity) fun u' => ?_
    obtain ⟨w', rfl⟩ := exists_resolvent (isUnit_one_add_smul hσ'0.le hT'0) u'
    -- `‖(Id + σΘ)⁻¹ η₊‖ ≤ K cos φ`
    have hwK : ‖w‖ ≤ K * (-⟪p, n⟫) := by
      refine norm_le_of_inner_le (by positivity) fun y => ?_
      obtain ⟨v, rfl⟩ := exists_resolvent (isUnit_one_add_smul hσ0.le hT0) y
      have e : ⟪w, v + σ • thetaOp κ n p X v⟫ = ⟪etaOut n p, v⟫ := by
        rw [← hw, inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right, hTs]
      rw [e]; exact kη v
    have hwK' : ‖w‖ ≤ K := hwK.trans (mul_le_of_le_one_right (by linarith) hk1)
    have ha : |⟪etaOut n p, w⟫| ≤ K * (-⟪p, n⟫) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hη1).trans hwK)
    have h0 := core_bil hκ hσ₀ hσ hσ' hM hL0 (by linarith) hn hp hn' hp' hk hk' hX's hT0 hT'0 hX' hL hcos
      hnn hpp hηη w w' (kη' w') (A := K) (by linarith) hwK' ha
    rw [hw] at h0
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hwK hL0
    have h2 := mul_le_mul_of_nonneg_left hwK' hM8
    have h3 : |σ' - σ| * (σ₀⁻¹ * σ₀⁻¹) * ‖etaOut n p‖ ≤ |σ' - σ| * (σ₀⁻¹ * σ₀⁻¹) :=
      mul_le_of_le_one_right (by positivity) hη1
    rw [hC]
    nlinarith

/-! ## Before the collision -/

lemma nonneg_of_perp {B : E →ₗ[ℝ] E} {p : E} {b : ℝ} (hp : ‖p‖ = 1) (hb : 0 ≤ b)
    (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B p = 0)
    (hB : ∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) (w : E) : 0 ≤ ⟪w, B w⟫ := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hw0 : ⟪w - ⟪w, p⟫ • p, p⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hpp]; ring
  have e1 : B (w - ⟪w, p⟫ • p) = B w := by rw [map_sub, map_smul, hBp, smul_zero, sub_zero]
  have e2 : ⟪p, B w⟫ = 0 := by rw [← hBs, hBp, inner_zero_left]
  have := hB _ hw0
  rw [e1, inner_sub_left, real_inner_smul_left, e2, mul_zero, sub_zero] at this
  exact le_trans (by positivity) this

lemma norm_Uop_le {B : E →ₗ[ℝ] E} {τ m : ℝ} (hτ : 0 ≤ τ) (h : IsUnit (1 + τ • B))
    (hB0 : ∀ w, 0 ≤ ⟪w, B w⟫) (hm : 0 ≤ m) (hB : ∀ w, ‖B w‖ ≤ m * ‖w‖) (a : E) :
    ‖Uop τ B a‖ ≤ m * ‖a‖ := by
  obtain ⟨w, rfl⟩ := exists_resolvent h a
  rw [Uop_apply_add h]
  exact (hB w).trans (mul_le_mul_of_nonneg_left (resolvent_bounds hτ (hB0 w)).1 hm)

/-- The gap of `X = 𝐔_τ(B)`. `H` bounds `‖B - B'‖` and `ω` bounds `‖(Id+τB)⁻¹‖` on `p^⊥`; in the direction
`p`, `(B - B')p = -B'(p - p')`. -/
lemma X_bil_of {p p' : E} {B B' : E →ₗ[ℝ] E} {τ τ' ω m m' H d : ℝ} (hp : ‖p‖ = 1) (hτ : 0 ≤ τ)
    (hτ' : 0 ≤ τ') (hω0 : 0 ≤ ω) (h : IsUnit (1 + τ • B)) (h' : IsUnit (1 + τ' • B'))
    (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B p = 0)
    (hB0 : ∀ w, 0 ≤ ⟪w, B w⟫) (hω : ∀ w, ⟪w, p⟫ = 0 → ‖w‖ ≤ ω * ‖w + τ • B w‖)
    (hB's : ∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) (hB'p : B' p' = 0) (hB'0 : ∀ w, 0 ≤ ⟪w, B' w⟫)
    (hm : 0 ≤ m) (hm' : 0 ≤ m') (hBm : ∀ w, ‖B w‖ ≤ m * ‖w‖) (hB'm : ∀ w, ‖B' w‖ ≤ m' * ‖w‖)
    (hH : 0 ≤ H) (hBB : ∀ w, ‖B w - B' w‖ ≤ H * ‖w‖) (hd : ‖p - p'‖ ≤ d) (a e : E) :
    |⟪Uop τ B a, e⟫ - ⟪a, Uop τ' B' e⟫| ≤
      (ω * H + m' * d + |τ' - τ| * (m * m')) * (‖a‖ * ‖e‖) := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  obtain ⟨w, hw⟩ := exists_resolvent h a
  obtain ⟨w', hw'⟩ := exists_resolvent h' e
  have r1 := (resolvent_bounds hτ (hB0 w)).1
  have r2 := (resolvent_bounds hτ' (hB'0 w')).1
  have e0 := Uop_bil h h' hB's w w'
  rw [inner_sub_left, Uop_symm h' hB's, hw, hw'] at e0
  rw [hw] at r1
  rw [hw'] at r2
  -- the component of `w` orthogonal to `p`
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = w - ⟪w, p⟫ • p := ⟨_, rfl⟩
  have hw₀p : ⟪w₀, p⟫ = 0 := by
    rw [hw₀, inner_sub_left, real_inner_smul_left, hpp]; ring
  have hBw : B w₀ = B w := by rw [hw₀, map_sub, map_smul, hBp, smul_zero, sub_zero]
  have hw₀n : ‖w₀‖ ≤ ω * ‖a‖ := by
    have k1 := hω w₀ hw₀p
    have k2 : ‖w₀ + τ • B w₀‖ ≤ ‖a‖ := by
      have e2 : w₀ + τ • B w₀ = a - ⟪a, p⟫ • p := by
        have e3 : ⟪a, p⟫ = ⟪w, p⟫ := by
          rw [← hw, inner_add_left, real_inner_smul_left, hBs, hBp, inner_zero_right, mul_zero,
            add_zero]
        rw [e3, hBw, hw₀, ← hw]; abel
      rw [e2]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs]
      nlinarith [sq_nonneg ⟪a, p⟫]
    exact k1.trans (mul_le_mul_of_nonneg_left k2 hω0)
  have hsplit : B w - B' w = (B w₀ - B' w₀) - ⟪w, p⟫ • B' (p - p') := by
    have e4 : B' w = B' w₀ + ⟪w, p⟫ • B' p := by rw [hw₀, map_sub, map_smul]; abel
    rw [hBw, e4, map_sub, hB'p, sub_zero]; abel
  have hwp : |⟪w, p⟫| ≤ ‖w‖ := by simpa [hp] using abs_real_inner_le_norm w p
  have k3 : ‖B w - B' w‖ ≤ (ω * H + m' * d) * ‖a‖ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have k4 := (hBB w₀).trans (mul_le_mul_of_nonneg_left hw₀n hH)
    have k5 : ‖B' (p - p')‖ ≤ m' * d := (hB'm _).trans (mul_le_mul_of_nonneg_left hd hm')
    have k6 := mul_le_mul (hwp.trans r1) k5 (norm_nonneg _) (norm_nonneg _)
    linarith
  have k7 : |⟪B w, w'⟫ - ⟪w, B' w'⟫| ≤ (ω * H + m' * d) * ‖a‖ * ‖e‖ := by
    rw [← hB's, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul k3 r2 (norm_nonneg _) (by positivity))
  have k8 : |(τ' - τ) * ⟪B w, B' w'⟫| ≤ |τ' - τ| * (m * ‖a‖ * (m' * ‖e‖)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul ((hBm w).trans (by gcongr)) ((hB'm w').trans (by gcongr)) (norm_nonneg _)
      (by positivity)
  rw [e0]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The gap of `X = 𝐔_τ(B)`, if `B ≥ b` on `p^⊥`: then `ω = (1 + τb)⁻¹` in `X_bil_of`. -/
lemma X_bil {p p' : E} {B B' : E →ₗ[ℝ] E} {τ τ' b m m' H d : ℝ} (hp : ‖p‖ = 1) (hτ : 0 ≤ τ)
    (hτ' : 0 ≤ τ') (hb : 0 ≤ b) (h : IsUnit (1 + τ • B)) (h' : IsUnit (1 + τ' • B'))
    (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B p = 0)
    (hB : ∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫)
    (hB's : ∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) (hB'p : B' p' = 0) (hB'0 : ∀ w, 0 ≤ ⟪w, B' w⟫)
    (hm : 0 ≤ m) (hm' : 0 ≤ m') (hBm : ∀ w, ‖B w‖ ≤ m * ‖w‖) (hB'm : ∀ w, ‖B' w‖ ≤ m' * ‖w‖)
    (hH : 0 ≤ H) (hBB : ∀ w, ‖B w - B' w‖ ≤ H * ‖w‖) (hd : ‖p - p'‖ ≤ d) (a e : E) :
    |⟪Uop τ B a, e⟫ - ⟪a, Uop τ' B' e⟫| ≤
      ((1 + τ * b)⁻¹ * H + m' * d + |τ' - τ| * (m * m')) * (‖a‖ * ‖e‖) := by
  refine X_bil_of hp hτ hτ' (by positivity) h h' hBs hBp (nonneg_of_perp hp hb hBs hBp hB) (fun w hw => ?_)
    hB's hB'p hB'0 hm hm' hBm hB'm hH hBB hd a e
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact norm_le_norm_add_smul hτ (hB w hw)

end Billiard3D

end
