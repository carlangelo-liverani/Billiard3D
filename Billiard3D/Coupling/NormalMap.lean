module

public import Billiard3D.Setting.FlowDerivative

/-!
# The momentum gap across one collision (Paper, `sec:one-collision`, `lem:normal-map`)

Notation of the paper: `n` is the normal at the collision point, `p` the incoming unit velocity,
`cos φ = -⟪p,n⟫ > 0`, `p₊ = 𝓡 p`, `η₊ = n - cos φ p₊`, `X = 𝐔_τ(B)`,
`Θ₀ = 𝓡 X 𝓡 + 2κ cos φ (Id - p₊⊗p₊)`, `Θ = Θ₀ + (2κ / cos φ) η₊⊗η₊`, `B_t = 𝐔_{s♭}(Θ)`,
`𝓝 = (Id + s♭Θ)⁻¹ 𝓡 (Id + τB)⁻¹`. Here `s = s♭`, and `Ring.inverse` is the inverse.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `η₊ = n - cos φ p₊`, with `cos φ = -⟪p,n⟫` and `p₊ = 𝓡 p`. -/
def etaOut (n p : E) : E := n - (-⟪p, n⟫) • reflOp n p

/-- The rank-one operator `a ⊗ a`. -/
def dyadOp (a : E) : E →ₗ[ℝ] E where
  toFun v := ⟪a, v⟫ • a
  map_add' u v := by rw [inner_add_right, add_smul]
  map_smul' s v := by rw [real_inner_smul_right, RingHom.id_apply, smul_smul]

@[simp] lemma dyadOp_apply (a v : E) : dyadOp a v = ⟪a, v⟫ • a := rfl

/-- `Θ₀ = 𝓡 X 𝓡 + 2κ cos φ (Id - p₊⊗p₊)`. -/
def thetaZero (κ : ℝ) (n p : E) (X : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  reflOp n ∘ₗ X ∘ₗ reflOp n + (2 * κ * (-⟪p, n⟫)) • perpOp (reflOp n p)

/-- `Θ = Θ₀ + (2κ / cos φ) η₊⊗η₊`. -/
def thetaOp (κ : ℝ) (n p : E) (X : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  thetaZero κ n p X + (2 * κ / (-⟪p, n⟫)) • dyadOp (etaOut n p)

/-- `𝓝 = (Id + sΘ)⁻¹ 𝓡 (Id + τB)⁻¹`, with `Θ` built on `X = 𝐔_τ(B)`. -/
def normalMap (κ : ℝ) (n p : E) (τ s : ℝ) (B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  Ring.inverse (1 + s • thetaOp κ n p (Uop τ B)) * reflOp n * Ring.inverse (1 + τ • B)

section

variable {n p : E}

/-- `‖η₊‖² = 1 - cos²φ ≤ 1`. -/
lemma norm_etaOut_le (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) : ‖etaOut n p‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [etaOut, @norm_sub_sq_real, hn, real_inner_smul_right,
    real_inner_comm (reflOp n p) n, inner_reflOp_normal hn, norm_smul, norm_reflOp hn, hp, Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith [sq_nonneg ⟪p, n⟫]

/-- The formula for `Θ` in the paper is `𝐊(X)` of `eq:GcK` (so that `B_t = 𝐔_s(𝐊(𝐔_τ(B)))`, which is
the curvature after the collision by `eq:B-evol`, see `B_evol`). -/
theorem thetaOp_eq_Kop (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ : ℝ)
    (X : E →ₗ[ℝ] E) : thetaOp κ n p X = Kop κ n p X := by
  ext v
  have hp' : ‖reflOp n p‖ = 1 := by rw [norm_reflOp hn, hp]
  have hc : -⟪p, n⟫ ≠ 0 := neg_ne_zero.2 hpn
  rw [Kop_eq hn hpn]
  simp only [thetaOp, thetaZero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    perpOp_apply, dyadOp_apply, etaOut]
  rw [projAdjOp_projOp_apply hp', inner_reflOp_normal hn, add_assoc]
  congr 1
  generalize reflOp n p = u
  simp only [inner_sub_left, real_inner_smul_left]
  generalize -⟪p, n⟫ = k at hc
  match_scalars <;> field_simp <;> ring

private lemma one_add_apply (t : ℝ) (T : E →ₗ[ℝ] E) (w : E) : (1 + t • T) w = w + t • T w := rfl

/-- `Id - s 𝐔_s(Θ) = (Id + sΘ)⁻¹` (used in the proof of Paper `lem:normal-map`). -/
lemma sub_smul_Uop {s : ℝ} {T : E →ₗ[ℝ] E} (h : IsUnit (1 + s • T)) (u : E) :
    u - s • Uop s T u = Ring.inverse (1 + s • T) u := by
  obtain ⟨z, hz⟩ : ∃ z, z = Ring.inverse (1 + s • T) u := ⟨_, rfl⟩
  have hu : u = z + s • T z := by
    rw [← one_add_apply, hz, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h, one_apply_eq_self]
  rw [← hz]
  conv_lhs => rw [hu, Uop_apply_add h]
  abel

/-- If `⟪w, T w⟫ ≥ b ‖w‖²`, then `(1 + t b) ‖w‖ ≤ ‖w + t T w‖`. -/
lemma norm_le_norm_add_smul {w Tw : E} {b t : ℝ} (ht : 0 ≤ t) (hb : b * ‖w‖ ^ 2 ≤ ⟪w, Tw⟫) :
    (1 + t * b) * ‖w‖ ≤ ‖w + t • Tw‖ := by
  have h1 := real_inner_le_norm w (w + t • Tw)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 := mul_le_mul_of_nonneg_left hb ht
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- The velocity part of the differential applied to `(0, δp)`:
`δp_t = 𝓡δp + τ Θ_c 𝓡δp`, with `Θ_c = Θ - 𝓡X𝓡` (Paper, proof of `lem:normal-map`). -/
lemma dpOne_zero (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ : ℝ)
    (X : E →ₗ[ℝ] E) (v : E) :
    dpOne κ n p τ (0, v) =
      reflOp n v + τ • (thetaOp κ n p X (reflOp n v) - reflOp n (X v)) := by
  rw [thetaOp_eq_Kop hn hp hpn, dpOne, Kop]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, reflOp_reflOp hn,
    zero_add, map_smul, curvOp, smul_smul]
  module

/-- The identity of Paper `lem:normal-map`: if `(δq_t, δp_t)` is the image of `(0, δp)` under the
differential across one collision (free flight `τ`, collision, free flight `s`), then
`δp_t - B_t δq_t = 𝓝 δp`, `B_t = 𝐔_s(Θ)`. -/
theorem sub_Uop_eq_normalMap (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ s : ℝ)
    {B : E →ₗ[ℝ] E} (h1 : IsUnit (1 + τ • B))
    (h2 : IsUnit (1 + s • thetaOp κ n p (Uop τ B))) (v : E) :
    (dPhiOne κ n p τ (τ + s) (0, v)).2 -
        Uop s (thetaOp κ n p (Uop τ B)) (dPhiOne κ n p τ (τ + s) (0, v)).1 =
      normalMap κ n p τ s B v := by
  -- `(Id + τB)⁻¹ δp = δp - τ X δp`
  have hw := sub_smul_Uop h1 v
  have hN : normalMap κ n p τ s B v =
      Ring.inverse (1 + s • thetaOp κ n p (Uop τ B))
        (reflOp n (Ring.inverse (1 + τ • B) v)) := rfl
  have hd := dpOne_zero hn hp hpn κ τ (Uop τ B) v
  set T := thetaOp κ n p (Uop τ B)
  -- `δp_t = 𝓡 (Id + τB)⁻¹ δp + τ Θ 𝓡 δp`
  have hd' : dpOne κ n p τ (0, v) =
      reflOp n (Ring.inverse (1 + τ • B) v) + τ • T (reflOp n v) := by
    rw [hd, ← hw, map_sub, map_smul]; module
  rw [hN, ← sub_smul_Uop h2]
  set z := reflOp n (Ring.inverse (1 + τ • B) v)
  -- `δq_t = (Id + sΘ)(τ 𝓡 δp) + s 𝓡 (Id + τB)⁻¹ δp`
  have hq : (dPhiOne κ n p τ (τ + s) (0, v)).1 =
      (τ • reflOp n v + s • T (τ • reflOp n v)) + s • z := by
    rw [dPhiOne, hd', add_sub_cancel_left, zero_add, map_smul, map_smul]; module
  rw [hq, map_add, Uop_apply_add h2, map_smul, map_smul,
    show (dPhiOne κ n p τ (τ + s) (0, v)).2 = z + τ • T (reflOp n v) from hd']
  abel

/-- The bound `‖𝓝 δp‖ ≤ (1 + τ b)⁻¹ ‖δp‖` for `δp ⊥ p`, if `B` is symmetric, `B p = 0` and
`B ≥ b Id` on `p^⊥`. -/
theorem norm_normalMap_le [FiniteDimensional ℝ E] (hn : ‖n‖ = 1) (hp : ‖p‖ = 1)
    (hpn : ⟪p, n⟫ < 0) {κ τ s b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    {B : E →ₗ[ℝ] E} (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B p = 0)
    (hB : ∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) :
    IsUnit (1 + τ • B) ∧ IsUnit (1 + s • thetaOp κ n p (Uop τ B)) ∧
      ∀ v, ⟪v, p⟫ = 0 → ‖normalMap κ n p τ s B v‖ ≤ (1 + τ * b)⁻¹ * ‖v‖ := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  -- `B ≥ 0` on the whole space
  have hB0 : ∀ w, 0 ≤ ⟪w, B w⟫ := by
    intro w
    have hw0 : ⟪w - ⟪w, p⟫ • p, p⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hpp]; ring
    have e1 : B (w - ⟪w, p⟫ • p) = B w := by rw [map_sub, map_smul, hBp, smul_zero, sub_zero]
    have e2 : ⟪p, B w⟫ = 0 := by rw [← hBs, hBp, inner_zero_left]
    have := hB _ hw0
    rw [e1, inner_sub_left, real_inner_smul_left, e2, mul_zero, sub_zero] at this
    exact le_trans (by positivity) this
  have h1 : IsUnit (1 + τ • B) := isUnit_one_add_smul hτ hB0
  have hT0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n p (Uop τ B) w⟫ := by
    rw [thetaOp_eq_Kop hn hp hpn.ne]
    exact Kop_nonneg hn hpn hκ (Uop_nonneg hτ h1 hB0)
  have h2 : IsUnit (1 + s • thetaOp κ n p (Uop τ B)) := isUnit_one_add_smul hs hT0
  refine ⟨h1, h2, fun v hv => ?_⟩
  set T := thetaOp κ n p (Uop τ B)
  set w := Ring.inverse (1 + τ • B) v with hwdef
  set z := Ring.inverse (1 + s • T) (reflOp n w) with hzdef
  have hNz : normalMap κ n p τ s B v = z := rfl
  have hvw : w + τ • B w = v := by
    rw [← one_add_apply, hwdef, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h1,
      one_apply_eq_self]
  have hzw : z + s • T z = reflOp n w := by
    rw [← one_add_apply, hzdef, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h2,
      one_apply_eq_self]
  have hwp : ⟪w, p⟫ = 0 := by
    have := hv
    rwa [← hvw, inner_add_left, real_inner_smul_left, hBs, hBp, inner_zero_right, mul_zero,
      add_zero] at this
  have a1 := norm_le_norm_add_smul hτ (hB w hwp)
  have a2 := norm_le_norm_add_smul (b := 0) hs (by rw [zero_mul]; exact hT0 z)
  rw [hvw] at a1
  rw [hzw, norm_reflOp hn, mul_zero, add_zero, one_mul] at a2
  rw [hNz, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 1 + τ * b)]

/-- The decomposition of Paper `lem:normal-map`, with the explicit vectors: for `δp ⊥ p`,
`δq_t = (τ + s + 2κ cos φ s τ) 𝓡δp + (a / cos φ) η₊`, `a = 2κ s τ ⟪η₊, 𝓡δp⟫`. -/
theorem dPhiOne_fst_zero (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ s : ℝ) {v : E}
    (hv : ⟪v, p⟫ = 0) :
    (dPhiOne κ n p τ (τ + s) (0, v)).1 =
      (τ + s + 2 * κ * (-⟪p, n⟫) * (s * τ)) • reflOp n v +
        (2 * κ * (s * τ) * ⟪etaOut n p, reflOp n v⟫ / (-⟪p, n⟫)) • etaOut n p := by
  have hv' : ⟪reflOp n p, reflOp n v⟫ = 0 := by
    rw [inner_reflOp_reflOp hn, real_inner_comm]; exact hv
  rw [dPhiOne, dpOne_zero hn hp hpn κ τ 0 v]
  simp only [thetaOp, thetaZero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    perpOp_apply, dyadOp_apply, LinearMap.zero_apply, map_zero, hv', zero_add, map_smul]
  module

/-- The bounds of the decomposition in Paper `lem:normal-map`: `‖w‖ + |a| ≤ C ‖δp‖` with
`C = τ + s + 4 κ s τ`. -/
theorem exists_dPhiOne_decomp (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ < 0) {κ τ s : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hs : 0 ≤ s) {v : E} (hv : ⟪v, p⟫ = 0) :
    ∃ (w : E) (a : ℝ), (dPhiOne κ n p τ (τ + s) (0, v)).1 = w + (a / (-⟪p, n⟫)) • etaOut n p ∧
      ‖w‖ + |a| ≤ (τ + s + 4 * κ * (s * τ)) * ‖v‖ := by
  refine ⟨_, _, dPhiOne_fst_zero hn hp hpn.ne κ τ s hv, ?_⟩
  have hc0 : 0 ≤ -⟪p, n⟫ := by linarith
  have hc1 : -⟪p, n⟫ ≤ 1 := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm p n)
    rw [hp, hn] at this; linarith
  have hst : 0 ≤ κ * (s * τ) := by positivity
  have hη : |⟪etaOut n p, reflOp n v⟫| ≤ ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_reflOp hn]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_etaOut_le hn hp)
  have h1 : 2 * κ * (-⟪p, n⟫) * (s * τ) ≤ 2 * (κ * (s * τ)) := by nlinarith
  have h0 : 0 ≤ 2 * κ * (-⟪p, n⟫) * (s * τ) := by positivity
  rw [norm_smul, norm_reflOp hn, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ 2 * κ * (s * τ))]
  have h2 := mul_le_mul_of_nonneg_left hη (by linarith : 0 ≤ 2 * κ * (s * τ))
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
  linarith

end

/-- **Paper `lem:normal-map` (partial: `B_ℓ(x)` enters as a symmetric operator `B` with `B p = 0` and
`B ≥ b Id` on `p^⊥`, `b = 𝔞` (`eq:B-section`), not as the curvature of the front of a pair; the flow
is `flowOne`, the flow with one collision with `S(c,r)`, `r = κ⁻¹`)**.
Let `x = (q,p)` collide, not tangentially, at the time `τ = h.τ ∈ [3s♭, T]`, where `s♭ = τ_min/4`, and
let `t = τ + s♭`, `(δq_t, δp_t) = dΦ_t(0, δp)`, `δp ⊥ p`. Then `δp_t - B_t δq_t = 𝓝 δp` with
`B_t = 𝐔_{s♭}(Θ)`, `‖𝓝 δp‖ ≤ λ ‖δp‖` with `λ = (1 + ½ τ_min b)⁻¹`, and
`δq_t = w + (a / cos φ) η₊` with `‖w‖ + |a| ≤ C ‖δp‖`, where `C = T + τ_min/4 + κ τ_min T`
depends only on `κ`, `τ_min` and the bound `T` (`= τ_max`) of the collision time. -/
theorem Hit.normal_map [FiniteDimensional ℝ E] {c : E} {r : ℝ} {x : E × E} (h : Hit c r x)
    (hr : 0 < r) (hp : ‖x.2‖ = 1) (hin : ⟪x.2, h.normal⟫ < 0) {τmin T b : ℝ} (hτmin : 0 < τmin)
    (hτ : 3 * (τmin / 4) ≤ h.τ) (hT : h.τ ≤ T) (hb : 0 < b) {B : E →ₗ[ℝ] E}
    (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B x.2 = 0)
    (hB : ∀ w, ⟪w, x.2⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) {δp : E} (hδ : ⟪δp, x.2⟫ = 0) :
    let Θ := thetaOp r⁻¹ h.normal x.2 (Uop h.τ B)
    let N := normalMap r⁻¹ h.normal x.2 h.τ (τmin / 4) B
    let δt := fderiv ℝ (flowOne c r (h.τ + τmin / 4)) x (0, δp)
    IsUnit (1 + h.τ • B) ∧ IsUnit (1 + (τmin / 4) • Θ) ∧
    δt.2 - Uop (τmin / 4) Θ δt.1 = N δp ∧
    ‖N δp‖ ≤ (1 + 1 / 2 * τmin * b)⁻¹ * ‖δp‖ ∧
    ∃ (w : E) (a : ℝ), δt.1 = w + (a / (-⟪x.2, h.normal⟫)) • etaOut h.normal x.2 ∧
      ‖w‖ + |a| ≤ (T + τmin / 4 + r⁻¹ * τmin * T) * ‖δp‖ := by
  intro Θ N δt
  have hn := h.norm_normal hr
  have hκ : 0 ≤ r⁻¹ := (inv_pos.2 hr).le
  have hs : 0 ≤ τmin / 4 := by positivity
  have hδt : δt = dPhiOne r⁻¹ h.normal x.2 h.τ (h.τ + τmin / 4) (0, δp) :=
    (h.fderiv_flowOne hr hin _).2 _
  obtain ⟨h1, h2, h3⟩ := norm_normalMap_le hn hp hin hκ h.τ_nonneg hs hb.le hBs hBp hB
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hδt]; exact sub_Uop_eq_normalMap hn hp hin.ne _ _ _ h1 h2 δp
  · refine (h3 δp hδ).trans ?_
    gcongr
    linarith
  · obtain ⟨w, a, e, hwa⟩ := exists_dPhiOne_decomp hn hp hin hκ h.τ_nonneg hs hδ
    refine ⟨w, a, by rw [hδt]; exact e, hwa.trans ?_⟩
    have : r⁻¹ * τmin * h.τ ≤ r⁻¹ * τmin * T := by gcongr
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Billiard3D
