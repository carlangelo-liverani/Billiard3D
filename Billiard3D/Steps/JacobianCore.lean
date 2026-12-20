module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Billiard3D.Coupling.CurvatureCore
public import Billiard3D.StandardPairs.StandardGraph
public import Mathlib.CategoryTheory.Category.Init

/-!
# Linear algebra for Paper `lem:jacobian`

* `abs_det_le_pow`, `abs_log_det_sub_le`: `|ln det M - ln det M'| ≤ 3 ‖M - M'‖` for `M, M' ≥ Id`;
* `det_frameOp`: the determinant of `π A`, for `A : ℝ² → u^⊥ ⊂ ℝ³`;
* `cos_mul_det`: `cos φ det(Id+sΘ) = det(Id+sΘ₀)(cos φ + 2κs⟪η₊,v⟫)`, `v = (Id+sΘ₀)⁻¹η₊`;
* `tangFac`: the last factor, with its lower bound and its variation.

The determinants of the paper are those of maps between planes of `ℝ³`; here the maps are extended to `ℝ³`
(they fix the normal of the plane, or map it to the normal of the image), with the same determinant.
-/

@[expose] public section

open RealInnerProductSpace Set

noncomputable section

namespace Billiard3D

/-! ## Scalar lemmas -/

lemma abs_log_sub_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have key : ∀ {x y : ℝ}, m ≤ x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := by
    intro x y hx hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [← Real.log_div hx0.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have e : x / y - 1 = (x - y) / y := by field_simp
    rw [e]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hy)
  rw [abs_le]
  constructor
  · have := key hy hx
    rw [abs_sub_comm] at this
    linarith
  · exact key hx hy

/-! ## Determinants in `ℝ³` -/

/-- `|det A| ≤ K³` if `‖A v‖ ≤ K ‖v‖`. -/
lemma abs_det_le_pow {A : E3 →ₗ[ℝ] E3} {K : ℝ} (hK : 0 ≤ K) (h : ∀ v, ‖A v‖ ≤ K * ‖v‖) :
    |LinearMap.det A| ≤ K ^ 3 := by
  have h1 := MeasureTheory.Measure.addHaar_image_linearMap (MeasureTheory.volume : MeasureTheory.Measure E3) A
    (Metric.closedBall 0 1)
  have h2 : A '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 K := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    exact (h v).trans (mul_le_of_le_one_right hK hv)
  have h3 := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure E3)) h2
  rw [h1, MeasureTheory.Measure.addHaar_closedBall _ _ hK,
    MeasureTheory.Measure.addHaar_closedBall _ _ zero_le_one, one_pow, ENNReal.ofReal_one, one_mul,
    finrank_euclideanSpace_fin] at h3
  have h0 : MeasureTheory.volume (Metric.ball (0 : E3) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have h4 := (ENNReal.mul_le_mul_iff_left h0 MeasureTheory.measure_ball_lt_top.ne).1 h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- `|det A| = 1` for an isometry. -/
lemma abs_det_isometry {A : E3 →ₗ[ℝ] E3} (h : ∀ v, ‖A v‖ = ‖v‖) : |LinearMap.det A| = 1 := by
  rw [← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one (⟨A, h⟩ : E3 →ₗᵢ[ℝ] E3)

/-- `|ln det M - ln det M'| ≤ 3 ‖M - M'‖`, for `M = Id + σY ≥ Id`, `M' = Id + σ'Y' ≥ Id`. -/
lemma abs_log_det_sub_le {σ σ' ε : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') {Y Y' : E3 →ₗ[ℝ] E3}
    (hY : ∀ w, 0 ≤ ⟪w, Y w⟫) (hY' : ∀ w, 0 ≤ ⟪w, Y' w⟫) (hε : 0 ≤ ε)
    (h : ∀ w, ‖σ • Y w - σ' • Y' w‖ ≤ ε * ‖w‖) :
    0 < |LinearMap.det (1 + σ • Y)| ∧ 0 < |LinearMap.det (1 + σ' • Y')| ∧
    |Real.log (|LinearMap.det (1 + σ • Y)|) - Real.log (|LinearMap.det (1 + σ' • Y')|)| ≤
      3 * ε := by
  have key : ∀ {σ σ' : ℝ} {Y Y' : E3 →ₗ[ℝ] E3}, 0 ≤ σ → 0 ≤ σ' → (∀ w, 0 ≤ ⟪w, Y w⟫) →
      (∀ w, 0 ≤ ⟪w, Y' w⟫) → (∀ w, ‖σ • Y w - σ' • Y' w‖ ≤ ε * ‖w‖) →
      0 < |LinearMap.det (1 + σ • Y)| ∧
      Real.log (|LinearMap.det (1 + σ • Y)|) - Real.log (|LinearMap.det (1 + σ' • Y')|) ≤
        3 * ε := by
    intro σ σ' Y Y' hσ hσ' hY hY' h
    have pos : ∀ {σ : ℝ} {Y : E3 →ₗ[ℝ] E3}, 0 ≤ σ → (∀ w, 0 ≤ ⟪w, Y w⟫) →
        0 < |LinearMap.det (1 + σ • Y)| := fun hσ hY =>
      abs_pos.2 (LinearMap.isUnit_iff_isUnit_det _ |>.1 (isUnit_one_add_smul hσ hY)).ne_zero
    have hu' := isUnit_one_add_smul hσ' hY'
    have p := pos hσ hY
    have p' := pos hσ' hY'
    refine ⟨p, ?_⟩
    have e : LinearMap.det (1 + σ • Y) =
        LinearMap.det ((1 + σ • Y) * Ring.inverse (1 + σ' • Y')) * LinearMap.det (1 + σ' • Y') := by
      rw [← map_mul, mul_assoc, Ring.inverse_mul_cancel _ hu', mul_one]
    have b : |LinearMap.det ((1 + σ • Y) * Ring.inverse (1 + σ' • Y'))| ≤ (1 + ε) ^ 3 := by
      refine abs_det_le_pow (by linarith) fun u => ?_
      obtain ⟨w, rfl⟩ := exists_resolvent hu' u
      have e1 : Ring.inverse (1 + σ' • Y') (w + σ' • Y' w) = w := by
        rw [show w + σ' • Y' w = (1 + σ' • Y') w from rfl, ← mul_apply_eq_comp,
          Ring.inverse_mul_cancel _ hu', one_apply_eq_self]
      rw [mul_apply_eq_comp, e1]
      have r := (resolvent_bounds hσ' (hY' w)).1
      have e2 : (1 + σ • Y) w = (w + σ' • Y' w) + (σ • Y w - σ' • Y' w) := by
        rw [show (1 + σ • Y) w = w + σ • Y w from rfl]; abel
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      have := (h w).trans (mul_le_mul_of_nonneg_left r hε)
      linarith
    have hle : |LinearMap.det (1 + σ • Y)| ≤ (1 + ε) ^ 3 * |LinearMap.det (1 + σ' • Y')| := by
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_right b p'.le
    have hl := Real.log_le_log p hle
    rw [Real.log_mul (by positivity) p'.ne', Real.log_pow] at hl
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)
    push_cast at hl
    linarith
  obtain ⟨a1, a2⟩ := key hσ hσ' hY hY' h
  obtain ⟨b1, b2⟩ := key hσ' hσ hY' hY fun w => by rw [norm_sub_rev]; exact h w
  exact ⟨a1, b1, abs_le.2 ⟨by linarith, a2⟩⟩

/-- The extension of `A : ℝ² → ℝ³` to `ℝ³` which maps `e₃` to `u`. -/
def frameOp (A : E2 →ₗ[ℝ] E3) (u : E3) : E3 →ₗ[ℝ] E3 where
  toFun y := A (projE y) + y 2 • u
  map_add' x y := by rw [map_add, map_add, PiLp.add_apply, add_smul]; abel
  map_smul' c y := by rw [map_smul, map_smul, PiLp.smul_apply, smul_add, smul_eq_mul, mul_smul]; rfl

lemma frameOp_apply (A : E2 →ₗ[ℝ] E3) (u y : E3) : frameOp A u y = A (projE y) + y 2 • u := rfl

/-- If `A : ℝ² → u^⊥` and `‖u‖ = 1` then `det(π A) = u₃ det(A,u)`. -/
lemma det_frameOp {A : E2 →ₗ[ℝ] E3} {u : E3} (hA : ∀ v, ⟪A v, u⟫ = 0) (hu : ‖u‖ = 1) :
    LinearMap.det ((projE : E3 →ₗ[ℝ] E2) ∘ₗ A) = LinearMap.det (frameOp A u) * u 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = A (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = A (EuclideanSpace.single 1 1) := ⟨_, rfl⟩
  have h1 := hA (EuclideanSpace.single 0 1)
  have h2 := hA (EuclideanSpace.single 1 1)
  rw [← ha] at h1
  rw [← hb] at h2
  have h3 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have p0 : projE (EuclideanSpace.single 0 1 : E3) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [projE]
  have p1 : projE (EuclideanSpace.single 1 1 : E3) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [projE]
  have p2 : projE (EuclideanSpace.single 2 1 : E3) = 0 := projE_e3
  have f0 : frameOp A u (EuclideanSpace.single 0 1) = a := by simp [frameOp_apply, p0, ha]
  have f1 : frameOp A u (EuclideanSpace.single 1 1) = b := by simp [frameOp_apply, p1, hb]
  have f2 : frameOp A u (EuclideanSpace.single 2 1) = u := by simp [frameOp_apply, p2]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_two,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← ha, ← hb, f0,
    f1, f2, projE_apply_zero, projE_apply_one]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2 h3
  linear_combination (-(a 0 * b 1 - a 1 * b 0)) * h3 + (b 1 * u 0 - b 0 * u 1) * h1 +
    (a 0 * u 1 - a 1 * u 0) * h2

/-! ## The factors near a tangency -/

section Tang

variable {n p n' p' : E3} {κ s s' : ℝ} {X X' : E3 →ₗ[ℝ] E3}

/-- `δq(t) = (Id + sΘ) 𝓡 (Id + τB) δq` (Paper, proof of `lem:jacobian`). -/
lemma dPhiOne_fst (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ t : ℝ)
    {B : E3 →ₗ[ℝ] E3} (h1 : IsUnit (1 + τ • B)) (v : E3) :
    (dPhiOne κ n p τ t (v, B v)).1 =
      (1 + (t - τ) • thetaOp κ n p (Uop τ B)) (reflOp n ((1 + τ • B) v)) := by
  have hK : dpOne κ n p τ (v, B v) = Kop κ n p (Uop τ B) (reflOp n (v + τ • B v)) := by
    rw [dpOne, Kop]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      reflOp_reflOp hn, Uop_apply_add h1, curvOp, LinearMap.smul_apply, map_smul, smul_smul]
    congr 2
    ring
  rw [dPhiOne, hK, thetaOp_eq_Kop hn hp hpn]
  rfl

lemma thetaZero_nonneg (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hκ : 0 ≤ κ) (hk : 0 < -⟪p, n⟫)
    (hX0 : ∀ w, 0 ≤ ⟪w, X w⟫) (w : E3) : 0 ≤ ⟪w, thetaZero κ n p X w⟫ := by
  have hP : ‖reflOp n p‖ = 1 := by rw [norm_reflOp hn, hp]
  rw [real_inner_comm, inner_thetaZero, real_inner_comm (reflOp n w)]
  have h1 := hX0 (reflOp n w)
  have h2 := abs_real_inner_le_norm (reflOp n p) w
  rw [hP, one_mul] at h2
  have h3 := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
  rw [real_inner_self_eq_norm_sq, ← sq]
  have : 0 ≤ 2 * κ * (-⟪p, n⟫) * (‖w‖ ^ 2 - ⟪reflOp n p, w⟫ ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- The last factor of `J`: `cos φ + 2κ s ⟪η₊, v⟫`, `v = (Id+sΘ₀)⁻¹ η₊`. -/
def tangFac (κ : ℝ) (n p : E3) (s : ℝ) (X : E3 →ₗ[ℝ] E3) : ℝ :=
  -⟪p, n⟫ + 2 * κ * s *
    ⟪etaOut n p, Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p)⟫

/-- `cos φ det(Id+sΘ) = det(Id+sΘ₀) (cos φ + 2κs⟪η₊,v⟫)`. -/
lemma cos_mul_det (hk : -⟪p, n⟫ ≠ 0) (hu : IsUnit (1 + s • thetaZero κ n p X)) :
    -⟪p, n⟫ * LinearMap.det (1 + s • thetaOp κ n p X) =
      LinearMap.det (1 + s • thetaZero κ n p X) * tangFac κ n p s X := by
  obtain ⟨η, hη⟩ : ∃ η, η = etaOut n p := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Ring.inverse (1 + s • thetaZero κ n p X) η := ⟨_, rfl⟩
  have e : 1 + s • thetaOp κ n p X = (1 + s • thetaZero κ n p X) *
      LinearMap.transvection ((2 * κ * s / (-⟪p, n⟫)) • (innerSL ℝ η : E3 →ₗ[ℝ] ℝ)) v := by
    refine LinearMap.ext fun w => ?_
    have h1 : (1 + s • thetaZero κ n p X) v = η := by
      rw [hv, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
    rw [mul_apply_eq_comp, LinearMap.transvection.apply, map_add, map_smul, h1,
      show (1 + s • thetaOp κ n p X) w = w + s • thetaOp κ n p X w from rfl,
      show (1 + s • thetaZero κ n p X) w = w + s • thetaZero κ n p X w from rfl, thetaOp_apply, ← hη,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
    module
  rw [e, map_mul, LinearMap.transvection.det, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul, tangFac, ← hη, ← hv]
  generalize -⟪p, n⟫ = k at hk
  field_simp

/-- The last factor is bounded below by `min 1 (2κ₀s₀/(1+SΛ)²)`, for `κ ≥ κ₀`, `s₀ ≤ s ≤ S`,
`‖Θ₀‖ ≤ Λ`. -/
lemma tangFac_ge {κ₀ s₀ S Λ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hs₀ : 0 < s₀) (hs : s₀ ≤ s)
    (hsS : s ≤ S) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hk : 0 < -⟪p, n⟫) (hX0 : ∀ w, 0 ≤ ⟪w, X w⟫)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ w, ‖thetaZero κ n p X w‖ ≤ Λ * ‖w‖) :
    min 1 (2 * κ₀ * s₀ / (1 + S * Λ) ^ 2) ≤ tangFac κ n p s X := by
  have hs0 : 0 ≤ s := hs₀.le.trans hs
  have hκ' : 0 ≤ κ := hκ₀.le.trans hκ
  have hT := thetaZero_nonneg hn hp hκ' hk hX0
  have hu := isUnit_one_add_smul hs0 hT
  have hc := (abs_le.1 (abs_cos_le hn hp)).1
  have hηs := norm_etaOut_sq hn hp
  rw [tangFac]
  obtain ⟨v, hv⟩ : ∃ v, v = Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p) := ⟨_, rfl⟩
  have e : v + s • thetaZero κ n p X v = etaOut n p := by
    rw [show v + s • thetaZero κ n p X v = (1 + s • thetaZero κ n p X) v from rfl, hv,
      ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  rw [← hv]
  obtain ⟨k, hkd⟩ : ∃ k, k = -⟪p, n⟫ := ⟨_, rfl⟩
  rw [← hkd] at hk hηs ⊢
  have hk1 : k ≤ 1 := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + S * Λ := ⟨_, rfl⟩
  have hQ0 : 1 ≤ Q := by rw [hQ]; linarith [mul_nonneg (hs0.trans hsS) hΛ0]
  have h1 : ‖v‖ ^ 2 ≤ ⟪etaOut n p, v⟫ := by
    rw [← e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith [mul_nonneg hs0 (hT v)]
  have h2 : ‖etaOut n p‖ ≤ Q * ‖v‖ := by
    rw [← e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hQ]
    have := mul_le_mul hsS (hΛ v) (norm_nonneg _) (hs0.trans hsS)
    linarith
  have h3 : 1 - k ^ 2 ≤ Q ^ 2 * ⟪etaOut n p, v⟫ := by
    rw [← hηs]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * κ₀ * s₀ / Q ^ 2 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hi : 0 ≤ ⟪etaOut n p, v⟫ := (sq_nonneg _).trans h1
  have h4 : m * (1 - k ^ 2) ≤ 2 * κ * s * ⟪etaOut n p, v⟫ := by
    calc m * (1 - k ^ 2) ≤ m * (Q ^ 2 * ⟪etaOut n p, v⟫) := mul_le_mul_of_nonneg_left h3 hm0
      _ = 2 * κ₀ * s₀ * ⟪etaOut n p, v⟫ := by rw [hm]; field_simp
      _ ≤ 2 * κ * s * ⟪etaOut n p, v⟫ := by
        refine mul_le_mul_of_nonneg_right ?_ hi
        exact mul_le_mul (by linarith) hs hs₀.le (by linarith)
  rw [← hQ, ← hm]
  have m1 := min_le_left 1 m
  have m2 := min_le_right 1 m
  have m0 : 0 ≤ min 1 m := le_min zero_le_one hm0
  have hk2 : k ^ 2 ≤ k := by nlinarith
  have hk3 : 0 ≤ 1 - k ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right m2 hk3, mul_le_mul_of_nonneg_right m1 (sq_nonneg k)]

/-- The variation of the last factor. -/
lemma abs_tangFac_sub_le {e S Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hs'S : s' ≤ S) (hsS : s ≤ S) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1)
    (hk : 0 < -⟪p, n⟫) (hk' : 0 < -⟪p', n'⟫) (hX0 : ∀ w, 0 ≤ ⟪w, X w⟫)
    (hX'0 : ∀ w, 0 ≤ ⟪w, X' w⟫) (hΛ : ∀ w, ‖thetaZero κ n' p' X' w‖ ≤ Λ * ‖w‖)
    (hkk : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ e) (hss : |s - s'| ≤ e)
    (hηη : ‖etaOut n p - etaOut n' p'‖ ≤ e)
    (hTT : ∀ w, ‖thetaZero κ n p X w - thetaZero κ n' p' X' w‖ ≤ e * ‖w‖) :
    |tangFac κ n p s X - tangFac κ n' p' s' X'| ≤
      (1 + 2 * κ * (1 + S * (2 + S + Λ))) * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans hss
  have hS : 0 ≤ S := hs.trans hsS
  have hT := thetaZero_nonneg hn hp hκ hk hX0
  have hT' := thetaZero_nonneg hn' hp' hκ hk' hX'0
  have hu := isUnit_one_add_smul hs hT
  have hu' := isUnit_one_add_smul hs' hT'
  have hη := norm_etaOut_le hn hp
  have hη' := norm_etaOut_le hn' hp'
  rw [tangFac, tangFac]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = thetaZero κ n p X := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = thetaZero κ n' p' X' := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η, η = etaOut n p := ⟨_, rfl⟩
  obtain ⟨η', hηd'⟩ : ∃ η', η' = etaOut n' p' := ⟨_, rfl⟩
  rw [← hY] at hT hu hTT ⊢
  rw [← hY'] at hT' hu' hΛ hTT ⊢
  rw [← hηd] at hη hηη ⊢
  rw [← hηd'] at hη' hηη ⊢
  obtain ⟨v, hv⟩ := exists_resolvent hu η
  obtain ⟨v', hv'⟩ := exists_resolvent hu' η'
  have ev : Ring.inverse (1 + s • Y) η = v := by
    rw [← hv, show v + s • Y v = (1 + s • Y) v from rfl, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  have ev' : Ring.inverse (1 + s' • Y') η' = v' := by
    rw [← hv', show v' + s' • Y' v' = (1 + s' • Y') v' from rfl, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu', one_apply_eq_self]
  rw [ev, ev']
  have r := (resolvent_bounds hs (hT v)).1
  have r' := (resolvent_bounds hs' (hT' v')).1
  rw [hv] at r
  rw [hv'] at r'
  have v1 : ‖v‖ ≤ 1 := r.trans hη
  have v1' : ‖v'‖ ≤ 1 := r'.trans hη'
  -- `v - v'`
  have hvv : ‖v - v'‖ ≤ (1 + S + Λ) * e := by
    have r2 := (resolvent_bounds hs (hT (v - v'))).1
    have e1 : (v - v') + s • Y (v - v') = (η - η') - s • (Y v' - Y' v') - (s - s') • Y' v' := by
      rw [← hv, ← hv', map_sub]; module
    rw [e1] at r2
    refine r2.trans ((norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
    have a1 := mul_le_mul hsS ((hTT v').trans (mul_le_of_le_one_right he v1')) (norm_nonneg _) hS
    have hΛv : ‖Y' v'‖ ≤ Λ := (hΛ v').trans (mul_le_of_le_one_right hΛ0 v1')
    have a2 := mul_le_mul hss hΛv (norm_nonneg _) he
    linarith
  have key : |s * ⟪η, v⟫ - s' * ⟪η', v'⟫| ≤ (1 + S * (2 + S + Λ)) * e := by
    have e1 : s * ⟪η, v⟫ - s' * ⟪η', v'⟫ =
        (s - s') * ⟪η, v⟫ + s' * (⟪η - η', v⟫ + ⟪η', v - v'⟫) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs']
    have b1 : |⟪η, v⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hη).trans v1)
    have b2 : |⟪η - η', v⟫| ≤ e := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hηη v1 (norm_nonneg _) he).trans_eq (mul_one e))
    have b3 : |⟪η', v - v'⟫| ≤ (1 + S + Λ) * e := (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hη').trans hvv)
    have b4 := mul_le_mul hss b1 (abs_nonneg _) he
    have b5 := mul_le_mul hs'S ((abs_add_le ⟪η - η', v⟫ ⟪η', v - v'⟫).trans (add_le_add b2 b3))
      (abs_nonneg _) hS
    linarith
  have e2 : -⟪p, n⟫ + 2 * κ * s * ⟪η, v⟫ - (-⟪p', n'⟫ + 2 * κ * s' * ⟪η', v'⟫) =
      (-⟪p, n⟫ - -⟪p', n'⟫) + 2 * κ * (s * ⟪η, v⟫ - s' * ⟪η', v'⟫) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * κ)]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 * κ)
  linarith

end Tang

end Billiard3D

end
