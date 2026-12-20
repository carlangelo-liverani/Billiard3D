module

public import Billiard3D.Coupling.CurvatureCore
public import Billiard3D.StandardPairs.BoundaryNormal

/-!
# The linear algebra of the crushing law (Paper `lem:crushing`)

* `norm_le_mul_abs_det`: for `A : ℝ² → ℝ²` and a unit vector `t̂`, with `n̂` the rotation of `t̂` by `π/2`, if
  `|⟪n̂,v⟫| ≤ a ‖A v‖` for all `v` then `‖A t̂‖ ≤ a |det A|`. This is the dual form of
  `‖A t̂‖ = |det A| ‖(A⁻¹)^* n̂‖`: no inverse is needed.
* `expand3`: the expansion of a vector in an orthonormal basis of `ℝ³`.
* `crush_core`: the estimate for one collision.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

/-! ## The plane -/

lemma det_E2 (A : E2 →L[ℝ] E2) : A.det = A (EuclideanSpace.single 0 1) 0 *
    A (EuclideanSpace.single 1 1) 1 - A (EuclideanSpace.single 1 1) 0 *
      A (EuclideanSpace.single 0 1) 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- `det A = ⟪(A t̂)^⊥, A t̂^⊥⟫` for a unit vector `t̂`. -/
lemma det_eq_inner (A : E2 →L[ℝ] E2) {t : E2} (ht : ‖t‖ = 1) :
    A.det = ⟪rot90 (A t), A (rot90 t)⟫ := by
  have h1 : t = t 0 • EuclideanSpace.single 0 1 + t 1 • EuclideanSpace.single 1 1 := by
    ext j; fin_cases j <;> simp
  have h2 : rot90 t = -t 1 • EuclideanSpace.single 0 1 + t 0 • EuclideanSpace.single 1 1 := by
    ext j; fin_cases j <;> simp [rot90]
  have h3 := norm_sq_E2 t
  rw [ht] at h3
  have h4 : A t = t 0 • A (EuclideanSpace.single 0 1) + t 1 • A (EuclideanSpace.single 1 1) := by
    rw [← map_smul, ← map_smul, ← map_add, ← h1]
  have h5 : A (rot90 t) = -t 1 • A (EuclideanSpace.single 0 1) +
      t 0 • A (EuclideanSpace.single 1 1) := by rw [← map_smul, ← map_smul, ← map_add, ← h2]
  rw [det_E2, inner_E2, rot90_zero, rot90_one, h4, h5]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
    A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1) * h3

/-- If `|⟪t̂^⊥, v⟫| ≤ a ‖A v‖` for all `v`, then `‖A t̂‖ ≤ a |det A|`. -/
lemma norm_le_mul_abs_det (A : E2 →L[ℝ] E2) {t : E2} (ht : ‖t‖ = 1) {a : ℝ}
    (h : ∀ v, |⟪rot90 t, v⟫| ≤ a * ‖A v‖) : ‖A t‖ ≤ a * |A.det| := by
  have hn : ‖rot90 t‖ = 1 := (norm_rot90 t).trans ht
  have h1 : 1 ≤ a * ‖A (rot90 t)‖ := by
    have := h (rot90 t)
    rwa [real_inner_self_eq_norm_sq, hn, one_pow, abs_one] at this
  have ha : 0 < a := by
    by_contra h0
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (norm_nonneg (A (rot90 t)))
    linarith
  rcases eq_or_ne (A t) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hN : 0 < ‖A t‖ := norm_pos_iff.2 h0
  set c := ⟪A t, A (rot90 t)⟫ / ‖A t‖ ^ 2 with hc
  set w := A (rot90 t) - c • A t with hw
  -- `w` is orthogonal to `A t`
  have h2 : ⟪A t, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc]
    field_simp; ring
  have h3 : A.det = ⟪rot90 (A t), w⟫ := by
    rw [det_eq_inner A ht, hw, inner_sub_right, real_inner_smul_right, inner_rot90_self]; ring
  have h4 : ‖A t‖ * ‖w‖ = |A.det| := by
    have e : ⟪A t, w⟫ ^ 2 + ⟪rot90 (A t), w⟫ ^ 2 = ‖A t‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [inner_E2, inner_E2, norm_sq_E2, norm_sq_E2, rot90_zero, rot90_one]; ring
    rw [h2, ← h3] at e
    rw [← abs_of_nonneg (mul_nonneg hN.le (norm_nonneg w)), ← sq_eq_sq_iff_abs_eq_abs]
    linarith [mul_pow ‖A t‖ ‖w‖ 2]
  have h5 : 1 ≤ a * ‖w‖ := by
    have e : A (rot90 t - c • t) = w := by rw [map_sub, map_smul]
    have := h (rot90 t - c • t)
    rwa [e, inner_sub_right, real_inner_smul_right, inner_rot90_self, mul_zero, sub_zero,
      real_inner_self_eq_norm_sq, hn, one_pow, abs_one] at this
  rw [← h4]
  nlinarith

/-! ## The space -/

/-- The expansion of a vector in an orthonormal basis of `ℝ³`. -/
lemma expand3 {a b c : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) (v : E3) :
    ⟪a, v⟫ • a + ⟪b, v⟫ • b + ⟪c, v⟫ • c = v := by
  have hon : Orthonormal ℝ ![a, b, c] := by
    refine ⟨fun j => by fin_cases j <;> simp [ha, hb, hc], fun j k hjk => ?_⟩
    fin_cases j <;> fin_cases k <;>
      simp_all [real_inner_comm]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  let B := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hB : ∀ j, B j = ![a, b, c] j := fun j => by simp [B]
  have := B.sum_repr' v
  rw [Fin.sum_univ_three, hB, hB, hB] at this
  simpa using this

/-- There is a unit vector orthogonal to two given vectors. -/
lemma exists_unit_perp (p q : E3) : ∃ b : E3, ‖b‖ = 1 ∧ ⟪b, p⟫ = 0 ∧ ⟪b, q⟫ = 0 := by
  classical
  set K : Submodule ℝ E3 := Submodule.span ℝ {p, q} with hK
  have h1 : Module.finrank ℝ K ≤ 2 := by
    refine (finrank_span_le_card ({p, q} : Set E3)).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  have h2 := K.finrank_add_finrank_orthogonal
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  have h4 : Kᗮ ≠ ⊥ := fun h0 => by
    rw [h0, finrank_bot, h3] at h2; omega
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  have h5 : ∀ u ∈ K, ⟪b, u⟫ = 0 := fun u hu => by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal K b).1 hb u hu
  refine ⟨‖b‖⁻¹ • b, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb0)]
  · rw [real_inner_smul_left, h5 p (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, h5 q (Submodule.subset_span (by simp)), mul_zero]

/-- If `e ⟂ m` in the plane `p^⊥` and `‖t'‖ ≥ 1` is in the same plane, the distance of `e` from the line
`ℝ t'` is at most `‖e‖ |⟪m,t'⟫| / ‖m‖`. -/
lemma dist_line_le {p e m t : E3} (hp : ‖p‖ = 1) (he : e ≠ 0) (hm : m ≠ 0) (hep : ⟪e, p⟫ = 0)
    (hmp : ⟪m, p⟫ = 0) (hem : ⟪e, m⟫ = 0) (htp : ⟪t, p⟫ = 0) (ht : 1 ≤ ‖t‖) :
    ‖e - (⟪e, t⟫ / ‖t‖ ^ 2) • t‖ ≤ ‖e‖ * (|⟪m, t⟫| / ‖m‖) := by
  have he' := norm_pos_iff.2 he
  have hm' := norm_pos_iff.2 hm
  have u1 : ‖‖e‖⁻¹ • e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he'.ne']
  have u2 : ‖‖m‖⁻¹ • m‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm'.ne']
  have hx := expand3 hp u1 u2 (by rw [real_inner_smul_right, real_inner_comm, hep, mul_zero])
    (by rw [real_inner_smul_right, real_inner_comm, hmp, mul_zero])
    (by rw [real_inner_smul_left, real_inner_smul_right, hem, mul_zero, mul_zero]) t
  rw [real_inner_comm, htp, zero_smul, zero_add, real_inner_smul_left, real_inner_smul_left] at hx
  set x := ‖e‖⁻¹ * ⟪e, t⟫ with hxdef
  set y := ‖m‖⁻¹ * ⟪m, t⟫ with hydef
  have h1 : ‖t‖ ^ 2 = x ^ 2 + y ^ 2 := by
    have e1 : ⟪x • ‖e‖⁻¹ • e + y • ‖m‖⁻¹ • m, t⟫ =
        x * ⟪‖e‖⁻¹ • e, t⟫ + y * ⟪‖m‖⁻¹ • m, t⟫ := by
      rw [inner_add_left, real_inner_smul_left _ _ x, real_inner_smul_left _ _ y]
    rw [hx, real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_left, ← hxdef,
      ← hydef] at e1
    rw [e1]; ring
  have h2 : ⟪e, t⟫ = ‖e‖ * x := by rw [hxdef]; field_simp
  have hT : 0 < ‖t‖ ^ 2 := by positivity
  have hT1 : 1 ≤ ‖t‖ ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3 : ‖e - (⟪e, t⟫ / ‖t‖ ^ 2) • t‖ ^ 2 = ‖e‖ ^ 2 - ⟪e, t⟫ ^ 2 / ‖t‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp; ring
  have h4 : (‖e‖ * (|⟪m, t⟫| / ‖m‖)) ^ 2 = ‖e‖ ^ 2 * y ^ 2 := by
    rw [mul_pow, div_pow, sq_abs, hydef]; field_simp
  rw [h3, h4, h2]
  have h5 : ‖e‖ ^ 2 - (‖e‖ * x) ^ 2 / ‖t‖ ^ 2 = ‖e‖ ^ 2 * y ^ 2 / ‖t‖ ^ 2 := by
    rw [eq_div_iff hT.ne', sub_mul, div_mul_cancel₀ _ hT.ne', h1]; ring
  rw [h5]
  exact div_le_self (by positivity) hT1

/-- `δq(t) = (Id + sΘ) 𝓡 (Id + τB) δq`, with `s = t - τ`. -/
lemma dPhiOne_fst_eq {n p : E3} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ t : ℝ)
    {B : E3 →ₗ[ℝ] E3} (h1 : IsUnit (1 + τ • B)) (v : E3) :
    (dPhiOne κ n p τ t (v, B v)).1 = reflOp n (v + τ • B v) +
      (t - τ) • thetaOp κ n p (Uop τ B) (reflOp n (v + τ • B v)) := by
  have hK : dpOne κ n p τ (v, B v) = Kop κ n p (Uop τ B) (reflOp n (v + τ • B v)) := by
    rw [dpOne, Kop]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      reflOp_reflOp hn, Uop_apply_add h1, curvOp, LinearMap.smul_apply, map_smul, smul_smul]
    congr 2
    ring
  rw [dPhiOne, hK, thetaOp_eq_Kop hn hp hpn]

/-- Paper, proof of `lem:crushing`, the constant (`eq:weak-expansion`): if `b̂ = e + τBe`, `B ≥ a` at `e`
and `θ ≥ ⟪Be,b̂⟫`, then `‖e‖ ≤ (1+(τ+s)a)⁻¹ (1+sθ)`. -/
lemma weak_expansion {e f : E3} {a τ s θ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (he : a * ‖e‖ ^ 2 ≤ ⟪e, f⟫) (h1 : ‖e + τ • f‖ = 1) (hθ : ⟪f, e + τ • f⟫ ≤ θ) :
    ‖e‖ ≤ (1 + (τ + s) * a)⁻¹ * (1 + s * θ) := by
  have k0 := norm_le_norm_add_smul hτ he
  rw [h1] at k0
  have hg : 0 ≤ ⟪e, f⟫ := le_trans (by positivity) he
  -- `⟪f, e + τ f⟫ ≥ a / (1 + τ a)`
  have h2 : ‖e‖ ^ 2 + 2 * τ * ⟪e, f⟫ + τ ^ 2 * ‖f‖ ^ 2 = 1 := by
    have : ‖e + τ • f‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
    linarith
  have h3 : ⟪f, e + τ • f⟫ = ⟪e, f⟫ + τ * ‖f‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  have h4 : a * ⟪e, f⟫ ≤ ‖f‖ ^ 2 := by
    have c := real_inner_le_norm e f
    rcases (norm_nonneg e).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at c
      rw [le_antisymm c hg, mul_zero]; positivity
    · have c1 : a * ‖e‖ ≤ ‖f‖ := by
        refine le_of_mul_le_mul_left ?_ h0
        nlinarith
      calc a * ⟪e, f⟫ ≤ a * (‖e‖ * ‖f‖) := mul_le_mul_of_nonneg_left c ha
        _ = a * ‖e‖ * ‖f‖ := by ring
        _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right c1 (norm_nonneg f)
        _ = _ := by ring
  have h5 : a ≤ (1 + τ * a) * θ := by
    have : a * 1 ≤ (1 + τ * a) * (⟪e, f⟫ + τ * ‖f‖ ^ 2) := by
      have g1 := mul_le_mul_of_nonneg_left h4 hτ
      have g2 : a * (‖e‖ ^ 2 + 2 * τ * ⟪e, f⟫ + τ ^ 2 * ‖f‖ ^ 2) = a * 1 := by rw [h2]
      rw [← g2]
      linarith
    calc a ≤ (1 + τ * a) * (⟪e, f⟫ + τ * ‖f‖ ^ 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← h3]; exact hθ) (by positivity)
  have hP : 0 < 1 + (τ + s) * a := by positivity
  have hQ : 0 < 1 + τ * a := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hP]
  have h6 : 1 + (τ + s) * a ≤ (1 + τ * a) * (1 + s * θ) := by nlinarith
  calc ‖e‖ * (1 + (τ + s) * a) ≤ ‖e‖ * ((1 + τ * a) * (1 + s * θ)) :=
        mul_le_mul_of_nonneg_left h6 (norm_nonneg e)
    _ = (1 + τ * a) * ‖e‖ * (1 + s * θ) := by ring
    _ ≤ 1 * (1 + s * θ) := by
        refine mul_le_mul_of_nonneg_right k0 ?_
        by_contra hneg
        have := mul_neg_of_pos_of_neg hQ (not_le.1 hneg)
        nlinarith
    _ = _ := one_mul _

set_option maxHeartbeats 1000000 in
/-- The crushing estimate for one collision, with incoming momentum `p`, normal `n`,
`c = cos φ = -⟪p,n⟫`, `η = n + c p`, `m = (Id + τB)η`. If `t'`, `v'` are tangent vectors (orthogonal to
`p`) and `d` bounds from below the distance of `v'` from the line `ℝ t'`, then

`d ≤ ((1+(τ+s)a)⁻¹ |⟪m,t'⟫|/‖m‖ + 2K(SΛL+1) cos φ) ‖δq(t)‖`,

where `δq(t)` is the image of `v'`, `K = keyK κ s₀ M`, `Λ = M + 4κ`, `‖t'‖ ≤ L`. -/
theorem crush_core {n p : E3} {κ τ s s₀ S a M L d : ℝ} {B : E3 →ₗ[ℝ] E3} (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hS : s ≤ S) (ha : 0 ≤ a) (hM : 0 ≤ M) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hc : 0 < -⟪p, n⟫) (hc' : (-⟪p, n⟫) ^ 2 ≤ 3 / 4)
    (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B p = 0)
    (hB : ∀ w, ⟪w, p⟫ = 0 → a * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) (hBM : ∀ w, ‖B w‖ ≤ M * ‖w‖)
    {t' v' : E3} (ht'p : ⟪t', p⟫ = 0) (hv'p : ⟪v', p⟫ = 0) (ht1 : 1 ≤ ‖t'‖) (htL : ‖t'‖ ≤ L)
    (hd : ∀ l : ℝ, d ≤ ‖v' - l • t'‖) :
    d ≤ ((1 + (τ + s) * a)⁻¹ *
          (|⟪(n + (-⟪p, n⟫) • p) + τ • B (n + (-⟪p, n⟫) • p), t'⟫| /
            ‖(n + (-⟪p, n⟫) • p) + τ • B (n + (-⟪p, n⟫) • p)‖) +
        2 * keyK κ s₀ M * (S * (M + 4 * κ) * L + 1) * (-⟪p, n⟫)) *
      ‖(dPhiOne κ n p τ (τ + s) (v', B v')).1‖ := by
  set c := -⟪p, n⟫ with hcdef
  set η := n + c • p with hη
  set m := η + τ • B η with hm
  have hs0 : 0 ≤ s := hs₀.le.trans hs
  have hS0 : 0 ≤ S := hs0.trans hS
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hB0 := nonneg_of_perp hp ha hBs hBp hB
  have hUn := isUnit_one_add_smul hτ hB0
  have hηp : ⟪η, p⟫ = 0 := by
    rw [hη, inner_add_left, real_inner_smul_left, hpp, real_inner_comm, hcdef]; ring
  have hηsq : ‖η‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hη]
    rw [inner_add_right, real_inner_smul_right, hηp, hη, inner_add_left, real_inner_smul_left, hnn]
    rw [show ⟪p, n⟫ = -c by rw [hcdef]; ring]; ring
  have hη2 : 1 / 2 ≤ ‖η‖ := by
    by_contra h0
    have : ‖η‖ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ (not_le.1 h0) (norm_nonneg _) two_ne_zero
    rw [hηsq] at this; linarith
  have hη0 : 0 < ‖η‖ := by linarith
  -- the unit vectors `b̂` and `η̂`
  obtain ⟨b, hb1, hbp, hbη⟩ := exists_unit_perp p η
  have hbn : ⟪b, n⟫ = 0 := by
    have : n = η - c • p := by rw [hη]; abel
    rw [this, inner_sub_right, real_inner_smul_right, hbp, hbη]; ring
  set h := ‖η‖⁻¹ • η with hh
  have hh1 : ‖h‖ = 1 := by rw [hh, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hη0.ne']
  have hhp : ⟪h, p⟫ = 0 := by rw [hh, real_inner_smul_left, hηp, mul_zero]
  have hbh : ⟪b, h⟫ = 0 := by rw [hh, real_inner_smul_right, hbη, mul_zero]
  -- `Id + τB` keeps the plane `p^⊥`
  have hMp : ∀ w, ⟪w + τ • B w, p⟫ = ⟪w, p⟫ := fun w => by
    rw [inner_add_left, real_inner_smul_left, hBs, hBp, inner_zero_right]; ring
  obtain ⟨e, he⟩ := exists_resolvent hUn b
  obtain ⟨f, hf⟩ := exists_resolvent hUn h
  have hep : ⟪e, p⟫ = 0 := by rw [← hMp, he, hbp]
  have hf1 : ‖f‖ ≤ 1 := by
    have := (resolvent_bounds hτ (hB0 f)).1
    rwa [hf, hh1] at this
  have he0 : e ≠ 0 := fun h0 => by
    rw [h0, map_zero, smul_zero, add_zero] at he
    rw [← he, norm_zero] at hb1; exact zero_ne_one hb1
  have hmp : ⟪m, p⟫ = 0 := by rw [hm, hMp, hηp]
  have hηm : ‖η‖ ≤ ‖m‖ := (resolvent_bounds hτ (hB0 η)).1
  have hm0 : m ≠ 0 := norm_pos_iff.1 (hη0.trans_le hηm)
  have hem : ⟪e, m⟫ = 0 := by
    have : ⟪e, m⟫ = ⟪e + τ • B e, η⟫ := by
      rw [hm, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hBs]
    rw [this, he, hbη]
  -- the coordinates of `(Id + τB) v'`
  set α := ⟪h, v' + τ • B v'⟫ with hα
  set β := ⟪b, v' + τ • B v'⟫ with hβ
  have hexp : β • b + α • h = v' + τ • B v' := by
    have := expand3 hp hb1 hh1 (by rw [real_inner_comm, hbp]) (by rw [real_inner_comm, hhp]) hbh
      (v' + τ • B v')
    rwa [real_inner_comm, hMp, hv'p, zero_smul, zero_add] at this
  have hv' : v' = β • e + α • f := by
    have e1 : (β • e + α • f) + τ • B (β • e + α • f) = v' + τ • B v' := by
      rw [← hexp, ← he, ← hf, map_add, map_smul, map_smul]; module
    have e2 := (resolvent_bounds hτ (hB0 (v' - (β • e + α • f)))).1
    rw [map_sub, show v' - (β • e + α • f) + τ • (B v' - B (β • e + α • f)) =
      (v' + τ • B v') - ((β • e + α • f) + τ • B (β • e + α • f)) by module, e1, sub_self,
      norm_zero] at e2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 e2)
  -- the image
  set X := Uop τ B with hX
  set u := reflOp n (v' + τ • B v') with hu
  have hxU : (dPhiOne κ n p τ (τ + s) (v', B v')).1 = u + s • thetaOp κ n p X u := by
    rw [dPhiOne_fst_eq hn hp (by rw [hcdef] at hc; linarith) κ τ (τ + s) hUn, add_sub_cancel_left]
  rw [hxU]
  set U := ‖u + s • thetaOp κ n p X u‖ with hU
  have hU0 : 0 ≤ U := norm_nonneg _
  have hXM : ∀ v, ‖X v‖ ≤ M * ‖v‖ := norm_Uop_le hτ hUn hB0 hM hBM
  have hX0 : ∀ v, 0 ≤ ⟪v, X v⟫ := Uop_nonneg hτ hUn hB0
  have hΘ0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n p X w⟫ := fun w => by
    rw [thetaOp_eq_Kop hn hp (by rw [hcdef] at hc; linarith)]
    exact Kop_nonneg hn (by rw [hcdef] at hc; linarith) hκ.le hX0 w
  -- `α` is small
  set K := keyK κ s₀ M with hK
  have hK0 : 0 ≤ K := by rw [hK, keyK]; positivity
  have hRb : reflOp n b = b := reflOp_of_perp hbn
  have hRη : etaOut n p = -reflOp n η := by
    rw [hη, map_add, map_smul, reflOp_normal hn, etaOut, ← hcdef]; module
  have hα1 : |α| ≤ 2 * K * c * U := by
    have k := key_eta_theta hκ hs₀ hs hM hn hp hc hXM hΘ0 u
    rw [← hcdef, ← hK, ← hU, hRη, inner_neg_left, abs_neg, hu, inner_reflOp_reflOp hn] at k
    have e1 : ⟪η, v' + τ • B v'⟫ = ‖η‖ * α := by
      rw [hα, hh, real_inner_smul_left]; field_simp
    rw [e1, abs_mul, abs_of_pos hη0] at k
    nlinarith [mul_le_mul_of_nonneg_right hη2 (abs_nonneg α)]
  -- `β`
  set θ := ⟪thetaZero κ n p X b, b⟫ with hθ
  have hub : ⟪u, b⟫ = β := by rw [hu, inner_reflOp_left, hRb, real_inner_comm, hβ]
  have hηb : ⟪etaOut n p, b⟫ = 0 := by
    rw [hRη, inner_neg_left, inner_reflOp_left, hRb, real_inner_comm, hbη, neg_zero]
  have hudec : u = β • b + α • reflOp n h := by rw [hu, ← hexp, map_add, map_smul, map_smul, hRb]
  set Λ := M + 4 * κ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hβ1 : |β| * (1 + s * θ) ≤ U + S * Λ * |α| := by
    have e1 : ⟪u + s • thetaOp κ n p X u, b⟫ =
        β * (1 + s * θ) + s * (α * ⟪thetaZero κ n p X (reflOp n h), b⟫) := by
      rw [inner_add_left, real_inner_smul_left, hub, thetaOp_apply, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hηb, hudec, map_add, map_smul, map_smul,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hθ]
      ring
    have e2 : |⟪u + s • thetaOp κ n p X u, b⟫| ≤ U := by
      simpa [hb1] using abs_real_inner_le_norm (u + s • thetaOp κ n p X u) b
    have e3 : |⟪thetaZero κ n p X (reflOp n h), b⟫| ≤ Λ := by
      have := (abs_real_inner_le_norm (thetaZero κ n p X (reflOp n h)) b).trans
        (mul_le_mul_of_nonneg_right (norm_thetaZero_le hn hp hκ.le hXM (reflOp n h)) (norm_nonneg b))
      rwa [hb1, norm_reflOp hn, hh1, mul_one, mul_one] at this
    have e4 : |s * (α * ⟪thetaZero κ n p X (reflOp n h), b⟫)| ≤ S * Λ * |α| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      calc s * (|α| * |⟪thetaZero κ n p X (reflOp n h), b⟫|) ≤ S * (|α| * Λ) := by gcongr
        _ = _ := by ring
    calc |β| * (1 + s * θ) ≤ |β| * |1 + s * θ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ = |β * (1 + s * θ)| := (abs_mul _ _).symm
      _ = |⟪u + s • thetaOp κ n p X u, b⟫ -
            s * (α * ⟪thetaZero κ n p X (reflOp n h), b⟫)| := by rw [e1]; ring_nf
      _ ≤ U + S * Λ * |α| := (abs_sub _ _).trans (add_le_add e2 e4)
  -- the constant
  have hθ1 : ⟪B e, e + τ • B e⟫ ≤ θ := by
    rw [hθ, inner_thetaZero, hRb, inner_reflOp_left, hRb, ← hcdef]
    have e1 : X b = B e := by rw [← he]; exact Uop_apply_add hUn e
    rw [e1, he, real_inner_self_eq_norm_sq, hb1, real_inner_comm b p, hbp]
    have := mul_pos hκ hc
    nlinarith
  have hw := weak_expansion ha hτ hs0 (hB e hep) (by rw [he, hb1]) hθ1
  set ν := (1 + (τ + s) * a)⁻¹ with hν
  have hν0 : 0 < ν := inv_pos.2 (by positivity)
  have hν1 : ν ≤ 1 := inv_le_one_of_one_le₀ (by
    have : 0 ≤ (τ + s) * a := by positivity
    linarith)
  -- the distance
  set Y := |⟪m, t'⟫| / ‖m‖ with hY
  have hm' := norm_pos_iff.2 hm0
  have hY0 : 0 ≤ Y := by positivity
  have hYL : Y ≤ L := by
    refine le_trans ?_ htL
    rw [hY, div_le_iff₀ hm', mul_comm]
    exact abs_real_inner_le_norm _ _
  have hdist := dist_line_le hp he0 hm0 hep hmp hem ht'p ht1
  have h1 : d ≤ |β| * (‖e‖ * Y) + |α| := by
    refine (hd (β * (⟪e, t'⟫ / ‖t'‖ ^ 2))).trans ?_
    have : v' - (β * (⟪e, t'⟫ / ‖t'‖ ^ 2)) • t' =
        β • (e - (⟪e, t'⟫ / ‖t'‖ ^ 2) • t') + α • f := by
      rw [hv']; module
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hf1
  have h2 : |β| * ‖e‖ ≤ ν * (U + S * Λ * |α|) := by
    calc |β| * ‖e‖ ≤ |β| * (ν * (1 + s * θ)) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ = ν * (|β| * (1 + s * θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ1 hν0.le
  have h3 : |β| * (‖e‖ * Y) ≤ ν * U * Y + S * Λ * |α| * L := by
    have g0 : 0 ≤ S * Λ * |α| := by positivity
    calc |β| * (‖e‖ * Y) = |β| * ‖e‖ * Y := by ring
      _ ≤ ν * (U + S * Λ * |α|) * Y := mul_le_mul_of_nonneg_right h2 hY0
      _ = ν * U * Y + ν * (S * Λ * |α|) * Y := by ring
      _ ≤ ν * U * Y + 1 * (S * Λ * |α|) * L := by gcongr
      _ = _ := by ring
  have hL0 : 0 ≤ L := hY0.trans hYL
  have h4 : (S * Λ * L + 1) * |α| ≤ (S * Λ * L + 1) * (2 * K * c * U) :=
    mul_le_mul_of_nonneg_left hα1 (by positivity)
  calc d ≤ ν * U * Y + (S * Λ * L + 1) * |α| := by linarith
    _ ≤ ν * U * Y + (S * Λ * L + 1) * (2 * K * c * U) := by linarith
    _ = _ := by ring

end Billiard3D
