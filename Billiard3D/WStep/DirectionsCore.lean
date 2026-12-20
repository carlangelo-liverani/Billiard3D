module

public import Billiard3D.Steps.CrushingCore
public import Billiard3D.Steps.CurveImage
public import Billiard3D.Steps.ImageStep
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Tools for the directions of the image of a curve (Paper `eq:dual`, `sec:aligned`)

* `inner_rot90_map`: `⟪(A x)^⊥, A y⟫ = det A ⟪x^⊥, y⟫` in the plane, that is, `A` multiplies the area of
  the parallelogram of sides `x`, `y` by `det A`.
* `half_norm_le_proj`, `norm_sub_le_of_proj_eq`: the projection `π v = projE (R⁻¹ v)` on the plane
  orthogonal to `R e₃`, restricted to the planes `p^⊥` with `⟪R e₃, p⟫ ≥ 1/2`.
* `ae_inner_normal_image`: the tangent to the image of a curve of tangent `t̂` is `DF t̂`.
* `curve_weight_dir_aux`: the change of variables with the factor `|⟪n',u⟫|`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## The plane -/

/-- `⟪(A x)^⊥, A y⟫ = det A ⟪x^⊥, y⟫`. -/
lemma inner_rot90_map (A : E2 →L[ℝ] E2) (x y : E2) :
    ⟪rot90 (A x), A y⟫ = A.det * ⟪rot90 x, y⟫ := by
  have h : ∀ v : E2, A v = v 0 • A (EuclideanSpace.single 0 1) +
      v 1 • A (EuclideanSpace.single 1 1) := fun v => by
    have h1 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp
    rw [← map_smul, ← map_smul, ← map_add, ← h1]
  rw [det_E2, inner_E2, inner_E2, rot90_zero, rot90_one, rot90_zero, rot90_one, h x, h y]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma inner_rot90_comm (x y : E2) : ⟪x, rot90 y⟫ = -⟪rot90 x, y⟫ := by
  rw [inner_E2, inner_E2, rot90_zero, rot90_one, rot90_zero, rot90_one]; ring

lemma inner_rot90_both (x y : E2) : ⟪rot90 x, rot90 y⟫ = ⟪x, y⟫ := by
  rw [inner_E2, inner_E2, rot90_zero, rot90_one, rot90_zero, rot90_one]; ring

lemma rot90_rot90 (x : E2) : rot90 (rot90 x) = -x := by ext i; fin_cases i <;> simp

/-- `|⟪A t, (A w)^⊥⟫| = |det A| |⟪t^⊥, w⟫|`. -/
lemma abs_inner_map_rot90 (A : E2 →L[ℝ] E2) (x w : E2) :
    |⟪A x, rot90 (A w)⟫| = |A.det| * |⟪rot90 x, w⟫| := by
  rw [inner_rot90_comm, abs_neg, inner_rot90_map, abs_mul]

/-- `|⟪A t, u^⊥⟫| / |det A| ≤ ‖w‖` if `A w = u` and `‖t‖ = 1`: see Paper `eq:dual`. -/
lemma abs_inner_div_det_le {A : E2 →L[ℝ] E2} (hA : A.det ≠ 0) {t : E2} (ht : ‖t‖ = 1) (w : E2) :
    |⟪A t, rot90 (A w)⟫| / |A.det| ≤ ‖w‖ := by
  rw [abs_inner_map_rot90, mul_div_assoc, mul_div_cancel₀ _ (abs_ne_zero.2 hA)]
  simpa [ht] using abs_real_inner_le_norm (rot90 t) w

lemma exists_preimage {A : E2 →L[ℝ] E2} (hA : A.det ≠ 0) (y : E2) : ∃ x, A x = y :=
  ⟨(A.toContinuousLinearEquivOfDetNeZero hA).symm y,
    (A.toContinuousLinearEquivOfDetNeZero hA).apply_symm_apply y⟩

/-- If the unit vector `n` is orthogonal to `w`, then `|⟪n,u⟫| ‖w‖ = |⟪w,u^⊥⟫|`. -/
lemma abs_inner_mul_norm_rot90 {n w : E2} (hn : ‖n‖ = 1) (h : ⟪n, w⟫ = 0) (u : E2) :
    |⟪n, u⟫| * ‖w‖ = |⟪w, rot90 u⟫| := by
  have h1 := eq_smul_rot90 hn h
  have h2 : ‖w‖ = |⟪rot90 n, w⟫| := by
    conv_lhs => rw [h1]
    rw [norm_smul, norm_rot90, hn, mul_one, Real.norm_eq_abs]
  conv_rhs => rw [h1]
  rw [real_inner_smul_left, inner_rot90_both, abs_mul, ← h2, mul_comm]

/-! ## The projection on the plane orthogonal to `R e₃` -/

section Proj

variable {R : E3 ≃ₗᵢ[ℝ] E3} {U U' p p' : E3}

lemma symm_two (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : (R.symm v) 2 = ⟪R e3, v⟫ := by
  rw [← inner_e3, ← R.inner_map_map, R.apply_symm_apply]

/-- `‖π v‖ ≤ ‖v - R e₃‖`. -/
lemma norm_proj_le_sub (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : ‖projE (R.symm v)‖ ≤ ‖v - R e3‖ := by
  have h := norm_projE_le (R.symm (v - R e3))
  rwa [LinearIsometryEquiv.norm_map, map_sub, map_sub, R.symm_apply_apply, projE_e3, sub_zero] at h

/-- On `p^⊥`, `‖π U‖ ≥ ½ ‖U‖` if `⟪R e₃, p⟫ ≥ 1/2`. -/
lemma half_norm_le_proj (hU : ⟪U, p⟫ = 0) (hp : ‖p‖ = 1) (h : 1 / 2 ≤ ⟪R e3, p⟫) :
    1 / 2 * ‖U‖ ≤ ‖projE (R.symm U)‖ := by
  obtain ⟨k, hk⟩ : ∃ k, k = ⟪R e3, p⟫ := ⟨_, rfl⟩
  rw [← hk] at h
  have h1 : ⟪R e3, U⟫ = ⟪R e3 - k • p, U⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm U p, hU]; ring
  have h2 : ‖R e3 - k • p‖ ^ 2 = 1 - k ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, R.norm_map, norm_e3, ← hk,
      Real.norm_eq_abs, mul_one, sq_abs]; ring
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (R e3 - k • p) U) 2
  rw [sq_abs, mul_pow, h2, ← h1, ← symm_two] at h3
  have h4 := norm_sq_projE (R.symm U)
  rw [LinearIsometryEquiv.norm_map] at h4
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have h5 : 0 ≤ (k ^ 2 - 1 / 4) * ‖U‖ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith

/-- The inverse of `π` on `p^⊥` is a Lipschitz function of `p`. -/
lemma norm_sub_le_of_proj_eq (hU : ⟪U, p⟫ = 0) (hU' : ⟪U', p'⟫ = 0) (hp' : ‖p'‖ = 1)
    (h : 1 / 2 ≤ ⟪R e3, p⟫) (h' : 1 / 2 ≤ ⟪R e3, p'⟫)
    (he : projE (R.symm U) = projE (R.symm U')) :
    ‖U - U'‖ ≤ 4 * ‖p - p'‖ * ‖projE (R.symm U')‖ := by
  obtain ⟨a, ha⟩ : ∃ a, a = (R.symm (U - U')) 2 := ⟨_, rfl⟩
  have h1 : U - U' = a • R e3 := by
    have e := inclE_projE_add (R.symm (U - U'))
    rw [map_sub R.symm, map_sub projE, he, sub_self, map_zero, zero_add, ← map_sub, ← ha] at e
    rw [← map_smul, e, R.apply_symm_apply]
  have h2 : a * ⟪R e3, p⟫ = -⟪U', p - p'⟫ := by
    rw [← real_inner_smul_left, ← h1, inner_sub_left, hU, inner_sub_right, hU']; ring
  have h3 : |a| * ⟪R e3, p⟫ ≤ ‖U'‖ * ‖p - p'‖ := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ ⟪R e3, p⟫), ← abs_mul, h2, abs_neg]
    exact abs_real_inner_le_norm _ _
  have h4 := half_norm_le_proj hU' hp' h'
  have h5 : ‖U - U'‖ = |a| := by
    rw [h1, norm_smul, R.norm_map, norm_e3, mul_one, Real.norm_eq_abs]
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  have h7 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (p - p'))
  linarith

end Proj

/-! ## The tangent to the image of a curve -/

/-- Let `F` be `𝒞¹` near the points of a Borel set `σ`, contained in a countable union of Lipschitz curves,
with unit normal `n`. Any unit normal of `F(σ)` is orthogonal to `DF t̂`, `t̂ = n^⊥`, at `ℋ¹`-almost all the
points of `σ`. -/
lemma ae_inner_normal_image {F : E2 → E2} {σ : Set E2} (hF : ∀ x ∈ σ, ContDiffAt ℝ 1 F x)
    (hσ : MeasurableSet σ) (hσc : CurveCovered σ) {n n' : E2 → E2} (hn : IsUnitNormal σ n)
    (hn' : IsUnitNormal (F '' σ) n') :
    ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ σ → ⟪n' (F x), fderiv ℝ F x (rot90 (n x))⟫ = 0 := by
  obtain ⟨C⟩ := exists_curveParam hσ hσc
  obtain ⟨U, G, hU, hG, hFG, hcov⟩ := exists_lipschitz_cover hF
  refine C.ae_of_param fun k => ?_
  obtain ⟨K, hK⟩ := C.lip k
  have h1 : ∀ j, ∀ᵐ s, G j (C.σ k s) ∈ F '' σ →
      ⟪n' (G j (C.σ k s)), deriv (fun s => G j (C.σ k s)) s⟫ = 0 := fun j => by
    obtain ⟨K', hK'⟩ := hG j
    exact hn'.orthogonal _ _ (hK'.comp hK)
  filter_upwards [ae_all_iff.2 h1, hn.orthogonal _ K hK] with s h2 h3 hs
  have hsσ : C.σ k s ∈ σ := C.sub (mem_iUnion.2 ⟨k, s, hs, rfl⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hsσ)
  have hd : HasDerivAt (fun s => G j (C.σ k s)) (fderiv ℝ F (C.σ k s) (deriv (C.σ k) s)) s := by
    have k1 : HasFDerivAt (G j) (fderiv ℝ F (C.σ k s)) (C.σ k s) := by
      refine (((hF _ hsσ).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [(hU j).mem_nhds hj] with y hy using (hFG j hy).symm
    exact k1.comp_hasDerivAt s (C.sub_reg k hs).1.hasDerivAt
  have e := hFG j hj
  have h4 := h2 j (by rw [← e]; exact mem_image_of_mem F hsσ)
  rw [hd.deriv, ← e, eq_smul_rot90 (hn.norm_eq_one _) (h3 hsσ), map_smul, real_inner_smul_right] at h4
  refine (mul_eq_zero.1 h4).resolve_left fun h0 => (C.sub_reg k hs).2 ?_
  rw [eq_smul_rot90 (hn.norm_eq_one _) (h3 hsσ), h0, zero_smul]

/-- The factor `|⟪n',u⟫|` in the change of variables: from the formula for the weight
(`∫_{F(σ)} ρ∘Y |det DF∘Y|⁻¹ = ∫_σ ρ ‖DF t̂‖/|det DF|`, for all `ρ`) to that for the directional weight. -/
lemma curve_weight_dir_aux {F : E2 → E2} {σ : Set E2} (hF : ∀ x ∈ σ, ContDiffAt ℝ 1 F x)
    (hσ : MeasurableSet σ) (hσc : CurveCovered σ) {n n' : E2 → E2} (hn : IsUnitNormal σ n)
    (hn' : IsUnitNormal (F '' σ) n') {Y : E2 → E2} (hY : ∀ x ∈ σ, Y (F x) = x)
    (hFm : MeasurableSet (F '' σ))
    (hw : ∀ ρ : E2 → ℝ≥0∞, Measurable (σ.indicator ρ) →
      ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ ∂μH[1] =
        ∫⁻ x in σ, ρ x * ENNReal.ofReal (‖fderiv ℝ F x (rot90 (n x))‖ / |(fderiv ℝ F x).det|)
          ∂μH[1])
    {ρ : E2 → ℝ≥0∞} (hρ : Measurable (σ.indicator ρ)) (u : E2) :
    ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
        ENNReal.ofReal |⟪n' y, u⟫| ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal (|⟪fderiv ℝ F x (rot90 (n x)), rot90 u⟫| /
        |(fderiv ℝ F x).det|) ∂μH[1] := by
  classical
  have hm : Measurable (σ.indicator fun x => ρ x * ENNReal.ofReal |⟪n' (F x), u⟫|) := by
    have h1 : Measurable (σ.piecewise F fun _ => 0) :=
      ContinuousOn.measurable_piecewise (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
        continuousOn_const hσ
    have h2 : Measurable fun x => ENNReal.ofReal |⟪n' (σ.piecewise F (fun _ => 0) x), u⟫| := by
      have k1 : Measurable fun y : E2 => |⟪y, u⟫| :=
        (continuous_id.inner continuous_const).abs.measurable
      exact (k1.comp (hn'.measurable.comp h1)).ennreal_ofReal
    have h3 : (σ.indicator fun x => ρ x * ENNReal.ofReal |⟪n' (F x), u⟫|) =
        fun x => σ.indicator ρ x * ENNReal.ofReal |⟪n' (σ.piecewise F (fun _ => 0) x), u⟫| := by
      funext x
      by_cases hx : x ∈ σ
      · rw [indicator_of_mem hx, indicator_of_mem hx, piecewise_eq_of_mem _ _ _ hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [h3]
    exact hρ.mul h2
  have e1 : ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
        ENNReal.ofReal |⟪n' y, u⟫| ∂μH[1] =
      ∫⁻ y in F '' σ, (ρ (Y y) * ENNReal.ofReal |⟪n' (F (Y y)), u⟫|) *
        ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ ∂μH[1] := by
    refine setLIntegral_congr_fun hFm ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [hY x hx]
    ring
  rw [e1, hw _ hm]
  refine setLIntegral_congr_fun_ae hσ ?_
  filter_upwards [ae_inner_normal_image hF hσ hσc hn hn'] with x hx hxσ
  rw [mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← mul_div_assoc,
    abs_inner_mul_norm_rot90 (hn'.norm_eq_one _) (hx hxσ) u]

end Billiard3D
