module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Billiard3D.Setting.Setting
public import Billiard3D.Setting.Tangency

/-!
# The area of `𝕊²`, and the measure `⟪p,n⟫ dA dω` in terms of lines

Preparation for `BilliardMeasure.lean` (the invariant measure of Paper `sec:setting`).

* `area` is `dω`, the area of `𝕊²` (Mathlib's `Measure.toSphere`), and `sphereArea c r` is `dA`, the area
  of the sphere `S(c,r)`; `outMeasure c r` is `⟪p,n(q)⟫₊ dA(q) dω(p)` on the states that leave the ball
  `B(c,r)`.
* `lintegral_cyl`: the projection along `p` sends `⟪p,n⟫₊ dA` to the Lebesgue measure of a disc of `p^⊥`
  (one change of variables in `ℝ³`).
* `lineMeasure` is the measure on the oriented lines, `dω(p)` times the Lebesgue measure of `p^⊥`. The
  planes `p^⊥` are avoided: a line is represented by its points `q` with `|⟪p,q⟫| < 1/2`.
* `lintegral_exitAt`, `lintegral_bounceAt`: `outMeasure c r` is `lineMeasure` on the lines that meet the
  ball, both when a line gives the state in which it leaves the ball and when it gives the state just
  after the collision of a particle that arrives along it.
-/

@[expose] public section

open Metric RealInnerProductSpace MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Billiard3D


/-- The area `dω` of the unit sphere `𝕊²`, as a measure on `ℝ³`. -/
def area : Measure E3 := (volume : Measure E3).toSphere.map Subtype.val

instance : IsFiniteMeasure area := by unfold area; infer_instance

lemma lintegral_area {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ n, F n ∂area = ∫⁻ n : sphere (0 : E3) 1, F n ∂(volume : Measure E3).toSphere :=
  lintegral_map hF measurable_subtype_coe

lemma ae_area : ∀ᵐ n ∂area, ‖n‖ = 1 := by
  rw [area, ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact Filter.Eventually.of_forall fun n => by simp

/-- Polar coordinates. -/
lemma lintegral_polar {F : E3 → ℝ≥0∞} (hF : Measurable F) (R : ℝ) :
    ∫⁻ x in ball (0 : E3) R, F (‖x‖⁻¹ • x) * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)
      = ENNReal.ofReal R * ∫⁻ n, F n ∂area := by
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at mp
  let g : Ioi (0 : ℝ) → ℝ≥0∞ := fun t => (Iio R).indicator (fun u : ℝ => ENNReal.ofReal ((u ^ 2)⁻¹)) t
  have hg0 : Measurable ((Iio R).indicator (fun u : ℝ => ENNReal.ofReal ((u ^ 2)⁻¹))) :=
    Measurable.indicator (by fun_prop) measurableSet_Iio
  have hg : Measurable g := hg0.comp measurable_subtype_coe
  have hF' : Measurable fun n : sphere (0 : E3) 1 => F n := hF.comp measurable_subtype_coe
  rw [← lintegral_indicator measurableSet_ball, ← restrict_compl_singleton (μ := volume) (0 : E3),
    ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  have e : ∀ x : ({0}ᶜ : Set E3), (ball (0 : E3) R).indicator
      (fun x => F (‖x‖⁻¹ • x) * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) x
      = (fun y : sphere (0 : E3) 1 × Ioi (0 : ℝ) => F y.1 * g y.2) (homeomorphUnitSphereProd E3 x) := by
    intro x
    by_cases h : ‖(x : E3)‖ < R
    · simp [g, h]
    · simp [g, h]
  simp_rw [e]
  rw [mp.lintegral_comp (f := fun y : sphere (0 : E3) 1 × Ioi (0 : ℝ) => F y.1 * g y.2)
    ((hF'.comp measurable_fst).mul (hg.comp measurable_snd)),
    lintegral_prod_mul hF'.aemeasurable hg.aemeasurable, lintegral_area hF, mul_comm]
  congr 1
  have hm : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2) := by fun_prop
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm hg]
  have e2 : ∀ r : Ioi (0 : ℝ), ((fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)) * g) r
      = (Iio R).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (r : ℝ) := by
    rintro ⟨r, hr⟩
    have hr' : (0 : ℝ) < r := hr
    by_cases h : r < R
    · simp only [Pi.mul_apply, g, indicator_of_mem (mem_Iio.2 h)]
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
    · simp [g, h]
  simp_rw [e2]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => (Iio R).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) r),
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  simp [Iio_inter_Ioi]

lemma det_rankTwo (s : ℝ) (a b p : E3) (L : E3 →L[ℝ] E3)
    (hL : ∀ v, L v = s • v + ⟪p, v⟫ • a + ⟪b, v⟫ • p) :
    L.det = s * ((s + ⟪p, a⟫) * (s + ⟪b, p⟫) - ⟪p, p⟫ * ⟪b, a⟫) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, hL, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-! ## The projection of the sphere along `p` -/

section Projection

variable {p : E3} {r : ℝ}

/-- For `q` with `‖q_⊥‖ < r` (`q_⊥ ⟂ p` the component of `q`): the point of the sphere `S(0,r)`
at which the line `q + ℝp` leaves the ball. -/
def capPt (p : E3) (r : ℝ) (q : E3) : E3 :=
  q - ⟪p, q⟫ • p + √(r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2)) • p

lemma inner_capPt (hp : ‖p‖ = 1) (q : E3) :
    ⟪p, capPt p r q⟫ = √(r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2)) := by
  simp only [capPt, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp]
  ring

lemma norm_capPt (hr : 0 < r) (hp : ‖p‖ = 1) {q : E3} (hq : ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 < r ^ 2) :
    ‖capPt p r q‖ = r := by
  obtain ⟨h, hh⟩ : ∃ h, h = √(r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2)) := ⟨_, rfl⟩
  have h2 : h ^ 2 = r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) := by rw [hh]; exact Real.sq_sqrt (by linarith)
  have : ‖capPt p r q‖ ^ 2 = r ^ 2 := by
    have e : capPt p r q = q + (h - ⟪p, q⟫) • p := by rw [capPt, ← hh]; module
    rw [e, @norm_add_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one,
      sq_abs, real_inner_comm p q]
    linear_combination h2
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 this

/-- The cylinder of height `1` over the disc of radius `r` in `p^⊥`. -/
def cyl (p : E3) (r : ℝ) : Set E3 :=
  {q | 0 < ⟪p, q⟫ ∧ ⟪p, q⟫ < 1 ∧ ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 < r ^ 2}

lemma measurableSet_cyl : MeasurableSet (cyl p r) := by
  have e : cyl p r = {q | 0 < ⟪p, q⟫} ∩ ({q | ⟪p, q⟫ < 1} ∩ {q | ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 < r ^ 2}) :=
    rfl
  rw [e]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

/-- The chart `q ↦ ⟪p,q⟫ E(q)` of the half ball. -/
def capCone (p : E3) (r : ℝ) (q : E3) : E3 := ⟪p, q⟫ • capPt p r q

lemma norm_capCone (hr : 0 < r) (hp : ‖p‖ = 1) {q : E3} (hq : q ∈ cyl p r) :
    ‖capCone p r q‖ = ⟪p, q⟫ * r := by
  rw [capCone, norm_smul, norm_capPt hr hp hq.2.2, Real.norm_eq_abs, abs_of_pos hq.1]

lemma injOn_capCone (hr : 0 < r) (hp : ‖p‖ = 1) : InjOn (capCone p r) (cyl p r) := by
  intro q hq q' hq' h
  have h1 : ⟪p, q⟫ = ⟪p, q'⟫ := by
    have := congrArg norm h
    rw [norm_capCone hr hp hq, norm_capCone hr hp hq'] at this
    exact mul_right_cancel₀ hr.ne' this
  have h2 : capPt p r q = capPt p r q' := by
    simp only [capCone, h1] at h
    exact smul_right_injective _ hq'.1.ne' h
  have h3 := congrArg (fun v => ⟪p, v⟫) h2
  simp only [inner_capPt hp] at h3
  rw [capPt, capPt, h3, h1] at h2
  exact sub_left_injective (add_left_injective _ h2)

lemma image_capCone (hr : 0 < r) (hp : ‖p‖ = 1) :
    capCone p r '' cyl p r = {x | x ∈ ball (0 : E3) r ∧ 0 < ⟪p, x⟫} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_capCone hr hp hq]
      nlinarith [hq.2.1]
    · rw [capCone, real_inner_smul_right, inner_capPt hp]
      exact mul_pos hq.1 (Real.sqrt_pos.2 (by linarith [hq.2.2]))
  · rintro ⟨hx, hpx⟩
    rw [mem_ball_zero_iff] at hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (by rintro rfl; simp at hpx)
    obtain ⟨s, hs⟩ : ∃ s, s = ‖x‖ / r := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s < 1 := by rw [hs, div_lt_one hr]; exact hx
    have hsr : ‖x‖ = s * r := by rw [hs]; field_simp
    obtain ⟨q, hq⟩ : ∃ q, q = s • p + s⁻¹ • (x - ⟪p, x⟫ • p) := ⟨_, rfl⟩
    have e1 : ⟪p, q⟫ = s := by
      rw [hq]
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp]
      ring
    have e2 : ‖q‖ ^ 2 = s ^ 2 + (s⁻¹) ^ 2 * (‖x‖ ^ 2 - ⟪p, x⟫ ^ 2) := by
      have : q = (s - s⁻¹ * ⟪p, x⟫) • p + s⁻¹ • x := by rw [hq]; module
      rw [this, @norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, hp, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, sq_abs,
        sq_abs]
      field_simp
      ring
    have e3 : r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) = (s⁻¹ * ⟪p, x⟫) ^ 2 := by
      rw [e1, e2, hsr]; field_simp; ring
    have e4 : √(r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2)) = s⁻¹ * ⟪p, x⟫ := by
      rw [e3, Real.sqrt_sq (by positivity)]
    refine ⟨q, ⟨by rw [e1]; exact hs0, by rw [e1]; exact hs1, ?_⟩, ?_⟩
    · have : 0 < (s⁻¹ * ⟪p, x⟫) ^ 2 := by positivity
      linarith
    · rw [capCone, capPt, e4, e1, hq]
      have : s • (s • p + s⁻¹ • (x - ⟪p, x⟫ • p) - s • p + (s⁻¹ * ⟪p, x⟫) • p)
          = (s * s⁻¹) • x := by module
      rw [this, mul_inv_cancel₀ hs0.ne', one_smul]

lemma hasFDerivAt_capCone (hp : ‖p‖ = 1) {q : E3} (hq : q ∈ cyl p r) :
    ∃ L : E3 →L[ℝ] E3, HasFDerivAt (capCone p r) L q ∧
      L.det = ⟪p, q⟫ ^ 2 * r ^ 2 / √(r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; linarith [hq.2.2]
  have i1 : HasFDerivAt (fun q : E3 => ⟪p, q⟫) (innerSL ℝ p) q := (innerSL ℝ p).hasFDerivAt
  have i2 : HasFDerivAt (fun q : E3 => ‖q‖ ^ 2) (2 • innerSL ℝ q) q :=
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  have i3 := ((i2.sub (i1.pow 2)).const_sub (r ^ 2)).sqrt (by
    show r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) ≠ 0
    rw [← hD]; exact hD0.ne')
  have i4 := ((hasFDerivAt_id q).sub (i1.smul_const p)).add (i3.smul_const p)
  have i5 := i1.smul i4
  refine ⟨_, i5, ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = √D := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; exact Real.sqrt_pos.2 hD0
  have hh2 : h ^ 2 = D := by rw [hh]; exact Real.sq_sqrt hD0.le
  rw [det_rankTwo ⟪p, q⟫ (capPt p r q)
    (-(⟪p, q⟫ • p) - (⟪p, q⟫ / h) • (q - ⟪p, q⟫ • p)) p]
  · rw [inner_capPt hp, ← hD, ← hh]
    simp only [capPt, ← hD, ← hh, inner_sub_left, inner_neg_left,
      real_inner_smul_left, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, real_inner_comm p q, norm_smul, Real.norm_eq_abs, mul_one,
      sq_abs]
    have : r ^ 2 = h ^ 2 + (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) := by rw [hh2, hD]; ring
    rw [this]
    field_simp
    ring
  · intro v
    simp only [capPt]
    simp [← hD, ← hh, inner_sub_left, real_inner_smul_left]
    match_scalars <;> field_simp
    ring

/-- Projection along `p` of the area of the sphere `S(0,r)`: the measure `⟪p,n⟫₊ dA` is the
Lebesgue measure of the disc of radius `r` in `p^⊥`. -/
lemma lintegral_cyl (hr : 0 < r) (hp : ‖p‖ = 1) {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in cyl p r, f (capPt p r q)
      = ENNReal.ofReal (r ^ 2) * ∫⁻ n, f (r • n) * ENNReal.ofReal ⟪p, n⟫ ∂area := by
  have hF : Measurable fun n : E3 => f (r • n) * ENNReal.ofReal ⟪p, n⟫ :=
    (hf.comp (by fun_prop)).mul (by fun_prop)
  have h1 := lintegral_polar hF r
  have hB : MeasurableSet {x : E3 | 0 < ⟪p, x⟫} := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have h2 : ∫⁻ x in ball (0 : E3) r, f (r • ‖x‖⁻¹ • x) * ENNReal.ofReal ⟪p, ‖x‖⁻¹ • x⟫ *
        ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)
      = ∫⁻ x in capCone p r '' cyl p r, f (r • ‖x‖⁻¹ • x) * ENNReal.ofReal ⟪p, ‖x‖⁻¹ • x⟫ *
        ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) := by
    rw [image_capCone hr hp]
    show _ = ∫⁻ x in ball (0 : E3) r ∩ {x : E3 | 0 < ⟪p, x⟫}, _
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_indicator (measurableSet_ball.inter hB)]
    congr 1
    ext x
    by_cases hx : x ∈ ball (0 : E3) r
    · by_cases hx' : 0 < ⟪p, x⟫
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ ball (0 : E3) r ∩ _ from ⟨hx, hx'⟩)]
      · rw [indicator_of_mem hx, indicator_of_notMem (fun h : x ∈ ball (0 : E3) r ∩ {x : E3 | 0 < ⟪p, x⟫} => hx' h.2), real_inner_smul_right,
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hx'))]
        simp
    · rw [indicator_of_notMem hx, indicator_of_notMem 
          (fun h : x ∈ ball (0 : E3) r ∩ {x : E3 | 0 < ⟪p, x⟫} => hx h.1)]
  choose! L hL hdet using fun q (hq : q ∈ cyl p r) => hasFDerivAt_capCone hp hq
  rw [h2, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_cyl
    (fun q hq => (hL q hq).hasFDerivWithinAt) (injOn_capCone hr hp)] at h1
  have h3 : ∀ q ∈ cyl p r, ENNReal.ofReal |(L q).det| *
      (f (r • ‖capCone p r q‖⁻¹ • capCone p r q) *
        ENNReal.ofReal ⟪p, ‖capCone p r q‖⁻¹ • capCone p r q⟫ *
        ENNReal.ofReal ((‖capCone p r q‖ ^ 2)⁻¹)) = ENNReal.ofReal r⁻¹ * f (capPt p r q) := by
    intro q hq
    obtain ⟨h, hh⟩ : ∃ h, h = √(r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2)) := ⟨_, rfl⟩
    have hh0 : 0 < h := by rw [hh]; exact Real.sqrt_pos.2 (by linarith [hq.2.2])
    obtain ⟨s, hs⟩ : ∃ s, s = ⟪p, q⟫ := ⟨_, rfl⟩
    have hs0 : 0 < s := hs ▸ hq.1
    have e : ‖capCone p r q‖⁻¹ • capCone p r q = r⁻¹ • capPt p r q := by
      rw [norm_capCone hr hp hq, capCone, smul_smul, ← hs]
      congr 1; field_simp
    rw [e, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hdet q hq, norm_capCone hr hp hq,
      real_inner_smul_right, inner_capPt hp, ← hh, ← hs, abs_of_pos (by positivity)]
    rw [mul_comm (f _), mul_assoc, mul_comm (f _), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  rw [setLIntegral_congr_fun measurableSet_cyl h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    at h1
  have h4 := congrArg (fun y => ENNReal.ofReal r * y) h1
  simp only [← mul_assoc] at h4
  rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul, ← sq] at h4
  exact h4

end Projection

/-! ## Isometries preserve the area of `𝕊²` -/

lemma lintegral_area_isometry (U : E3 ≃ₗᵢ[ℝ] E3) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ n, F (U n) ∂area = ∫⁻ n, F n ∂area := by
  have hFU : Measurable fun n => F (U n) := hF.comp U.continuous.measurable
  have h1 := lintegral_polar hFU 1
  have h2 := lintegral_polar hF 1
  rw [ENNReal.ofReal_one, one_mul] at h1 h2
  have h3 := U.measurePreserving.setLIntegral_comp_preimage (s := ball (0 : E3) 1) measurableSet_ball
    (f := fun x => F (‖x‖⁻¹ • x) * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹))
    ((hF.comp (by fun_prop)).mul (by fun_prop))
  have e : U ⁻¹' ball (0 : E3) 1 = ball 0 1 := by ext x; simp
  rw [e] at h3
  rw [← h1, ← h2, ← h3]
  refine lintegral_congr fun x => ?_
  rw [U.norm_map, map_smul]

/-! ## The measure `⟪p,n(q)⟫ dA(q) dω(p)` on the states leaving a sphere -/

/-- The area `dA` of the sphere `S(c,r)`, as a measure on `ℝ³`. -/
def sphereArea (c : E3) (r : ℝ) : Measure E3 :=
  ENNReal.ofReal (r ^ 2) • area.map fun n => c + r • n

instance (c : E3) (r : ℝ) : IsFiniteMeasure (sphereArea c r) := by
  constructor
  rw [sphereArea, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The measure `⟪p,n(q)⟫₊ dA(q) dω(p)`, `q ∈ S(c,r)`, `p ∈ 𝕊²`, `n(q) = (q - c)/r`. The positive
part restricts it to the states that leave the ball. -/
def outMeasure (c : E3) (r : ℝ) : Measure (E3 × E3) :=
  ((sphereArea c r).prod area).withDensity fun x => ENNReal.ofReal ⟪x.2, r⁻¹ • (x.1 - c)⟫

lemma lintegral_sphereArea {c : E3} {r : ℝ} {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂sphereArea c r = ENNReal.ofReal (r ^ 2) * ∫⁻ n, g (c + r • n) ∂area := by
  rw [sphereArea, lintegral_smul_measure, lintegral_map hg (by fun_prop), smul_eq_mul]

section OneSphere

variable {c : E3} {r : ℝ}

lemma measurable_outDensity :
    Measurable fun x : E3 × E3 => ENNReal.ofReal ⟪x.2, r⁻¹ • (x.1 - c)⟫ := by fun_prop

lemma outNormal (hr : 0 < r) (n : E3) : r⁻¹ • (c + r • n - c) = n := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- First the integral in `q`, for a fixed velocity `p`. -/
lemma lintegral_outMeasure (hr : 0 < r) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂outMeasure c r =
      ∫⁻ p, ENNReal.ofReal (r ^ 2) * ∫⁻ n, f (c + r • n, p) * ENNReal.ofReal ⟪p, n⟫ ∂area ∂area := by
  rw [outMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_outDensity hf,
    lintegral_prod_symm' _ (measurable_outDensity.mul hf)]
  refine lintegral_congr fun p => ?_
  refine (lintegral_sphereArea (c := c) (r := r) (g := fun q =>
    ((fun x : E3 × E3 => ENNReal.ofReal ⟪x.2, r⁻¹ • (x.1 - c)⟫) * f) (q, p))
    ((measurable_outDensity.mul hf).comp (by fun_prop : Measurable fun q : E3 => (q, p)))).trans ?_
  congr 1
  refine lintegral_congr fun n => ?_
  simp only [Pi.mul_apply, outNormal hr]
  rw [mul_comm]

/-- First the integral in `p`, at a fixed point of the sphere. -/
lemma lintegral_outMeasure' (hr : 0 < r) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂outMeasure c r =
      ENNReal.ofReal (r ^ 2) * ∫⁻ n, ∫⁻ p, f (c + r • n, p) * ENNReal.ofReal ⟪p, n⟫ ∂area ∂area := by
  rw [outMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_outDensity hf,
    lintegral_prod _ (measurable_outDensity.mul hf).aemeasurable,
    lintegral_sphereArea (measurable_outDensity.mul hf).lintegral_prod_right']
  congr 1
  refine lintegral_congr fun n => lintegral_congr fun p => ?_
  simp only [Pi.mul_apply, outNormal hr]
  rw [mul_comm]

/-- The involution `(q,p) ↦ (q, 2⟪p,n⟫n - p)` on the states of the sphere `S(c,r)`. -/
def starAt (c : E3) (r : ℝ) (x : E3 × E3) : E3 × E3 :=
  (x.1, (2 * ⟪x.2, r⁻¹ • (x.1 - c)⟫) • (r⁻¹ • (x.1 - c)) - x.2)

lemma measurable_starAt : Measurable (starAt c r) := by unfold starAt; fun_prop

/-- `outMeasure` is invariant under `starAt`: at a fixed `q` it is an isometry of `𝕊²` that
preserves `⟪p,n⟫`. -/
lemma lintegral_starAt (hr : 0 < r) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (starAt c r x) ∂outMeasure c r = ∫⁻ x, f x ∂outMeasure c r := by
  rw [lintegral_outMeasure' hr (f := fun x => f (starAt c r x)) (hf.comp measurable_starAt), lintegral_outMeasure' hr hf]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_area] with n hn
  obtain ⟨U, hU⟩ : ∃ U : E3 ≃ₗᵢ[ℝ] E3, ∀ p, U p = (2 * ⟪p, n⟫) • n - p := by
    refine ⟨(ℝ ∙ n).reflection, fun p => ?_⟩
    rw [Submodule.reflection_singleton_apply, hn, real_inner_comm]
    simp [two_smul, two_mul, add_smul]
  have h := lintegral_area_isometry U (F := fun p => f (c + r • n, p) * ENNReal.ofReal ⟪p, n⟫)
    (by fun_prop)
  rw [← h]
  refine lintegral_congr fun p => ?_
  have e : ⟪U p, n⟫ = ⟪p, n⟫ := by
    rw [hU, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
  simp only [starAt, outNormal hr]
  rw [e, hU]

/-! ## Oriented lines -/

/-- A fundamental domain for the translations `(q,p) ↦ (q + tp, p)`, up to a null set: each
oriented line `q + ℝp` has the points with `|⟪p,q⟫| < 1/2`, a segment of length `1`. -/
def lineSlab : Set (E3 × E3) := {y | |⟪y.2, y.1⟫| < 1 / 2}

lemma measurableSet_lineSlab : MeasurableSet lineSlab := measurableSet_lt (by fun_prop) (by fun_prop)

/-- The measure on the oriented lines: `dω(p)` times the Lebesgue measure of `p^⊥`. -/
def lineMeasure : Measure (E3 × E3) := ((volume : Measure E3).prod area).restrict lineSlab

/-- The states whose line meets the open ball `B(c,r)`. -/
def meets (c : E3) (r : ℝ) : Set (E3 × E3) := {y | tanH c r y < 0}

lemma measurable_tanS : Measurable (tanS c) := by unfold tanS; fun_prop

lemma measurable_tanH : Measurable (tanH c r) := by unfold tanH tanPerp tanS; fun_prop

lemma measurableSet_meets : MeasurableSet (meets c r) :=
  measurableSet_lt measurable_tanH measurable_const

/-- The state in which the line of `y` leaves the ball `B(c,r)`. -/
def exitAt (c : E3) (r : ℝ) (y : E3 × E3) : E3 × E3 :=
  (y.1 + (-tanS c y + √(-tanH c r y)) • y.2, y.2)

/-- The state just after the collision with `S(c,r)` of a particle that comes along the line of
`y`. -/
def bounceAt (c : E3) (r : ℝ) (y : E3 × E3) : E3 × E3 :=
  (y.1 + (-tanS c y - √(-tanH c r y)) • y.2,
    y.2 - (2 * ⟪y.2, r⁻¹ • (y.1 + (-tanS c y - √(-tanH c r y)) • y.2 - c)⟫) •
      (r⁻¹ • (y.1 + (-tanS c y - √(-tanH c r y)) • y.2 - c)))

lemma measurable_exitAt : Measurable (exitAt c r) := by
  have h1 := measurable_tanS (c := c)
  have h2 := measurable_tanH (c := c) (r := r)
  unfold exitAt; fun_prop

lemma measurable_bounceAt : Measurable (bounceAt c r) := by
  have h1 := measurable_tanS (c := c)
  have h2 := measurable_tanH (c := c) (r := r)
  unfold bounceAt; fun_prop

/-- In the coordinates (velocity, line) the measure `⟪p,n⟫ dA dω` on the states that leave a ball
is `lineMeasure`, restricted to the lines that meet the ball. -/
lemma lintegral_exitAt (hr : 0 < r) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂outMeasure c r
      = ∫⁻ y, (meets c r).indicator (fun y => f (exitAt c r y)) y ∂lineMeasure := by
  have hm : Measurable ((meets c r).indicator fun y => f (exitAt c r y)) :=
    (hf.comp measurable_exitAt).indicator measurableSet_meets
  rw [lintegral_outMeasure hr hf, lineMeasure, ← lintegral_indicator measurableSet_lineSlab,
    lintegral_prod_symm' _ (hm.indicator measurableSet_lineSlab)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_area] with p hp
  have h := lintegral_cyl hr hp (f := fun q => f (c + q, p)) (by fun_prop)
  rw [← h, ← lintegral_indicator measurableSet_cyl]
  obtain ⟨w, hw⟩ : ∃ w, w = c - (⟪p, c⟫ + 1 / 2) • p := ⟨_, rfl⟩
  refine Eq.trans ?_ (lintegral_add_right_eq_self (μ := volume) (fun q : E3 =>
    lineSlab.indicator ((meets c r).indicator fun y => f (exitAt c r y)) (q, p)) w)
  refine lintegral_congr fun q => ?_
  have e1 : ⟪p, q + w⟫ = ⟪p, q⟫ - 1 / 2 := by
    rw [hw]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp]
    ring
  have e0 : q + w - c = q - (⟪p, c⟫ + 1 / 2) • p := by rw [hw]; abel
  have e2 : tanS c (q + w, p) = ⟪p, q⟫ - (⟪p, c⟫ + 1 / 2) := by
    simp only [tanS, e0, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp,
      real_inner_comm p q]
    ring
  have e3 : tanH c r (q + w, p) = ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 - r ^ 2 := by
    rw [tanH_eq (y := (q + w, p)) hp, e2]
    simp only [e0]
    rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs,
      real_inner_comm p q]
    ring
  have e4 : q ∈ cyl p r ↔ (q + w, p) ∈ lineSlab ∧ (q + w, p) ∈ meets c r := by
    simp only [cyl, lineSlab, meets, mem_ofPred_eq, e1, e3, abs_lt]
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, d⟩; exact ⟨by linarith, by linarith, by linarith⟩
  by_cases hq : q ∈ cyl p r
  · obtain ⟨k1, k2⟩ := e4.1 hq
    rw [indicator_of_mem hq, indicator_of_mem k1, indicator_of_mem k2]
    congr 1
    refine Prod.ext ?_ rfl
    simp only [exitAt, e2, e3, capPt]
    rw [show -(‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 - r ^ 2) = r ^ 2 - (‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) by ring, hw]
    module
  · rw [indicator_of_notMem hq]
    by_cases k1 : (q + w, p) ∈ lineSlab
    · rw [indicator_of_mem k1, indicator_of_notMem fun k2 => hq (e4.2 ⟨k1, k2⟩)]
    · rw [indicator_of_notMem k1]

/-- The reversal of the lines. -/
def negLine (y : E3 × E3) : E3 × E3 := (y.1, -y.2)

lemma measurePreserving_negLine : MeasurePreserving negLine lineMeasure lineMeasure := by
  have h1 : MeasurePreserving (fun p : E3 => -p) area area := by
    refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_neg hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (measurable_neg hs),
      ← lintegral_area_isometry (LinearIsometryEquiv.neg ℝ) (measurable_one.indicator hs)]
    rfl
  have h2 : MeasurePreserving negLine ((volume : Measure E3).prod area) (volume.prod area) :=
    (MeasurePreserving.id volume).prod h1
  have h3 := h2.restrict_preimage measurableSet_lineSlab
  have e : negLine ⁻¹' lineSlab = lineSlab := by ext y; simp [negLine, lineSlab]
  rwa [e] at h3

/-- The same for the states just after a collision, in terms of the line before the collision. -/
lemma lintegral_bounceAt (hr : 0 < r) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂outMeasure c r
      = ∫⁻ y, (meets c r).indicator (fun y => f (bounceAt c r y)) y ∂lineMeasure := by
  have hm : Measurable ((meets c r).indicator fun y => f (starAt c r (exitAt c r y))) :=
    ((hf.comp measurable_starAt).comp measurable_exitAt).indicator measurableSet_meets
  rw [← lintegral_starAt hr hf, lintegral_exitAt hr (f := fun x => f (starAt c r x)) (hf.comp measurable_starAt),
    ← measurePreserving_negLine.lintegral_comp hm]
  refine lintegral_congr fun y => ?_
  have e1 : tanS c (negLine y) = -tanS c y := by simp [tanS, negLine]
  have e2 : tanH c r (negLine y) = tanH c r y := by
    simp only [tanH, tanPerp, e1]; simp [negLine]
  have e3 : negLine y ∈ meets c r ↔ y ∈ meets c r := by simp only [meets, mem_ofPred_eq, e2]
  by_cases hy : y ∈ meets c r
  · rw [indicator_of_mem hy, indicator_of_mem (e3.2 hy)]
    congr 1
    have e4 : (exitAt c r (negLine y)).1 = y.1 + (-tanS c y - √(-tanH c r y)) • y.2 := by
      simp only [exitAt, e1, e2]; simp only [negLine]; module
    have e5 : (exitAt c r (negLine y)).2 = -y.2 := rfl
    simp only [starAt, bounceAt, e4, e5, inner_neg_left]
    refine Prod.ext rfl ?_
    simp only
    module
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt e3.1 hy)]

end OneSphere

end Billiard3D

end
