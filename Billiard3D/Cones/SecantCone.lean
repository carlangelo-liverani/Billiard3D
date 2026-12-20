module

public import Billiard3D.Cones.LocalCones
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Module

/-!
# The local cone condition under the flow (Paper, §3.3: `lem:secant-cone`, `lem:cones-matrices`)

* `Hit.secant_cone` (one collision with a sphere of radius `r = κ⁻¹`) and `secant_cone_free`
  (no collision): **Paper `lem:secant-cone`**. They are derived from versions with an arbitrary
  parameter `a₁` satisfying `0 ≤ a₁`, `4 t a₁ ≤ 1`, `a₁ (1 + 2 t â) ≤ â`
  (`Hit.secant_cone_of_le`, `secant_cone_free_of_le`).
* `cones_matrices`, `cones_matrices_b_zero`: **Paper `lem:cones-matrices`**, on an abstract real
  inner product space `E` standing for `p^⊥`. No spectral theorem: a quadratic-form argument.

Notation: `n = h.normal`, `cos φ = -⟪p, n⟫`, `P = h.pout = p(t)`, `d = q₋' - q₋`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Elementary identities for two hits of the same sphere -/

/-- `‖A u' - B u‖² = (A - B)² + A B ‖u' - u‖²` for unit vectors. -/
private lemma secantCone_norm_smul_sub {u u' : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (A B : ℝ) :
    ‖A • u' - B • u‖ ^ 2 = (A - B) ^ 2 + A * B * ‖u' - u‖ ^ 2 := by
  rw [@norm_sub_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    hu, hu']
  ring

/-- `⟪q₋' - q₋, n(q₋)⟫ = -(κ/2) ‖q₋' - q₋‖²` (sphere of radius `κ⁻¹`). -/
private lemma secantCone_inner_normal {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E}
    (h : Hit c r x) (h' : Hit c r x') :
    ⟪h'.point - h.point, h.normal⟫ = -(r⁻¹ / 2 * ‖h'.point - h.point‖ ^ 2) := by
  have e := inner_sub_normal_sphere (a := h.point) (b := h'.point) hr h.on_sphere h'.on_sphere
  rw [Hit.normal, e]
  field_simp

/-- `⟪q₋' - q₋, n(q₋')⟫ = (κ/2) ‖q₋' - q₋‖²` (sphere of radius `κ⁻¹`). -/
private lemma secantCone_inner_normal' {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E}
    (h : Hit c r x) (h' : Hit c r x') :
    ⟪h'.point - h.point, h'.normal⟫ = r⁻¹ / 2 * ‖h'.point - h.point‖ ^ 2 := by
  have e := secantCone_inner_normal hr h' h
  have e1 : h.point - h'.point = -(h'.point - h.point) := by abel
  rw [e1, inner_neg_left, norm_neg] at e
  linarith

/-- `⟪q₋' - q₋, p(t) - p⟫ = -κ cos φ ‖q₋' - q₋‖²`. -/
private lemma secantCone_inner_pout_sub {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E}
    (h : Hit c r x) (h' : Hit c r x') :
    ⟪h'.point - h.point, h.pout - x.2⟫ =
      -(r⁻¹ * (-⟪x.2, h.normal⟫) * ‖h'.point - h.point‖ ^ 2) := by
  have e : h.pout - x.2 = (-(2 * ⟪x.2, h.normal⟫)) • h.normal := by
    simp only [Hit.pout, neg_smul]; abel
  rw [e, real_inner_smul_right, secantCone_inner_normal hr h h']
  ring

/-- `⟪q₋' - q₋, p'(t) - p'⟫ = κ cos φ' ‖q₋' - q₋‖²`. -/
private lemma secantCone_inner_pout_sub' {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E}
    (h : Hit c r x) (h' : Hit c r x') :
    ⟪h'.point - h.point, h'.pout - x'.2⟫ =
      r⁻¹ * (-⟪x'.2, h'.normal⟫) * ‖h'.point - h.point‖ ^ 2 := by
  have e : h'.pout - x'.2 = (-(2 * ⟪x'.2, h'.normal⟫)) • h'.normal := by
    simp only [Hit.pout, neg_smul]; abel
  rw [e, real_inner_smul_right, secantCone_inner_normal' hr h h']
  ring

/-- `q₋' - q₋ = q' - q + τ' p' - τ p`. -/
private lemma secantCone_point_sub {c : E} {r : ℝ} {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') :
    h'.point - h.point = (x'.1 - x.1) + (h'.τ • x'.2 - h.τ • x.2) := by
  simp only [Hit.point]; abel

/-! ## `eq:g-bound`: the beam diverges -/

/-- Step of the paper eq:g-bound: the beam is divergent. If `⟪q'-q,p⟫ ≤ 0 ≤ ⟪q'-q,p'⟫`
(i.e. `|𝔩| ≤ 𝔪`), then `‖q₋' - q₋‖ ≥ ‖q' - q‖`, where `q₋ = q + τ p`, `q₋' = q' + τ' p'`,
`τ, τ' ≥ 0` (here in squared form, for arbitrary `τ, τ' ≥ 0` and arbitrary `p, p'`). -/
lemma secantCone_beam_diverges {x x' : E × E} (hm : |fl x x'| ≤ fm x x') {τ τ' : ℝ}
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') :
    ‖x'.1 - x.1‖ ^ 2 ≤ ‖(x'.1 + τ' • x'.2) - (x.1 + τ • x.2)‖ ^ 2 := by
  rw [abs_fl_le_fm_iff] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have e : (x'.1 + τ' • x'.2) - (x.1 + τ • x.2) = (x'.1 - x.1) + (τ' • x'.2 - τ • x.2) := by abel
  rw [e, @norm_add_sq_real, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_nonneg hτ' hm2, mul_nonneg hτ (neg_nonneg.mpr hm1),
    sq_nonneg ‖τ' • x'.2 - τ • x.2‖]

/-- **Paper `eq:g-bound`**: with `𝔤 = (κ/2)(cos φ + cos φ') ‖q₋' - q₋‖²`,
`𝔤 ≥ (κ/2)(cos φ + cos φ') ‖q' - q‖²`. -/
lemma Hit.secantCone_g_bound {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hm : |fl x x'| ≤ fm x x') :
    r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) * ‖x'.1 - x.1‖ ^ 2 ≤
      r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) * ‖h'.point - h.point‖ ^ 2 := by
  have hc : 0 ≤ r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) := by
    have := h.inner_normal_nonpos
    have := h'.inner_normal_nonpos
    exact mul_nonneg (div_nonneg (inv_nonneg.mpr hr.le) zero_le_two) (by linarith)
  exact mul_le_mul_of_nonneg_left
    (secantCone_beam_diverges hm h.τ_nonneg h'.τ_nonneg) hc

/-! ## `eq:m-identity` -/

/-- **Paper `eq:m-identity`**: for two hits of the same sphere, with `τ̄ = (τ+τ')/2` and
`𝔤 = (κ/2)(cos φ + cos φ') ‖q₋' - q₋‖²`,
`𝔪(Φₜx,Φₜx') = 𝔪(x,x') + τ̄ ‖p'-p‖² + 2𝔤 + (t - τ̄) ‖p'(t) - p(t)‖²`. -/
lemma Hit.secantCone_m_identity {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) (t : ℝ) :
    fm (h.state t) (h'.state t) = fm x x' + (h.τ + h'.τ) / 2 * ‖x'.2 - x.2‖ ^ 2
      + 2 * (r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) * ‖h'.point - h.point‖ ^ 2)
      + (t - (h.τ + h'.τ) / 2) * ‖h'.pout - h.pout‖ ^ 2 := by
  obtain ⟨d, hd⟩ : ∃ d, d = h'.point - h.point := ⟨_, rfl⟩
  have hP : ‖h.pout‖ = 1 := h.norm_pout hr hp
  have hP' : ‖h'.pout‖ = 1 := h'.norm_pout hr hp'
  have nP : ‖h'.pout - h.pout‖ ^ 2 = 2 - 2 * ⟪h'.pout, h.pout⟫ := by
    rw [@norm_sub_sq_real, hP, hP']; ring
  have np : ‖x'.2 - x.2‖ ^ 2 = 2 - 2 * ⟪x'.2, x.2⟫ := by
    rw [@norm_sub_sq_real, hp, hp']; ring
  -- eq:m-after
  have after : fm (h.state t) (h'.state t)
      = ⟪d, h'.pout - h.pout⟫ + (2 * t - h.τ - h'.τ) / 2 * ‖h'.pout - h.pout‖ ^ 2 := by
    have e : (h'.state t).1 - (h.state t).1 =
        d + ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout) := by
      simp only [Hit.state, hd]; abel
    simp only [fm]
    rw [e, nP]
    simp only [Hit.state, inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hP, hP', real_inner_comm h'.pout h.pout]
    ring
  -- eq:m-collision, with the sphere identity
  have coll : ⟪d, h'.pout - h.pout⟫ = ⟪d, x'.2 - x.2⟫
      + 2 * (r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) * ‖d‖ ^ 2) := by
    have e : h'.pout - h.pout = (x'.2 - x.2) + ((h'.pout - x'.2) - (h.pout - x.2)) := by abel
    rw [e, hd, inner_add_right, inner_sub_right _ (h'.pout - x'.2) (h.pout - x.2),
      secantCone_inner_pout_sub hr h h',
      secantCone_inner_pout_sub' hr h h']
    ring
  -- eq:m-before
  have before : ⟪d, x'.2 - x.2⟫ = fm x x' + (h.τ + h'.τ) / 2 * ‖x'.2 - x.2‖ ^ 2 := by
    simp only [fm]
    rw [hd, secantCone_point_sub, np]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hp, hp', real_inner_comm x'.2 x.2]
    ring
  rw [after, coll, before, ← hd]
  ring

/-! ## The distance from above -/

/-- The paper eq:dist-identity (re-proved here, independently of the file on `lem:distances`):
`‖q'(t)-q(t)‖² = ‖q'-q+t(p'-p)‖² + (t-τ)(t-τ')(‖p'(t)-p(t)‖² - ‖p'-p‖²)
  + 2⟪q₋'-q₋, (t-τ')(p'(t)-p') - (t-τ)(p(t)-p)⟫`. -/
private lemma Hit.secantCone_dist_identity {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E}
    (h : Hit c r x) (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) (t : ℝ) :
    ‖(h'.state t).1 - (h.state t).1‖ ^ 2 = ‖(x'.1 - x.1) + t • (x'.2 - x.2)‖ ^ 2
      + (t - h.τ) * (t - h'.τ) * (‖h'.pout - h.pout‖ ^ 2 - ‖x'.2 - x.2‖ ^ 2)
      + 2 * ⟪h'.point - h.point,
          (t - h'.τ) • (h'.pout - x'.2) - (t - h.τ) • (h.pout - x.2)⟫ := by
  obtain ⟨d, hd⟩ : ∃ d, d = h'.point - h.point := ⟨_, rfl⟩
  have hP : ‖h.pout‖ = 1 := h.norm_pout hr hp
  have hP' : ‖h'.pout‖ = 1 := h'.norm_pout hr hp'
  have eX : (h'.state t).1 - (h.state t).1 =
      d + ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout) := by
    simp only [Hit.state, hd]; abel
  have eY : (x'.1 - x.1) + t • (x'.2 - x.2) = d + ((t - h'.τ) • x'.2 - (t - h.τ) • x.2) := by
    rw [hd, secantCone_point_sub]; module
  have eZ : (t - h'.τ) • (h'.pout - x'.2) - (t - h.τ) • (h.pout - x.2) =
      ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout) - ((t - h'.τ) • x'.2 - (t - h.τ) • x.2) := by
    module
  rw [eX, eY, eZ, ← hd, @norm_add_sq_real, @norm_add_sq_real,
    inner_sub_right d ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout),
    secantCone_norm_smul_sub hP hP', secantCone_norm_smul_sub hp hp']
  ring

/-- The upper bound on the distance in the proof of the paper lem:secant-cone:
`‖q'(t)-q(t)‖² ≤ ‖q'-q‖² + 2t 𝔪(x,x') + 2tτ̄ ‖p'-p‖² + t(t-τ̄) ‖p'(t)-p(t)‖² + 4t𝔤`. -/
lemma Hit.secantCone_dist_le {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t : ℝ} (hτ : h.τ ≤ t)
    (hτ' : h'.τ ≤ t) :
    ‖(h'.state t).1 - (h.state t).1‖ ^ 2 ≤ ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x'
      + 2 * t * ((h.τ + h'.τ) / 2) * ‖x'.2 - x.2‖ ^ 2
      + t * (t - (h.τ + h'.τ) / 2) * ‖h'.pout - h.pout‖ ^ 2
      + 4 * t * (r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) * ‖h'.point - h.point‖ ^ 2)
      := by
  have h0 := h.τ_nonneg
  have h0' := h'.τ_nonneg
  have hc := neg_nonneg.mpr h.inner_normal_nonpos
  have hc' := neg_nonneg.mpr h'.inner_normal_nonpos
  have hk : 0 ≤ r⁻¹ * ‖h'.point - h.point‖ ^ 2 := by positivity
  -- eq:dist-free
  have free : ‖(x'.1 - x.1) + t • (x'.2 - x.2)‖ ^ 2 =
      ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x' + t ^ 2 * ‖x'.2 - x.2‖ ^ 2 := by
    rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      fm]
    ring
  -- the last term of eq:dist-identity is `2κ[(t-τ)cos φ + (t-τ')cos φ'] ‖q₋'-q₋‖²`
  have last : 2 * ⟪h'.point - h.point,
        (t - h'.τ) • (h'.pout - x'.2) - (t - h.τ) • (h.pout - x.2)⟫ =
      2 * (r⁻¹ * ‖h'.point - h.point‖ ^ 2) *
        ((t - h.τ) * (-⟪x.2, h.normal⟫) + (t - h'.τ) * (-⟪x'.2, h'.normal⟫)) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      secantCone_inner_pout_sub hr h h', secantCone_inner_pout_sub' hr h h']
    ring
  rw [h.secantCone_dist_identity hr h' hp hp' t, free, last]
  -- `t² - (t-τ)(t-τ') ≤ 2tτ̄`, `(t-τ)(t-τ') ≤ t(t-τ̄)`, and the last term is at most `4t𝔤`
  have n1 := sq_nonneg ‖x'.2 - x.2‖
  have n2 := sq_nonneg ‖h'.pout - h.pout‖
  have i1 : t ^ 2 - (t - h.τ) * (t - h'.τ) ≤ 2 * t * ((h.τ + h'.τ) / 2) := by
    nlinarith [mul_nonneg h0 h0']
  have i2 : (t - h.τ) * (t - h'.τ) ≤ t * (t - (h.τ + h'.τ) / 2) := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hτ'), mul_nonneg h0' (sub_nonneg.mpr hτ)]
  have i3 : (t - h.τ) * (-⟪x.2, h.normal⟫) + (t - h'.τ) * (-⟪x'.2, h'.normal⟫) ≤
      t * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) := by
    nlinarith [mul_nonneg h0 hc, mul_nonneg h0' hc']
  nlinarith [mul_le_mul_of_nonneg_right i1 n1, mul_le_mul_of_nonneg_right i2 n2,
    mul_le_mul_of_nonneg_left i3 hk]

/-! ## `lem:secant-cone` -/

/-- The paper lem:secant-cone, one collision, generalised form with an arbitrary parameter `a₁`
satisfying `0 ≤ a₁`, `a₁ ≤ 1/(4t)` and `a₁ (1 + 2tâ) ≤ â`, where
`â = a + (κ/2)(cos φ + cos φ')`. Hypotheses: two orbits hit the same sphere `S(c, κ⁻¹)` at
times `τ, τ' ≤ t`, `|𝔩(x,x')| ≤ 𝔪(x,x')` and `𝔪(x,x') ≥ a ‖q'-q‖²`. -/
theorem Hit.secant_cone_of_le {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t a a₁ : ℝ} (ht : 0 < t)
    (hτ : h.τ ≤ t) (hτ' : h'.τ ≤ t) (hm : |fl x x'| ≤ fm x x')
    (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x') (ha₁ : 0 ≤ a₁) (ha₁t : 4 * t * a₁ ≤ 1)
    (ha₁a : a₁ * (1 + 2 * t * (a + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫))) ≤
      a + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫)) :
    a₁ * ‖(h'.state t).1 - (h.state t).1‖ ^ 2
      + 3 / 4 * (t - (h.τ + h'.τ) / 2) * ‖(h'.state t).2 - (h.state t).2‖ ^ 2 ≤
      fm (h.state t) (h'.state t) := by
  obtain ⟨k, hk⟩ : ∃ k, k = r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = k * ‖h'.point - h.point‖ ^ 2 := ⟨_, rfl⟩
  have gb := h.secantCone_g_bound hr h' hm
  have mid := h.secantCone_m_identity hr h' hp hp' t
  have dle := h.secantCone_dist_le hr h' hp hp' hτ hτ'
  rw [← hk, ← hg] at gb mid dle
  rw [← hk] at ha₁a
  have eP : (h'.state t).2 - (h.state t).2 = h'.pout - h.pout := rfl
  rw [eP]
  have hc := neg_nonneg.mpr h.inner_normal_nonpos
  have hc' := neg_nonneg.mpr h'.inner_normal_nonpos
  have hk0 : 0 ≤ k := by
    rw [hk]; exact mul_nonneg (div_nonneg (inv_nonneg.mpr hr.le) zero_le_two) (by linarith)
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hτb : 0 ≤ t - (h.τ + h'.τ) / 2 := by linarith
  have hτb0 : 0 ≤ (h.τ + h'.τ) / 2 := by linarith [h.τ_nonneg, h'.τ_nonneg]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖x'.1 - x.1‖ ^ 2 := ⟨_, rfl⟩
  rw [← hQ] at gb dle hcone
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have n1 := sq_nonneg ‖x'.2 - x.2‖
  have n2 := sq_nonneg ‖h'.pout - h.pout‖
  have s1 : 0 ≤ 1 - 2 * t * a₁ := by linarith
  -- subtract `a₁ ×` the distance bound from eq:m-identity
  have step : (1 - 2 * t * a₁) * fm x x' + g - a₁ * Q ≤
      fm (h.state t) (h'.state t) - a₁ * ‖(h'.state t).1 - (h.state t).1‖ ^ 2
        - 3 / 4 * (t - (h.τ + h'.τ) / 2) * ‖h'.pout - h.pout‖ ^ 2 := by
    rw [mid]
    have := mul_le_mul_of_nonneg_left dle ha₁
    nlinarith [mul_nonneg (mul_nonneg s1 hτb0) n1, mul_nonneg hτb n2,
      mul_nonneg (mul_nonneg hτb n2) (by linarith : 0 ≤ 1 - 4 * t * a₁),
      mul_nonneg (by linarith : 0 ≤ 1 - 4 * t * a₁) hg0]
  -- eq:g-bound and `𝔪 ≥ a‖q'-q‖²`
  have fin : 0 ≤ (1 - 2 * t * a₁) * fm x x' + g - a₁ * Q := by
    have e1 := mul_le_mul_of_nonneg_left hcone s1
    have e2 : 0 ≤ 2 * t * a₁ * (k * Q) := by positivity
    have e3 : 0 ≤ (a + k - a₁ * (1 + 2 * t * (a + k))) * Q :=
      mul_nonneg (by linarith) hQ0
    nlinarith
  linarith

/-- The parameter `a₁ = min {â/(1+2tâ), 1/(4t)}` of the paper eq:secant-cone satisfies the
three conditions used in `Hit.secant_cone_of_le`. -/
private lemma secantCone_min_aux {t â : ℝ} (ht : 0 < t) (hâ : 0 ≤ â) :
    0 ≤ min (â / (1 + 2 * t * â)) (1 / (4 * t)) ∧
      4 * t * min (â / (1 + 2 * t * â)) (1 / (4 * t)) ≤ 1 ∧
      min (â / (1 + 2 * t * â)) (1 / (4 * t)) * (1 + 2 * t * â) ≤ â := by
  have hpos : 0 < 1 + 2 * t * â := by positivity
  refine ⟨le_min (by positivity) (by positivity), ?_, ?_⟩
  · have := min_le_right (â / (1 + 2 * t * â)) (1 / (4 * t))
    have e : 4 * t * (1 / (4 * t)) = 1 := by field_simp
    nlinarith
  · have := min_le_left (â / (1 + 2 * t * â)) (1 / (4 * t))
    have e : â / (1 + 2 * t * â) * (1 + 2 * t * â) = â := by field_simp
    nlinarith

/-- **Paper `lem:secant-cone`**, **Paper `eq:secant-cone`**, case of one collision. Two orbits hit the
same sphere `S(c, r)`, `κ = r⁻¹`, at times `τ, τ' ≤ t`; `|𝔩(x,x')| ≤ 𝔪(x,x')` and
`𝔪(x,x') ≥ a‖q'-q‖²` with `a ≥ 0`. Then
`𝔪(Φₜx,Φₜx') ≥ a₁ ‖q'(t)-q(t)‖² + b₁ ‖p'(t)-p(t)‖²` with
`a₁ = min {â/(1+2tâ), 1/(4t)}`, `â = a + (κ/2)(cos φ + cos φ')`, `b₁ = (3/4)(t - τ̄)`. -/
theorem Hit.secant_cone {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t a : ℝ} (ht : 0 < t)
    (hτ : h.τ ≤ t) (hτ' : h'.τ ≤ t) (hm : |fl x x'| ≤ fm x x') (ha : 0 ≤ a)
    (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x') :
    let â := a + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫)
    min (â / (1 + 2 * t * â)) (1 / (4 * t)) * ‖(h'.state t).1 - (h.state t).1‖ ^ 2
      + 3 / 4 * (t - (h.τ + h'.τ) / 2) * ‖(h'.state t).2 - (h.state t).2‖ ^ 2 ≤
      fm (h.state t) (h'.state t) := by
  intro â
  have hâ : 0 ≤ â := by
    have := neg_nonneg.mpr h.inner_normal_nonpos
    have := neg_nonneg.mpr h'.inner_normal_nonpos
    have : 0 ≤ r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) :=
      mul_nonneg (div_nonneg (inv_nonneg.mpr hr.le) zero_le_two) (by linarith)
    show 0 ≤ a + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫)
    linarith
  obtain ⟨m0, m1, m2⟩ := secantCone_min_aux ht hâ
  exact h.secant_cone_of_le hr h' hp hp' ht hτ hτ' hm hcone m0 m1 m2

/-- The paper lem:secant-cone, case of no collision, generalised form with an arbitrary parameter `a₁`
satisfying `a₁ ≤ 1/(4t)` and `a₁ (1 + 2ta) ≤ a`. Neither monotonicity nor unit velocities are
needed. -/
theorem secant_cone_free_of_le {x x' : E × E} {t a a₁ : ℝ} (ht : 0 < t)
    (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x') (ha₁t : 4 * t * a₁ ≤ 1)
    (ha₁a : a₁ * (1 + 2 * t * a) ≤ a) :
    a₁ * ‖(flow0 t x').1 - (flow0 t x).1‖ ^ 2 + 3 / 4 * t * ‖(flow0 t x').2 - (flow0 t x).2‖ ^ 2
      ≤ fm (flow0 t x) (flow0 t x') := by
  rw [fm_flow0]
  have e : (flow0 t x').1 - (flow0 t x).1 = (x'.1 - x.1) + t • (x'.2 - x.2) := by
    simp only [flow0]; module
  -- eq:dist-free
  have free : ‖(x'.1 - x.1) + t • (x'.2 - x.2)‖ ^ 2 =
      ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x' + t ^ 2 * ‖x'.2 - x.2‖ ^ 2 := by
    rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      fm]
    ring
  rw [e, free]
  simp only [flow0]
  have s1 : 0 ≤ 1 - 2 * t * a₁ := by linarith
  have e1 := mul_le_mul_of_nonneg_left hcone s1
  have hQ0 := sq_nonneg ‖x'.1 - x.1‖
  have e3 : 0 ≤ (a - a₁ * (1 + 2 * t * a)) * ‖x'.1 - x.1‖ ^ 2 := mul_nonneg (by linarith) hQ0
  have e4 : 0 ≤ t * (1 - 4 * t * a₁) * ‖x'.2 - x.2‖ ^ 2 :=
    mul_nonneg (mul_nonneg ht.le (by linarith)) (sq_nonneg _)
  nlinarith

/-- **Paper `lem:secant-cone`**, **Paper `eq:secant-cone`**, case of no collision:
`𝔪(Φₜx,Φₜx') ≥ a₁ ‖q'(t)-q(t)‖² + (3/4) t ‖p'(t)-p(t)‖²`, `a₁ = min {a/(1+2ta), 1/(4t)}`. -/
theorem secant_cone_free {x x' : E × E} {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x') :
    min (a / (1 + 2 * t * a)) (1 / (4 * t)) * ‖(flow0 t x').1 - (flow0 t x).1‖ ^ 2
      + 3 / 4 * t * ‖(flow0 t x').2 - (flow0 t x).2‖ ^ 2 ≤ fm (flow0 t x) (flow0 t x') := by
  obtain ⟨_, m1, m2⟩ := secantCone_min_aux ht ha
  exact secant_cone_free_of_le ht hcone m1 m2

/-! ## `lem:cones-matrices` -/

/-- If `X` is symmetric and `0 ≤ X ≤ s Id` (as quadratic forms), then `X² ≤ s X`, i.e.
`‖X v‖² ≤ s ⟪X v, v⟫`. Proof: with `Y = s Id - X`, `s ⟪Xv, Yv⟫ = ⟪Y(Xv), Xv⟫ + ⟪X(Yv), Yv⟫`. -/
private lemma conesMatrices_sq_le {X : E →ₗ[ℝ] E} (hX : X.IsSymmetric) {s : ℝ}
    (h0 : ∀ v, 0 ≤ ⟪X v, v⟫) (h1 : ∀ v, ⟪X v, v⟫ ≤ s * ‖v‖ ^ 2) (v : E) :
    ‖X v‖ ^ 2 ≤ s * ⟪X v, v⟫ := by
  obtain ⟨u, hu⟩ : ∃ u, u = X v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s • v - u := ⟨_, rfl⟩
  have hXu : ⟪X u, v⟫ = ‖u‖ ^ 2 := by rw [hX, ← hu, real_inner_self_eq_norm_sq]
  have hXw : X w = s • u - X u := by rw [hw, map_sub, map_smul, hu]
  have k1 := h1 u
  have k2 := h0 w
  rw [hXw, hw] at k2
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hXu] at k2
  rw [← hu]
  -- `k1 + k2`: `s (s ⟪u,v⟫ - ‖u‖²) ≥ 0`
  have key : 0 ≤ s * (s * ⟪u, v⟫ - ‖u‖ ^ 2) := by
    nlinarith
  rcases lt_trichotomy s 0 with hs | hs | hs
  · -- `s < 0`: then `0 ≤ ⟪Xv,v⟫ ≤ s‖v‖²` forces `v = 0`
    have a1 := h0 v
    have a2 := h1 v
    rw [← hu] at a1 a2
    have : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
    have hv : v = 0 := by simpa using this
    rw [hu, hv, map_zero, norm_zero, inner_zero_left]; simp
  · -- `s = 0`: `⟪X w, w⟫ = 0` for all `w`, hence `X v = 0` (polarisation)
    subst hs
    have a0 : ⟪u, v⟫ = 0 := le_antisymm (by simpa [hu] using h1 v) (by simpa [hu] using h0 v)
    have b0 : ⟪X u, u⟫ = 0 := le_antisymm (by simpa using h1 u) (h0 u)
    have c0 : ⟪X (v + u), v + u⟫ = 0 :=
      le_antisymm (by simpa using h1 (v + u)) (h0 (v + u))
    rw [map_add, ← hu] at c0
    simp only [inner_add_left, inner_add_right, a0, b0, hXu] at c0
    rw [real_inner_self_eq_norm_sq] at c0
    nlinarith [sq_nonneg ‖u‖]
  · have := (mul_nonneg_iff_of_pos_left hs).mp key
    linarith

/-- Upper/lower root form of the paper lem:cones-matrices: if `b(ℓ₋+ℓ₊) = 1`, `bℓ₋ℓ₊ = a`,
`ℓ₋ ≤ ℓ₊`, `b ≥ 0`, then for a symmetric `B`:
`a‖v‖² + b‖Bv‖² ≤ ⟪v,Bv⟫ ∀v ↔ ℓ₋‖v‖² ≤ ⟪Bv,v⟫ ≤ ℓ₊‖v‖² ∀v`. -/
private lemma conesMatrices_roots {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) {a b l m : ℝ}
    (hb : 0 ≤ b) (hsum : b * (l + m) = 1) (hprod : b * (l * m) = a) (hlm : l ≤ m) :
    (∀ v, a * ‖v‖ ^ 2 + b * ‖B v‖ ^ 2 ≤ ⟪v, B v⟫) ↔
      ∀ v, l * ‖v‖ ^ 2 ≤ ⟪B v, v⟫ ∧ ⟪B v, v⟫ ≤ m * ‖v‖ ^ 2 := by
  constructor
  · -- Cauchy–Schwarz: `⟪Bv,v⟫² ≤ ‖v‖²‖Bv‖²`, so `b x² - N x + a N² ≤ 0`
    intro H v
    have hv := H v
    rw [real_inner_comm] at hv
    obtain ⟨xx, hxx⟩ : ∃ xx, xx = ⟪B v, v⟫ := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = ‖v‖ ^ 2 := ⟨_, rfl⟩
    have cs : xx ^ 2 ≤ N * ‖B v‖ ^ 2 := by
      have := abs_real_inner_le_norm (B v) v
      rw [hxx, hN, ← sq_abs]
      have h2 : |⟪B v, v⟫| ^ 2 ≤ (‖B v‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith
    rw [← hxx, ← hN] at hv
    have hN0 : 0 ≤ N := by rw [hN]; positivity
    have q : b * (xx - l * N) * (xx - m * N) ≤ 0 := by
      have e : b * (xx - l * N) * (xx - m * N) = b * xx ^ 2 - b * (l + m) * N * xx
          + b * (l * m) * N ^ 2 := by ring
      rw [e, hsum, hprod]
      nlinarith [mul_le_mul_of_nonneg_left cs hb, mul_le_mul_of_nonneg_left hv hN0]
    have hmN : l * N ≤ m * N := mul_le_mul_of_nonneg_right hlm hN0
    have hb' : 0 < b := by
      rcases hb.eq_or_lt with h | h
      · rw [← h] at hsum; simp at hsum
      · exact h
    have q' : (xx - l * N) * (xx - m * N) ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_pos hb' hc]
    rw [← hxx, ← hN]
    constructor
    · by_contra hc; push Not at hc; nlinarith [mul_pos (by linarith : 0 < l * N - xx)
        (by linarith : 0 < m * N - xx)]
    · by_contra hc; push Not at hc; nlinarith [mul_pos (by linarith : 0 < xx - l * N)
        (by linarith : 0 < xx - m * N)]
  · -- `⟪v,Bv⟫ - a‖v‖² - b‖Bv‖² = b(s⟪Xv,v⟫ - ‖Xv‖²)`, `X = B - ℓ₋ Id`, `s = ℓ₊ - ℓ₋`
    intro H v
    let X : E →ₗ[ℝ] E := B - l • LinearMap.id
    have hXv : ∀ w, X w = B w - l • w := fun w => rfl
    have hX : X.IsSymmetric := by
      intro w z
      rw [hXv, hXv, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hB w z]
    have h0 : ∀ w, 0 ≤ ⟪X w, w⟫ := by
      intro w
      rw [hXv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [(H w).1]
    have h1 : ∀ w, ⟪X w, w⟫ ≤ (m - l) * ‖w‖ ^ 2 := by
      intro w
      rw [hXv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [(H w).2]
    have key := conesMatrices_sq_le hX h0 h1 v
    rw [hXv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      @norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      at key
    have k := mul_le_mul_of_nonneg_left key hb
    have e1 : b * ((m - l) * (⟪B v, v⟫ - l * ‖v‖ ^ 2)) - b * (-2 * (l * ⟪B v, v⟫)
        + l ^ 2 * ‖v‖ ^ 2) = ⟪B v, v⟫ - a * ‖v‖ ^ 2 := by
      linear_combination ⟪B v, v⟫ * hsum - ‖v‖ ^ 2 * hprod
    rw [real_inner_comm]
    linarith

/-- **Paper `lem:cones-matrices`**, **Paper `eq:Bbound`**, case `b > 0`. `E` stands for `p^⊥` and `B`
for the restriction of `B` to `p^⊥` (symmetric). The Lagrangian space `{(v, Bv)}` lies in the cone
`𝒞_{a,b} = {⟪δq,δp⟫ ≥ a‖δq‖² + b‖δp‖²}` iff
`(1-√(1-4ab))/(2b) Id ≤ B ≤ (1+√(1-4ab))/(2b) Id`. Extra hypothesis `4ab ≤ 1` (see the
remark after `eq:cone_def`). -/
theorem cones_matrices {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) {a b : ℝ} (hb : 0 < b)
    (hab : 4 * a * b ≤ 1) :
    (∀ v, a * ‖v‖ ^ 2 + b * ‖B v‖ ^ 2 ≤ ⟪v, B v⟫) ↔
      ∀ v, (1 - √(1 - 4 * a * b)) / (2 * b) * ‖v‖ ^ 2 ≤ ⟪B v, v⟫ ∧
        ⟪B v, v⟫ ≤ (1 + √(1 - 4 * a * b)) / (2 * b) * ‖v‖ ^ 2 := by
  have hS := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * a * b)
  have hS0 := Real.sqrt_nonneg (1 - 4 * a * b)
  obtain ⟨S, hSd⟩ : ∃ S, S = √(1 - 4 * a * b) := ⟨_, rfl⟩
  rw [← hSd] at hS hS0 ⊢
  apply conesMatrices_roots hB hb.le
  · field_simp; ring
  · rw [show b * ((1 - S) / (2 * b) * ((1 + S) / (2 * b))) = (1 - S ^ 2) / (4 * b) by
      field_simp; ring, hS]
    field_simp; ring
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith

/-- **Paper `lem:cones-matrices`**, case `b = 0`: `{(v, Bv)} ⊂ 𝒞_{a,0}` iff `B ≥ a Id`
(no symmetry needed). -/
theorem cones_matrices_b_zero (B : E →ₗ[ℝ] E) (a : ℝ) :
    (∀ v, a * ‖v‖ ^ 2 + 0 * ‖B v‖ ^ 2 ≤ ⟪v, B v⟫) ↔ ∀ v, a * ‖v‖ ^ 2 ≤ ⟪B v, v⟫ := by
  simp only [zero_mul, add_zero, real_inner_comm (B _)]

end Billiard3D

end
