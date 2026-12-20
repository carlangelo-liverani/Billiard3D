module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar

/-!
# Unstable surfaces and local cones (Paper, §3.3)

A phase point is a pair `x = (q, p)`. Everything is stated in an arbitrary real inner product
space `E` (the paper uses `E = ℝ³`).

The motion near one obstacle (a sphere of centre `c` and radius `r = κ⁻¹`) is described by
`Hit c r x`: the orbit of `x` hits the sphere at time `τ ≥ 0`, with incoming velocity, and is
reflected. `Hit.state h t` is the state at time `t ≥ τ`, assuming no other collision in `[0,t]`.
Two orbits have the same itinerary with one collision when they hit the same sphere.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Paper `eq:secant-ml`** `𝔪(x,x') = ⟪q'-q, p'-p⟫`. -/
def fm (x x' : E × E) : ℝ := ⟪x'.1 - x.1, x'.2 - x.2⟫

/-- **Paper `eq:secant-ml`** `𝔩(x,x') = ⟪q'-q, p'+p⟫`. -/
def fl (x x' : E × E) : ℝ := ⟪x'.1 - x.1, x'.2 + x.2⟫

/-- **Paper `def:monotone`** A set of phase points is monotone if `|𝔩| ≤ 𝔪` on each pair. -/
def IsMonotoneSet (W : Set (E × E)) : Prop := ∀ x ∈ W, ∀ x' ∈ W, |fl x x'| ≤ fm x x'

/-- **Paper `def:local-cone`** The local cone condition with parameters `(a, b)`. -/
def LocalCone (a b : ℝ) (W : Set (E × E)) : Prop :=
  IsMonotoneSet W ∧ ∀ x ∈ W, ∀ x' ∈ W, a * ‖x'.1 - x.1‖ ^ 2 + b * ‖x'.2 - x.2‖ ^ 2 ≤ fm x x'

/-- The remark after `def:monotone`: `|𝔩| ≤ 𝔪` iff `⟪q'-q,p⟫ ≤ 0 ≤ ⟪q'-q,p'⟫`. -/
lemma abs_fl_le_fm_iff (x x' : E × E) :
    |fl x x'| ≤ fm x x' ↔ ⟪x'.1 - x.1, x.2⟫ ≤ 0 ∧ 0 ≤ ⟪x'.1 - x.1, x'.2⟫ := by
  unfold fl fm
  rw [inner_add_right, inner_sub_right, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-! ## Free flight -/

/-- Free flight for time `t`. -/
def flow0 (t : ℝ) (x : E × E) : E × E := (x.1 + t • x.2, x.2)

/-- **Paper `eq:no-collision-global-cones`** (first identity). -/
lemma fm_flow0 (t : ℝ) (x x' : E × E) :
    fm (flow0 t x) (flow0 t x') = fm x x' + t * ‖x'.2 - x.2‖ ^ 2 := by
  have h : x'.1 + t • x'.2 - (x.1 + t • x.2) = (x'.1 - x.1) + t • (x'.2 - x.2) := by
    rw [smul_sub]; abel
  simp only [fm, flow0]
  rw [h, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **Paper `eq:no-collision-global-cones`** (second identity), for unit velocities. -/
lemma fl_flow0 (t : ℝ) (x x' : E × E) (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) :
    fl (flow0 t x) (flow0 t x') = fl x x' := by
  have h : x'.1 + t • x'.2 - (x.1 + t • x.2) = (x'.1 - x.1) + t • (x'.2 - x.2) := by
    rw [smul_sub]; abel
  have h2 : ⟪x'.2 - x.2, x'.2 + x.2⟫ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hp, hp', real_inner_comm x.2 x'.2]
    ring
  simp only [fl, flow0]
  rw [h, inner_add_left, real_inner_smul_left, h2, mul_zero, add_zero]

/-! ## Spheres -/

/-- Convexity of a spherical obstacle, in the exact form used in the paper (proof of
`lem:secant-cone`): for `a, b` on the sphere `S(c,r)` and `n(a) = (a-c)/r`,
`⟪b - a, n(a)⟫ = -‖b - a‖² / (2r)`. -/
lemma inner_sub_normal_sphere {a b c : E} {r : ℝ} (hr : 0 < r) (ha : ‖a - c‖ = r)
    (hb : ‖b - c‖ = r) : ⟪b - a, r⁻¹ • (a - c)⟫ = -(‖b - a‖ ^ 2 / (2 * r)) := by
  have e : b - a = (b - c) - (a - c) := by abel
  have hn : ‖b - a‖ ^ 2 = 2 * r ^ 2 - 2 * ⟪b - c, a - c⟫ := by
    rw [e, @norm_sub_sq_real, ha, hb]; ring
  rw [real_inner_smul_right, e, inner_sub_left, real_inner_self_eq_norm_sq, ha, ← e, hn]
  field_simp
  ring

/-- One collision with the sphere `S(c,r)`: the orbit of `x = (q,p)` reaches the sphere at time
`τ ≥ 0`, with incoming velocity `⟪p, n⟫ ≤ 0`, where `n` is the normal pointing out of the
obstacle (into the billiard table). -/
structure Hit (c : E) (r : ℝ) (x : E × E) where
  τ : ℝ
  τ_nonneg : 0 ≤ τ
  on_sphere : ‖x.1 + τ • x.2 - c‖ = r
  incoming : ⟪x.2, r⁻¹ • (x.1 + τ • x.2 - c)⟫ ≤ 0

namespace Hit

variable {c : E} {r : ℝ} {x : E × E} (h : Hit c r x)

/-- The collision point `q₋ = q + τ p`. -/
def point : E := x.1 + h.τ • x.2

/-- The unit normal `n(q₋)`. -/
def normal : E := r⁻¹ • (h.point - c)

/-- The outgoing velocity `p₊ = p - 2⟪p,n⟫ n = p + 2 cos φ n`. -/
def pout : E := x.2 - (2 * ⟪x.2, h.normal⟫) • h.normal

/-- The state at time `t ≥ τ`, when there is no other collision in `[0, t]`
(Paper `eq:flow-one-coll`). -/
def state (t : ℝ) : E × E := (h.point + (t - h.τ) • h.pout, h.pout)

lemma norm_normal (hr : 0 < r) : ‖h.normal‖ = 1 := by
  rw [normal, point, norm_smul, h.on_sphere, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_cancel₀ hr.ne']

lemma inner_normal_nonpos : ⟪x.2, h.normal⟫ ≤ 0 := h.incoming

lemma norm_pout (hr : 0 < r) (hp : ‖x.2‖ = 1) : ‖h.pout‖ = 1 := by
  have hn := h.norm_normal hr
  have : ‖h.pout‖ ^ 2 = 1 := by
    rw [pout, @norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, hn, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  nlinarith [norm_nonneg h.pout]

end Hit

/-- Convexity, in the form `⟪q₋' - q₋, n(q₋)⟫ ≤ 0` for two hits of the same sphere. -/
lemma Hit.inner_point_sub_normal_nonpos {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E}
    (h : Hit c r x) (h' : Hit c r x') : ⟪h'.point - h.point, h.normal⟫ ≤ 0 := by
  have e := inner_sub_normal_sphere hr h.on_sphere h'.on_sphere
  show ⟪(x'.1 + h'.τ • x'.2) - (x.1 + h.τ • x.2), r⁻¹ • ((x.1 + h.τ • x.2) - c)⟫ ≤ 0
  rw [e]
  have : 0 ≤ ‖(x'.1 + h'.τ • x'.2) - (x.1 + h.τ • x.2)‖ ^ 2 / (2 * r) := by positivity
  linarith

/-- The core inequality of **Paper `lem:monotone-inv` (partial)**:
`⟪q'(t) - q(t), p(t)⟫ ≤ ⟪q' - q, p⟫` for two orbits hitting the same sphere before `t`. -/
lemma Hit.inner_state_le {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t : ℝ} (ht' : h'.τ ≤ t) :
    ⟪(h'.state t).1 - (h.state t).1, (h.state t).2⟫ ≤ ⟪x'.1 - x.1, x.2⟫ := by
  obtain ⟨d, hd⟩ : ∃ d, d = h'.point - h.point := ⟨_, rfl⟩
  have hP : ‖h.pout‖ = 1 := h.norm_pout hr hp
  have hP' : ‖h'.pout‖ = 1 := h'.norm_pout hr hp'
  -- ⟪p'(t), p(t)⟫ ≤ 1 and ⟪p', p⟫ ≤ 1
  have c1 : ⟪h'.pout, h.pout⟫ ≤ 1 := by
    have := real_inner_le_norm h'.pout h.pout; rw [hP, hP'] at this; linarith
  have c2 : ⟪x'.2, x.2⟫ ≤ 1 := by
    have := real_inner_le_norm x'.2 x.2; rw [hp, hp'] at this; linarith
  -- step 1: ⟪q'(t)-q(t), p(t)⟫ = ⟪d, p(t)⟫ + (t-τ')⟪p'(t),p(t)⟫ - (t-τ)
  have s1 : ⟪(h'.state t).1 - (h.state t).1, (h.state t).2⟫
      = ⟪d, h.pout⟫ + (t - h'.τ) * ⟪h'.pout, h.pout⟫ - (t - h.τ) := by
    have e : (h'.state t).1 - (h.state t).1 = d + ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout) := by
      simp only [Hit.state, hd]; abel
    rw [e]
    simp only [Hit.state, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hP]
    ring
  -- step 2: ⟪d, p(t)⟫ ≤ ⟪d, p⟫ (convexity and incoming velocity)
  have s2 : ⟪d, h.pout⟫ ≤ ⟪d, x.2⟫ := by
    have hc := h.inner_point_sub_normal_nonpos hr h'
    rw [← hd] at hc
    have hi := h.inner_normal_nonpos
    simp only [Hit.pout, inner_sub_right, real_inner_smul_right]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hi hc]
  -- step 3: ⟪d, p⟫ = ⟪q'-q, p⟫ + τ'⟪p',p⟫ - τ
  have s3 : ⟪d, x.2⟫ = ⟪x'.1 - x.1, x.2⟫ + h'.τ * ⟪x'.2, x.2⟫ - h.τ := by
    have e : d = (x'.1 - x.1) + (h'.τ • x'.2 - h.τ • x.2) := by
      simp only [hd, Hit.point]; abel
    rw [e]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
    ring
  rw [s1]
  nlinarith [h.τ_nonneg, h'.τ_nonneg, mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left c2 h'.τ_nonneg]

/-- **Paper `lem:monotone-inv` (partial)**, the case of one collision: if two orbits hit the same sphere before
time `t` and `|𝔩| ≤ 𝔪` at time 0, then `|𝔩| ≤ 𝔪` at time `t`. -/
theorem Hit.monotone_inv {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t : ℝ} (ht : h.τ ≤ t)
    (ht' : h'.τ ≤ t) (hm : |fl x x'| ≤ fm x x') :
    |fl (h.state t) (h'.state t)| ≤ fm (h.state t) (h'.state t) := by
  rw [abs_fl_le_fm_iff] at hm ⊢
  have a := h.inner_state_le hr h' hp hp' ht'
  have b := h'.inner_state_le hr h hp' hp ht
  have e1 : (h.state t).1 - (h'.state t).1 = -((h'.state t).1 - (h.state t).1) := by abel
  have e2 : x.1 - x'.1 = -(x'.1 - x.1) := by abel
  rw [e1, e2, inner_neg_left, inner_neg_left] at b
  exact ⟨a.trans hm.1, by linarith [hm.2]⟩

/-- **Paper `lem:secant`** (with the quantitative gain): for two orbits hitting the same sphere,
`𝔪(Φₜx, Φₜx') - 𝔪(x,x') ≥ (2t - τ - τ')/2 ‖p'(t) - p(t)‖²`. -/
theorem Hit.secant {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) (t : ℝ) :
    (2 * t - h.τ - h'.τ) / 2 * ‖h'.pout - h.pout‖ ^ 2 ≤
      fm (h.state t) (h'.state t) - fm x x' := by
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
    have e : (h'.state t).1 - (h.state t).1 = d + ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout) := by
      simp only [Hit.state, hd]; abel
    simp only [fm]
    rw [e, nP]
    simp only [Hit.state, inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hP, hP', real_inner_comm h'.pout h.pout]
    ring
  -- eq:m-collision, with the two convexity terms dropped
  have coll : ⟪d, x'.2 - x.2⟫ ≤ ⟪d, h'.pout - h.pout⟫ := by
    have hc := h.inner_point_sub_normal_nonpos hr h'
    have hc' := h'.inner_point_sub_normal_nonpos hr h
    have hi := h.inner_normal_nonpos
    have hi' := h'.inner_normal_nonpos
    have ed : h.point - h'.point = -d := by rw [hd]; abel
    rw [ed, inner_neg_left] at hc'
    rw [← hd] at hc
    simp only [Hit.pout, inner_sub_right, real_inner_smul_right]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hi hc,
      mul_nonneg_of_nonpos_of_nonpos hi' (by linarith : -⟪d, h'.normal⟫ ≤ 0)]
  -- eq:m-before
  have before : ⟪d, x'.2 - x.2⟫ = fm x x' + (h.τ + h'.τ) / 2 * ‖x'.2 - x.2‖ ^ 2 := by
    have e : d = (x'.1 - x.1) + (h'.τ • x'.2 - h.τ • x.2) := by
      simp only [hd, Hit.point]; abel
    simp only [fm]
    rw [e, np]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hp, hp', real_inner_comm x'.2 x.2]
    ring
  have hpos : 0 ≤ (h.τ + h'.τ) / 2 * ‖x'.2 - x.2‖ ^ 2 := by
    exact mul_nonneg (by linarith [h.τ_nonneg, h'.τ_nonneg]) (sq_nonneg _)
  linarith

end Billiard3D

end
