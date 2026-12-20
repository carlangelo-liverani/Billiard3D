module

public import Billiard3D.Setting.FlowDerivative
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Tangencies (Paper, `sec:tang`), at the level of points

One sphere `S(c,r)`, `r = κ⁻¹`, and points `y = (q,p)` with `‖p‖ = 1`. The paper puts the origin at the
centre `c`; here `q - c` is written for the paper's `q`. The points of a standard pair enter only through
`‖p - p'‖ ≤ C₁ ‖q - q'‖` (Paper `lem:C2bound`) and `‖q - c‖ ≤ R`.

`tanH` is the paper's `h` (`eq:hdef`), `tanCos` and `tanTau` are `cos φ` and `τ` of `eq:tau-explicit`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟪q, p⟫`, with the origin of `q` at the centre `c` of the sphere. -/
def tanS (c : E) (y : E × E) : ℝ := ⟪y.1 - c, y.2⟫

/-- `q_⊥ = q - ⟪q,p⟫ p`, with the origin of `q` at the centre `c` of the sphere. -/
def tanPerp (c : E) (y : E × E) : E := (y.1 - c) - tanS c y • y.2

/-- **Paper `eq:hdef`** `h = ‖q_⊥‖² - κ⁻²`, `κ⁻¹ = r`. -/
def tanH (c : E) (r : ℝ) (y : E × E) : ℝ := ‖tanPerp c y‖ ^ 2 - r ^ 2

/-- `cos φ = κ √(-h)` (Paper `eq:tau-explicit`; it is `-⟪p,n⟫` at the collision, see
`Hit.tau_explicit`). -/
def tanCos (c : E) (r : ℝ) (y : E × E) : ℝ := r⁻¹ * √(-tanH c r y)

/-- `τ = -⟪q,p⟫ - κ⁻¹ cos φ` (Paper `eq:tau-explicit`; it is the collision time, see
`Hit.tau_explicit`). -/
def tanTau (c : E) (r : ℝ) (y : E × E) : ℝ := -tanS c y - r * tanCos c r y

/-- `q₋ = q + τ p` (Paper `eq:tau-explicit`). -/
def tanPoint (c : E) (r : ℝ) (y : E × E) : E := y.1 + tanTau c r y • y.2

section Algebra

variable {c : E} {r : ℝ} {y : E × E}

lemma norm_tanPerp_sq (hp : ‖y.2‖ = 1) : ‖tanPerp c y‖ ^ 2 = ‖y.1 - c‖ ^ 2 - tanS c y ^ 2 := by
  rw [tanPerp, @norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one,
    sq_abs, ← tanS]
  ring

/-- `h = ‖q‖² - ⟪q,p⟫² - κ⁻²` (proof of Paper `lem:singularity`). -/
lemma tanH_eq (hp : ‖y.2‖ = 1) : tanH c r y = ‖y.1 - c‖ ^ 2 - tanS c y ^ 2 - r ^ 2 := by
  rw [tanH, norm_tanPerp_sq hp]

/-- The discriminant of the collision equation (`FlowDerivative.lean`) is `-h`. -/
lemma colDisc_eq_neg_tanH (hp : ‖y.2‖ = 1) : colDisc c r y = -tanH c r y := by
  rw [colDisc, tanH_eq hp, hp, tanS]; ring

lemma mul_tanCos (hr : 0 < r) : r * tanCos c r y = √(-tanH c r y) := by
  rw [tanCos, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma tanCos_nonneg (hr : 0 < r) : 0 ≤ tanCos c r y := by unfold tanCos; positivity

/-- `tanTau` is the explicit collision time `colTime` of `FlowDerivative.lean`. -/
lemma colTime_eq_tanTau (hr : 0 < r) (hp : ‖y.2‖ = 1) : colTime c r y = tanTau c r y := by
  rw [colTime, tanTau, mul_tanCos hr, colDisc_eq_neg_tanH hp, hp, tanS]; ring

lemma colPoint_eq_tanPoint (hr : 0 < r) (hp : ‖y.2‖ = 1) : colPoint c r y = tanPoint c r y := by
  rw [colPoint, tanPoint, colTime_eq_tanTau hr hp]

/-- The distance from the centre along the line: `‖q + s p‖² - κ⁻² = h + (s + ⟪q,p⟫)²`. -/
lemma norm_line_sq (hp : ‖y.2‖ = 1) (s : ℝ) :
    ‖y.1 + s • y.2 - c‖ ^ 2 - r ^ 2 = tanH c r y + (s + tanS c y) ^ 2 := by
  have e : y.1 + s • y.2 - c = (y.1 - c) + s • y.2 := by abel
  rw [e, @norm_add_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one,
    sq_abs, tanH_eq hp, ← tanS]
  ring

/-- `‖q_⊥‖` is the distance between the line `q + ℝ p` and the centre, and it is attained at the
time `-⟪q,p⟫` (remark after Paper `eq:hdef`). -/
theorem norm_tanPerp_le (hp : ‖y.2‖ = 1) :
    ‖y.1 + (-tanS c y) • y.2 - c‖ = ‖tanPerp c y‖ ∧
      ∀ s : ℝ, ‖tanPerp c y‖ ≤ ‖y.1 + s • y.2 - c‖ := by
  refine ⟨by congr 1; rw [tanPerp]; module, fun s => ?_⟩
  have := norm_line_sq (c := c) (r := 0) hp s
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [tanH] at this
  nlinarith [sq_nonneg (s + tanS c y)]

/-- The remark after Paper `eq:hdef`: the line `q + ℝ p` enters the open ball of radius
`r = κ⁻¹` iff `h < 0`; it is tangent to the sphere (it touches the closed ball in exactly one
point, on the sphere) iff `h = 0`; it misses the closed ball iff `h > 0`. -/
theorem line_ball (hr : 0 < r) (hp : ‖y.2‖ = 1) :
    ((∃ s : ℝ, ‖y.1 + s • y.2 - c‖ < r) ↔ tanH c r y < 0) ∧
    ((∃! s : ℝ, ‖y.1 + s • y.2 - c‖ ≤ r) ↔ tanH c r y = 0) ∧
    ((∀ s : ℝ, r < ‖y.1 + s • y.2 - c‖) ↔ 0 < tanH c r y) := by
  have key := norm_line_sq (c := c) (r := r) hp
  have hlt : ∀ s : ℝ, ‖y.1 + s • y.2 - c‖ < r ↔ tanH c r y + (s + tanS c y) ^ 2 < 0 := by
    intro s; rw [← key, sub_neg]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
  have hle : ∀ s : ℝ, ‖y.1 + s • y.2 - c‖ ≤ r ↔ tanH c r y + (s + tanS c y) ^ 2 ≤ 0 := by
    intro s; rw [← key, sub_nonpos]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).symm
  refine ⟨⟨?_, fun h => ⟨-tanS c y, (hlt _).2 (by simpa using h)⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩
    have := (hlt s).1 hs
    nlinarith [sq_nonneg (s + tanS c y)]
  · rintro ⟨s, hs, hu⟩
    have h0 := (hle s).1 hs
    by_contra hne
    have hneg : tanH c r y < 0 := lt_of_le_of_ne (by nlinarith [sq_nonneg (s + tanS c y)]) hne
    have hsq : √(-tanH c r y) ^ 2 = -tanH c r y := Real.sq_sqrt (by linarith)
    have hpos : 0 < √(-tanH c r y) := Real.sqrt_pos.2 (by linarith)
    have a1 := hu (-tanS c y + √(-tanH c r y)) ((hle _).2 (by ring_nf; rw [hsq]; linarith))
    have a2 := hu (-tanS c y - √(-tanH c r y)) ((hle _).2 (by ring_nf; rw [hsq]; linarith))
    linarith
  · intro h
    refine ⟨-tanS c y, (hle _).2 (by rw [h]; simp), fun s hs => ?_⟩
    have h0 := (hle s).1 hs
    rw [h, zero_add] at h0
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
    linarith
  · intro h
    have := h (-tanS c y)
    rw [← not_le, hle, not_le] at this
    simpa using this
  · intro h s
    rw [← not_le, hle, not_le]
    nlinarith [sq_nonneg (s + tanS c y)]

/-- If `h < 0`, the line `q + s p` is outside the closed ball for `s < τ`, on the sphere at `τ` and
inside the open ball for `τ < s < τ + 2 κ⁻¹ cos φ`: `τ` is the entry time. -/
theorem entry_time (hr : 0 < r) (hp : ‖y.2‖ = 1) (hh : tanH c r y < 0) :
    (∀ s < tanTau c r y, r < ‖y.1 + s • y.2 - c‖) ∧ ‖tanPoint c r y - c‖ = r ∧
      ∀ s, tanTau c r y < s → s < tanTau c r y + 2 * (r * tanCos c r y) →
        ‖y.1 + s • y.2 - c‖ < r := by
  have key := norm_line_sq (c := c) (r := r) hp
  have hsq : √(-tanH c r y) ^ 2 = -tanH c r y := Real.sq_sqrt (by linarith)
  have hpos : 0 < √(-tanH c r y) := Real.sqrt_pos.2 (by linarith)
  simp only [tanPoint, tanTau, mul_tanCos hr]
  refine ⟨fun s hs => ?_, ?_, fun s h1 h2 => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have := key s
    nlinarith
  · refine (sq_eq_sq₀ (norm_nonneg _) hr.le).1 ?_
    have := key (-tanS c y - √(-tanH c r y))
    ring_nf at this ⊢
    rw [hsq] at this
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    have := key s
    nlinarith

end Algebra

/-! ## Relation with `Hit` -/

section HitRel

variable {c : E} {r : ℝ} {x : E × E}

/-- **Paper `eq:tau-explicit`** At a collision (tangent or not) with the sphere `S(c,r)`, `r = κ⁻¹`:
`cos φ = -⟪p, n⟫ = κ √(-h)`, `τ = -⟪q,p⟫ - κ⁻¹ cos φ` and `q₋ = q + τ p`. -/
theorem Hit.tau_explicit (h : Hit c r x) (hr : 0 < r) (hp : ‖x.2‖ = 1) :
    -⟪x.2, h.normal⟫ = tanCos c r x ∧ h.τ = tanTau c r x ∧ h.point = tanPoint c r x := by
  have hp0 : x.2 ≠ 0 := by rintro h0; rw [h0, norm_zero] at hp; exact zero_ne_one hp
  have hτ : h.τ = tanTau c r x := (h.τ_eq_colTime hr hp0).trans (colTime_eq_tanTau hr hp)
  refine ⟨?_, hτ, by rw [Hit.point, tanPoint, hτ]⟩
  have hneg : r * ⟪x.2, h.normal⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hr.le h.inner_normal_nonpos
  rw [tanCos, ← colDisc_eq_neg_tanH hp, h.colDisc_eq hr, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
  field_simp

/-- At a collision `h = -(κ⁻¹ cos φ)²`. -/
lemma Hit.tanH_eq (h : Hit c r x) (hr : 0 < r) (hp : ‖x.2‖ = 1) :
    tanH c r x = -(r * ⟪x.2, h.normal⟫) ^ 2 := by
  rw [← h.colDisc_eq hr, colDisc_eq_neg_tanH hp, neg_neg]

/-- The collision is tangent (`cos φ = 0`) iff `h = 0`, and not tangent iff `h < 0`. -/
theorem Hit.tangent_iff (h : Hit c r x) (hr : 0 < r) (hp : ‖x.2‖ = 1) :
    (⟪x.2, h.normal⟫ = 0 ↔ tanH c r x = 0) ∧ (⟪x.2, h.normal⟫ < 0 ↔ tanH c r x < 0) := by
  have e := h.tanH_eq hr hp
  have h0 : ⟪x.2, h.normal⟫ = 0 ↔ tanH c r x = 0 := by rw [e]; simp [hr.ne']
  refine ⟨h0, ?_⟩
  have h1 : tanH c r x ≤ 0 := by rw [e]; nlinarith [sq_nonneg (r * ⟪x.2, h.normal⟫)]
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, Ne, h0]
  exact ⟨fun a => ⟨h1, a.2⟩, fun a => ⟨h.inner_normal_nonpos, a.2⟩⟩

/-- A point outside the obstacle collides with it in the future (possibly tangentially) iff `h ≤ 0`
and `⟪q,p⟫ ≤ 0`. (Paper, after `eq:hdef`, mentions only the sign of `h`: the condition
`⟪q,p⟫ ≤ 0`, the obstacle lies ahead, is needed.) -/
theorem nonempty_hit_iff (hr : 0 < r) (hp : ‖x.2‖ = 1) (hq : r ≤ ‖x.1 - c‖) :
    Nonempty (Hit c r x) ↔ tanH c r x ≤ 0 ∧ tanS c x ≤ 0 := by
  constructor
  · rintro ⟨h⟩
    refine ⟨by rw [h.tanH_eq hr hp]; nlinarith [sq_nonneg (r * ⟪x.2, h.normal⟫)], ?_⟩
    have h2 := (h.tau_explicit hr hp).2.1
    rw [tanTau] at h2
    nlinarith [h.τ_nonneg, mul_nonneg hr.le (tanCos_nonneg (c := c) (y := x) hr)]
  · rintro ⟨hh, hs⟩
    have hsq : √(-tanH c r x) ^ 2 = -tanH c r x := Real.sq_sqrt (by linarith)
    have hτ : tanTau c r x = -tanS c x - √(-tanH c r x) := by rw [tanTau, mul_tanCos hr]
    have key := norm_line_sq (c := c) (r := r) hp (tanTau c r x)
    refine ⟨⟨tanTau c r x, ?_, ?_, ?_⟩⟩
    · rw [hτ, sub_nonneg]
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      rw [Billiard3D.tanH_eq hp]
      nlinarith
    · refine (sq_eq_sq₀ (norm_nonneg _) hr.le).1 ?_
      rw [hτ] at key ⊢
      ring_nf at key ⊢
      rw [hsq] at key
      linarith
    · have e : x.1 + tanTau c r x • x.2 - c = (x.1 - c) + tanTau c r x • x.2 := by abel
      rw [e, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp, real_inner_comm, ← tanS, hτ]
      have : 0 ≤ r⁻¹ * √(-tanH c r x) := by positivity
      linarith

/-- Paper, before `eq:h-lip`: `‖q‖ ≤ κ⁻¹ + τ_max + 2δ` on `D`, because some point `x` of the pair
reaches the obstacle within time `τ_max` and the points of the pair are at distance `≤ 2δ`. -/
lemma Hit.norm_sub_le (h : Hit c r x) (hp : ‖x.2‖ = 1) {T d : ℝ} (hT : h.τ ≤ T) {q : E}
    (hq : ‖q - x.1‖ ≤ d) : ‖q - c‖ ≤ r + T + d := by
  have e : q - c = (q - x.1) + ((x.1 + h.τ • x.2 - c) - h.τ • x.2) := by abel
  have h1 : ‖h.τ • x.2‖ = h.τ := by
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_nonneg h.τ_nonneg]
  have h2 := _root_.norm_sub_le (x.1 + h.τ • x.2 - c) (h.τ • x.2)
  have h3 := norm_add_le (q - x.1) ((x.1 + h.τ • x.2 - c) - h.τ • x.2)
  rw [h.on_sphere, h1] at h2
  rw [e]; linarith

end HitRel

/-! ## The bounds `eq:h-lip`, `eq:half-hoelder` -/

section Bounds

variable {c : E} {r : ℝ} {y y' : E × E}

/-- The Lipschitz constant of `⟪q,p⟫`. -/
def lipS (C₁ R : ℝ) : ℝ := 1 + R * C₁

/-- The Lipschitz constant of `h`. -/
def lipH (C₁ R : ℝ) : ℝ := 2 * R * (1 + lipS C₁ R)

/-- The constant of `eq:half-hoelder`; `r = κ⁻¹`. -/
def hoelC (r C₁ R : ℝ) : ℝ :=
  r⁻¹ * √(lipH C₁ R) + 2 * (lipS C₁ R + √(lipH C₁ R)) + (1 + (R + r) * C₁)

lemma abs_tanS_le {R : ℝ} (hp : ‖y.2‖ = 1) (hq : ‖y.1 - c‖ ≤ R) : |tanS c y| ≤ R := by
  have := abs_real_inner_le_norm (y.1 - c) y.2
  rw [hp, mul_one] at this
  exact this.trans hq

lemma abs_tanS_sub_le {C₁ R : ℝ} (hp : ‖y.2‖ = 1) (hq' : ‖y'.1 - c‖ ≤ R)
    (hpp : ‖y.2 - y'.2‖ ≤ C₁ * ‖y.1 - y'.1‖) :
    |tanS c y - tanS c y'| ≤ lipS C₁ R * ‖y.1 - y'.1‖ := by
  have e : tanS c y - tanS c y' = ⟪y.1 - y'.1, y.2⟫ + ⟪y'.1 - c, y.2 - y'.2⟫ := by
    have : y.1 - y'.1 = (y.1 - c) - (y'.1 - c) := by abel
    rw [this, inner_sub_left, inner_sub_right, tanS, tanS]; ring
  have h1 := abs_real_inner_le_norm (y.1 - y'.1) y.2
  have h2 := abs_real_inner_le_norm (y'.1 - c) (y.2 - y'.2)
  have h3 : ‖y'.1 - c‖ * ‖y.2 - y'.2‖ ≤ R * (C₁ * ‖y.1 - y'.1‖) :=
    mul_le_mul hq' hpp (norm_nonneg _) ((norm_nonneg _).trans hq')
  rw [hp, mul_one] at h1
  rw [e, lipS]
  refine (abs_add_le _ _).trans ?_
  linarith

lemma abs_tanH_sub_le {C₁ R : ℝ} (hp : ‖y.2‖ = 1) (hp' : ‖y'.2‖ = 1)
    (hq : ‖y.1 - c‖ ≤ R) (hq' : ‖y'.1 - c‖ ≤ R)
    (hpp : ‖y.2 - y'.2‖ ≤ C₁ * ‖y.1 - y'.1‖) :
    |tanH c r y - tanH c r y'| ≤ lipH C₁ R * ‖y.1 - y'.1‖ := by
  have hS := abs_tanS_sub_le hp hq' hpp
  have hN : |‖y.1 - c‖ - ‖y'.1 - c‖| ≤ ‖y.1 - y'.1‖ := by
    have := abs_norm_sub_norm_le (y.1 - c) (y'.1 - c)
    rwa [sub_sub_sub_cancel_right] at this
  have hN2 : |‖y.1 - c‖ + ‖y'.1 - c‖| ≤ 2 * R := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hS2 : |tanS c y + tanS c y'| ≤ 2 * R := by
    refine (abs_add_le _ _).trans ?_
    linarith [abs_tanS_le hp hq, abs_tanS_le hp' hq']
  have e : tanH c r y - tanH c r y' =
      (‖y.1 - c‖ + ‖y'.1 - c‖) * (‖y.1 - c‖ - ‖y'.1 - c‖) -
        (tanS c y + tanS c y') * (tanS c y - tanS c y') := by
    rw [tanH_eq hp, tanH_eq hp']; ring
  have hR : 0 ≤ 2 * R := (abs_nonneg _).trans hN2
  rw [e, lipH]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul hN2 hN (abs_nonneg _) hR
  have a2 := mul_le_mul hS2 hS (abs_nonneg _) hR
  linarith

/-- **Paper `eq:h-lip` (partial: for two points with `‖p - p'‖ ≤ C₁ ‖q - q'‖` and
`‖q‖, ‖q'‖ ≤ R`, not for the points of a standard pair)**
`|h - h'| + |⟪q,p⟫ - ⟪q',p'⟫| ≤ C ‖q - q'‖`, with `C = lipH C₁ R + lipS C₁ R`. -/
theorem h_lip {C₁ R : ℝ} (hp : ‖y.2‖ = 1) (hp' : ‖y'.2‖ = 1)
    (hq : ‖y.1 - c‖ ≤ R) (hq' : ‖y'.1 - c‖ ≤ R)
    (hpp : ‖y.2 - y'.2‖ ≤ C₁ * ‖y.1 - y'.1‖) :
    |tanH c r y - tanH c r y'| + |tanS c y - tanS c y'| ≤
      (lipH C₁ R + lipS C₁ R) * ‖y.1 - y'.1‖ := by
  rw [add_mul]
  exact add_le_add (abs_tanH_sub_le hp hp' hq hq' hpp) (abs_tanS_sub_le hp hq' hpp)

/-- `|√a - √b| ≤ √|a - b|` (for all reals, with `√` zero on the negative ones). -/
lemma abs_sqrt_sub_sqrt_le (a b : ℝ) : |√a - √b| ≤ √|a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (not_le.1 hab).le
  rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hab)), abs_of_nonneg (sub_nonneg.2 hab),
    sub_le_iff_le_add]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : √(a - b) ^ 2 = a - b := Real.sq_sqrt (sub_nonneg.2 hab)
  have h2 : b ≤ √b ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  nlinarith [mul_nonneg (Real.sqrt_nonneg (a - b)) (Real.sqrt_nonneg b)]

/-- `κ⁻¹ cos φ ≤ κ⁻¹`. -/
lemma mul_tanCos_le (hr : 0 < r) : r * tanCos c r y ≤ r := by
  rw [mul_tanCos hr]
  refine Real.sqrt_le_iff.2 ⟨hr.le, ?_⟩
  rw [tanH]; nlinarith [sq_nonneg ‖tanPerp c y‖]

lemma abs_tanTau_le {R : ℝ} (hr : 0 < r) (hp : ‖y.2‖ = 1) (hq : ‖y.1 - c‖ ≤ R) :
    |tanTau c r y| ≤ R + r := by
  have h1 := abs_le.1 (abs_tanS_le hp hq)
  have h2 := mul_tanCos_le (c := c) (y := y) hr
  have h3 := mul_nonneg hr.le (tanCos_nonneg (c := c) (y := y) hr)
  rw [tanTau, abs_le]
  constructor <;> linarith

/-- The bounds of `lem:two-point`, for the explicit functions of `eq:tau-explicit`. -/
theorem tan_half_hoelder {C₁ R : ℝ} (hr : 0 < r) (hC : 0 ≤ C₁) (hp : ‖y.2‖ = 1)
    (hp' : ‖y'.2‖ = 1) (hq : ‖y.1 - c‖ ≤ R) (hq' : ‖y'.1 - c‖ ≤ R)
    (hpp : ‖y.2 - y'.2‖ ≤ C₁ * ‖y.1 - y'.1‖) (hd : ‖y.1 - y'.1‖ ≤ 1) :
    |tanCos c r y - tanCos c r y'| + |tanTau c r y - tanTau c r y'| +
        ‖tanPoint c r y - tanPoint c r y'‖ ≤
      hoelC r C₁ R * ‖y.1 - y'.1‖ ^ (1 / 2 : ℝ) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hq
  have hS := abs_tanS_sub_le hp hq' hpp
  have hH := abs_tanH_sub_le (r := r) hp hp' hq hq' hpp
  have hT := abs_tanTau_le hr hp' hq'
  have hL : 0 ≤ lipS C₁ R := by unfold lipS; positivity
  have hLh : 0 ≤ lipH C₁ R := by unfold lipH; positivity
  rw [← Real.sqrt_eq_rpow]
  set d := ‖y.1 - y'.1‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdd : d ≤ √d := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsd : 0 ≤ √d := Real.sqrt_nonneg _
  -- `√(-h)`
  have hA : |√(-tanH c r y) - √(-tanH c r y')| ≤ √(lipH C₁ R) * √d := by
    refine (abs_sqrt_sub_sqrt_le _ _).trans ?_
    rw [← Real.sqrt_mul hLh]
    refine Real.sqrt_le_sqrt ?_
    rwa [neg_sub_neg, abs_sub_comm]
  -- `cos φ`
  have hcos : |tanCos c r y - tanCos c r y'| ≤ r⁻¹ * (√(lipH C₁ R) * √d) := by
    rw [tanCos, tanCos, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hr)]
    gcongr
  -- `τ`
  have hτ : |tanTau c r y - tanTau c r y'| ≤ (lipS C₁ R + √(lipH C₁ R)) * √d := by
    have e : tanTau c r y - tanTau c r y' =
        -(tanS c y - tanS c y') - (√(-tanH c r y) - √(-tanH c r y')) := by
      rw [tanTau, tanTau, mul_tanCos hr, mul_tanCos hr]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have := mul_le_mul_of_nonneg_left hdd hL
    linarith
  -- `q₋`
  have hpt : ‖tanPoint c r y - tanPoint c r y'‖ ≤
      d + |tanTau c r y - tanTau c r y'| + (R + r) * (C₁ * d) := by
    have e : tanPoint c r y - tanPoint c r y' =
        (y.1 - y'.1) + (tanTau c r y - tanTau c r y') • y.2 +
          tanTau c r y' • (y.2 - y'.2) := by
      rw [tanPoint, tanPoint]; module
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul hT hpp (norm_nonneg _) (by positivity)
    linarith
  have hlast : d + (R + r) * (C₁ * d) ≤ (1 + (R + r) * C₁) * √d := by
    have := mul_le_mul_of_nonneg_left hdd (by positivity : 0 ≤ 1 + (R + r) * C₁)
    linarith
  rw [hoelC]
  linarith

/-- **Paper `lem:two-point` (partial: for two points with `‖p - p'‖ ≤ C₁ ‖q - q'‖`,
`‖q‖, ‖q'‖ ≤ R`, `‖q - q'‖ ≤ 1`, not for the points of a standard pair)** and
**Paper `eq:half-hoelder` (partial: same restriction)**:
if both points collide with the sphere `S(c,r)`, `r = κ⁻¹`, then
`|cos φ - cos φ'| + |τ - τ'| + ‖q₋ - q₋'‖ ≤ C ‖q - q'‖^{1/2}` with `C = hoelC r C₁ R`. The
collisions may be tangent. -/
theorem Hit.two_point {C₁ R : ℝ} (hr : 0 < r) (hC : 0 ≤ C₁) (h : Hit c r y) (h' : Hit c r y')
    (hp : ‖y.2‖ = 1) (hp' : ‖y'.2‖ = 1) (hq : ‖y.1 - c‖ ≤ R) (hq' : ‖y'.1 - c‖ ≤ R)
    (hpp : ‖y.2 - y'.2‖ ≤ C₁ * ‖y.1 - y'.1‖) (hd : ‖y.1 - y'.1‖ ≤ 1) :
    |(-⟪y.2, h.normal⟫) - (-⟪y'.2, h'.normal⟫)| + |h.τ - h'.τ| + ‖h.point - h'.point‖ ≤
      hoelC r C₁ R * ‖y.1 - y'.1‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨a1, a2, a3⟩ := h.tau_explicit hr hp
  obtain ⟨b1, b2, b3⟩ := h'.tau_explicit hr hp'
  rw [a1, a2, a3, b1, b2, b3]
  exact tan_half_hoelder hr hC hp hp' hq hq' hpp hd

/-- **Paper `eq:nablacos` (partial: at a point where `|h| ≤ C_g δ`, instead of a pair near
tangency)** `cos φ ≤ κ (C_g δ)^{1/2}`, `r = κ⁻¹`. -/
theorem tanCos_le {Cg δ : ℝ} (hr : 0 < r) (hh : |tanH c r y| ≤ Cg * δ) :
    tanCos c r y ≤ r⁻¹ * (Cg * δ) ^ (1 / 2 : ℝ) := by
  rw [tanCos, ← Real.sqrt_eq_rpow]
  gcongr
  exact (neg_le_abs _).trans hh

end Bounds

/-! ## The derivative of `h` (proof of `lem:singularity`) -/

section Gradient

variable {c : E} {r : ℝ}

/-- The impact vector corrected by the expansion of the front, `w = (Id - ⟪q,p⟫ B) q_⊥`
(Paper `eq:varsigma`). -/
def tanW (c : E) (B : E →ₗ[ℝ] E) (y : E × E) : E := tanPerp c y - tanS c y • B (tanPerp c y)

lemma inner_tanPerp {y : E × E} {v : E} (hv : ⟪v, y.2⟫ = 0) :
    ⟪tanPerp c y, v⟫ = ⟪y.1 - c, v⟫ := by
  rw [tanPerp, inner_sub_left, real_inner_smul_left, real_inner_comm v y.2, hv, mul_zero,
    sub_zero]

/-- The derivative of `h` along a curve `s ↦ (q(s), p(s))` with `‖p(s)‖ = 1` and velocity
`(δq, δp)`: `½ h' = ⟪q,δq⟫ - ⟪q,p⟫ (⟪q,δp⟫ + ⟪δq,p⟫)`. -/
theorem hasDerivAt_tanH {q p : ℝ → E} {s : ℝ} {δq δp : E} (hp : ∀ u, ‖p u‖ = 1)
    (hq' : HasDerivAt q δq s) (hp' : HasDerivAt p δp s) :
    HasDerivAt (fun u => tanH c r (q u, p u))
      (2 * (⟪q s - c, δq⟫ - ⟪q s - c, p s⟫ * (⟪q s - c, δp⟫ + ⟪δq, p s⟫))) s := by
  have e : (fun u => tanH c r (q u, p u)) =
      fun u => ‖q u - c‖ ^ 2 - ⟪q u - c, p u⟫ ^ 2 - r ^ 2 := by
    funext u; rw [tanH_eq (hp u), tanS]
  have h1 := hq'.sub_const c
  have h2 := ((h1.norm_sq).sub ((h1.inner ℝ hp').pow 2)).sub_const (r ^ 2)
  rw [e]
  refine h2.congr_deriv ?_
  push_cast
  ring

/-- **Paper `eq:varsigma` (partial: the derivative of `h` along a curve in phase space, without the
chart of the standard pair)**. If `δq, δp ⊥ p` and `δp = B δq` with `B` symmetric, then
`½ h' = ⟪q,δq⟫ - ⟪q,p⟫⟪q,δp⟫ = ⟪q_⊥, δq - ⟪q,p⟫ B δq⟫ = ⟪w, δq⟫`, `w = (Id - ⟪q,p⟫B) q_⊥`. -/
theorem hasDerivAt_tanH_front {q p : ℝ → E} {s : ℝ} {δq : E} {B : E →ₗ[ℝ] E}
    (hB : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hp : ∀ u, ‖p u‖ = 1) (hq' : HasDerivAt q δq s)
    (hp' : HasDerivAt p (B δq) s) (h1 : ⟪δq, p s⟫ = 0) (h2 : ⟪B δq, p s⟫ = 0) :
    HasDerivAt (fun u => tanH c r (q u, p u)) (2 * ⟪tanW c B (q s, p s), δq⟫) s := by
  refine (hasDerivAt_tanH hp hq' hp').congr_deriv ?_
  have e : ⟪tanW c B (q s, p s), δq⟫ =
      ⟪tanPerp c (q s, p s), δq⟫ - tanS c (q s, p s) * ⟪tanPerp c (q s, p s), B δq⟫ := by
    rw [tanW, inner_sub_left, real_inner_smul_left, hB]
  rw [e, inner_tanPerp h1, inner_tanPerp h2, h1, add_zero, tanS]

/-- **Paper `eq:qperp` (partial: at a point)**: if `|h| ≤ ¾ κ⁻²`, then `‖q_⊥‖ ≥ (2κ)⁻¹`. -/
lemma norm_tanPerp_ge {y : E × E} (hh : |tanH c r y| ≤ 3 / 4 * r ^ 2) :
    r / 2 ≤ ‖tanPerp c y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have := (abs_le.1 hh).1
  rw [tanH] at this
  linarith

/-- Proof of Paper `lem:singularity` (the lower bound on `∇h`): if the obstacle lies ahead (`⟪q,p⟫ ≤ 0`) and `B ≥ 0` on
`p^⊥`, then `⟪q_⊥, w⟫ ≥ ‖q_⊥‖²`, hence `‖w‖ ≥ ‖q_⊥‖`. -/
theorem norm_tanPerp_le_tanW {y : E × E} {B : E →ₗ[ℝ] E} (hp : ‖y.2‖ = 1)
    (hB : ∀ v, ⟪v, y.2⟫ = 0 → 0 ≤ ⟪v, B v⟫) (hs : tanS c y ≤ 0) :
    ‖tanPerp c y‖ ^ 2 ≤ ⟪tanPerp c y, tanW c B y⟫ ∧ ‖tanPerp c y‖ ≤ ‖tanW c B y‖ := by
  have hperp : ⟪tanPerp c y, y.2⟫ = 0 := by
    rw [tanPerp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp, tanS]; ring
  have h1 : ‖tanPerp c y‖ ^ 2 ≤ ⟪tanPerp c y, tanW c B y⟫ := by
    rw [tanW, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (neg_nonneg.2 hs) (hB _ hperp)]
  refine ⟨h1, ?_⟩
  have h2 := h1.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (tanPerp c y)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · rw [sq] at h2; exact le_of_mul_le_mul_left h2 h0

end Gradient

end Billiard3D
