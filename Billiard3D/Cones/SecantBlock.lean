module

public import Billiard3D.Cones.SecantCone
public import Billiard3D.Cones.Distances

/-!
# The local cone condition along a common itinerary (Paper, §3.3: `cor:secant-block`)

* `Step`, `SChain l x x' y y'`: a refinement of `ItinChain` which records, for each step of the
  common itinerary, its duration and, for a collision step, the curvature `κ = r⁻¹` of the sphere,
  the collision times `τ, τ'` (counted from the beginning of the step) and the cosines
  `cos φ, cos φ'` of the collision angles of the two orbits
  (`SChain.itinChain`, `ItinChain.exists_sChain`).
* `Step.trail c₀ l`: the number of steps of `l` after the last *good* collision, i.e. the last
  collision step with `cos φ ≥ c₀` (`cos φ` of the first orbit); it is the whole length of `l` if
  there is none. `Step.lastLag l`: for the last step of `l`, its duration `s` (free flight) or
  `s - (τ+τ')/2` (collision).
* `SChain.secant_block` (two points) and `secant_block` (a set `W`): Paper `cor:secant-block`, with
  hypotheses on the chain; they are proved for the flow in `SecantBlockFlow.lean`.

The inputs of the paper's proof which are not proved here are hypotheses on the list of steps:
each step lasts at most `2 τmax`; every sphere has curvature at least `κ`;
`Step.trail (cos φ₀) l ≤ N` (from Paper `def:mild-tangency`: `N = M` if all the steps are collisions,
`N = M + 1` if a free flight follows the last collision, see `Step.trail_le`,
`Step.trail_concat_free`); `t - δ₀ ≤ Step.lastLag l` (no collision in `[δ₀,t)`).
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Steps of an itinerary -/

/-- The data of one step of a common itinerary of two orbits: free flight of duration `s`, or a
collision of both orbits with a sphere of curvature `k`, at times `τ, τ' ≤ s` and with
`cos φ = cosφ`, `cos φ' = cosφ'`, followed by free flight up to time `s`. -/
inductive Step : Type
  | free (s : ℝ)
  | hit (s k τ τ' cosφ cosφ' : ℝ)

namespace Step

/-- The duration of a step. -/
def dur : Step → ℝ
  | free s => s
  | hit s _ _ _ _ _ => s

/-- `s` for a free step, `s - (τ+τ')/2` for a collision step: the coefficient `t - τ̄` of
Paper `eq:secant-cone`. -/
def lag : Step → ℝ
  | free s => s
  | hit s _ τ τ' _ _ => s - (τ + τ') / 2

/-- A good step: a collision with `cos φ ≥ c₀` (for the first orbit). -/
def Good (c₀ : ℝ) : Step → Prop
  | free _ => False
  | hit _ _ _ _ c _ => c₀ ≤ c

/-- The sphere of a collision step has curvature at least `κ`. -/
def CurvGE (κ : ℝ) : Step → Prop
  | free _ => True
  | hit _ k _ _ _ _ => κ ≤ k

open Classical in
/-- `trailFrom c₀ k l`: the number of steps of `l` after its last good step; `k + l.length` if
`l` has no good step. -/
def trailFrom (c₀ : ℝ) : ℕ → List Step → ℕ
  | k, [] => k
  | k, e :: l => trailFrom c₀ (if e.Good c₀ then 0 else k + 1) l

/-- The number of steps of `l` after its last good step (`l.length` if there is none). -/
def trail (c₀ : ℝ) (l : List Step) : ℕ := trailFrom c₀ 0 l

/-- `lastLagFrom β l`: the `lag` of the last step of `l`; `β` if `l` is empty. -/
def lastLagFrom : ℝ → List Step → ℝ
  | β, [] => β
  | _, e :: l => lastLagFrom e.lag l

/-- The `lag` of the last step of `l` (`0` if `l` is empty). -/
def lastLag (l : List Step) : ℝ := lastLagFrom 0 l

lemma trailFrom_cons_good {c₀ : ℝ} {e : Step} (h : e.Good c₀) (k : ℕ) (l : List Step) :
    trailFrom c₀ k (e :: l) = trailFrom c₀ 0 l := by
  simp [trailFrom, h]

lemma trailFrom_cons_not_good {c₀ : ℝ} {e : Step} (h : ¬ e.Good c₀) (k : ℕ) (l : List Step) :
    trailFrom c₀ k (e :: l) = trailFrom c₀ (k + 1) l := by
  simp [trailFrom, h]

open Classical in
lemma trailFrom_concat (c₀ : ℝ) (k : ℕ) (l : List Step) (e : Step) :
    trailFrom c₀ k (l ++ [e]) = if e.Good c₀ then 0 else trailFrom c₀ k l + 1 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact ih _

/-- A good last step: `trail = 0`. -/
lemma trail_concat_good {c₀ : ℝ} {e : Step} (h : e.Good c₀) (l : List Step) :
    trail c₀ (l ++ [e]) = 0 := by
  simp [trail, trailFrom_concat, h]

/-- A last step which is not good adds one to `trail`. -/
lemma trail_concat_not_good {c₀ : ℝ} {e : Step} (h : ¬ e.Good c₀) (l : List Step) :
    trail c₀ (l ++ [e]) = trail c₀ l + 1 := by
  simp [trail, trailFrom_concat, h]

/-- A final free flight adds one to `trail`. -/
lemma trail_concat_free (c₀ s : ℝ) (l : List Step) :
    trail c₀ (l ++ [free s]) = trail c₀ l + 1 :=
  trail_concat_not_good (show ¬ Good c₀ (free s) from fun h => h) l

/-- `trail c₀ l` is the length of a final segment of `l` without good steps. -/
lemma exists_suffix_trail (c₀ : ℝ) (l : List Step) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ e ∈ l₂, ¬ e.Good c₀) ∧ l₂.length = trail c₀ l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, rfl⟩
  | append_singleton l e ih =>
    by_cases h : e.Good c₀
    · exact ⟨l ++ [e], [], by simp, by simp, by rw [trail_concat_good h]; rfl⟩
    · obtain ⟨l₁, l₂, rfl, h2, h3⟩ := ih
      refine ⟨l₁, l₂ ++ [e], by simp, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_append.1 he' with h' | h'
        · exact h2 e' h'
        · rw [List.mem_singleton.1 h']; exact h
      · rw [trail_concat_not_good h, ← h3]; simp

/-- The form in which Paper `def:mild-tangency` enters: if every final segment of `l` without good
steps (in particular: every run of consecutive collisions with `cos φ < c₀`, when all the steps
of `l` are collisions) has length at most `N`, then `trail c₀ l ≤ N`. -/
lemma trail_le {c₀ : ℝ} {l : List Step} {N : ℕ}
    (h : ∀ l₁ l₂, l = l₁ ++ l₂ → (∀ e ∈ l₂, ¬ e.Good c₀) → l₂.length ≤ N) :
    trail c₀ l ≤ N := by
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := exists_suffix_trail c₀ l
  rw [← h3]
  exact h l₁ l₂ h1 h2

end Step

/-! ## Chains with recorded data -/

/-- `SChain l x x' y y'`: an `ItinChain` from `(x,x')` to `(y,y')` whose steps have the data
listed in `l` (durations; for the collisions: curvature `r⁻¹`, collision times, and
`cos φ = -⟪p, n⟫`, `cos φ' = -⟪p', n'⟫`). -/
inductive SChain : List Step → E × E → E × E → E × E → E × E → Prop
  | nil (x x' : E × E) : SChain [] x x' x x'
  | free {l : List Step} {x x' y y' : E × E} (s : ℝ) (hs : 0 ≤ s) :
      SChain l (flow0 s x) (flow0 s x') y y' → SChain (Step.free s :: l) x x' y y'
  | hit {l : List Step} {x x' y y' : E × E} (c : E) (r : ℝ) (hr : 0 < r) (h : Hit c r x)
      (h' : Hit c r x') (s : ℝ) (hs : h.τ ≤ s) (hs' : h'.τ ≤ s) :
      SChain l (h.state s) (h'.state s) y y' →
      SChain (Step.hit s r⁻¹ h.τ h'.τ (-⟪x.2, h.normal⟫) (-⟪x'.2, h'.normal⟫) :: l) x x' y y'

/-- An `SChain` is an `ItinChain` whose time is the sum of the durations of the steps. -/
theorem SChain.itinChain {l : List Step} {x x' y y' : E × E} (hc : SChain l x x' y y') :
    ItinChain (l.map Step.dur).sum x x' y y' := by
  induction hc with
  | nil x x' => exact ItinChain.nil x x'
  | free s hs _ ih => simpa [Step.dur] using ItinChain.free s hs ih
  | hit c r hr h h' s hs hs' _ ih => simpa [Step.dur] using ItinChain.hit c r hr h h' s hs hs' ih

/-- Every `ItinChain` is an `SChain` for some list of steps. -/
theorem ItinChain.exists_sChain {t : ℝ} {x x' y y' : E × E} (hc : ItinChain t x x' y y') :
    ∃ l, SChain l x x' y y' ∧ (l.map Step.dur).sum = t := by
  induction hc with
  | nil x x' => exact ⟨[], SChain.nil x x', by simp⟩
  | free s hs _ ih =>
    obtain ⟨l, hl, e⟩ := ih
    exact ⟨_, SChain.free s hs hl, by simp [Step.dur, e]⟩
  | hit c r hr h h' s hs hs' _ ih =>
    obtain ⟨l, hl, e⟩ := ih
    exact ⟨_, SChain.hit c r hr h h' s hs hs' hl, by simp [Step.dur, e]⟩

/-! ## One step -/

/-- One collision step of duration `0 ≤ s ≤ D`, with `χ (1 + D) ≤ 1`: Paper `lem:secant-cone` holds
with any parameter `0 ≤ a₁ ≤ min {χ/4, χ â}` (the two bounds on `a₁` in the proof of
Paper `cor:secant-block`). -/
private lemma Hit.secantBlock_step {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {s a a₁ χ D : ℝ}
    (hτ : h.τ ≤ s) (hτ' : h'.τ ≤ s) (hsD : s ≤ D) (hχ0 : 0 < χ) (hχ : χ * (1 + D) ≤ 1)
    (hm : |fl x x'| ≤ fm x x') (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x') (ha₁ : 0 ≤ a₁)
    (h4 : a₁ ≤ χ / 4)
    (hâ : a₁ ≤ χ * (a + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫))) :
    a₁ * ‖(h'.state s).1 - (h.state s).1‖ ^ 2
      + 3 / 4 * (s - (h.τ + h'.τ) / 2) * ‖(h'.state s).2 - (h.state s).2‖ ^ 2 ≤
      fm (h.state s) (h'.state s) := by
  have hk0 : 0 ≤ r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) := by
    have := h.inner_normal_nonpos
    have := h'.inner_normal_nonpos
    exact mul_nonneg (div_nonneg (inv_nonneg.mpr hr.le) zero_le_two) (by linarith)
  obtain ⟨â, hâdef⟩ : ∃ â, â = a + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) :=
    ⟨_, rfl⟩
  rw [← hâdef] at hâ
  have hs0 : 0 ≤ s := h.τ_nonneg.trans hτ
  have hχ1 : χ ≤ 1 := by nlinarith [mul_nonneg hχ0.le (hs0.trans hsD)]
  have hâ0 : 0 ≤ â := by
    by_contra hneg
    have : χ * â < 0 := mul_neg_of_pos_of_neg hχ0 (not_le.1 hneg)
    linarith
  have hâle : a₁ ≤ â := by nlinarith [mul_le_mul_of_nonneg_right hχ1 hâ0]
  rcases hs0.eq_or_lt with h0 | hpos
  · subst h0
    have e0 : h.τ = 0 := le_antisymm hτ h.τ_nonneg
    have e0' : h'.τ = 0 := le_antisymm hτ' h'.τ_nonneg
    have mid := h.secantCone_m_identity hr h' hp hp' 0
    have epoint : h'.point - h.point = x'.1 - x.1 := by
      simp only [Hit.point, e0, e0', zero_smul, add_zero]
    have estate : (h'.state 0).1 - (h.state 0).1 = x'.1 - x.1 := by
      simp only [Hit.state, Hit.point, e0, e0', sub_self, zero_smul, add_zero]
    rw [estate, mid, epoint, e0, e0']
    have q1 := mul_le_mul_of_nonneg_right hâle (sq_nonneg ‖x'.1 - x.1‖)
    rw [hâdef] at q1
    have q2 := mul_nonneg hk0 (sq_nonneg ‖x'.1 - x.1‖)
    norm_num
    linarith
  · refine h.secant_cone_of_le hr h' hp hp' hpos hτ hτ' hm hcone ha₁ ?_ ?_
    · have q1 := mul_le_mul_of_nonneg_left h4 hs0
      have q2 := mul_le_mul_of_nonneg_left hsD hχ0.le
      nlinarith
    · rw [← hâdef]
      have q1 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs0 hâ0)
      have q2 := mul_le_mul_of_nonneg_left hsD (mul_nonneg hχ0.le hâ0)
      have q3 := mul_le_mul_of_nonneg_right hχ hâ0
      nlinarith

/-- One free step of duration `0 ≤ s ≤ D`, with `χ (1 + D) ≤ 1`: Paper `lem:secant-cone` holds
with any parameter `0 ≤ a₁ ≤ min {χ/4, χ a}`. -/
private lemma secantBlock_free_step {x x' : E × E} {s a a₁ χ D : ℝ} (hs0 : 0 ≤ s) (hsD : s ≤ D)
    (hχ0 : 0 < χ) (hχ : χ * (1 + D) ≤ 1) (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x')
    (ha₁ : 0 ≤ a₁) (h4 : a₁ ≤ χ / 4) (hâ : a₁ ≤ χ * a) :
    a₁ * ‖(flow0 s x').1 - (flow0 s x).1‖ ^ 2
      + 3 / 4 * s * ‖(flow0 s x').2 - (flow0 s x).2‖ ^ 2 ≤ fm (flow0 s x) (flow0 s x') := by
  have hχ1 : χ ≤ 1 := by nlinarith [mul_nonneg hχ0.le (hs0.trans hsD)]
  have ha0 : 0 ≤ a := by
    by_contra hneg
    have : χ * a < 0 := mul_neg_of_pos_of_neg hχ0 (not_le.1 hneg)
    linarith
  have hale : a₁ ≤ a := by nlinarith [mul_le_mul_of_nonneg_right hχ1 ha0]
  rcases hs0.eq_or_lt with h0 | hpos
  · subst h0
    have q1 := mul_le_mul_of_nonneg_right hale (sq_nonneg ‖x'.1 - x.1‖)
    simp only [flow0, zero_smul, add_zero, mul_zero, zero_mul]
    linarith
  · refine secant_cone_free_of_le hpos hcone ?_ ?_
    · have q1 := mul_le_mul_of_nonneg_left h4 hs0
      have q2 := mul_le_mul_of_nonneg_left hsD hχ0.le
      nlinarith
    · have q1 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs0 ha0)
      have q2 := mul_le_mul_of_nonneg_left hsD (mul_nonneg hχ0.le ha0)
      have q3 := mul_le_mul_of_nonneg_right hχ ha0
      nlinarith

/-! ## Induction along the chain -/

/-- The induction in the proof of Paper `cor:secant-block`. Here `A ≤ a₀ = χ min {κ c₀/2, 1/4}`
and the bound at the beginning of the chain is `𝔪 ≥ χ^k A ‖q'-q‖²`: each step multiplies the
parameter by `χ`, except a good collision, which restores `A`. -/
private lemma SChain.cone_aux {χ D κ c₀ A : ℝ} (hχ0 : 0 < χ) (hD : 0 ≤ D)
    (hχ : χ * (1 + D) ≤ 1) (hκ : 0 ≤ κ) (hA0 : 0 ≤ A)
    (hA : A ≤ χ * min (κ / 2 * c₀) (1 / 4)) {l : List Step} {x x' y y' : E × E}
    (hc : SChain l x x' y y') :
    ∀ (k : ℕ) (β : ℝ), ‖x.2‖ = 1 → ‖x'.2‖ = 1 → |fl x x'| ≤ fm x x' → 0 ≤ β →
      (∀ e ∈ l, e.dur ≤ D) → (∀ e ∈ l, e.CurvGE κ) →
      χ ^ k * A * ‖x'.1 - x.1‖ ^ 2 + 3 / 4 * β * ‖x'.2 - x.2‖ ^ 2 ≤ fm x x' →
      χ ^ Step.trailFrom c₀ k l * A * ‖y'.1 - y.1‖ ^ 2
        + 3 / 4 * Step.lastLagFrom β l * ‖y'.2 - y.2‖ ^ 2 ≤ fm y y' := by
  have hχ1 : χ ≤ 1 := by nlinarith [mul_nonneg hχ0.le hD]
  have hA4 : A ≤ χ / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (κ / 2 * c₀) (1 / 4)) hχ0.le
    linarith
  induction hc with
  | nil => intro k β _ _ _ _ _ _ h; exact h
  | @free l x x' y y' s hs _ ih =>
    intro k β hp hp' hm hβ hd hcv hcone
    have hpk0 : 0 ≤ χ ^ k := pow_nonneg hχ0.le k
    have hpk1 : χ ^ k ≤ 1 := pow_le_one₀ hχ0.le hχ1
    have hkA0 : 0 ≤ χ ^ k * A := mul_nonneg hpk0 hA0
    have hkA : χ ^ k * A ≤ A := by nlinarith [mul_le_mul_of_nonneg_right hpk1 hA0]
    have hcone' : χ ^ k * A * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x' := by
      nlinarith [mul_nonneg hβ (sq_nonneg ‖x'.2 - x.2‖)]
    have hsD : s ≤ D := hd _ List.mem_cons_self
    have hm' : |fl (flow0 s x) (flow0 s x')| ≤ fm (flow0 s x) (flow0 s x') := by
      rw [fl_flow0 s x x' hp hp', fm_flow0]
      nlinarith [mul_nonneg hs (sq_nonneg ‖x'.2 - x.2‖)]
    have step := secantBlock_free_step (a₁ := χ ^ (k + 1) * A) hs hsD hχ0 hχ hcone'
      (mul_nonneg (pow_nonneg hχ0.le _) hA0)
      (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hkA hχ0.le])
      (by rw [pow_succ]; nlinarith)
    have := ih (k + 1) s hp hp' hm' hs (fun e he => hd e (List.mem_cons_of_mem _ he))
      (fun e he => hcv e (List.mem_cons_of_mem _ he)) step
    rw [Step.trailFrom_cons_not_good (show ¬ Step.Good c₀ (Step.free s) from fun h => h)]
    exact this
  | @hit l x x' y y' c r hr h h' s hs hs' _ ih =>
    intro k β hp hp' hm hβ hd hcv hcone
    have hpk0 : 0 ≤ χ ^ k := pow_nonneg hχ0.le k
    have hpk1 : χ ^ k ≤ 1 := pow_le_one₀ hχ0.le hχ1
    have hkA0 : 0 ≤ χ ^ k * A := mul_nonneg hpk0 hA0
    have hkA : χ ^ k * A ≤ A := by nlinarith [mul_le_mul_of_nonneg_right hpk1 hA0]
    have hcone' : χ ^ k * A * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x' := by
      nlinarith [mul_nonneg hβ (sq_nonneg ‖x'.2 - x.2‖)]
    have hsD : s ≤ D := hd _ List.mem_cons_self
    have hκr : κ ≤ r⁻¹ := hcv _ List.mem_cons_self
    have hP := h.norm_pout hr hp
    have hP' := h'.norm_pout hr hp'
    have hm' := h.monotone_inv hr h' hp hp' hs hs' hm
    have hlag : 0 ≤ s - (h.τ + h'.τ) / 2 := by linarith
    have hcos : 0 ≤ -⟪x.2, h.normal⟫ := neg_nonneg.mpr h.inner_normal_nonpos
    have hcos' : 0 ≤ -⟪x'.2, h'.normal⟫ := neg_nonneg.mpr h'.inner_normal_nonpos
    have hr0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    have hd' : ∀ e ∈ l, e.dur ≤ D := fun e he => hd e (List.mem_cons_of_mem _ he)
    have hcv' : ∀ e ∈ l, e.CurvGE κ := fun e he => hcv e (List.mem_cons_of_mem _ he)
    by_cases hg : c₀ ≤ -⟪x.2, h.normal⟫
    · -- a good collision: the parameter `A` is restored
      have hmin : min (κ / 2 * c₀) (1 / 4)
          ≤ χ ^ k * A + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) := by
        have q0 := min_le_left (κ / 2 * c₀) (1 / 4)
        have q1 := mul_le_mul_of_nonneg_left hg hκ
        have q2 := mul_le_mul_of_nonneg_right hκr hcos
        have q3 := mul_nonneg hr0 hcos'
        nlinarith
      have step := h.secantBlock_step hr h' hp hp' (a := χ ^ k * A) (a₁ := A) hs hs' hsD
        hχ0 hχ hm hcone' hA0 hA4 (hA.trans (mul_le_mul_of_nonneg_left hmin hχ0.le))
      have step' : χ ^ 0 * A * ‖(h'.state s).1 - (h.state s).1‖ ^ 2
          + 3 / 4 * (s - (h.τ + h'.τ) / 2) * ‖(h'.state s).2 - (h.state s).2‖ ^ 2 ≤
          fm (h.state s) (h'.state s) := by
        rw [pow_zero, one_mul]; exact step
      have := ih 0 _ hP hP' hm' hlag hd' hcv' step'
      rw [Step.trailFrom_cons_good (show Step.Good c₀ (Step.hit _ _ _ _ _ _) from hg)]
      exact this
    · -- a near-tangent collision: the parameter is multiplied by `χ`
      have step := h.secantBlock_step hr h' hp hp' (a := χ ^ k * A) (a₁ := χ ^ (k + 1) * A)
        hs hs' hsD hχ0 hχ hm hcone' (mul_nonneg (pow_nonneg hχ0.le _) hA0)
        (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hkA hχ0.le])
        (by
          rw [pow_succ]
          have q := mul_nonneg hχ0.le
            (mul_nonneg (div_nonneg hr0 zero_le_two) (add_nonneg hcos hcos'))
          nlinarith)
      have := ih (k + 1) _ hP hP' hm' hlag hd' hcv' step
      rw [Step.trailFrom_cons_not_good (show ¬ Step.Good c₀ (Step.hit _ _ _ _ _ _) from hg)]
      exact this

lemma Step.trailFrom_of_good {c₀ : ℝ} {l : List Step} (h : ∃ e ∈ l, e.Good c₀) (k : ℕ) :
    Step.trailFrom c₀ k l = Step.trail c₀ l := by
  classical
  have key : ∀ (l : List Step), (∃ e ∈ l, e.Good c₀) → ∀ k k',
      Step.trailFrom c₀ k l = Step.trailFrom c₀ k' l := by
    intro l
    induction l with
    | nil => rintro ⟨e, he, -⟩; simp at he
    | cons e l ih =>
      rintro ⟨e', he', hg⟩ k k'
      by_cases h : e.Good c₀
      · rw [Step.trailFrom_cons_good h, Step.trailFrom_cons_good h]
      · rw [Step.trailFrom_cons_not_good h, Step.trailFrom_cons_not_good h]
        rcases List.mem_cons.1 he' with rfl | he'
        · exact absurd hg h
        · exact ih ⟨e', he', hg⟩ _ _
  exact key l h k 0

/-- The induction of `SChain.cone_aux` from the parameter `0`: the parameter stays `0` until the
first good collision, which gives `A`. Hence, if one of the collisions is good, the bound at the end
does not need any cone parameter at the beginning. -/
private lemma SChain.cone_zero {χ D κ c₀ A : ℝ} (hχ0 : 0 < χ) (hD : 0 ≤ D)
    (hχ : χ * (1 + D) ≤ 1) (hκ : 0 ≤ κ) (hA0 : 0 ≤ A)
    (hA : A ≤ χ * min (κ / 2 * c₀) (1 / 4)) {l : List Step} {x x' y y' : E × E}
    (hc : SChain l x x' y y') :
    (∃ e ∈ l, e.Good c₀) → ‖x.2‖ = 1 → ‖x'.2‖ = 1 → |fl x x'| ≤ fm x x' →
      (∀ e ∈ l, e.dur ≤ D) → (∀ e ∈ l, e.CurvGE κ) →
      χ ^ Step.trail c₀ l * A * ‖y'.1 - y.1‖ ^ 2
        + 3 / 4 * Step.lastLag l * ‖y'.2 - y.2‖ ^ 2 ≤ fm y y' := by
  have hA4 : A ≤ χ / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (κ / 2 * c₀) (1 / 4)) hχ0.le
    linarith
  -- the statement for an arbitrary initial value of the lag
  have key : ∀ {l : List Step} {x x' y y' : E × E}, SChain l x x' y y' →
      ∀ β : ℝ, (∃ e ∈ l, e.Good c₀) → ‖x.2‖ = 1 → ‖x'.2‖ = 1 → |fl x x'| ≤ fm x x' →
      (∀ e ∈ l, e.dur ≤ D) → (∀ e ∈ l, e.CurvGE κ) →
      χ ^ Step.trailFrom c₀ 0 l * A * ‖y'.1 - y.1‖ ^ 2
        + 3 / 4 * Step.lastLagFrom β l * ‖y'.2 - y.2‖ ^ 2 ≤ fm y y' := by
    intro l x x' y y' hc
    induction hc with
    | nil => rintro β ⟨e, he, -⟩; simp at he
    | @free l x x' y y' s hs _ ih =>
      rintro β ⟨e, he, hg⟩ hp hp' hm hd hcv
      have he' : e ∈ l := by
        rcases List.mem_cons.1 he with rfl | he
        · exact absurd hg (fun h => h)
        · exact he
      have hm' : |fl (flow0 s x) (flow0 s x')| ≤ fm (flow0 s x) (flow0 s x') := by
        rw [fl_flow0 s x x' hp hp', fm_flow0]
        nlinarith [mul_nonneg hs (sq_nonneg ‖x'.2 - x.2‖)]
      have := ih s ⟨e, he', hg⟩ hp hp' hm' (fun e he => hd e (List.mem_cons_of_mem _ he))
        (fun e he => hcv e (List.mem_cons_of_mem _ he))
      rw [Step.trailFrom_cons_not_good (show ¬ Step.Good c₀ (Step.free s) from fun h => h),
        Step.trailFrom_of_good ⟨e, he', hg⟩]
      exact this
    | @hit l x x' y y' c r hr h h' s hs hs' hl ih =>
      rintro β ⟨e, he, hg'⟩ hp hp' hm hd hcv
      have hsD : s ≤ D := hd _ List.mem_cons_self
      have hκr : κ ≤ r⁻¹ := hcv _ List.mem_cons_self
      have hP := h.norm_pout hr hp
      have hP' := h'.norm_pout hr hp'
      have hm' := h.monotone_inv hr h' hp hp' hs hs' hm
      have hlag : 0 ≤ s - (h.τ + h'.τ) / 2 := by linarith
      have hcos : 0 ≤ -⟪x.2, h.normal⟫ := neg_nonneg.mpr h.inner_normal_nonpos
      have hcos' : 0 ≤ -⟪x'.2, h'.normal⟫ := neg_nonneg.mpr h'.inner_normal_nonpos
      have hr0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
      have hd' : ∀ e ∈ l, e.dur ≤ D := fun e he => hd e (List.mem_cons_of_mem _ he)
      have hcv' : ∀ e ∈ l, e.CurvGE κ := fun e he => hcv e (List.mem_cons_of_mem _ he)
      by_cases hg : c₀ ≤ -⟪x.2, h.normal⟫
      · have hmin : min (κ / 2 * c₀) (1 / 4)
            ≤ 0 + r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) := by
          have q0 := min_le_left (κ / 2 * c₀) (1 / 4)
          have q1 := mul_le_mul_of_nonneg_left hg hκ
          have q2 := mul_le_mul_of_nonneg_right hκr hcos
          have q3 := mul_nonneg hr0 hcos'
          nlinarith
        have step := h.secantBlock_step hr h' hp hp' (a := 0) (a₁ := A) hs hs' hsD
          hχ0 hχ hm (by rw [zero_mul]; exact (abs_nonneg _).trans hm) hA0 hA4
          (hA.trans (mul_le_mul_of_nonneg_left hmin hχ0.le))
        have step' : χ ^ 0 * A * ‖(h'.state s).1 - (h.state s).1‖ ^ 2
            + 3 / 4 * (s - (h.τ + h'.τ) / 2) * ‖(h'.state s).2 - (h.state s).2‖ ^ 2 ≤
            fm (h.state s) (h'.state s) := by
          rw [pow_zero, one_mul]; exact step
        have := SChain.cone_aux hχ0 hD hχ hκ hA0 hA hl 0 _ hP hP' hm' hlag hd' hcv' step'
        rw [Step.trailFrom_cons_good (show Step.Good c₀ (Step.hit _ _ _ _ _ _) from hg)]
        exact this
      · have he' : e ∈ l := by
          rcases List.mem_cons.1 he with rfl | he
          · exact absurd hg' hg
          · exact he
        have := ih (s - (h.τ + h'.τ) / 2) ⟨e, he', hg'⟩ hP hP' hm' hd' hcv'
        rw [Step.trailFrom_cons_not_good (show ¬ Step.Good c₀ (Step.hit _ _ _ _ _ _) from hg),
          Step.trailFrom_of_good ⟨e, he', hg'⟩]
        exact this
  exact key hc 0

/-! ## The proposition -/

/-- Towards Paper `cor:secant-block` (full version: `Table.secant_block_flow`), for two points `x, x'` with a common itinerary `l`
(`SChain l x x' y y'`, `y = Φₜx`, `y' = Φₜx'`). Assume `|𝔩(x,x')| ≤ 𝔪(x,x')` and
`𝔪(x,x') ≥ a‖q'-q‖²`, `a ≥ 0`, and

* each step lasts at most `2 τmax`;
* each sphere hit has curvature at least `κ ≥ 0`, and `cosφ₀ ≥ 0`;
* at most `N` steps follow the last collision with `cos φ ≥ cosφ₀`
  (`Step.trail cosφ₀ l ≤ N`; in the paper, `N = M` by Paper `def:mild-tangency`, with the partition of
  the proof: one collision per step, no free step after the last one);
* `t - δ₀ ≤ Step.lastLag l` (in the paper: no collision in `[δ₀, t)`).

Then, with `χ = (1 + 2 τmax)⁻¹` and `a₀ = χ min {κ cosφ₀/2, 1/4}`,
`|𝔩(y,y')| ≤ 𝔪(y,y')` and `𝔪(y,y') ≥ χ^N min {a₀, a} ‖q'(t)-q(t)‖² + (3/4)(t-δ₀)‖p'(t)-p(t)‖²`. -/
theorem SChain.secant_block {l : List Step} {x x' y y' : E × E} (hc : SChain l x x' y y')
    {τmax κ cosφ₀ a t δ₀ : ℝ} {N : ℕ} (hτmax : 0 ≤ τmax) (hκ : 0 ≤ κ) (hφ : 0 ≤ cosφ₀)
    (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) (hm : |fl x x'| ≤ fm x x') (ha : 0 ≤ a)
    (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x')
    (hdur : ∀ e ∈ l, e.dur ≤ 2 * τmax) (hcurv : ∀ e ∈ l, e.CurvGE κ)
    (hN : Step.trail cosφ₀ l ≤ N) (hδ : t - δ₀ ≤ Step.lastLag l) :
    |fl y y'| ≤ fm y y' ∧
      (1 + 2 * τmax)⁻¹ ^ N * min ((1 + 2 * τmax)⁻¹ * min (κ / 2 * cosφ₀) (1 / 4)) a
          * ‖y'.1 - y.1‖ ^ 2
        + 3 / 4 * (t - δ₀) * ‖y'.2 - y.2‖ ^ 2 ≤ fm y y' := by
  refine ⟨hc.itinChain.monotone_inv hp hp' hm, ?_⟩
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = (1 + 2 * τmax)⁻¹ := ⟨_, rfl⟩
  rw [← hχdef]
  have hpos : 0 < 1 + 2 * τmax := by linarith
  have hχ0 : 0 < χ := by rw [hχdef]; exact inv_pos.mpr hpos
  have hχ : χ * (1 + 2 * τmax) ≤ 1 := by rw [hχdef, inv_mul_cancel₀ hpos.ne']
  have hχ1 : χ ≤ 1 := by nlinarith [mul_nonneg hχ0.le hτmax]
  obtain ⟨A, hAdef⟩ : ∃ A, A = min (χ * min (κ / 2 * cosφ₀) (1 / 4)) a := ⟨_, rfl⟩
  rw [← hAdef]
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    exact le_min (mul_nonneg hχ0.le (le_min (mul_nonneg (by linarith) hφ) (by norm_num))) ha
  have hAa : A ≤ a := by rw [hAdef]; exact min_le_right _ _
  have start : χ ^ 0 * A * ‖x'.1 - x.1‖ ^ 2 + 3 / 4 * 0 * ‖x'.2 - x.2‖ ^ 2 ≤ fm x x' := by
    have := mul_le_mul_of_nonneg_right hAa (sq_nonneg ‖x'.1 - x.1‖)
    rw [pow_zero, one_mul, mul_zero, zero_mul, add_zero]
    linarith
  have main := SChain.cone_aux (c₀ := cosφ₀) hχ0 (by linarith : (0 : ℝ) ≤ 2 * τmax) hχ hκ hA0
    (by rw [hAdef]; exact min_le_left _ _) hc 0 0 hp hp' hm le_rfl hdur hcurv start
  have hpow : χ ^ N ≤ χ ^ Step.trail cosφ₀ l := pow_le_pow_of_le_one hχ0.le hχ1 hN
  have q1 := mul_le_mul_of_nonneg_right hpow (mul_nonneg hA0 (sq_nonneg ‖y'.1 - y.1‖))
  have q2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖y'.2 - y.2‖)
  have e1 : Step.trailFrom cosφ₀ 0 l = Step.trail cosφ₀ l := rfl
  have e2 : Step.lastLagFrom 0 l = Step.lastLag l := rfl
  rw [e1, e2] at main
  nlinarith

/-- The last claim of Paper `cor:secant-block` for two points: if one of the collisions is good,
the cone parameter at the end does not depend on the one at the beginning. -/
theorem SChain.secant_block_good {l : List Step} {x x' y y' : E × E} (hc : SChain l x x' y y')
    {τmax κ cosφ₀ a t δ₀ : ℝ} {N : ℕ} (hτmax : 0 < τmax) (hκ : 0 ≤ κ) (hφ : 0 ≤ cosφ₀)
    (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) (hm : |fl x x'| ≤ fm x x') (_ha : 0 ≤ a)
    (_hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x')
    (hdur : ∀ e ∈ l, e.dur ≤ 2 * τmax) (hcurv : ∀ e ∈ l, e.CurvGE κ)
    (hN : Step.trail cosφ₀ l ≤ N) (hδ : t - δ₀ ≤ Step.lastLag l) (hg : ∃ e ∈ l, e.Good cosφ₀) :
    |fl y y'| ≤ fm y y' ∧
      (1 + 2 * τmax)⁻¹ ^ N * ((1 + 2 * τmax)⁻¹ * min (κ / 2 * cosφ₀) (1 / 4))
          * ‖y'.1 - y.1‖ ^ 2
        + 3 / 4 * (t - δ₀) * ‖y'.2 - y.2‖ ^ 2 ≤ fm y y' := by
  refine ⟨hc.itinChain.monotone_inv hp hp' hm, ?_⟩
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = (1 + 2 * τmax)⁻¹ := ⟨_, rfl⟩
  rw [← hχdef]
  have hpos : 0 < 1 + 2 * τmax := by linarith
  have hχ0 : 0 < χ := by rw [hχdef]; exact inv_pos.mpr hpos
  have hχ : χ * (1 + 2 * τmax) ≤ 1 := by rw [hχdef, inv_mul_cancel₀ hpos.ne']
  have hχ1 : χ ≤ 1 := by nlinarith [mul_nonneg hχ0.le hτmax.le]
  obtain ⟨A, hAdef⟩ : ∃ A, A = χ * min (κ / 2 * cosφ₀) (1 / 4) := ⟨_, rfl⟩
  rw [← hAdef]
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg hχ0.le (le_min (mul_nonneg (by linarith) hφ) (by norm_num))
  have main := SChain.cone_zero (c₀ := cosφ₀) hχ0 (by linarith : (0 : ℝ) ≤ 2 * τmax) hχ hκ hA0
    hAdef.le hc hg hp hp' hm hdur hcurv
  have hpow : χ ^ N ≤ χ ^ Step.trail cosφ₀ l := pow_le_pow_of_le_one hχ0.le hχ1 hN
  have q1 := mul_le_mul_of_nonneg_right hpow (mul_nonneg hA0 (sq_nonneg ‖y'.1 - y.1‖))
  have q2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖y'.2 - y.2‖)
  nlinarith

/-- Towards Paper `cor:secant-block` (full version: `Table.secant_block_flow`), for a set `W`: if `W` satisfies the local cone condition with
parameters `(a, b)`, its velocities have norm one, and any two points `x, x'` of `W` have a
common itinerary up to time `t` (`SChain l x x' (Φ x) (Φ x')`) with the properties listed in
`SChain.secant_block` (steps of duration at most `2 τmax`, curvatures at least `κ`, at most
`M` steps after the last collision with `cos φ ≥ cosφ₀`, `t - δ₀ ≤ Step.lastLag l`), then
`Φ(W)` satisfies the local cone condition with parameters `χ^M min {a₀, a}` and
`(3/4)(t - δ₀)`, where `χ = (1 + 2 τmax)⁻¹`, `a₀ = χ min {κ cosφ₀/2, 1/4}`. -/
theorem secant_block {W : Set (E × E)} {Φ : E × E → E × E} {τmax κ cosφ₀ a b t δ₀ : ℝ} {M : ℕ}
    (hτmax : 0 ≤ τmax) (hκ : 0 ≤ κ) (hφ : 0 ≤ cosφ₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : LocalCone a b W) (hunit : ∀ x ∈ W, ‖x.2‖ = 1)
    (hitin : ∀ x ∈ W, ∀ x' ∈ W, ∃ l, SChain l x x' (Φ x) (Φ x') ∧
      (∀ e ∈ l, e.dur ≤ 2 * τmax) ∧ (∀ e ∈ l, e.CurvGE κ) ∧
      Step.trail cosφ₀ l ≤ M ∧ t - δ₀ ≤ Step.lastLag l) :
    LocalCone ((1 + 2 * τmax)⁻¹ ^ M
        * min ((1 + 2 * τmax)⁻¹ * min (κ / 2 * cosφ₀) (1 / 4)) a)
      (3 / 4 * (t - δ₀)) (Φ '' W) := by
  have key : ∀ x ∈ W, ∀ x' ∈ W, |fl (Φ x) (Φ x')| ≤ fm (Φ x) (Φ x') ∧
      (1 + 2 * τmax)⁻¹ ^ M * min ((1 + 2 * τmax)⁻¹ * min (κ / 2 * cosφ₀) (1 / 4)) a
          * ‖(Φ x').1 - (Φ x).1‖ ^ 2
        + 3 / 4 * (t - δ₀) * ‖(Φ x').2 - (Φ x).2‖ ^ 2 ≤ fm (Φ x) (Φ x') := by
    intro x hx x' hx'
    obtain ⟨l, hc, hdur, hcurv, hN, hδ⟩ := hitin x hx x' hx'
    have hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x' := by
      have := hW.2 x hx x' hx'
      nlinarith [mul_nonneg hb (sq_nonneg ‖x'.2 - x.2‖)]
    exact hc.secant_block hτmax hκ hφ (hunit x hx) (hunit x' hx') (hW.1 x hx x' hx') ha hcone
      hdur hcurv hN hδ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact (key x hx x' hx').1
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact (key x hx x' hx').2

end Billiard3D

end
