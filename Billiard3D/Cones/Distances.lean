module

public import Billiard3D.Cones.LocalCones

/-!
# Growth of distances and iteration over several collisions (Paper, §3.3)

* `distances_free`, `Hit.dist_identity`, `Hit.distances`: Paper `lem:distances` for free flight and
  for one collision, following the paper's proof (`eq:dist-free`, `eq:dist-identity`).
* `ItinChain t x x' y y'`: an explicit model of "the orbits of `x` and `x'` have the same
  itinerary on `[0,t)` and are at `y`, `y'` at time `t`". It is a finite list of steps, each of
  which is either a free flight of both orbits, or one collision of both orbits with the same
  sphere followed by free flight (two `Hit`s of the same sphere). The interlacing condition of the paper
  (`max{T_k,T_k'} < min{T_{k+1},T_{k+1}'}`) is exactly what allows to cut `[0,t)` at times `t_k`
  between consecutive collisions, as in the proof of Paper `cor:secant-block`.
* `ItinChain.monotone_inv`, `ItinChain.distances`: the general cases of Paper `lem:monotone-inv`
  and `lem:distances`, by induction on the chain ("by iterating").
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Free flight -/

/-- **Paper `eq:dist-free`** `‖q'-q+t(p'-p)‖² = ‖q'-q‖² + 2t𝔪(x,x') + t²‖p'-p‖²`. -/
lemma distances_free_sq (t : ℝ) (x x' : E × E) :
    ‖x'.1 - x.1 + t • (x'.2 - x.2)‖ ^ 2
      = ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x' + t ^ 2 * ‖x'.2 - x.2‖ ^ 2 := by
  rw [@norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [fm]
  ring

private lemma flow0_fst_sub (t : ℝ) (x x' : E × E) :
    (flow0 t x').1 - (flow0 t x).1 = x'.1 - x.1 + t • (x'.2 - x.2) := by
  simp only [flow0, smul_sub]; abel

/-- **Paper `lem:distances` (partial)**, the case without collisions:
`‖q'(t)-q(t)‖² ≥ ‖q'-q‖² + 2t𝔪(x,x')`. -/
lemma distances_free (t : ℝ) (x x' : E × E) :
    ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x' ≤ ‖(flow0 t x').1 - (flow0 t x).1‖ ^ 2 := by
  rw [flow0_fst_sub, distances_free_sq]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖x'.2 - x.2‖)]

/-! ## One collision -/

/-- **Paper `eq:dist-identity`**: with `d = q₋' - q₋`, `P = p(t)`, `P' = p'(t)`,
`‖q'(t)-q(t)‖² = ‖q'-q+t(p'-p)‖² + (t-τ)(t-τ')(‖P'-P‖² - ‖p'-p‖²)
  + 2⟪d, (t-τ')(P'-p') - (t-τ)(P-p)⟫`. -/
lemma Hit.dist_identity {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) (t : ℝ) :
    ‖(h'.state t).1 - (h.state t).1‖ ^ 2
      = ‖x'.1 - x.1 + t • (x'.2 - x.2)‖ ^ 2
        + (t - h.τ) * (t - h'.τ) * (‖h'.pout - h.pout‖ ^ 2 - ‖x'.2 - x.2‖ ^ 2)
        + 2 * ⟪h'.point - h.point,
            (t - h'.τ) • (h'.pout - x'.2) - (t - h.τ) • (h.pout - x.2)⟫ := by
  obtain ⟨d, hd⟩ : ∃ d, d = h'.point - h.point := ⟨_, rfl⟩
  have hP : ‖h.pout‖ = 1 := h.norm_pout hr hp
  have hP' : ‖h'.pout‖ = 1 := h'.norm_pout hr hp'
  have e1 : (h'.state t).1 - (h.state t).1
      = d + ((t - h'.τ) • h'.pout - (t - h.τ) • h.pout) := by
    simp only [Hit.state, hd]; abel
  have e2 : x'.1 - x.1 + t • (x'.2 - x.2) = d + ((t - h'.τ) • x'.2 - (t - h.τ) • x.2) := by
    simp only [hd, Hit.point, smul_sub, sub_smul]; abel
  rw [e1, e2, ← hd]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  have u1 : ⟪h.pout, h.pout⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hP]; norm_num
  have u2 : ⟪h'.pout, h'.pout⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hP']; norm_num
  have u3 : ⟪x.2, x.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have u4 : ⟪x'.2, x'.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp']; norm_num
  rw [u1, u2, u3, u4, real_inner_comm h.pout h'.pout, real_inner_comm x.2 x'.2,
    real_inner_comm h.pout d, real_inner_comm h'.pout d, real_inner_comm x.2 d,
    real_inner_comm x'.2 d]
  ring

/-- **Paper `lem:distances` (partial)**, the case of one collision: if two orbits hit the same sphere
before time `t`, then `‖q'(t)-q(t)‖² ≥ ‖q'-q‖² + 2t𝔪(x,x')`. -/
theorem Hit.distances {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t : ℝ} (ht : h.τ ≤ t)
    (ht' : h'.τ ≤ t) :
    ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x' ≤ ‖(h'.state t).1 - (h.state t).1‖ ^ 2 := by
  rw [h.dist_identity hr h' hp hp' t, distances_free_sq]
  obtain ⟨d, hd⟩ : ∃ d, d = h'.point - h.point := ⟨_, rfl⟩
  rw [← hd]
  -- the last term of `eq:dist-identity` is non negative (convexity, incoming velocities)
  have last : 0 ≤ ⟪d, (t - h'.τ) • (h'.pout - x'.2) - (t - h.τ) • (h.pout - x.2)⟫ := by
    have hc := h.inner_point_sub_normal_nonpos hr h'
    have hc' := h'.inner_point_sub_normal_nonpos hr h
    have hi := h.inner_normal_nonpos
    have hi' := h'.inner_normal_nonpos
    have ed : h.point - h'.point = -d := by rw [hd]; abel
    rw [ed, inner_neg_left] at hc'
    rw [← hd] at hc
    have q1 : h.pout - x.2 = -(2 * ⟪x.2, h.normal⟫) • h.normal := by
      rw [Hit.pout, neg_smul]; abel
    have q2 : h'.pout - x'.2 = -(2 * ⟪x'.2, h'.normal⟫) • h'.normal := by
      rw [Hit.pout, neg_smul]; abel
    rw [q1, q2, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    have a1 : 0 ≤ t - h.τ := sub_nonneg.mpr ht
    have a2 : 0 ≤ t - h'.τ := sub_nonneg.mpr ht'
    have b1 : 0 ≤ ⟪x.2, h.normal⟫ * ⟪d, h.normal⟫ := mul_nonneg_of_nonpos_of_nonpos hi hc
    have b2 : 0 ≤ -⟪x'.2, h'.normal⟫ * ⟪d, h'.normal⟫ :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg a1 b1, mul_nonneg a2 b2]
  -- `0 ≤ (t-τ)(t-τ') ≤ t²`
  have a1 : 0 ≤ t - h.τ := sub_nonneg.mpr ht
  have a2 : 0 ≤ t - h'.τ := sub_nonneg.mpr ht'
  have ab0 : 0 ≤ (t - h.τ) * (t - h'.τ) := mul_nonneg a1 a2
  have abt : (t - h.τ) * (t - h'.τ) ≤ t ^ 2 := by
    nlinarith [h.τ_nonneg, h'.τ_nonneg, mul_nonneg h.τ_nonneg h'.τ_nonneg]
  nlinarith [mul_nonneg (sub_nonneg.mpr abt) (sq_nonneg ‖x'.2 - x.2‖),
    mul_nonneg ab0 (sq_nonneg ‖h'.pout - h.pout‖)]

/-- `𝔪` does not decrease through one collision (consequence of **Paper `lem:secant`**). -/
lemma Hit.fm_le {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {t : ℝ} (ht : h.τ ≤ t)
    (ht' : h'.τ ≤ t) : fm x x' ≤ fm (h.state t) (h'.state t) := by
  have := h.secant hr h' hp hp' t
  have : 0 ≤ (2 * t - h.τ - h'.τ) / 2 * ‖h'.pout - h.pout‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-! ## Same itinerary: chains of steps -/

/-- `ItinChain t x x' y y'`: the orbits of `x` and `x'` have the same itinerary on `[0,t)` and
`Φₜx = y`, `Φₜx' = y'`. The time interval is cut into steps (at times `t_k` with
`max{T_k,T_k'} < t_k < min{T_{k+1},T_{k+1}'}`, as in the proof of Paper `cor:secant-block`); each step
of duration `s` is either free flight of both orbits (`free`), or a collision of both orbits with
the same sphere at times `τ, τ' ≤ s` followed by free flight up to time `s` (`hit`). -/
inductive ItinChain : ℝ → E × E → E × E → E × E → E × E → Prop
  | nil (x x' : E × E) : ItinChain 0 x x' x x'
  | free {t : ℝ} {x x' y y' : E × E} (s : ℝ) (hs : 0 ≤ s) :
      ItinChain t (flow0 s x) (flow0 s x') y y' → ItinChain (s + t) x x' y y'
  | hit {t : ℝ} {x x' y y' : E × E} (c : E) (r : ℝ) (hr : 0 < r) (h : Hit c r x)
      (h' : Hit c r x') (s : ℝ) (hs : h.τ ≤ s) (hs' : h'.τ ≤ s) :
      ItinChain t (h.state s) (h'.state s) y y' → ItinChain (s + t) x x' y y'

namespace ItinChain

variable {t : ℝ} {x x' y y' : E × E}

/-- The total time of a chain is non negative. -/
lemma time_nonneg (hc : ItinChain t x x' y y') : 0 ≤ t := by
  induction hc with
  | nil => exact le_rfl
  | free s hs _ ih => linarith
  | hit c r hr h h' s hs hs' _ ih => linarith [h.τ_nonneg]

/-- Velocities stay of norm one along a chain. -/
lemma norm_snd (hc : ItinChain t x x' y y') :
    ‖x.2‖ = 1 → ‖x'.2‖ = 1 → ‖y.2‖ = 1 ∧ ‖y'.2‖ = 1 := by
  induction hc with
  | nil => exact fun hp hp' => ⟨hp, hp'⟩
  | free s hs _ ih => exact fun hp hp' => ih hp hp'
  | hit c r hr h h' s hs hs' _ ih =>
    exact fun hp hp' => ih (h.norm_pout hr hp) (h'.norm_pout hr hp')

/-- `𝔪` does not decrease along a chain (**Paper `eq:no-collision-global-cones`** and
**Paper `lem:secant`**, iterated). -/
lemma fm_le (hc : ItinChain t x x' y y') :
    ‖x.2‖ = 1 → ‖x'.2‖ = 1 → fm x x' ≤ fm y y' := by
  induction hc with
  | nil => exact fun _ _ => le_rfl
  | @free t x x' y y' s hs _ ih =>
    intro hp hp'
    have := ih hp hp'
    rw [fm_flow0] at this
    nlinarith [mul_nonneg hs (sq_nonneg ‖x'.2 - x.2‖)]
  | hit c r hr h h' s hs hs' _ ih =>
    intro hp hp'
    exact (h.fm_le hr h' hp hp' hs hs').trans (ih (h.norm_pout hr hp) (h'.norm_pout hr hp'))

/-- **Paper `lem:monotone-inv`** for a pair of points, general case (any number of collisions):
if `|𝔩| ≤ 𝔪` at time `0`, then `|𝔩| ≤ 𝔪` at time `t`. -/
theorem monotone_inv (hc : ItinChain t x x' y y') :
    ‖x.2‖ = 1 → ‖x'.2‖ = 1 → |fl x x'| ≤ fm x x' → |fl y y'| ≤ fm y y' := by
  induction hc with
  | nil => exact fun _ _ hm => hm
  | @free t x x' y y' s hs _ ih =>
    intro hp hp' hm
    apply ih hp hp'
    rw [fl_flow0 s x x' hp hp', fm_flow0]
    nlinarith [mul_nonneg hs (sq_nonneg ‖x'.2 - x.2‖)]
  | hit c r hr h h' s hs hs' _ ih =>
    intro hp hp' hm
    exact ih (h.norm_pout hr hp) (h'.norm_pout hr hp')
      (h.monotone_inv hr h' hp hp' hs hs' hm)

/-- **Paper `lem:distances`**, general case (any number of collisions):
`‖q'(t)-q(t)‖² ≥ ‖q'-q‖² + 2t𝔪(x,x')`. -/
theorem distances (hc : ItinChain t x x' y y') :
    ‖x.2‖ = 1 → ‖x'.2‖ = 1 → ‖x'.1 - x.1‖ ^ 2 + 2 * t * fm x x' ≤ ‖y'.1 - y.1‖ ^ 2 := by
  induction hc with
  | nil => intro _ _; simp
  | @free t x x' y y' s hs hrest ih =>
    intro hp hp'
    have h1 := distances_free s x x'
    have h2 := ih hp hp'
    have h3 : fm x x' ≤ fm (flow0 s x) (flow0 s x') := by
      rw [fm_flow0]; nlinarith [mul_nonneg hs (sq_nonneg ‖x'.2 - x.2‖)]
    have ht := hrest.time_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h3 ht]
  | @hit t x x' y y' c r hr h h' s hs hs' hrest ih =>
    intro hp hp'
    have h1 := h.distances hr h' hp hp' hs hs'
    have h2 := ih (h.norm_pout hr hp) (h'.norm_pout hr hp')
    have h3 := h.fm_le hr h' hp hp' hs hs'
    have ht := hrest.time_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h3 ht]

end ItinChain

/-- **Paper `lem:monotone-inv`**: if `W` is monotone, its velocities have norm one, and any two
points of `W` have the same itinerary up to time `t` (`ItinChain t x x' (Φ x) (Φ x')`), then
`Φ(W)` is monotone. -/
theorem monotone_inv_image {W : Set (E × E)} {t : ℝ} {Φ : E × E → E × E}
    (hW : IsMonotoneSet W) (hunit : ∀ x ∈ W, ‖x.2‖ = 1)
    (hitin : ∀ x ∈ W, ∀ x' ∈ W, ItinChain t x x' (Φ x) (Φ x')) :
    IsMonotoneSet (Φ '' W) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact (hitin x hx x' hx').monotone_inv (hunit x hx) (hunit x' hx') (hW x hx x' hx')

end Billiard3D

end
