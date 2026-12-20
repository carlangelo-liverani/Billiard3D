module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Paper, App. `app:periodic`. Periodic orbits by convexity: the elementary inequalities

A closed polygon of minimal length, with vertices in given balls, is compared with an orbit of the
billiard that visits the same balls. No stable manifold is used: everything follows from the
first variation of the length (`ncone_of_min`) and from the convexity of the balls.
-/

@[expose] public section

open RealInnerProductSpace Metric

namespace Billiard3D

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `a` is in the normal cone of `C` at `z`. -/
def NCone (C : Set E) (z a : E) : Prop := ∀ x ∈ C, ⟪a, x - z⟫ ≤ 0

/-- First variation of the length at a vertex of a minimal polygon. -/
theorem ncone_of_min {C : Set E} (hC : Convex ℝ C) {z a b : E} (hz : z ∈ C)
    (hza : z ≠ a) (hzb : z ≠ b)
    (hmin : ∀ x ∈ C, ‖z - a‖ + ‖b - z‖ ≤ ‖x - a‖ + ‖b - x‖) :
    NCone C z (‖b - z‖⁻¹ • (b - z) - ‖z - a‖⁻¹ • (z - a)) := by
  intro x hx
  have hA : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hB : 0 < ‖b - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzb.symm)
  -- for `ε ∈ (0,1]`, `‖w + ε h‖ ≤ ‖w‖ + ε ⟪w,h⟫/‖w‖ + ε² ‖h‖²/(2‖w‖)`
  have key : ∀ w h : E, 0 < ‖w‖ → ∀ ε : ℝ,
      ‖w + ε • h‖ ≤ ‖w‖ + ε * (‖w‖⁻¹ * ⟪w, h⟫) + ε ^ 2 * (‖h‖ ^ 2 / (2 * ‖w‖)) := by
    intro w h hw ε
    have h1 : ‖w + ε • h‖ ^ 2 = ‖w‖ ^ 2 + 2 * (ε * ⟪w, h⟫) + ε ^ 2 * ‖h‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : 2 * ‖w‖ * ‖w + ε • h‖ ≤ ‖w‖ ^ 2 + ‖w + ε • h‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w‖ - ‖w + ε • h‖)]
    have h3 : ‖w‖ + ε * (‖w‖⁻¹ * ⟪w, h⟫) + ε ^ 2 * (‖h‖ ^ 2 / (2 * ‖w‖)) =
        (‖w‖ ^ 2 + ‖w + ε • h‖ ^ 2) / (2 * ‖w‖) := by
      rw [h1]; field_simp; ring
    rw [h3, le_div_iff₀ (by positivity)]
    linarith
  set h := x - z with hh
  set I := ⟪‖b - z‖⁻¹ • (b - z) - ‖z - a‖⁻¹ • (z - a), h⟫ with hI
  set K := ‖h‖ ^ 2 / (2 * ‖z - a‖) + ‖h‖ ^ 2 / (2 * ‖b - z‖) with hK
  have hK0 : 0 ≤ K := by positivity
  have hineq : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → I ≤ ε * K := by
    intro ε h0 h1
    have hmem : z + ε • h ∈ C := by
      have := hC.add_smul_sub_mem hz hx ⟨h0.le, h1⟩
      simpa [hh] using this
    have e1 := key (z - a) h hA ε
    have e2 := key (b - z) (-h) hB ε
    have e3 := hmin _ hmem
    have r1 : z + ε • h - a = z - a + ε • h := by abel
    have r2 : b - (z + ε • h) = b - z + ε • (-h) := by rw [smul_neg]; abel
    rw [r1, r2] at e3
    rw [inner_neg_right, norm_neg] at e2
    have hI' : I = ‖b - z‖⁻¹ * ⟪b - z, h⟫ - ‖z - a‖⁻¹ * ⟪z - a, h⟫ := by
      rw [hI, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have : ε * I ≤ ε * (ε * K) := by rw [hI', hK]; nlinarith
    exact le_of_mul_le_mul_left this h0
  by_contra hpos
  push Not at hpos
  have h1 := hineq (min 1 (I / (2 * (K + 1)))) (by positivity) (min_le_left _ _)
  have h2 : min 1 (I / (2 * (K + 1))) * K ≤ I / (2 * (K + 1)) * K :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hK0
  have h3 : I / (2 * (K + 1)) * K < I := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- The free flight. -/
theorem flight {u p : E} (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) (s t : ℝ) :
    ⟪s • u - t • p, u - p⟫ = (s + t) / 2 * ‖u - p‖ ^ 2 := by
  rw [norm_sub_sq_real, hu, hp, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hp, real_inner_comm u p]
  ring

/-- A collision: the vertex `z` of the polygon against the true collision point `c + r n`, with
`p₊ - p₋ = 2κ n`, `κ = cos φ`. -/
theorem collision {c z n a : E} {r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hn : ‖n‖ = 1)
    (hz : z ∈ closedBall c r) (ha : NCone (closedBall c r) z a) :
    κ / r * ‖z - (c + r • n)‖ ^ 2 ≤ ⟪z - (c + r • n), a - (2 * κ) • n⟫ := by
  have hx : c + r • n ∈ closedBall c r := by
    simp [norm_smul, hn, abs_of_pos hr]
  have h1 := ha _ hx
  have h2 : ‖z - c‖ ^ 2 ≤ r ^ 2 := by
    have : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  set d := z - (c + r • n) with hd
  have h3 : z - c = d + r • n := by rw [hd]; abel
  rw [h3, norm_add_sq_real, inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs] at h2
  have h4 : ⟪a, c + r • n - z⟫ = -⟪d, a⟫ := by
    rw [show c + r • n - z = -d by rw [hd]; abel, inner_neg_right, real_inner_comm]
  rw [h4] at h1
  rw [inner_sub_right, inner_smul_right, div_mul_eq_mul_div, div_le_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_left (show ‖d‖ ^ 2 + 2 * (r * ⟪d, n⟫) ≤ 0 by linarith) hκ]

/-- **Paper `lem:per-step`** One flight and one collision. `D i = z i - x i`, `P i = u i - p i` are the differences of the
positions and of the velocities after the collision `i`; `q i = ⟪D i, P i⟫`. The flight goes from
`i` to `i + 1`, where the collision has `cos φ = κ` and radius `r`. -/
theorem step {D D' u p u' p' c n z : E} {s t τ r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hn : ‖n‖ = 1)
    (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) (hs : τ ≤ s) (ht : τ ≤ t) (hD : D' = D + (s • u - t • p))
    (hD' : D' = z - (c + r • n)) (hz : z ∈ closedBall c r) (ha : NCone (closedBall c r) z (u' - u))
    (hp' : p' - p = (2 * κ) • n) :
    τ * ‖u - p‖ ^ 2 + κ / r * ‖D'‖ ^ 2 ≤ ⟪D', u' - p'⟫ - ⟪D, u - p⟫ := by
  have h1 := collision hr hκ hn hz ha
  rw [← hD', ← hp'] at h1
  have h2 := flight hu hp s t
  have h3 : ⟪D', u - p⟫ = ⟪D, u - p⟫ + (s + t) / 2 * ‖u - p‖ ^ 2 := by
    rw [hD, inner_add_left, h2]
  have h4 : ⟪D', u' - u - (p' - p)⟫ = ⟪D', u' - p'⟫ - ⟪D', u - p⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h4] at h1
  nlinarith [sq_nonneg ‖u - p‖, mul_le_mul_of_nonneg_right
    (show τ ≤ (s + t) / 2 by linarith) (sq_nonneg ‖u - p‖)]

/-- The closing estimate. `D`, `P` are the differences at time `0`, `D - e`, `P - f` those at time
`k`, when the orbit comes back with errors `e`, `f`. -/
theorem closing {D P e f : E} {m δ S : ℝ} (hm : 0 < m) (he : ‖e‖ ≤ δ) (hf : ‖f‖ ≤ δ)
    (hP : ‖P‖ ^ 2 ≤ S)
    (h : m * (S + ‖D - e‖ ^ 2) ≤ ⟪D - e, P - f⟫ - ⟪D, P⟫) :
    S + ‖D - e‖ ^ 2 ≤ 2 * δ ^ 2 / m ^ 2 := by
  have h1 : ⟪D - e, P - f⟫ - ⟪D, P⟫ = -⟪D - e, f⟫ - ⟪e, P⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (D - e) f)
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm e P)
  have h4 : ‖D - e‖ * ‖f‖ ≤ ‖D - e‖ * δ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
  have h5 : ‖e‖ * ‖P‖ ≤ δ * ‖P‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
  set x := ‖D - e‖
  set y := ‖P‖
  set X := S + x ^ 2
  have h6 : m * X ≤ δ * (x + y) := by rw [h1] at h; linarith
  have h7 : (x + y) ^ 2 ≤ 2 * X := by simp only [X]; nlinarith [sq_nonneg (x - y)]
  have hX : 0 ≤ X := by simp only [X]; nlinarith [sq_nonneg x, sq_nonneg y]
  have h8 : (m * X) ^ 2 ≤ δ ^ 2 * (2 * X) := by
    calc (m * X) ^ 2 ≤ (δ * (x + y)) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      _ = δ ^ 2 * (x + y) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  rcases hX.eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith [sq_nonneg δ]
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- A good collision (`cos φ / r ≥ m`) controls `q` by its increment. -/
theorem good {D P : E} {m q₀ q₂ : ℝ} (hm : 0 < m) (h1 : m * ‖D‖ ^ 2 ≤ ⟪D, P⟫ - q₀)
    (h2 : m * ‖P‖ ^ 2 ≤ q₂ - ⟪D, P⟫) : |⟪D, P⟫| ≤ (2 * m)⁻¹ * (q₂ - q₀) := by
  have h := abs_real_inner_le_norm D P
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖D‖ - ‖P‖)]

/-- **Paper `lem:per-refl`** If the velocity changes at the vertex, the vertex is on the sphere and the polygon is
reflected there, not tangentially. -/
theorem reflection {c z u u' : E} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hne : u ≠ u') (hz : z ∈ closedBall c r) (ha : NCone (closedBall c r) z (u - u')) :
    ‖z - c‖ = r ∧ 0 < ⟪u, z - c⟫ ∧ ⟪u', z - c⟫ < 0 ∧
      u = u' - (2 * ⟪u', r⁻¹ • (z - c)⟫) • (r⁻¹ • (z - c)) := by
  set a := u - u' with hadef
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hzr : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
  have h1 := ha (c + (r * ‖a‖⁻¹) • a) (by
    simp [norm_smul, abs_of_pos hr, ha0.ne'])
  have h2 : ⟪a, c + (r * ‖a‖⁻¹) • a - z⟫ = r * ‖a‖ - ⟪a, z - c⟫ := by
    rw [show c + (r * ‖a‖⁻¹) • a - z = (r * ‖a‖⁻¹) • a - (z - c) by abel, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [h2] at h1
  have h3 := real_inner_le_norm a (z - c)
  have h4 : ‖z - c‖ = r := le_antisymm hzr (le_of_mul_le_mul_left (by nlinarith) ha0)
  have h5 : ⟪a, z - c⟫ = ‖a‖ * ‖z - c‖ := by rw [h4] at h3 ⊢; linarith
  have h6 : ‖a‖ • (z - c) = r • a := by
    have := inner_eq_norm_mul_iff_real.1 h5
    rw [h4] at this; exact this.symm
  have h7 : ⟪u, a⟫ = ‖a‖ ^ 2 / 2 := by
    rw [hadef, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu, hu']; ring
  have h8 : ⟪u', a⟫ = -(‖a‖ ^ 2 / 2) := by
    rw [hadef, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu, hu',
      real_inner_comm]; ring
  have h9 : z - c = (r * ‖a‖⁻¹) • a := by
    rw [mul_comm, mul_smul, ← h6, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  refine ⟨h4, ?_, ?_, ?_⟩
  · rw [h9, inner_smul_right, h7]; positivity
  · rw [h9, inner_smul_right, h8]
    have : 0 < r * ‖a‖⁻¹ * (‖a‖ ^ 2 / 2) := by positivity
    linarith
  · have h10 : r⁻¹ • (z - c) = ‖a‖⁻¹ • a := by
      rw [h9, smul_smul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [h10, inner_smul_right, h8, smul_smul]
    have : 2 * (‖a‖⁻¹ * -(‖a‖ ^ 2 / 2)) * ‖a‖⁻¹ = -1 := by field_simp
    rw [this, neg_one_smul, sub_neg_eq_add, hadef]; abel

/-- Exponential growth of the positive values: one window. -/
theorem window {q : ℕ → ℝ} (hq : Monotone q) {K : ℝ} (hK : 0 < K) {m a : ℕ}
    (hgood : ∃ i, a ≤ i ∧ i + 2 ≤ a + m ∧ |q (i + 1)| ≤ K * (q (i + 2) - q i)) :
    (0 ≤ q a → (1 + K⁻¹) * q a ≤ q (a + m)) ∧
      (q (a + m) ≤ 0 → (1 + K⁻¹) * -q (a + m) ≤ -q a) := by
  obtain ⟨i, h1, h2, h3⟩ := hgood
  have a1 := hq h1
  have a2 := hq h2
  have a3 := hq (show i ≤ i + 1 by omega)
  have a4 := hq (show i + 1 ≤ i + 2 by omega)
  have h4 : K⁻¹ * |q (i + 1)| ≤ q (i + 2) - q i := by
    rw [inv_mul_le_iff₀ hK]; exact h3
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  constructor
  · intro h0
    have : K⁻¹ * q a ≤ K⁻¹ * |q (i + 1)| :=
      mul_le_mul_of_nonneg_left ((a1.trans a3).trans (le_abs_self _)) hKi.le
    linarith
  · intro h0
    have : K⁻¹ * -q (a + m) ≤ K⁻¹ * |q (i + 1)| :=
      mul_le_mul_of_nonneg_left ((by linarith : -q (a + m) ≤ -q (i + 1)).trans (neg_le_abs _)) hKi.le
    linarith

/-- Iterated: the positive part decays away from the right end. -/
theorem decay_pos {q : ℕ → ℝ} (hq : Monotone q) {K : ℝ} (hK : 0 < K) {m k : ℕ}
    (hgood : ∀ a, a + m ≤ k → ∃ i, a ≤ i ∧ i + 2 ≤ a + m ∧ |q (i + 1)| ≤ K * (q (i + 2) - q i))
    (j a : ℕ) (hj : a + j * m ≤ k) : (1 + K⁻¹) ^ j * max (q a) 0 ≤ max (q k) 0 := by
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  induction j generalizing a with
  | zero => simpa using max_le_max_right 0 (hq (by omega : a ≤ k))
  | succ j ih =>
    have e : a + m + j * m = a + (j + 1) * m := by ring
    have h1 := ih (a + m) (by omega)
    have h2 := (window hq hK (hgood a (by nlinarith))).1
    refine le_trans ?_ h1
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total 0 (q a) with h | h
    · rw [max_eq_left h]; exact (h2 h).trans (le_max_left _ _)
    · rw [max_eq_right h, mul_zero]; exact le_max_right _ _

/-- Iterated: the negative part decays away from the left end. -/
theorem decay_neg {q : ℕ → ℝ} (hq : Monotone q) {K : ℝ} (hK : 0 < K) {m k : ℕ}
    (hgood : ∀ a, a + m ≤ k → ∃ i, a ≤ i ∧ i + 2 ≤ a + m ∧ |q (i + 1)| ≤ K * (q (i + 2) - q i))
    (j a : ℕ) (hj : j * m ≤ a) (hak : a ≤ k) :
    (1 + K⁻¹) ^ j * max (-q a) 0 ≤ max (-q 0) 0 := by
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  induction j generalizing a with
  | zero => simpa using max_le_max_right 0 (neg_le_neg (hq (Nat.zero_le a)))
  | succ j ih =>
    have e : (j + 1) * m = j * m + m := by ring
    obtain ⟨b, rfl⟩ : ∃ b, a = b + m := ⟨a - m, by omega⟩
    have h1 := ih b (by omega) (by omega)
    have h2 := (window hq hK (hgood b hak)).2
    refine le_trans ?_ h1
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total 0 (q (b + m)) with h | h
    · rw [max_eq_right (by linarith : -q (b + m) ≤ 0), mul_zero]; exact le_max_right _ _
    · rw [max_eq_left (by linarith : 0 ≤ -q (b + m))]; exact (h2 h).trans (le_max_left _ _)

/-- Three displacements congruent to the basis modulo 2 are independent. -/
theorem indep_of_parity (w : Fin 3 → Fin 3 → ℤ)
    (h : ∀ i j, ((w i j : ℤ) : ZMod 2) = if i = j then 1 else 0) :
    LinearIndependent ℝ (fun j i => (w j i : ℝ)) := by
  have hdet : ((Matrix.of w).det : ZMod 2) = 1 := by
    have := (Int.castRingHom (ZMod 2)).map_det (Matrix.of w)
    have e : (Int.castRingHom (ZMod 2)).mapMatrix (Matrix.of w) = 1 := by
      ext i j; simp [Matrix.one_apply, h]
    rw [e, Matrix.det_one] at this
    simpa using this
  have h0 : (Matrix.of w).det ≠ 0 := by
    intro h0; rw [h0] at hdet; simp at hdet
  have h1 : (Matrix.of fun j i => (w j i : ℝ)).det ≠ 0 := by
    have := (Int.castRingHom ℝ).map_det (Matrix.of w)
    have e : (Int.castRingHom ℝ).mapMatrix (Matrix.of w) = Matrix.of fun j i => (w j i : ℝ) := by
      ext i j; simp
    rw [e] at this
    rw [← this]; simpa using h0
  exact Matrix.linearIndependent_rows_of_det_ne_zero h1

end Polygon

end Billiard3D
