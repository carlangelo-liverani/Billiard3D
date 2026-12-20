module

public import Billiard3D.Coupling.CurvatureGap
public import Billiard3D.Setting.Setting
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Two points after a collision with the same sphere, for `lem:update`

The partner after the collision is unique, and two points with the same partner coincide. The proofs
use only the secant form of the cones for the two orbits, not the fronts after the collision.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

section Hits

variable {o : E3} {r : ℝ} {x x' : E3 × E3}

lemma fm_comm (x x' : E3 × E3) : fm x x' = fm x' x := by
  unfold fm
  rw [← neg_sub x.1 x'.1, ← neg_sub x.2 x'.2, inner_neg_neg]

/-- Just after the collision the two orbits still diverge. -/
lemma Hit.cone_out (hr : 0 < r) (h : Hit o r x) (h' : Hit o r x') (hp : ‖x.2‖ = 1)
    (hp' : ‖x'.2‖ = 1) (h0 : 0 ≤ fm x x') : 0 ≤ ⟪h'.point - h.point, h'.pout - h.pout⟫ := by
  have k := h.secant hr h' hp hp' 0
  have n1 := h.norm_pout hr hp
  have n2 := h'.norm_pout hr hp'
  have e1 : ‖h'.pout - h.pout‖ ^ 2 = 2 - 2 * ⟪h'.pout, h.pout⟫ := by
    rw [@norm_sub_sq_real, n1, n2]; ring
  have e2 : fm (h.state 0) (h'.state 0) = ⟪h'.point - h.point, h'.pout - h.pout⟫ -
      (h.τ + h'.τ) / 2 * ‖h'.pout - h.pout‖ ^ 2 := by
    have : (h'.state 0).1 - (h.state 0).1 =
        (h'.point - h.point) + (h.τ • h.pout - h'.τ • h'.pout) := by
      simp only [Hit.state]; module
    rw [fm, this, inner_add_left, e1]
    simp only [Hit.state, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, n1, n2, real_inner_comm h'.pout h.pout]
    ring
  rw [e2] at k
  linarith

/-- The state before the collision is determined by the one after it. -/
lemma Hit.eq_of_out (hr : 0 < r) (h : Hit o r x) (h' : Hit o r x') (h1 : h.point = h'.point)
    (h2 : h.pout = h'.pout) : x.2 = x'.2 := by
  have hn : h.normal = h'.normal := by unfold Hit.normal; rw [h1]
  have key : ∀ {y : E3 × E3} (k : Hit o r y),
      y.2 = k.pout - (2 * ⟪k.pout, k.normal⟫) • k.normal := fun {y} k => by
    have := k.norm_normal hr
    have e : ⟪k.pout, k.normal⟫ = -⟪y.2, k.normal⟫ := by
      rw [Hit.pout, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, this]; ring
    rw [e, Hit.pout]; module
  rw [key h, key h', hn, h2]

lemma Hit.out_inner_nonneg (hr : 0 < r) (h : Hit o r x) :
    ⟪h.point - o, h.pout⟫ = r * -⟪x.2, h.normal⟫ := by
  have hn := h.norm_normal hr
  have e : h.point - o = r • h.normal := by
    rw [Hit.normal, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [e, real_inner_smul_left, Hit.pout, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, real_inner_comm]
  ring

/-- Two points of the sphere on an outgoing line coincide. -/
lemma Hit.point_eq_of_smul (hr : 0 < r) (h : Hit o r x) (h' : Hit o r x') (hp : ‖x.2‖ = 1)
    (h2 : h.pout = h'.pout) {v : ℝ} (hv : h'.point = h.point + v • h.pout) :
    h.point = h'.point := by
  have n1 := h.norm_pout hr hp
  have c1 := h.out_inner_nonneg hr
  have c2 := h'.out_inner_nonneg hr
  have i1 := mul_nonneg hr.le (neg_nonneg.2 h.inner_normal_nonpos)
  have i2 := mul_nonneg hr.le (neg_nonneg.2 h'.inner_normal_nonpos)
  rw [← c1] at i1
  rw [← c2, ← h2] at i2
  have e : h'.point - o = (h.point - o) + v • h.pout := by rw [hv]; abel
  have s1 : ‖h.point - o‖ = r := h.on_sphere
  have s2 : ‖h'.point - o‖ = r := h'.on_sphere
  have s3 : ‖h'.point - o‖ ^ 2 = r ^ 2 + 2 * v * ⟪h.point - o, h.pout⟫ + v ^ 2 := by
    rw [e, @norm_add_sq_real, s1, real_inner_smul_right, norm_smul, n1, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  rw [e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, n1] at i2
  rw [s2] at s3
  have : v = 0 := by
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · nlinarith
    · exact hv0
    · nlinarith [mul_nonneg hv0.le i1]
  rw [hv, this, zero_smul, add_zero]

/-- The orbits do not cross each other after the collision. -/
lemma Hit.eq_of_meet (hr : 0 < r) (h : Hit o r x) (h' : Hit o r x') (hp : ‖x.2‖ = 1)
    (hp' : ‖x'.2‖ = 1) (h0 : 0 ≤ fm x x') {a a' : ℝ} (ha : 0 < a + a')
    (he : h.point + a • h.pout = h'.point + a' • h'.pout) : x.2 = x'.2 := by
  have k := h.cone_out hr h' hp hp' h0
  have n1 := h.norm_pout hr hp
  have n2 := h'.norm_pout hr hp'
  have e1 : ‖h'.pout - h.pout‖ ^ 2 = 2 - 2 * ⟪h'.pout, h.pout⟫ := by
    rw [@norm_sub_sq_real, n1, n2]; ring
  have e : h'.point - h.point = a • h.pout - a' • h'.pout := by
    rw [sub_eq_sub_iff_add_eq_add, ← he]; abel
  have e2 : ⟪h'.point - h.point, h'.pout - h.pout⟫ =
      -((a + a') / 2 * ‖h'.pout - h.pout‖ ^ 2) := by
    rw [e, e1]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, n1, n2, real_inner_comm h'.pout h.pout]
    ring
  have hP : h.pout = h'.pout := by
    have : ‖h'.pout - h.pout‖ ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos (half_pos ha) (not_le.1 hc)
      linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  refine h.eq_of_out hr h' (h.point_eq_of_smul hr h' hp hP (v := a - a') ?_) hP
  rw [← sub_eq_iff_eq_add', e, ← hP]; module

/-- Two orbits that, a time `s` after the collision, are on a line of direction `P` coincide, if
their momenta are within `η` of `P` and `2η < cos φ`. -/
lemma Hit.eq_of_line (hr : 0 < r) (h : Hit o r x) (h' : Hit o r x') (hp : ‖x.2‖ = 1)
    (hp' : ‖x'.2‖ = 1) (h0 : 0 ≤ fm x x') {s η v : ℝ} (hs : 0 < s) {P : E3} (hP : ‖P‖ = 1)
    (he : h'.point + s • h'.pout = h.point + s • h.pout + v • P)
    (g : ‖h.pout - P‖ ≤ η) (g' : ‖h'.pout - P‖ ≤ η) (hc : 2 * η < -⟪x.2, h.normal⟫)
    (hc' : 2 * η < -⟪x'.2, h'.normal⟫) : x.2 = x'.2 := by
  wlog hv : 0 ≤ v generalizing x x' v
  · exact (this h' h hp' hp (by rwa [fm_comm]) (v := -v) (by rw [he]; module) g' g hc' hc
      (by linarith)).symm
  have k := h.cone_out hr h' hp hp' h0
  have n1 := h.norm_pout hr hp
  have n2 := h'.norm_pout hr hp'
  have hη : 0 ≤ η := (norm_nonneg _).trans g
  obtain ⟨D, hD⟩ : ∃ D, D = h'.pout - h.pout := ⟨_, rfl⟩
  have e : h'.point - h.point = v • P - s • D := by
    rw [hD, smul_sub, sub_eq_iff_eq_add]
    have := congrArg (fun q => q - s • h'.pout) he
    simp only [add_sub_cancel_right] at this
    rw [this]; abel
  rw [← hD, e, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at k
  -- `s ‖D‖ ≤ v η`
  have i1 : ⟪P, D⟫ ≤ η * ‖D‖ := by
    have a1 : ⟪P, D⟫ = (‖h.pout - P‖ ^ 2 - ‖h'.pout - P‖ ^ 2) / 2 := by
      rw [@norm_sub_sq_real, @norm_sub_sq_real, n1, n2, hP, hD, inner_sub_right,
        real_inner_comm P h.pout, real_inner_comm P h'.pout]
      ring
    have a2 : ‖h.pout - P‖ - ‖h'.pout - P‖ ≤ ‖D‖ := by
      have := norm_sub_norm_le (h.pout - P) (h'.pout - P)
      rwa [sub_sub_sub_cancel_right, norm_sub_rev h.pout h'.pout, ← hD] at this
    have a3 := mul_le_mul_of_nonneg_right a2
      (add_nonneg (norm_nonneg (h.pout - P)) (norm_nonneg (h'.pout - P)))
    have a4 := mul_le_mul_of_nonneg_left (add_le_add g g') (norm_nonneg D)
    rw [a1]
    nlinarith
  have i2 : s * ‖D‖ ≤ v * η := by
    rcases (norm_nonneg D).eq_or_lt with h1 | h1
    · rw [← h1, mul_zero]; positivity
    · refine le_of_mul_le_mul_right ?_ h1
      nlinarith [mul_le_mul_of_nonneg_left i1 hv]
  -- the points on the sphere
  have s1 : ‖h.point - o‖ = r := h.on_sphere
  have s2 : ‖h'.point - o‖ = r := h'.on_sphere
  have e' : h'.point - o = (h.point - o) + (h'.point - h.point) := by abel
  have i3 : ⟪h.point - o, h'.point - h.point⟫ ≤ 0 := by
    have := congrArg (fun q => ‖q‖ ^ 2) e'
    rw [@norm_add_sq_real, s1, s2] at this
    nlinarith [sq_nonneg ‖h'.point - h.point‖]
  have i4 : ⟪h.point - o, h'.point - h.point⟫ ≥ v * (r * (-⟪x.2, h.normal⟫ - 2 * η)) := by
    have b1 : h'.point - h.point = v • h.pout - (v • (h.pout - P) + s • D) := by rw [e]; module
    have b2 : ‖v • (h.pout - P) + s • D‖ ≤ 2 * (v * η) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv,
        abs_of_pos hs]
      linarith [mul_le_mul_of_nonneg_left g hv]
    have b3 := (real_inner_le_norm (h.point - o) (v • (h.pout - P) + s • D)).trans
      (mul_le_mul_of_nonneg_left b2 (norm_nonneg _))
    rw [s1] at b3
    rw [b1, inner_sub_right, real_inner_smul_right, h.out_inner_nonneg hr]
    linarith
  have hv0 : v = 0 := by
    rcases hv.eq_or_lt with h1 | h1
    · exact h1.symm
    · have := mul_pos h1 (mul_pos hr (sub_pos.2 hc)); linarith
  have hD0 : D = 0 := by
    rw [hv0, zero_mul] at i2
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right i2 hs) (norm_nonneg _))
  refine h.eq_of_out hr h' ?_ (sub_eq_zero.1 (hD ▸ hD0)).symm
  rw [hv0, hD0, zero_smul, smul_zero, sub_zero] at e
  exact (sub_eq_zero.1 e).symm

end Hits

/-- The gap of the momenta after the collision, for two orbits at distance `d`, if `cos φ ≥ c` at
the first one and `G d ≤ c²`. -/
lemma pout_gap {r Tm : ℝ} (hr : 0 < r) (hT : 0 ≤ Tm) : ∃ G, 1 ≤ G ∧
    ∀ (o : E3) (x z : E3 × E3) (h : Hit o r x) (h' : Hit o r z) (c d : ℝ), ‖x.2‖ = 1 → ‖z.2‖ = 1 →
      h.τ ≤ Tm → h'.τ ≤ Tm → 0 < c → c ≤ -⟪x.2, h.normal⟫ → ‖x - z‖ ≤ d → G * d ≤ c ^ 2 →
      ‖h.pout - h'.pout‖ ≤ G * (d / c) := by
  obtain ⟨G, hG, hgap⟩ := reg_gap (E := E3) hr hT
  obtain ⟨R, hR⟩ : ∃ R, R = r + Tm := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * R * (2 + R) / r ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨1 + 2 * G + 2 * K, by linarith, fun o x z h h' c d hp hp' hτ hτ' hc hk hd hsm => ?_⟩
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have d1 : ‖x.1 - z.1‖ ≤ d := (norm_fst_le (x - z)).trans hd
  have d2 : ‖x.2 - z.2‖ ≤ d := (norm_snd_le (x - z)).trans hd
  have q1 : ‖x.1 - o‖ ≤ R := by
    have := h.norm_sub_le hp hτ (q := x.1) (d := 0) (by simp)
    rwa [add_zero, ← hR] at this
  have q2 : ‖z.1 - o‖ ≤ R := by
    have := h'.norm_sub_le hp' hτ' (q := z.1) (d := 0) (by simp)
    rwa [add_zero, ← hR] at this
  have hk' : c / 2 ≤ -⟪z.2, h'.normal⟫ := by
    have a1 := h.tanH_eq hr hp
    have a2 := h'.tanH_eq hr hp'
    rw [Billiard3D.tanH_eq hp] at a1
    rw [Billiard3D.tanH_eq hp'] at a2
    have b1 : |‖x.1 - o‖ ^ 2 - ‖z.1 - o‖ ^ 2| ≤ 2 * R * d := by
      have : |‖x.1 - o‖ - ‖z.1 - o‖| ≤ d := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rwa [sub_sub_sub_cancel_right]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) this (abs_nonneg _) (by positivity)
    have t1 := abs_tanS_le hp q1
    have t2 := abs_tanS_le hp' q2
    have b2 : |tanS o x - tanS o z| ≤ (1 + R) * d := by
      have : tanS o x - tanS o z = ⟪x.1 - z.1, x.2⟫ + ⟪z.1 - o, x.2 - z.2⟫ := by
        unfold tanS
        rw [← sub_sub_sub_cancel_right x.1 z.1 o, inner_sub_left (x.1 - o), inner_sub_right]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      have c1 := abs_real_inner_le_norm (x.1 - z.1) x.2
      have c2 := (abs_real_inner_le_norm (z.1 - o) (x.2 - z.2)).trans
        (mul_le_mul q2 d2 (norm_nonneg _) hR0.le)
      rw [hp, mul_one] at c1
      linarith
    have b3 : |tanS o x ^ 2 - tanS o z ^ 2| ≤ 2 * R * ((1 + R) * d) := by
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) b2 (abs_nonneg _) (by positivity)
    obtain ⟨k, ek⟩ : ∃ k, k = -⟪x.2, h.normal⟫ := ⟨_, rfl⟩
    obtain ⟨k', ek'⟩ : ∃ k, k = -⟪z.2, h'.normal⟫ := ⟨_, rfl⟩
    have e1 : ⟪x.2, h.normal⟫ = -k := by rw [ek]; ring
    have e2 : ⟪z.2, h'.normal⟫ = -k' := by rw [ek']; ring
    have k0 : 0 ≤ k' := by rw [ek']; exact neg_nonneg.2 h'.inner_normal_nonpos
    rw [e1] at a1
    rw [e2] at a2
    rw [← ek] at hk
    rw [← ek']
    have b4 : r ^ 2 * (k ^ 2 - k' ^ 2) ≤ r ^ 2 * (K * d) := by
      have : r ^ 2 * (K * d) = 2 * R * (2 + R) * d := by rw [hK]; field_simp
      rw [this]
      nlinarith [abs_le.1 b1, abs_le.1 b3]
    have b5 := le_of_mul_le_mul_left b4 (by positivity)
    have b6 : c ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hc.le hk 2
    have b7 : 2 * (K * d) ≤ c ^ 2 := by nlinarith [mul_nonneg hG hd0]
    refine (sq_le_sq₀ (by positivity) k0).1 ?_
    nlinarith
  obtain ⟨-, -, -, g, -⟩ := hgap o x z h h' (c / 2) d hp hp' hτ hτ' (by linarith) (by linarith) hk'
    d1 d2
  have e : ∀ {y : E3 × E3} (k : Hit o r y), reflOp k.normal y.2 = k.pout := fun _ => rfl
  rw [e, e] at g
  refine g.trans ?_
  have : G * (d / (c / 2)) = 2 * G * (d / c) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Billiard3D
