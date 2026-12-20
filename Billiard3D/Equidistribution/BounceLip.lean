module

public import Billiard3D.Equidistribution.Average
public import Billiard3D.Equidistribution.CosLast

/-!
# The collision with a given obstacle is Lipschitz, away from the tangencies

`Table.hitO_lipschitz`: for Paper `lem:rotated` (the dependence on `t` of the moved pieces, and the
expansion of the charts).
-/

@[expose] public section

open Set Filter Topology MeasureTheory RealInnerProductSpace
open scoped ENNReal NNReal Quaternion

noncomputable section

namespace Billiard3D

lemma norm_reflect_sub_le {p p' n n' : E3} (hn : ‖n‖ = 1) (hp' : ‖p'‖ = 1) (hn' : ‖n'‖ = 1) :
    ‖(p - (2 * ⟪p, n⟫) • n) - (p' - (2 * ⟪p', n'⟫) • n')‖ ≤ 3 * ‖p - p'‖ + 4 * ‖n - n'‖ := by
  have e : (p - (2 * ⟪p, n⟫) • n) - (p' - (2 * ⟪p', n'⟫) • n') = (p - p') -
      (2 * (⟪p - p', n⟫ + ⟪p', n - n'⟫)) • n - (2 * ⟪p', n'⟫) • (n - n') := by
    rw [inner_sub_left, inner_sub_right]; module
  rw [e]
  have k1 := abs_real_inner_le_norm (p - p') n
  have k2 := abs_real_inner_le_norm p' (n - n')
  have k3 := abs_real_inner_le_norm p' n'
  rw [hn, mul_one] at k1
  rw [hp', one_mul] at k2
  rw [hp', hn', one_mul] at k3
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_two]
  have k4 := abs_add_le ⟪p - p', n⟫ ⟪p', n - n'⟫
  have k5 := mul_le_mul_of_nonneg_right k3 (norm_nonneg (n - n'))
  linarith

set_option maxHeartbeats 800000 in
/-- The collision with one sphere, followed by a flight of duration `s`, is Lipschitz where the cosine is
bounded away from zero. -/
lemma bounceAt_lipschitz {r R m s : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hm : 0 < m) (hs : 0 ≤ s) :
    ∃ L > 0, ∀ (c : E3) (x y : E3 × E3), ‖x.2‖ = 1 → ‖y.2‖ = 1 → ‖x.1 - c‖ ≤ R → ‖y.1 - c‖ ≤ R →
      tanH c r x ≤ -m ^ 2 → tanH c r y ≤ -m ^ 2 →
      ‖flow0 s (bounceAt c r x) - flow0 s (bounceAt c r y)‖ ≤ L * ‖x - y‖ := by
  obtain ⟨S, hS⟩ : ∃ S, S = (1 + R) + R * (2 + R) / m := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = 1 + S + (R + r) := ⟨_, rfl⟩
  have hS₁0 : 0 ≤ S₁ := by rw [hS₁]; positivity
  refine ⟨S₁ + (1 + s) * (3 + 4 * (r⁻¹ * S₁)), by positivity, fun c x y hx hy hxR hyR hxm hym => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ‖x - y‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have d1 : ‖x.1 - y.1‖ ≤ d := hd ▸ norm_fst_le (x - y)
  have d2 : ‖x.2 - y.2‖ ≤ d := hd ▸ norm_snd_le (x - y)
  have eA : (x.1 - c) - (y.1 - c) = x.1 - y.1 := by abel
  -- `⟪q,p⟫`
  have hu : |tanS c x - tanS c y| ≤ (1 + R) * d := by
    have e : tanS c x - tanS c y = ⟪(x.1 - c) - (y.1 - c), x.2⟫ + ⟪y.1 - c, x.2 - y.2⟫ := by
      rw [tanS, tanS, inner_sub_left (x.1 - c), inner_sub_right]; ring
    rw [e, eA]
    refine (abs_add_le _ _).trans ?_
    have k1 := abs_real_inner_le_norm (x.1 - y.1) x.2
    have k2 := abs_real_inner_le_norm (y.1 - c) (x.2 - y.2)
    rw [hx, mul_one] at k1
    have k3 := mul_le_mul hyR d2 (norm_nonneg _) hR
    linarith
  have huR : ∀ z : E3 × E3, ‖z.2‖ = 1 → ‖z.1 - c‖ ≤ R → |tanS c z| ≤ R := fun z hz hzR => by
    have := abs_real_inner_le_norm (z.1 - c) z.2
    rw [hz, mul_one] at this
    exact this.trans hzR
  have ux := huR x hx hxR
  have uy := huR y hy hyR
  -- `h`
  have hh : |tanH c r x - tanH c r y| ≤ 2 * (R * (2 + R)) * d := by
    rw [tanH_eq hx, tanH_eq hy]
    have e : ‖x.1 - c‖ ^ 2 - tanS c x ^ 2 - r ^ 2 - (‖y.1 - c‖ ^ 2 - tanS c y ^ 2 - r ^ 2) =
        (‖x.1 - c‖ - ‖y.1 - c‖) * (‖x.1 - c‖ + ‖y.1 - c‖) -
          (tanS c x - tanS c y) * (tanS c x + tanS c y) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k1 : |‖x.1 - c‖ - ‖y.1 - c‖| ≤ d :=
      (abs_norm_sub_norm_le _ _).trans (by rw [eA]; exact d1)
    have k2 : |‖x.1 - c‖ + ‖y.1 - c‖| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have k3 : |tanS c x + tanS c y| ≤ 2 * R := (abs_add_le _ _).trans (by linarith)
    have k4 := mul_le_mul k1 k2 (abs_nonneg _) hd0
    have k5 := mul_le_mul hu k3 (abs_nonneg _) (by positivity)
    nlinarith
  -- the cosine
  have hw : ∀ z, tanH c r z ≤ -m ^ 2 → m ≤ √(-tanH c r z) := fun z hz =>
    Real.le_sqrt_of_sq_le (by linarith)
  have wx := hw x hxm
  have wy := hw y hym
  have hsq : |√(-tanH c r x) - √(-tanH c r y)| ≤ R * (2 + R) / m * d := by
    have e : (√(-tanH c r x) - √(-tanH c r y)) * (√(-tanH c r x) + √(-tanH c r y)) =
        -(tanH c r x - tanH c r y) := by
      have a1 := Real.sq_sqrt (show 0 ≤ -tanH c r x by nlinarith)
      have a2 := Real.sq_sqrt (show 0 ≤ -tanH c r y by nlinarith)
      ring_nf
      rw [a1, a2]; ring
    have e' := congrArg abs e
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ √(-tanH c r x) + √(-tanH c r y))] at e'
    have k := mul_le_mul_of_nonneg_left (by linarith : 2 * m ≤ √(-tanH c r x) + √(-tanH c r y))
      (abs_nonneg (√(-tanH c r x) - √(-tanH c r y)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith
  have hwr : ∀ z : E3 × E3, √(-tanH c r z) ≤ r := fun z => by
    refine Real.sqrt_le_iff.2 ⟨hr.le, ?_⟩
    rw [tanH]; nlinarith [sq_nonneg ‖tanPerp c z‖]
  -- the time
  obtain ⟨t, ht⟩ : ∃ t : E3 × E3 → ℝ, t = fun z => -tanS c z - √(-tanH c r z) := ⟨_, rfl⟩
  have ht1 : |t x - t y| ≤ S * d := by
    have e : t x - t y = -(tanS c x - tanS c y) - (√(-tanH c r x) - √(-tanH c r y)) := by
      rw [ht]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, hS, add_mul]
    exact add_le_add hu hsq
  have ht2 : |t y| ≤ R + r := by
    rw [ht]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add uy (hwr y)
  -- the point
  obtain ⟨X, hX⟩ : ∃ X : E3 × E3 → E3, X = fun z => z.1 + t z • z.2 := ⟨_, rfl⟩
  have hX1 : ‖X x - X y‖ ≤ S₁ * d := by
    have e : X x - X y = (x.1 - y.1) + (t x - t y) • x.2 + t y • (x.2 - y.2) := by
      rw [hX]; module
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, hx, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, hS₁, add_mul, add_mul,
      one_mul]
    exact add_le_add (add_le_add d1 ht1) (mul_le_mul ht2 d2 (norm_nonneg _) (by positivity))
  have hXr : ∀ z : E3 × E3, ‖z.2‖ = 1 → tanH c r z ≤ -m ^ 2 → ‖r⁻¹ • (X z - c)‖ = 1 := fun z hz hzm => by
    have k := norm_line_sq (c := c) (r := r) hz (t z)
    have e : t z + tanS c z = -√(-tanH c r z) := by rw [ht]; ring
    rw [e, neg_sq, Real.sq_sqrt (by nlinarith), add_neg_cancel, sub_eq_zero] at k
    have k2 : ‖X z - c‖ = r := by
      rw [hX]; exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 k
    rw [norm_smul, k2, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
  obtain ⟨n, hn⟩ : ∃ n : E3 × E3 → E3, n = fun z => r⁻¹ • (X z - c) := ⟨_, rfl⟩
  have nx : ‖n x‖ = 1 := by rw [hn]; exact hXr x hx hxm
  have ny : ‖n y‖ = 1 := by rw [hn]; exact hXr y hy hym
  have hn1 : ‖n x - n y‖ ≤ r⁻¹ * S₁ * d := by
    have e : n x - n y = r⁻¹ • (X x - X y) := by rw [hn]; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), mul_assoc]
    exact mul_le_mul_of_nonneg_left hX1 (inv_pos.2 hr).le
  -- the velocity
  obtain ⟨v, hv⟩ : ∃ v : E3 × E3 → E3, v = fun z => z.2 - (2 * ⟪z.2, n z⟫) • n z := ⟨_, rfl⟩
  have hv1 : ‖v x - v y‖ ≤ (3 + 4 * (r⁻¹ * S₁)) * d := by
    rw [hv]
    refine (norm_reflect_sub_le nx hy ny).trans ?_
    have := mul_le_mul_of_nonneg_left hn1 (by norm_num : (0 : ℝ) ≤ 4)
    calc _ ≤ 3 * d + 4 * (r⁻¹ * S₁ * d) := by linarith
      _ = _ := by ring
  have e1 : ∀ z, flow0 s (bounceAt c r z) = (X z + s • v z, v z) := fun z => by
    rw [hv, hn, hX, ht]; rfl
  rw [e1, e1, ← hd]
  clear e1 hv hn hX ht nx ny hn1 hXr ht1 ht2 hwr hsq wx wy hw hh ux uy huR hu
  have hfin : 0 ≤ (3 + 4 * (r⁻¹ * S₁)) * d := by positivity
  have hf2 : 0 ≤ S₁ * d := by positivity
  have hf3 : 0 ≤ s * ((3 + 4 * (r⁻¹ * S₁)) * d) := mul_nonneg hs hfin
  have e2 : (S₁ + (1 + s) * (3 + 4 * (r⁻¹ * S₁))) * d = S₁ * d + (3 + 4 * (r⁻¹ * S₁)) * d +
      s * ((3 + 4 * (r⁻¹ * S₁)) * d) := by ring
  rw [e2]
  refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
  · show ‖X x + s • v x - (X y + s • v y)‖ ≤ _
    have e : X x + s • v x - (X y + s • v y) = (X x - X y) + s • (v x - v y) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    have := mul_le_mul_of_nonneg_left hv1 hs
    linarith
  · show ‖v x - v y‖ ≤ _
    linarith

private lemma tanS_line {c q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    tanS c (q + t • p, p) = tanS c (q, p) + t := by
  have : q + t • p - c = (q - c) + t • p := by abel
  simp only [tanS, this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
  ring

private lemma tanH_line' {c : E3} {r : ℝ} {q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    tanH c r (q + t • p, p) = tanH c r (q, p) := by
  have : tanPerp c (q + t • p, p) = tanPerp c (q, p) := by
    simp only [tanPerp, tanS_line hp]; module
  rw [tanH, tanH, this]

/-- `bounceAt` depends only on the line. -/
private lemma bounceAt_line {c : E3} {r : ℝ} {q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    bounceAt c r (q + t • p, p) = bounceAt c r (q, p) := by
  have h3 : q + t • p + (-(tanS c (q, p) + t) - √(-tanH c r (q, p))) • p =
      q + (-tanS c (q, p) - √(-tanH c r (q, p))) • p := by module
  simp only [bounceAt, tanS_line hp, tanH_line' hp, h3]

namespace Table

variable {T : Table}

/-- The map `hitO s a` is Lipschitz where the cosine is bounded away from zero, uniformly in the
obstacle. -/
theorem hitO_lipschitz (T : Table) {R m s : ℝ} (hR : 0 ≤ R) (hm : 0 < m) (hs : 0 ≤ s) :
    ∃ L > 0, ∀ (a : Fin T.k × (Fin 3 → ℤ)) (x y : E3 × E3), ‖x.2‖ = 1 → ‖y.2‖ = 1 →
      ‖x.1 - T.ctr a.1 a.2‖ ≤ R → ‖y.1 - T.ctr a.1 a.2‖ ≤ R →
      tanH (T.ctr a.1 a.2) (T.radius a.1) x ≤ -m ^ 2 → tanH (T.ctr a.1 a.2) (T.radius a.1) y ≤ -m ^ 2 →
      ‖T.hitO s a x - T.hitO s a y‖ ≤ L * ‖x - y‖ := by
  choose L hL h using fun i => bounceAt_lipschitz (T.radius_pos i) hR hm hs
  refine ⟨1 + ∑ i, L i, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hL i).le
                           linarith, fun a x y h1 h2 h3 h4 h5 h6 => ?_⟩
  refine (h a.1 _ x y h1 h2 h3 h4 h5 h6).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ a.1)
  linarith

lemma hitO_flow0 {y : E3 × E3} (hy : ‖y.2‖ = 1) (s t : ℝ) (a : Fin T.k × (Fin 3 → ℤ)) :
    T.hitO s a (flow0 t y) = T.hitO s a y := by
  rw [hitO, hitO]
  exact congrArg _ (bounceAt_line (q := y.1) (p := y.2) hy t)

/-- `𝓕_♭` on the points whose next collision is with the obstacle `a`. -/
lemma Fb_eq_hitO {τmin s : ℝ} (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) {y : E3 × E3} (hy : y ∈ T.Sigma s) {i : Fin T.k} {v : Fin 3 → ℤ}
    (hc : T.IsCol y i v (T.tau1 y)) : T.Fb s y = T.hitO s (i, v) y ∧
      tanH (T.ctr i v) (T.radius i) y = -(T.radius i * T.cp s y) ^ 2 ∧ y ∈ T.meetsO (i, v) := by
  have hp := (sigma_subset_Omega h0.le hy).2.1
  have hr := T.radius_pos i
  obtain ⟨k1, k2⟩ := eq_bounceAt hp hc.2.1 hc.2.2
  have h1 := (hit hc).tau_explicit hr hp
  have hcol : T.HasCol y := ⟨_, i, v, hc⟩
  refine ⟨?_, ?_, k1⟩
  · rw [Fb_eqOn hT hg h0 hs hy, F_eq hcol, nrm_eq hc.2.1]
    show flow0 s _ = flow0 s (bounceAt (T.ctr i v) (T.radius i) y)
    rw [bounceAt, ← k2]
  · rw [cp_eq_hit hT hg h0 hs hy hc, h1.1, mul_tanCos hr,
      Real.sq_sqrt (by linarith [show tanH (T.ctr i v) (T.radius i) y < 0 from k1])]
    ring

end Table

end Billiard3D
