module

public import Billiard3D.Coupling.FlatPairsCore

/-!
# Geometry of two partners near a collision (for Paper `lem:mismatch`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ : E2}

/-- The flight time `u` between a point and its partner is at most `s_♭/4` if the gap `d` is small:
the two orbits leave the same obstacle at distance at most `C √d`. -/
lemma abs_partner_time_le {c : TableConst} (hc : T.IsConst c) {x x' : E3 × E3} {u d : ℝ}
    (hx : x ∈ T.Sigma c.sf) (hx' : x' ∈ T.Sigma c.sf) (hu : |u| ≤ c.sf / 2)
    (hq : (flow0 u x').1 = x.1) (hd : ‖x.2 - x'.2‖ ≤ d) (h1 : d ≤ 1 / 8)
    (h2 : 192 * c.κ⁻¹ * d < c.sf) : |u| ≤ c.sf / 4 := by
  have hs := c.sf_pos
  have hsτ : c.τmin = 4 * c.sf := by unfold TableConst.sf; ring
  have hκ := inv_pos.2 c.κ_pos
  obtain ⟨y, hy, rfl⟩ := hc.sep.exists_base c.sf_lt_τmin hx
  obtain ⟨y', hy', rfl⟩ := hc.sep.exists_base c.sf_lt_τmin hx'
  obtain ⟨hp, i, z, hi, hi2⟩ := hy
  obtain ⟨hp', j, v, hj, hj2⟩ := hy'
  simp only [flow0] at hq hd
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have e : y'.1 - y.1 = c.sf • (y.2 - y'.2) - u • y'.2 := by
    have : y.1 = y'.1 + c.sf • y'.2 + u • y'.2 - c.sf • y.2 := by rw [hq]; module
    rw [this]; module
  have hn := norm_sub_le (c.sf • (y.2 - y'.2)) (u • y'.2)
  have hn' : |u| ≤ ‖y'.1 - y.1‖ + c.sf * d := by
    have h3 : u • y'.2 = c.sf • (y.2 - y'.2) - (y'.1 - y.1) := by rw [e]; module
    have h4 := (congrArg norm h3).trans_le (norm_sub_le _ _)
    rw [norm_smul, norm_smul, hp', mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs] at h4
    linarith [mul_le_mul_of_nonneg_left hd hs.le]
  rw [← e, norm_smul, norm_smul, hp', mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs] at hn
  have hsd := mul_le_mul_of_nonneg_left hd hs.le
  have hsd1 := mul_le_mul_of_nonneg_left h1 hs.le
  by_contra hlt
  rw [not_le] at hlt
  -- the obstacle is the same
  have hij : (i, z) = (j, v) := by
    by_contra hne
    have h3 := hc.sep.far hi hne
    have h4 : ‖y.1 - T.ctr j v‖ ≤ ‖y'.1 - y.1‖ + ‖y'.1 - T.ctr j v‖ := by
      rw [norm_sub_rev y'.1 y.1]
      simpa using norm_add_le (y.1 - y'.1) (y'.1 - T.ctr j v)
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
  obtain ⟨o, ho⟩ : ∃ o, o = T.ctr i z := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = T.radius i := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ T.radius_pos i
  have hrκ : r ≤ c.κ⁻¹ := hr ▸ hc.radius_le i
  rw [← ho, ← hr] at hi hj
  rw [← ho] at hi2 hj2
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = y'.1 - y.1 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = y.2 - y'.2 := ⟨_, rfl⟩
  rw [← hΔ] at e hn hn'
  rw [← hδ] at e hd hn
  have hA : ‖Δ‖ ^ 2 = -2 * ⟪Δ, y.1 - o⟫ := by
    have : y'.1 - o = (y.1 - o) + Δ := by rw [hΔ]; abel
    have h3 := congrArg (fun v => ‖v‖ ^ 2) this
    simp only [@norm_add_sq_real, hi, hj, real_inner_comm Δ] at h3
    linarith
  have hB : ‖Δ‖ ^ 2 = 2 * ⟪Δ, y'.1 - o⟫ := by
    have : y.1 - o = (y'.1 - o) - Δ := by rw [hΔ]; abel
    have h3 := congrArg (fun v => ‖v‖ ^ 2) this
    simp only [@norm_sub_sq_real, hi, hj, real_inner_comm Δ] at h3
    linarith
  have i1 : |⟪δ, y.1 - o⟫| ≤ d * r := (abs_real_inner_le_norm _ _).trans (by
    rw [hi]; exact mul_le_mul_of_nonneg_right hd hr0.le)
  have i2 : |⟪δ, y'.1 - o⟫| ≤ d * r := (abs_real_inner_le_norm _ _).trans (by
    rw [hj]; exact mul_le_mul_of_nonneg_right hd hr0.le)
  have hdr : 0 ≤ d * r := mul_nonneg hd0 hr0.le
  have key : ‖Δ‖ ^ 2 ≤ 3 * c.sf * (d * r) := by
    rcases le_total u 0 with h0 | h0
    · have h3 : ⟪y'.2, y.1 - o⟫ = ⟪y.2, y.1 - o⟫ - ⟪δ, y.1 - o⟫ := by
        rw [hδ, inner_sub_left]; ring
      rw [hA, e, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h3]
      have h4 := abs_le.1 i1
      have h5 : -u ≤ c.sf / 2 := by rw [← abs_of_nonpos h0]; exact hu
      have h6 := mul_le_mul_of_nonneg_left h4.2 (by linarith : 0 ≤ -u)
      have h7 := mul_nonneg (by linarith : 0 ≤ -u) hi2
      have h8 := mul_le_mul_of_nonneg_left h4.1 hs.le
      have h9 := mul_le_mul_of_nonneg_right h5 hdr
      linarith
    · rw [hB, e, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      have h4 := abs_le.1 i2
      have h7 := mul_nonneg h0 hj2
      have h8 := mul_le_mul_of_nonneg_left h4.2 hs.le
      have h9 := mul_nonneg hs.le hdr
      linarith
  have h5 : c.sf / 8 ≤ ‖Δ‖ := by linarith
  have h6 : (c.sf / 8) ^ 2 ≤ ‖Δ‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h7 := mul_le_mul_of_nonneg_left hrκ hd0
  have h8 := mul_le_mul_of_nonneg_left h7 hs.le
  have h9 := mul_lt_mul_of_pos_left h2 hs
  nlinarith

/-- The point `𝓕_♭ x` in terms of the collision. -/
lemma Fb_eq {c : TableConst} (hc : T.IsConst c) {x : E3 × E3} (hx : ‖x.2‖ = 1) {i : Fin T.k}
    {z : Fin 3 → ℤ} (hk : T.IsCol x i z (T.tau1 x)) : T.Fb c.sf x =
      flow0 c.sf (x.1 + T.tau1 x • x.2, reflOp (hit hk).normal x.2) := by
  have hM : T.F x ∈ T.M := MPos_subset_M (post_mem_MPos ⟨_, i, z, hk⟩ hx)
  rw [Fb, hc.sep.flow_eq c.sf_lt_τmin hM]
  congr 1
  rw [F, post_eq hk, Hit.state, hit_τ, sub_self, zero_smul, add_zero]
  rfl

/-- Back through one collision: if `𝓕_♭ x`, `𝓕_♭ y` are at distance `g`, then `x` and `y` collide
with the same obstacle, and the gaps of `n`, `p₊`, `p` are at most `C g`. -/
lemma col_back {c : TableConst} (hc : T.IsConst c) {x y : E3 × E3} (hx : ‖x.2‖ = 1)
    (hy : ‖y.2‖ = 1) {i : Fin T.k} {z : Fin 3 → ℤ} (hk : T.IsCol x i z (T.tau1 x))
    (hcy : T.HasCol y) {g : ℝ} (hg : ‖T.Fb c.sf y - T.Fb c.sf x‖ ≤ g)
    (hgs : (1 + c.sf) * g < c.τmin) : ∃ hk' : T.IsCol y i z (T.tau1 y),
      ‖(y.1 + T.tau1 y • y.2) - (x.1 + T.tau1 x • x.2)‖ ≤ (1 + c.sf) * g ∧
      ‖(hit hk').normal - (hit hk).normal‖ ≤ (T.radius i)⁻¹ * ((1 + c.sf) * g) ∧
      ‖reflOp (hit hk').normal y.2 - reflOp (hit hk).normal x.2‖ ≤ g ∧
      ‖y.2 - x.2‖ ≤ (1 + 4 * ((T.radius i)⁻¹ * (1 + c.sf))) * g := by
  have hs := c.sf_pos
  obtain ⟨j, v, hj⟩ := isCol_tau1 hcy
  have ex := Fb_eq hc hx hk
  have ey := Fb_eq hc hy hj
  obtain ⟨a, ha⟩ : ∃ a, a = x.1 + T.tau1 x • x.2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y.1 + T.tau1 y • y.2 := ⟨_, rfl⟩
  have g1 := (norm_snd_le (T.Fb c.sf y - T.Fb c.sf x)).trans hg
  have g2 := (norm_fst_le (T.Fb c.sf y - T.Fb c.sf x)).trans hg
  rw [ex, ey, ← ha, ← hb] at g1 g2
  have g1' : ‖reflOp (hit hj).normal y.2 - reflOp (hit hk).normal x.2‖ ≤ g := g1
  have g3 : ‖b - a‖ ≤ (1 + c.sf) * g := by
    have e : b - a = (flow0 c.sf (b, reflOp (hit hj).normal y.2) -
        flow0 c.sf (a, reflOp (hit hk).normal x.2)).1 -
        c.sf • (reflOp (hit hj).normal y.2 - reflOp (hit hk).normal x.2) := by
      simp only [flow0, Prod.fst_sub]; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left g1' hs.le]
  have hij : (i, z) = (j, v) := by
    by_contra hne
    have h3 := hc.sep.far hk.2.1 hne
    rw [← ha] at h3
    have h4 := hj.2.1
    rw [← hb] at h4
    have h5 : ‖a - T.ctr j v‖ ≤ ‖b - a‖ + ‖b - T.ctr j v‖ := by
      rw [norm_sub_rev b a]
      simpa using norm_add_le (a - b) (b - T.ctr j v)
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
  have hr := T.radius_pos i
  have nn : ‖(hit hj).normal - (hit hk).normal‖ ≤ (T.radius i)⁻¹ * ((1 + c.sf) * g) := by
    have e : (hit hj).normal - (hit hk).normal = (T.radius i)⁻¹ • (b - a) := by
      change (T.radius i)⁻¹ • ((y.1 + T.tau1 y • y.2) - _) - (T.radius i)⁻¹ •
        ((x.1 + T.tau1 x • x.2) - _) = _
      rw [← ha, ← hb]; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    exact mul_le_mul_of_nonneg_left g3 (inv_pos.2 hr).le
  refine ⟨hj, by rw [← ha, ← hb]; exact g3, nn, g1', ?_⟩
  have n1 := (hit hj).norm_normal hr
  have n2 := (hit hk).norm_normal hr
  obtain ⟨n, hn⟩ : ∃ n, n = (hit hj).normal := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = (hit hk).normal := ⟨_, rfl⟩
  rw [← hn, ← hn'] at nn g1'
  rw [← hn] at n1
  rw [← hn'] at n2
  have e : y.2 - x.2 = reflOp n (reflOp n y.2 - reflOp n' x.2) +
      (reflOp n (reflOp n' x.2) - reflOp n' (reflOp n' x.2)) := by
    rw [map_sub, reflOp_reflOp n1, reflOp_reflOp n2]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h5 := norm_reflOp_sub_le n1 n2 nn (reflOp n' x.2)
  rw [norm_reflOp n2, hx] at h5
  rw [norm_reflOp n1]
  linarith

end Table

end Billiard3D
