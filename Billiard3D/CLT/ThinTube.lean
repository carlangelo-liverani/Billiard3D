module

public import Billiard3D.CLT.Defs
public import Billiard3D.CLT.RegularBalls

/-! # Thin tubes around a periodic orbit (Paper `lem:CLT-thin`) -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## The area of the caps of the sphere -/

lemma measurableSet_cap (n : E3) (t : ℝ) : MeasurableSet {p : E3 | ‖p - n‖ ≤ t} :=
  measurableSet_le (by fun_prop) measurable_const

/-- The area of a cap of radius `t ≤ 1` is at least `π t² / 4`. -/
lemma area_cap_ge {n : E3} (hn : ‖n‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ENNReal.ofReal (Real.pi * t ^ 2 / 4) ≤ area {p | ‖p - n‖ ≤ t} := by
  obtain ⟨R, hR⟩ := exists_rot hn
  have hm := measurableSet_cap n t
  have hc := lintegral_cap (R := R) (f := {p | ‖p - n‖ ≤ t}.indicator fun _ => (1 : ℝ≥0∞))
    one_pos (measurableSet_ball (x := (0 : E2)) (ε := t / 2))
    (fun ξ hξ => (mem_ball_zero_iff.1 hξ).trans_le (by linarith)) (measurable_const.indicator hm)
  simp only [one_pow, ENNReal.ofReal_one, one_mul, hR] at hc
  have k1 : ∀ ξ ∈ ball (0 : E2) (t / 2), capVel 1 R ξ ∈ {p | ‖p - n‖ ≤ t} := by
    intro ξ hξ
    have hξ' := mem_ball_zero_iff.1 hξ
    have ha : ‖ξ‖ ≤ 1 := by linarith
    show ‖capVel 1 R ξ - n‖ ≤ t
    rw [capVel, inv_one, one_smul, ← hR, ← map_sub, R.norm_map,
      show inclE ξ + Cap.ht 1 ξ • e3 - e3 = inclE ξ + (Cap.ht 1 ξ - 1) • e3 by module]
    have h0 : 0 ≤ 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    have hh : Cap.ht 1 ξ = √(1 - ‖ξ‖ ^ 2) := by rw [Cap.ht, one_pow]
    have hs1 : √(1 - ‖ξ‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [norm_nonneg ξ])
    have hs2 : 1 - ‖ξ‖ ^ 2 ≤ √(1 - ‖ξ‖ ^ 2) := by
      have := Real.sq_sqrt h0
      nlinarith [Real.sqrt_nonneg (1 - ‖ξ‖ ^ 2)]
    have hsq := norm_sq_inclE_add ξ (Cap.ht 1 ξ - 1)
    rw [hh] at hsq
    have hb : ‖inclE ξ + (√(1 - ‖ξ‖ ^ 2) - 1) • e3‖ ^ 2 ≤ t ^ 2 := by
      rw [hsq]
      have hb1 : 0 ≤ 1 - √(1 - ‖ξ‖ ^ 2) := by linarith
      have hb2 : 1 - √(1 - ‖ξ‖ ^ 2) ≤ ‖ξ‖ ^ 2 := by linarith
      have : (√(1 - ‖ξ‖ ^ 2) - 1) ^ 2 ≤ (‖ξ‖ ^ 2) ^ 2 := by
        have := mul_le_mul hb2 hb2 hb1 (by positivity)
        nlinarith
      nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
    rw [hh]
    exact (sq_le_sq₀ (norm_nonneg _) ht).1 hb
  have k2 : ∫⁻ ξ in ball (0 : E2) (t / 2), {p | ‖p - n‖ ≤ t}.indicator (fun _ => (1 : ℝ≥0∞))
      (capVel 1 R ξ) = ENNReal.ofReal (Real.pi * t ^ 2 / 4) := by
    rw [setLIntegral_congr_fun measurableSet_ball (g := fun _ => (1 : ℝ≥0∞))
      fun ξ hξ => indicator_of_mem (k1 ξ hξ) _]
    rw [setLIntegral_const, one_mul, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [k2] at hc
  rw [hc, ← lintegral_indicator_one hm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_area] with p hp
  by_cases h : p ∈ capCoord 1 R ⁻¹' ball 0 (t / 2)
  · rw [indicator_of_mem h]
    by_cases h' : p ∈ {p | ‖p - n‖ ≤ t}
    · rw [indicator_of_mem h', indicator_of_mem h', one_mul]
      refine ENNReal.ofReal_le_one.2 ?_
      have := real_inner_le_norm n p
      rw [hn, hp] at this; linarith
    · rw [indicator_of_notMem h', indicator_of_notMem h', zero_mul]
  · rw [indicator_of_notMem h, zero_mul]; exact zero_le

/-! ## The quantity `𝔪 = ⟪q'-q, p'-p⟫` in one step -/

section OneStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `|𝔪(x,x')| ≤ ‖x'-x‖²`. -/
private lemma abs_fm_le (x x' : E × E) : |fm x x'| ≤ ‖x' - x‖ ^ 2 := by
  have h1 : ‖x'.1 - x.1‖ ≤ ‖x' - x‖ := norm_fst_le (x' - x)
  have h2 : ‖x'.2 - x.2‖ ≤ ‖x' - x‖ := norm_snd_le (x' - x)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq]
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- The growth of `𝔪` in one collision with the same sphere, followed by a free flight of duration
`s` for both orbits. -/
private lemma fm_next {c : E} {r : ℝ} (hr : 0 < r) {x x' : E × E} (h : Hit c r x)
    (h' : Hit c r x') (hp : ‖x.2‖ = 1) (hp' : ‖x'.2‖ = 1) {γ : ℝ}
    (hγ : γ ≤ -⟪x'.2, h'.normal⟫) (s : ℝ) :
    fm x x' + r⁻¹ * γ * ‖h'.point - h.point‖ ^ 2 + s * ‖h'.pout - h.pout‖ ^ 2 ≤
      fm (h.point + s • h.pout, h.pout) (h'.point + s • h'.pout, h'.pout) := by
  let k : Hit c r (flow0 h.τ x) := ⟨0, le_rfl, by simpa [flow0] using h.on_sphere,
    by simpa [flow0] using h.incoming⟩
  let k' : Hit c r (flow0 h'.τ x') := ⟨0, le_rfl, by simpa [flow0] using h'.on_sphere,
    by simpa [flow0] using h'.incoming⟩
  have e1 : k.point = h.point := by simp [k, Hit.point, flow0]
  have e1' : k'.point = h'.point := by simp [k', Hit.point, flow0]
  have e2 : k.normal = h.normal := by rw [Hit.normal, e1, Hit.normal]
  have e2' : k'.normal = h'.normal := by rw [Hit.normal, e1', Hit.normal]
  have e3 : k.pout = h.pout := by rw [Hit.pout, e2, Hit.pout]; rfl
  have e3' : k'.pout = h'.pout := by rw [Hit.pout, e2', Hit.pout]; rfl
  have key := k.secantCone_m_identity hr k' hp hp' s
  have t0 : k.τ = 0 := rfl
  have t0' : k'.τ = 0 := rfl
  simp only [Hit.state, t0, t0', e1, e1', e2, e2', e3, e3', sub_zero, add_zero, zero_div,
    zero_mul] at key
  rw [key]
  have free : fm (flow0 h.τ x) (flow0 h'.τ x') =
      fm x x' + (h.τ + h'.τ) / 2 * ‖x'.2 - x.2‖ ^ 2 := by
    have np : ‖x'.2 - x.2‖ ^ 2 = 2 - 2 * ⟪x'.2, x.2⟫ := by
      rw [@norm_sub_sq_real, hp, hp']; ring
    have e : x'.1 + h'.τ • x'.2 - (x.1 + h.τ • x.2) =
        (x'.1 - x.1) + (h'.τ • x'.2 - h.τ • x.2) := by abel
    simp only [fm, flow0]
    rw [e, np]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hp, hp', real_inner_comm x'.2 x.2]
    ring
  rw [free]
  have h1 : 0 ≤ (h.τ + h'.τ) / 2 * ‖x'.2 - x.2‖ ^ 2 :=
    mul_nonneg (by linarith [h.τ_nonneg, h'.τ_nonneg]) (sq_nonneg _)
  have h2 : r⁻¹ * γ * ‖h'.point - h.point‖ ^ 2 ≤ 2 * (r⁻¹ / 2 *
      (-⟪(flow0 h.τ x).2, h.normal⟫ + -⟪(flow0 h'.τ x').2, h'.normal⟫) *
        ‖h'.point - h.point‖ ^ 2) := by
    have h3 : γ ≤ -⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫ := by
      linarith [h.inner_normal_nonpos]
    have h4 : 0 ≤ r⁻¹ * ‖h'.point - h.point‖ ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    show _ ≤ 2 * (r⁻¹ / 2 * (-⟪x.2, h.normal⟫ + -⟪x'.2, h'.normal⟫) * ‖h'.point - h.point‖ ^ 2)
    linarith
  linarith

end OneStep

/-- The sequences of the proof of Paper `lem:CLT-thin`: if `k` increases at each step by at least
`c d²` and `|k| ≤ d² ≤ B`, then far from the two ends `d²` is exponentially small. -/
private lemma seq_decay {c B : ℝ} (hc : 0 < c) {N : ℕ} {d k : ℕ → ℝ}
    (hk : ∀ i ≤ N, |k i| ≤ d i ^ 2) (hB : ∀ i ≤ N, d i ^ 2 ≤ B)
    (hs : ∀ i < N, c * d (i + 1) ^ 2 ≤ k (i + 1) - k i) {n i : ℕ} (h1 : n + 1 ≤ i)
    (h2 : i + n ≤ N) : c * d i ^ 2 ≤ 2 * ((1 + c)⁻¹ ^ n * B) := by
  have hθ : 0 < (1 + c)⁻¹ := by positivity
  have hθ1 : (1 + c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hθc : (1 + c) * (1 + c)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hstep : ∀ i < N, c * |k (i + 1)| ≤ k (i + 1) - k i := fun i hi =>
    (mul_le_mul_of_nonneg_left (hk _ hi) hc.le).trans (hs i hi)
  have up : ∀ j, ∀ i, i + j = N → k i ≤ (1 + c)⁻¹ ^ j * B := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have hi' : i ≤ N := by omega
      rw [pow_zero, one_mul]
      exact (le_abs_self _).trans ((hk i hi').trans (hB i hi'))
    | succ j ih =>
      intro i hi
      have h3 := ih (i + 1) (by omega)
      have h4 := hstep i (by omega)
      have h0 : 0 ≤ (1 + c)⁻¹ ^ (j + 1) * B := by positivity
      rcases le_or_gt (k i) 0 with h5 | h5
      · exact h5.trans h0
      · have h7 : 0 < k (i + 1) := by nlinarith [abs_nonneg (k (i + 1))]
        rw [abs_of_pos h7] at h4
        have h8 : (1 + c) * k i ≤ k (i + 1) := by
          nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + c),
            mul_nonneg (sq_nonneg c) h7.le]
        calc k i = (1 + c)⁻¹ * ((1 + c) * k i) := by field_simp
          _ ≤ (1 + c)⁻¹ * ((1 + c)⁻¹ ^ j * B) := mul_le_mul_of_nonneg_left (h8.trans h3) hθ.le
          _ = _ := by ring
  have down : ∀ i ≤ N, -k i ≤ (1 + c)⁻¹ ^ i * B := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [pow_zero, one_mul]
      exact (neg_le_abs _).trans ((hk 0 hi).trans (hB 0 hi))
    | succ i ih =>
      intro hi
      have h3 := ih (by omega)
      have h4 := hstep i (by omega)
      have h5 := neg_le_abs (k (i + 1))
      have h8 : (1 + c) * -k (i + 1) ≤ -k i := by nlinarith
      calc -k (i + 1) = (1 + c)⁻¹ * ((1 + c) * -k (i + 1)) := by field_simp
        _ ≤ (1 + c)⁻¹ * ((1 + c)⁻¹ ^ i * B) := mul_le_mul_of_nonneg_left (h8.trans h3) hθ.le
        _ = _ := by ring
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have k1 := hs j (by omega)
  have k2 := up (N - (j + 1)) (j + 1) (by omega)
  have k3 := down j (by omega)
  have k4 : (1 + c)⁻¹ ^ (N - (j + 1)) * B ≤ (1 + c)⁻¹ ^ n * B :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le hθ1 (by omega)) hB0
  have k5 : (1 + c)⁻¹ ^ j * B ≤ (1 + c)⁻¹ ^ n * B :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le hθ1 (by omega)) hB0
  linarith

namespace Table

variable {T : Table} {τmin s : ℝ}

/-! ## The periodic orbit -/

section Orbit

variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hT hg h0 hs

/-- The orbit of a nonsingular periodic point does not meet `𝔖_s`. -/
private lemma isPer_notMem {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) {i : ℕ} (hi : i < q) :
    (T.Fb s)^[i] z ∉ T.SingS s ∧ 0 < T.cm s ((T.Fb s)^[i] z) := by
  obtain ⟨hzS, hfw⟩ := (mem_regF_iff hT hg h0 hs).1 hz.mem
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hzS
  rw [fwd_flow0 hT hg h0 hs hx] at hfw
  have hcm : ∀ j, 1 ≤ j → 0 < T.cm s ((T.Fb s)^[j] (flow0 s x)) := by
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [Fb_iterate hT hg h0 hs hx, cm, flow0_neg_flow0]
    have : T.F^[j + 1] x ∈ T.MPos := by
      rw [Function.iterate_succ_apply']
      exact F_mem_MPos' hT (M_subset_Omega (iterate_mem_M hx j))
    exact (mem_MPos_iff.1 this).2
  have hcmi : 0 < T.cm s ((T.Fb s)^[i] (flow0 s x)) := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · obtain ⟨w, hw⟩ := hz.per
      have := hcm q hz.one_le
      rw [hw, cm_tshift hg hs hzS] at this
      exact this
    · exact hcm i h
  refine ⟨?_, hcmi⟩
  rintro (h | h)
  · refine ((mem_sing_neg_one hT hg h0 hs).1 h).2 ?_
    have hM := iterate_mem_M hx i
    rw [Fb_iterate hT hg h0 hs hx, hg.noTang_flow0 h0 hs hM (hasCol_M hT hM)]
    exact hfw i hi
  · exact hcmi.ne' h.2

omit hT hg h0 hs in
/-- `𝓕_♭^{jq} z` is a translate of `z`. -/
private lemma isPer_mul {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) (j : ℕ) :
    ∃ w, (T.Fb s)^[q * j] z = tshift w z := by
  obtain ⟨w, hw⟩ := hz.per
  induction j with
  | zero => exact ⟨0, by rw [tshift_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨w + u, by rw [Nat.mul_succ, Function.iterate_add_apply, hw, iterate_Fb_tshift, hu,
      tshift_tshift, add_comm]⟩

/-- The orbit of `z` is at a positive distance from `𝔖_s`. -/
private lemma isPer_infDist {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) :
    ∃ d > 0, ∀ i, d ≤ infDist ((T.Fb s)^[i] z) (T.SingS s) := by
  have hne : (T.SingS s).Nonempty := (sing_neg_one_nonempty hT hg h0 hs).mono subset_union_left
  obtain ⟨d, hd, h⟩ := exists_pos_le_of_finset (Finset.range q)
    (fun i => infDist ((T.Fb s)^[i] z) (T.SingS s)) fun i hi =>
      ((singS_closed hT hg h0 hs).notMem_iff_infDist_pos hne).1
        (isPer_notMem hT hg h0 hs hz (Finset.mem_range.1 hi)).1
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨w, hw⟩ := isPer_mul hz (i / q)
  have e : (T.Fb s)^[i] z = tshift w ((T.Fb s)^[i % q] z) := by
    conv_lhs => rw [← Nat.mod_add_div i q, Function.iterate_add_apply, hw, iterate_Fb_tshift]
  rw [e, infDist_tshift_singS hT hg h0 hs]
  exact h _ (Finset.mem_range.2 (Nat.mod_lt _ hz.one_le))

/-- One step near the periodic orbit: `𝔪` increases by at least `c ‖𝓕_♭ y - a_{i+1}‖²`, and `𝓕_♭` is
Lipschitz. -/
private lemma isPer_step {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) :
    ∃ ε > 0, ∃ c > 0, ∃ Λ ≥ 1, ∀ i, ∀ y ∈ T.Sigma s, ‖y - (T.Fb s)^[i] z‖ < ε →
      c * ‖T.Fb s y - (T.Fb s)^[i + 1] z‖ ^ 2 ≤
        fm ((T.Fb s)^[i + 1] z) (T.Fb s y) - fm ((T.Fb s)^[i] z) y ∧
      ‖T.Fb s y - (T.Fb s)^[i + 1] z‖ ≤ Λ * ‖y - (T.Fb s)^[i] z‖ := by
  obtain ⟨d, hd, hdi⟩ := isPer_infDist hT hg h0 hs hz
  obtain ⟨cr, hcr0, -, hRB⟩ := reg_balls hT hg h0 hs
  obtain ⟨κ, hκ, hκi⟩ := exists_pos_le_of_finset Finset.univ (fun i => (T.radius i)⁻¹)
    fun i _ => inv_pos.2 (T.radius_pos i)
  have hzS := ((mem_regF_iff hT hg h0 hs).1 hz.mem).1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = cr * d := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ mul_pos hcr0 hd
  obtain ⟨c, hc⟩ : ∃ c, c = min (κ * c₀ / 2) (s / (2 * (1 + s) ^ 2)) := ⟨_, rfl⟩
  have hc1 : c ≤ κ * c₀ / 2 := hc ▸ min_le_left _ _
  have hc2 : c * (2 * (1 + s) ^ 2) ≤ s := by
    rw [← le_div_iff₀ (by positivity)]; exact hc ▸ min_le_right _ _
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨c₀, hc₀0, c, hcpos, max 1 (1 / (cr * √c₀)), le_max_left _ _, fun i y hy hyi => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (T.Fb s)^[i] z := ⟨_, rfl⟩
  have haS : a ∈ T.Sigma s := ha ▸ Fb_iterate_mem hT hg h0 hs hzS i
  have had : d ≤ infDist a (T.SingS s) := ha ▸ hdi i
  rw [Function.iterate_succ_apply', ← ha]
  rw [← ha] at hyi
  have hle : c₀ ≤ cr * infDist a (T.SingS s) := by rw [hc₀]; gcongr
  have hya : dist y a < cr * infDist a (T.SingS s) := by
    rw [dist_eq_norm]; exact hyi.trans_le hle
  obtain ⟨-, ⟨j, v, hca, hcy⟩, hcp, -, hlip⟩ := hRB a haS (hd.trans_le had) y hy a haS hya
    (by rw [dist_self]; exact hc₀0.trans_le hle)
  constructor
  · have hFy : T.Fb s y ∈ T.Sigma s := by simpa using Fb_iterate_mem hT hg h0 hs hy 1
    have hcp0 : 0 ≤ T.cp s y := cm_nonneg hg hs hFy
    have hcp1 : T.cp s y ≤ 1 := cm_le_one hg hs hFy
    have hγ : c₀ ≤ T.cp s y := by nlinarith
    rw [cp_eq_hit hT hg h0 hs hy hcy] at hγ
    have hpy := (sigma_subset_Omega h0.le hy).2.1
    have hpa := (sigma_subset_Omega h0.le haS).2.1
    have key := fm_next (T.radius_pos j) (hit hca) (hit hcy) hpa hpy hγ s
    rw [Fb_eq_hit hT hg h0 hs hy hcy, Fb_eq_hit hT hg h0 hs haS hca]
    obtain ⟨u, hu⟩ : ∃ u, u = ‖(hit hcy).point - (hit hca).point‖ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = ‖(hit hcy).pout - (hit hca).pout‖ := ⟨_, rfl⟩
    rw [← hu, ← hw] at key
    have hu0 : 0 ≤ u := hu ▸ norm_nonneg _
    have hw0 : 0 ≤ w := hw ▸ norm_nonneg _
    have hn : ‖((hit hcy).point + s • (hit hcy).pout, (hit hcy).pout) -
        ((hit hca).point + s • (hit hca).pout, (hit hca).pout)‖ ≤ u + (1 + s) * w := by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · show ‖(hit hcy).point + s • (hit hcy).pout - ((hit hca).point + s • (hit hca).pout)‖ ≤ _
        have e : (hit hcy).point + s • (hit hcy).pout - ((hit hca).point + s • (hit hca).pout) =
          ((hit hcy).point - (hit hca).point) + s • ((hit hcy).pout - (hit hca).pout) := by module
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0, ← hu, ← hw]
        linarith
      · show ‖(hit hcy).pout - (hit hca).pout‖ ≤ _
        rw [← hw]
        nlinarith
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hn3 : (u + (1 + s) * w) ^ 2 ≤ 2 * u ^ 2 + 2 * (1 + s) ^ 2 * w ^ 2 := by
      nlinarith [sq_nonneg (u - (1 + s) * w)]
    have hκj : κ * c₀ ≤ (T.radius j)⁻¹ * c₀ :=
      mul_le_mul_of_nonneg_right (hκi j (Finset.mem_univ j)) hc₀0.le
    have m1 := mul_le_mul_of_nonneg_left (hn2.trans hn3) hcpos.le
    have m2 := mul_le_mul_of_nonneg_right (show c * 2 ≤ (T.radius j)⁻¹ * c₀ by linarith)
      (sq_nonneg u)
    have m3 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg w)
    linarith
  · have h1 : ‖T.Fb s y - T.Fb s a‖ ≤ ‖y - a‖ / (cr * √(cr * infDist a (T.SingS s))) := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      linarith [abs_nonneg (T.tau1 y - T.tau1 a)]
    refine h1.trans ?_
    have h2 : 0 < cr * √c₀ := by positivity
    calc ‖y - a‖ / (cr * √(cr * infDist a (T.SingS s))) ≤ ‖y - a‖ / (cr * √c₀) := by gcongr
      _ = 1 / (cr * √c₀) * ‖y - a‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ## The measure of the small balls -/

/-- The ball of radius `r` around a point of `Σ_♭` whose last contact is not tangent has measure at
least `c r⁴`. -/
private lemma ball_mass {z : E3 × E3} (hzS : z ∈ T.Sigma s) (hcm : 0 < T.cm s z) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ENNReal.ofReal (c * r ^ 4) ≤ T.muFlat s {y ∈ T.Sigma s | ∃ v, ‖y - tshift v z‖ < r} := by
  obtain ⟨hp, i, w, h1, -⟩ := mem_sigma_lastObs hg hs hzS
  have hR := T.radius_pos i
  obtain ⟨R, hRd⟩ : ∃ R, R = T.radius i := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = T.nrm (flow0 (-s) z).1 := ⟨_, rfl⟩
  have hn1 : ‖n₀‖ = 1 := hn₀ ▸ norm_nrm h1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ⟪z.2, n₀⟫ := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ, hn₀]; exact hcm
  have hz1 : z.1 = T.ctr i w + R • n₀ + s • z.2 := by
    have e1 : (flow0 (-s) z).1 = T.ctr i w + R • n₀ := by
      rw [hn₀, nrm_eq h1, smul_smul, hRd, mul_inv_cancel₀ hR.ne', one_smul]; abel
    rw [← e1, flow0_neg_fst]; abel
  rw [← hRd] at hR
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ((T.cellMeasure univ)⁻¹).toReal := ⟨_, rfl⟩
  have hct : (T.cellMeasure univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (cell_ne_zero hT)
  have hκ0 : 0 < κ := hκ ▸ ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 cell_lt_top.ne) hct
  have hκe : ENNReal.ofReal κ = (T.cellMeasure univ)⁻¹ := hκ ▸ ENNReal.ofReal_toReal hct
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (2 * (1 + R + s)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ * (2 * (1 + R + s)) = 1 := by rw [hδ]; field_simp
  have hδ2 : δ ≤ 1 / 2 := by nlinarith [mul_pos hδ0 hR, mul_pos hδ0 h0]
  refine ⟨κ * (R ^ 2 * (γ / 2 * (Real.pi * δ ^ 2 / 4) * (Real.pi * δ ^ 2 / 4))), by positivity,
    min 1 (γ / 2), by positivity, fun r hr hr0 => ?_⟩
  have hr1 : r ≤ 1 := hr0.trans (min_le_left _ _)
  have hr2 : r ≤ γ / 2 := hr0.trans (min_le_right _ _)
  obtain ⟨A, hA⟩ : ∃ A, A = {y ∈ T.Sigma s | ∃ v, ‖y - tshift v z‖ < r} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    have e : A = T.Sigma s ∩ ⋃ v, {y | ‖y - tshift v z‖ < r} := by rw [hA]; ext y; simp
    rw [e]
    exact (hg.isClosed_sigma hs).measurableSet.inter (MeasurableSet.iUnion fun v =>
      measurableSet_lt (by fun_prop) measurable_const)
  have hBm := (continuous_flow0 s).measurable hAm
  have hfm : Measurable ((flow0 s ⁻¹' A).indicator (1 : E3 × E3 → ℝ≥0∞)) :=
    measurable_one.indicator hBm
  -- the states close to `z`, on the copy `(i,0)`
  have hmem : ∀ n p : E3, ‖n‖ = 1 → ‖p‖ = 1 → ‖n - n₀‖ ≤ δ * r → ‖p - z.2‖ ≤ δ * r →
      γ / 2 ≤ ⟪p, n⟫ ∧ (T.ctr i 0 + R • n, p) ∈ flow0 s ⁻¹' A := by
    intro n p hn hp' hnn hpp
    have hδr : 0 < δ * r := mul_pos hδ0 hr
    have hin : γ / 2 ≤ ⟪p, n⟫ := by
      have e : ⟪p, n⟫ = γ + (⟪p - z.2, n⟫ + ⟪z.2, n - n₀⟫) := by
        rw [hγ, inner_sub_left, inner_sub_right]; ring
      have k1 := (abs_le.1 (abs_real_inner_le_norm (p - z.2) n)).1
      have k2 := (abs_le.1 (abs_real_inner_le_norm z.2 (n - n₀))).1
      rw [hn, mul_one] at k1
      rw [hp, one_mul] at k2
      nlinarith
    refine ⟨hin, ?_⟩
    have hb : T.ctr i 0 + R • n - T.ctr i 0 = R • n := by abel
    have hM : (T.ctr i 0 + R • n, p) ∈ T.M := by
      refine ⟨hp', i, 0, ?_, ?_⟩
      · show ‖T.ctr i 0 + R • n - T.ctr i 0‖ = T.radius i
        rw [hb, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hR, hRd]
      · show 0 ≤ ⟪p, T.ctr i 0 + R • n - T.ctr i 0⟫
        rw [hb, real_inner_smul_right]
        exact mul_nonneg hR.le (by linarith)
    rw [mem_preimage, hA]
    refine ⟨hg.flow0_mem_sigma hs hM, -w, ?_⟩
    have hc : T.ctr i w + lattice (-w) = T.ctr i 0 := by
      rw [← ctr_add_lattice, add_neg_cancel]
    have hlt : ∀ u : ℝ, u ≤ (R + s) * (δ * r) → u < r := fun u hu => by nlinarith
    rw [Prod.norm_def]
    refine max_lt ?_ ?_
    · show ‖T.ctr i 0 + R • n + s • p - (z.1 + lattice (-w))‖ < r
      have e : T.ctr i 0 + R • n + s • p - (z.1 + lattice (-w)) =
          R • (n - n₀) + s • (p - z.2) := by rw [hz1, ← hc]; module
      rw [e]
      refine hlt _ ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR, abs_of_pos h0]
      nlinarith
    · show ‖p - z.2‖ < r
      nlinarith
  have hPm := measurableSet_cap z.2 (δ * r)
  have hNm := measurableSet_cap n₀ (δ * r)
  have hcap : ∀ {n : E3}, ‖n‖ = 1 → ENNReal.ofReal (Real.pi * δ ^ 2 / 4 * r ^ 2) ≤
      area {p | ‖p - n‖ ≤ δ * r} := fun hn => by
    refine le_trans (le_of_eq ?_) (area_cap_ge hn (by positivity) (by nlinarith))
    congr 1; ring
  have hint : ENNReal.ofReal (γ / 2) * area {p | ‖p - z.2‖ ≤ δ * r} *
      area {n | ‖n - n₀‖ ≤ δ * r} ≤
      ∫⁻ n, ∫⁻ p, (flow0 s ⁻¹' A).indicator 1 (T.ctr i 0 + R • n, p) *
        ENNReal.ofReal ⟪p, n⟫ ∂area ∂area := by
    rw [← lintegral_indicator_const hPm, ← lintegral_indicator_const hNm]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_area] with n hn
    by_cases hnN : n ∈ {n | ‖n - n₀‖ ≤ δ * r}
    · rw [indicator_of_mem hnN]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_area] with p hp'
      by_cases hpP : p ∈ {p | ‖p - z.2‖ ≤ δ * r}
      · obtain ⟨k1, k2⟩ := hmem n p hn hp' hnN hpP
        rw [indicator_of_mem hpP, indicator_of_mem k2, Pi.one_apply, one_mul]
        exact ENNReal.ofReal_le_ofReal k1
      · rw [indicator_of_notMem hpP]; exact zero_le
    · rw [indicator_of_notMem hnN]; exact zero_le
  rw [← hA, muFlat_apply hg hs hAm, ← lintegral_indicator_one hBm, lintegral_mu, ← hκe]
  calc ENNReal.ofReal
        (κ * (R ^ 2 * (γ / 2 * (Real.pi * δ ^ 2 / 4) * (Real.pi * δ ^ 2 / 4))) * r ^ 4)
      = ENNReal.ofReal κ * (ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal (γ / 2) *
          ENNReal.ofReal (Real.pi * δ ^ 2 / 4 * r ^ 2) *
          ENNReal.ofReal (Real.pi * δ ^ 2 / 4 * r ^ 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal (γ / 2) *
          area {p | ‖p - z.2‖ ≤ δ * r} * area {n | ‖n - n₀‖ ≤ δ * r})) := by
        gcongr
        · exact hcap hp
        · exact hcap hn1
    _ ≤ ENNReal.ofReal κ * ∫⁻ x, (flow0 s ⁻¹' A).indicator 1 x ∂T.outO (i, 0) := by
        rw [outO, lintegral_outMeasure' (T.radius_pos i) hfm, ← hRd]
        gcongr
    _ ≤ _ := by
        gcongr
        exact le_tsum (fun i => ∫⁻ x, (flow0 s ⁻¹' A).indicator 1 x ∂T.outO (i, 0)) i

/-! ## The tubes -/

omit hT hg h0 hs in
/-- The tube, with the translation on the point. -/
private lemma mem_tubeF_iff {z y : E3 × E3} {L : ℕ} {ρ : ℝ} : y ∈ T.tubeF s z L ρ ↔
    y ∈ T.Sigma s ∧ ∃ v, ∀ i ≤ L, ‖(T.Fb s)^[i] (tshift v y) - (T.Fb s)^[i] z‖ < ρ := by
  refine and_congr_right fun _ => ⟨fun ⟨v, h⟩ => ⟨-v, fun i hi => ?_⟩,
    fun ⟨v, h⟩ => ⟨-v, fun i hi => ?_⟩⟩
  · rw [iterate_Fb_tshift, ← norm_tshift_sub v, tshift_self_neg]
    exact h i hi
  · rw [← norm_tshift_sub v, tshift_self_neg, ← iterate_Fb_tshift]
    exact h i hi

omit hT h0 in
/-- The tubes are periodic. -/
private lemma isPeriodic_tubeF (z : E3 × E3) (L : ℕ) (ρ : ℝ) : IsPeriodic (T.tubeF s z L ρ) := by
  refine isPeriodic_of_invariant fun v y hy => ?_
  obtain ⟨hyS, u, hu⟩ := mem_tubeF_iff.1 hy
  refine mem_tubeF_iff.2 ⟨hg.sigma_tshift hs hyS, -v + u, fun i hi => ?_⟩
  rw [← tshift_tshift, tshift_neg_self]
  exact hu i hi

/-- The tubes are Borel sets. -/
private lemma measurableSet_tubeF (z : E3 × E3) (L : ℕ) (ρ : ℝ) :
    MeasurableSet (T.tubeF s z L ρ) := by
  have e : T.tubeF s z L ρ = T.Sigma s ∩ ⋃ v, ⋂ i : ℕ, ⋂ _ : i ≤ L,
      {y | ‖(T.Fbs s)^[i] y - tshift v ((T.Fb s)^[i] z)‖ < ρ} := by
    ext y
    simp only [tubeF, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    exact and_congr_right fun hy => by simp only [iterate_Fbs_eq hT hg h0 hs hy]
  rw [e]
  exact (hg.isClosed_sigma hs).measurableSet.inter (MeasurableSet.iUnion fun v =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((measurable_Fbs.iterate i).sub_const _).norm measurable_const)

/-- `μ^♭` is invariant under `𝓕_♭^j`, for periodic Borel sets. -/
private lemma muFlat_preimage_iterate (j : ℕ) {B : Set (E3 × E3)} (hB : MeasurableSet B)
    (hBp : IsPeriodic B) : T.muFlat s ((T.Fbs s)^[j] ⁻¹' B) = T.muFlat s B := by
  induction j generalizing B with
  | zero => rfl
  | succ j ih =>
    have e : (T.Fbs s)^[j + 1] ⁻¹' B = (T.Fbs s)^[j] ⁻¹' (T.Fbs s ⁻¹' B) := by
      rw [Function.iterate_succ', preimage_comp]
    rw [e, ih (measurable_Fbs hB) fun v x => by rw [mem_preimage, Fbs_tshift, hBp v, mem_preimage],
      ← muFlat_preimage_Fb hg hs hT h0.le hB hBp]
    refine measure_congr ?_
    filter_upwards [ae_muFlat_sigma hg hs] with z hz
    show T.Fbs s z ∈ B ↔ T.Fb s z ∈ B
    rw [Fb_eqOn hT hg h0 hs hz, Fbs]

/-- The tube of length `L` contains a ball of radius `Const Λ^{-L}`, so its measure is at least
`b Λ^{-4L}`. -/
private lemma tubeF_ge {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) {ε Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hlip : ∀ i, ∀ y ∈ T.Sigma s, ‖y - (T.Fb s)^[i] z‖ < ε →
      ‖T.Fb s y - (T.Fb s)^[i + 1] z‖ ≤ Λ * ‖y - (T.Fb s)^[i] z‖) {ρ : ℝ} (hρ : 0 < ρ)
    (hρε : ρ ≤ ε) :
    ∃ b > 0, ∀ L, ENNReal.ofReal (b * (Λ⁻¹ ^ 4) ^ L) ≤ T.muFlat s (T.tubeF s z L ρ) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hzS := ((mem_regF_iff hT hg h0 hs).1 hz.mem).1
  obtain ⟨c, hc, r₀, hr₀, hball⟩ := ball_mass hT hg h0 hs hzS
    (isPer_notMem hT hg h0 hs hz hz.one_le).2
  have hm : 0 < min ρ r₀ := lt_min hρ hr₀
  refine ⟨c * min ρ r₀ ^ 4, by positivity, fun L => ?_⟩
  have hpL : Λ⁻¹ ^ L ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hΛ)
  have e : c * min ρ r₀ ^ 4 * (Λ⁻¹ ^ 4) ^ L = c * (min ρ r₀ * Λ⁻¹ ^ L) ^ 4 := by ring
  rw [e]
  refine (hball _ (by positivity)
    ((mul_le_of_le_one_right hm.le hpL).trans (min_le_right _ _))).trans (measure_mono ?_)
  rintro y ⟨hy, v, hyv⟩
  refine mem_tubeF_iff.2 ⟨hy, -v, ?_⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = tshift (-v) y := ⟨_, rfl⟩
  have hy'S : y' ∈ T.Sigma s := hy' ▸ hg.sigma_tshift hs hy
  rw [← hy']
  have hd : ‖y' - z‖ < ρ * Λ⁻¹ ^ L := by
    rw [hy', ← norm_tshift_sub v, tshift_self_neg]
    exact hyv.trans_le (by gcongr; exact min_le_left _ _)
  have hsmall : ∀ i ≤ L, Λ ^ i * ‖y' - z‖ < ρ := fun i hi => by
    calc Λ ^ i * ‖y' - z‖ ≤ Λ ^ L * ‖y' - z‖ := by gcongr
      _ < Λ ^ L * (ρ * Λ⁻¹ ^ L) := by gcongr
      _ = ρ := by rw [inv_pow]; field_simp
  have hi : ∀ i ≤ L, ‖(T.Fb s)^[i] y' - (T.Fb s)^[i] z‖ ≤ Λ ^ i * ‖y' - z‖ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hiL
      have k1 := ih (by omega)
      have k2 := hlip i _ (Fb_iterate_mem hT hg h0 hs hy'S i)
        ((k1.trans_lt (hsmall i (by omega))).trans_le hρε)
      rw [Function.iterate_succ_apply' _ _ y']
      calc _ ≤ _ := k2
        _ ≤ Λ * (Λ ^ i * ‖y' - z‖) := by gcongr
        _ = _ := by ring
  exact fun i hiL => (hi i hiL).trans_lt (hsmall i hiL)

/-- The contraction of the tubes: `𝓕_♭^m (𝒯_{L+2m}(ρ')) ⊂ 𝒯_L(ρ)`, if `m` is a large multiple
of `q`; so the measures are in the same order. -/
private lemma tubeF_shrink {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) {ε c : ℝ} (hc : 0 < c)
    (hstep : ∀ i, ∀ y ∈ T.Sigma s, ‖y - (T.Fb s)^[i] z‖ < ε → c * ‖T.Fb s y -
      (T.Fb s)^[i + 1] z‖ ^ 2 ≤ fm ((T.Fb s)^[i + 1] z) (T.Fb s y) - fm ((T.Fb s)^[i] z) y)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρε : ρ' ≤ ε) {n j : ℕ} (hnj : n + 1 ≤ q * j)
    (hn : 2 * ((1 + c)⁻¹ ^ n * ρ' ^ 2) < c * ρ ^ 2) (L : ℕ) :
    T.muFlat s (T.tubeF s z (L + 2 * (q * j)) ρ') ≤ T.muFlat s (T.tubeF s z L ρ) := by
  rw [← muFlat_preimage_iterate hT hg h0 hs (q * j) (measurableSet_tubeF hT hg h0 hs z L ρ)
    (isPeriodic_tubeF hg hs z L ρ)]
  refine measure_mono fun y hy => ?_
  obtain ⟨hyS, v, hv⟩ := mem_tubeF_iff.1 hy
  rw [mem_preimage, iterate_Fbs_eq hT hg h0 hs hyS]
  obtain ⟨y', hy'⟩ : ∃ y', y' = tshift v y := ⟨_, rfl⟩
  have hy'S : y' ∈ T.Sigma s := hy' ▸ hg.sigma_tshift hs hyS
  rw [← hy'] at hv
  obtain ⟨w, hw⟩ := isPer_mul hz j
  refine mem_tubeF_iff.2 ⟨Fb_iterate_mem hT hg h0 hs hyS _, -w + v, fun i hi => ?_⟩
  have e1 : (T.Fb s)^[i] (tshift (-w + v) ((T.Fb s)^[q * j] y)) =
      tshift (-w) ((T.Fb s)^[i + q * j] y') := by
    rw [hy', add_comm (-w) v, ← tshift_tshift, iterate_Fb_tshift, ← iterate_Fb_tshift s _ y,
      ← Function.iterate_add_apply]
  have e2 : tshift w ((T.Fb s)^[i] z) = (T.Fb s)^[i + q * j] z := by
    rw [Function.iterate_add_apply, hw, iterate_Fb_tshift]
  rw [e1, ← norm_tshift_sub w, tshift_self_neg, e2]
  have key := seq_decay (c := c) (B := ρ' ^ 2) hc (N := L + 2 * (q * j))
    (d := fun i => ‖(T.Fb s)^[i] y' - (T.Fb s)^[i] z‖)
    (k := fun i => fm ((T.Fb s)^[i] z) ((T.Fb s)^[i] y')) (fun i _ => abs_fm_le _ _)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hv i hi).le 2)
    (fun i hi => by
      have := hstep i _ (Fb_iterate_mem hT hg h0 hs hy'S i) ((hv i hi.le).trans_le hρε)
      rw [← Function.iterate_succ_apply' (T.Fb s) i y'] at this
      exact this) (n := n) (i := i + q * j) (by omega) (by omega)
  have h3 := lt_of_mul_lt_mul_left (key.trans_lt hn) hc.le
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le h3

end Orbit

/-- The tubes have positive measure. -/
theorem muFlat_tubeF_pos (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
    {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) (L : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < T.muFlat s (T.tubeF s z L ρ) := by
  obtain ⟨ε, hε, c, -, Λ, hΛ, h⟩ := isPer_step hT hg h0 hs hz
  obtain ⟨b, hb, hL⟩ := tubeF_ge hT hg h0 hs hz hΛ (fun i y hy hyi => (h i y hy hyi).2)
    (lt_min hρ hε) (min_le_right ρ ε)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  refine (ENNReal.ofReal_pos.2 (by positivity)).trans_le ((hL L).trans (measure_mono ?_))
  rintro y ⟨hy, v, hv⟩
  exact ⟨hy, v, fun i hi => (hv i hi).trans_le (min_le_left _ _)⟩

/-- **Paper `lem:CLT-thin`** The tube does not become much smaller if its radius is divided by a
constant, for infinitely many multiples `L = Kq` of the period. -/
theorem thin_tube (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
    {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) : ∃ εa > 0, ∀ R ≥ 1, ∀ ρ > 0, R * ρ ≤ εa →
      ∃ C : ℝ, 0 < C ∧ ∃ᶠ K : ℕ in atTop,
        T.muFlat s (T.tubeF s z (K * q) (R * ρ)) ≤
          ENNReal.ofReal C * T.muFlat s (T.tubeF s z (K * q) ρ) := by
  obtain ⟨ε, hε, c, hc, Λ, hΛ, h⟩ := isPer_step hT hg h0 hs hz
  refine ⟨ε, hε, fun R hR ρ hρ hRρ => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hprob := isProbabilityMeasure_muFlat hg hs hT
  obtain ⟨b, hb, hL⟩ := tubeF_ge hT hg h0 hs hz hΛ (fun i y hy hyi => (h i y hy hyi).2)
    (mul_pos hR0 hρ) hRρ
  -- the choice of `m = q (n + 1)`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 + c)⁻¹ ^ n < c * ρ ^ 2 / (2 * (R * ρ) ^ 2) :=
    exists_pow_lt_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  rw [lt_div_iff₀ (by positivity)] at hn
  have hq := hz.one_le
  have hshrink := tubeF_shrink hT hg h0 hs hz hc (fun i y hy hyi => (h i y hy hyi).1) hρ hRρ
    (n := n) (j := n + 1) (by nlinarith) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (n + 1) := ⟨_, rfl⟩
  have hsh : ∀ K, T.muFlat s (T.tubeF s z ((K + M) * q) (R * ρ)) ≤
      T.muFlat s (T.tubeF s z (K * q) ρ) := fun K => by
    have e : (K + M) * q = K * q + 2 * (q * (n + 1)) := by rw [hM]; ring
    rw [e]; exact hshrink (K * q)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Λ⁻¹ ^ 4 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  rw [← hlam] at hL
  -- `C = 2 Λ^{8m}`
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (lam ^ (M * q))⁻¹ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, hC0, fun hnot => ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hnot
  have hbound : ∀ j : ℕ, ENNReal.ofReal (C ^ j) *
      T.muFlat s (T.tubeF s z ((K₀ + M * j) * q) (R * ρ)) ≤ 1 := by
    intro j
    induction j with
    | zero => rw [pow_zero, ENNReal.ofReal_one, one_mul]; exact prob_le_one
    | succ j ih =>
      refine le_trans ?_ ih
      have k1 := (not_le.1 (hK₀ (K₀ + M * j) (Nat.le_add_right _ _))).le
      have k2 := hsh (K₀ + M * j)
      have e : K₀ + M * (j + 1) = K₀ + M * j + M := by ring
      rw [e, pow_succ, ENNReal.ofReal_mul (by positivity), mul_assoc]
      gcongr
      exact (mul_le_mul_right k2 _).trans k1
  have hfin : ∀ j : ℕ, 2 ^ j * (b * lam ^ (K₀ * q)) ≤ 1 := by
    intro j
    have k1 := (mul_le_mul_right (hL ((K₀ + M * j) * q)) (ENNReal.ofReal (C ^ j))).trans (hbound j)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at k1
    have e : C ^ j * (b * lam ^ ((K₀ + M * j) * q)) = 2 ^ j * (b * lam ^ (K₀ * q)) := by
      have e1 : lam ^ ((K₀ + M * j) * q) = lam ^ (K₀ * q) * (lam ^ (M * q)) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hC, e1, mul_pow, inv_pow]
      field_simp
    rwa [e] at k1
  have hβ : 0 < b * lam ^ (K₀ * q) := by positivity
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (b * lam ^ (K₀ * q))⁻¹ (one_lt_two (α := ℝ))
  have := hfin j
  rw [inv_lt_iff_one_lt_mul₀ hβ] at hj
  linarith

end Table

end Billiard3D
