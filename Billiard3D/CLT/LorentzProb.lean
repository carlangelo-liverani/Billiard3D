module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar

/-!
# The random change of time (proof of Paper `thm:lorentz`)

Statements of probability, without the billiard.

* `tendsto_window`: if `Θ_n` is close to `nτ` and the increments of `S_n` have variance at most
  linear, then `S_n - S_{⌊t/τ⌋} = o(√t)` in probability, for all the `n` with `Θ_n = t + O(1)`;
* `gaussian_scale`, `tendsto_time_change`: the limit law along `n = ⌊t/τ⌋`;
* `tendsto_inv_sqrt_smul`: `t^{-1/2} Y → 0` in probability.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The numerical part of `tendsto_window`: the choice of the window and of the grid, `t = r⁸`. -/
private lemma window_bound {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) {S : ℕ → X → E} {Θ : ℕ → X → ℝ} {τ b c C : ℝ} {G : Set X} (hτ : 0 < τ)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hG : ∀ᵐ x ∂μ, x ∈ G) (hmono : ∀ x ∈ G, Monotone fun n => Θ n x)
    (hlip : ∀ x ∈ G, ∀ m n, m ≤ n → ‖S n x - S m x‖ ≤ b * ((n : ℝ) - m))
    (htS : ∀ m n : ℕ, m ≤ n → ∀ a > 0,
      μ {x | a ≤ ‖S n x - S m x‖} ≤ ENNReal.ofReal (C * ((n : ℝ) - m) / a ^ 2))
    (htΘ : ∀ n : ℕ, ∀ a > 0, μ {x | a ≤ |Θ n x - n * τ|} ≤ ENNReal.ofReal (C * n / a ^ 2))
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 1 ≤ r) (h1 : c + τ ≤ τ * r ^ 5 / 2)
    (h2 : 4 * r ^ 5 + 1 ≤ r ^ 8 / τ) (h3 : b * (r ^ 3 + 1) ≤ ε * r ^ 4 / 2) :
    μ {x | ∃ n, |Θ n x - r ^ 8| ≤ c ∧ ε * r ^ 4 ≤ ‖S n x - S ⌊r ^ 8 / τ⌋₊ x‖}
      ≤ ENNReal.ofReal ((8 * C * (τ⁻¹ + 4) / τ ^ 2 + 96 * C / ε ^ 2) / r) := by
  have r0 : 0 < r := by linarith
  have p1 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have p2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have p3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have p5 : 1 ≤ r ^ 5 := one_le_pow₀ hr
  have p58 : r ^ 5 ≤ r ^ 8 := pow_le_pow_right₀ hr (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊r ^ 8 / τ⌋₊ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ⌈r ^ 3⌉₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌈r ^ 2⌉₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ r ^ 8 / τ := by rw [hN]; exact Nat.floor_le (by positivity)
  have hN2 : r ^ 8 / τ < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have hs1 : r ^ 3 ≤ s := by rw [hs]; exact Nat.le_ceil _
  have hs2 : (s : ℝ) < r ^ 3 + 1 := by rw [hs]; exact Nat.ceil_lt_add_one (by positivity)
  have hJ1 : r ^ 2 ≤ J := by rw [hJ]; exact Nat.le_ceil _
  have hJ2 : (J : ℝ) < r ^ 2 + 1 := by rw [hJ]; exact Nat.ceil_lt_add_one (by positivity)
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  obtain ⟨W, hW⟩ : ∃ W, W = J * s := ⟨_, rfl⟩
  have hWc : (W : ℝ) = J * s := by rw [hW]; push_cast; rfl
  have hW1 : r ^ 5 ≤ W := by
    rw [hWc]
    calc r ^ 5 = r ^ 2 * r ^ 3 := by ring
      _ ≤ _ := mul_le_mul hJ1 hs1 (by positivity) (by positivity)
  have hW2 : (W : ℝ) ≤ 4 * r ^ 5 := by
    rw [hWc]
    calc (J : ℝ) * s ≤ (2 * r ^ 2) * (2 * r ^ 3) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 4 * r ^ 5 := by ring
  have hWN : W ≤ N := by
    have : (W : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNτ : (N : ℝ) * τ ≤ r ^ 8 := (le_div_iff₀ hτ).1 hN1
  have hNτ2 : r ^ 8 < (N + 1) * τ := (div_lt_iff₀ hτ).1 hN2
  have hWτ : r ^ 5 * τ ≤ W * τ := mul_le_mul_of_nonneg_right hW1 hτ.le
  rw [← hN]
  obtain ⟨a, ha⟩ : ∃ a, a = τ * r ^ 5 / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = ε * r ^ 4 / 2 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hsub : {x | ∃ n, |Θ n x - r ^ 8| ≤ c ∧ ε * r ^ 4 ≤ ‖S n x - S N x‖} ⊆
      Gᶜ ∪ (({x | a ≤ |Θ (N + W) x - (N + W : ℕ) * τ|} ∪
        {x | a ≤ |Θ (N - W) x - (N - W : ℕ) * τ|}) ∪
        ⋃ j ∈ Finset.range (J + 1), ({x | e ≤ ‖S (N + j * s) x - S N x‖} ∪
          {x | e ≤ ‖S N x - S (N - j * s) x‖})) := by
    rintro x ⟨n, hn1, hn2⟩
    by_cases hx : x ∈ G
    swap
    · exact Or.inl hx
    refine Or.inr ?_
    obtain ⟨k1, k2⟩ := abs_le.1 hn1
    have hmid : ∀ m j, j ≤ J → m ≤ N + W → ‖S n x - S m x‖ ≤ b * s →
        (m = N + j * s ∨ m = N - j * s) →
        x ∈ ⋃ j ∈ Finset.range (J + 1), ({x | e ≤ ‖S (N + j * s) x - S N x‖} ∪
          {x | e ≤ ‖S N x - S (N - j * s) x‖}) := by
      intro m j hj _ hd hm
      have hb' : b * s ≤ e := by
        rw [he]; exact (mul_le_mul_of_nonneg_left hs2.le hb).trans h3
      have h5 : e ≤ ‖S m x - S N x‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (S n x) (S m x) (S N x)
        rw [he] at hb' ⊢
        linarith
      refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) ?_
      rcases hm with rfl | rfl
      · exact Or.inl h5
      · exact Or.inr (by show e ≤ _; rw [norm_sub_rev]; exact h5)
    rcases le_or_gt (N + W) n with h | h
    · refine Or.inl (Or.inl ?_)
      have h4 : Θ (N + W) x ≤ Θ n x := hmono x hx h
      show a ≤ |_|
      rw [le_abs]; right
      push_cast
      rw [ha]
      nlinarith
    rcases le_or_gt n (N - W) with h' | h'
    · refine Or.inl (Or.inr ?_)
      have h4 : Θ n x ≤ Θ (N - W) x := hmono x hx h'
      show a ≤ |_|
      rw [le_abs]; left
      rw [Nat.cast_sub hWN, ha]
      nlinarith
    refine Or.inr ?_
    rcases le_or_gt N n with h'' | h''
    · obtain ⟨j, hj⟩ : ∃ j, j = (n - N) / s := ⟨_, rfl⟩
      have q1 : j * s ≤ n - N := by rw [hj]; exact Nat.div_mul_le_self _ _
      have q2 : n - N < (j + 1) * s := by
        rw [hj, mul_comm]; exact Nat.lt_mul_div_succ _ hs0
      have q3 : j ≤ J := by
        have : j * s < J * s + s := by omega
        have : j * s < (J + 1) * s := by linarith
        exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right this)
      have q4 : N + j * s ≤ n := by omega
      have q5 : n < N + j * s + s := by
        have : (j + 1) * s = j * s + s := by ring
        omega
      refine hmid (N + j * s) j q3 (by omega) ?_ (Or.inl rfl)
      refine (hlip x hx _ _ q4).trans (mul_le_mul_of_nonneg_left ?_ hb)
      have : (n : ℝ) ≤ (N + j * s : ℕ) + s := by exact_mod_cast q5.le
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, j = (N - n) / s := ⟨_, rfl⟩
      have q1 : j * s ≤ N - n := by rw [hj]; exact Nat.div_mul_le_self _ _
      have q2 : N - n < (j + 1) * s := by
        rw [hj, mul_comm]; exact Nat.lt_mul_div_succ _ hs0
      have q3 : j ≤ J := by
        have : j * s < (J + 1) * s := by
          have : (J + 1) * s = J * s + s := by ring
          omega
        exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right this)
      have q4 : n ≤ N - j * s := by omega
      have q5 : N - j * s < n + s := by
        have : (j + 1) * s = j * s + s := by ring
        omega
      refine hmid (N - j * s) j q3 (by omega) ?_ (Or.inr rfl)
      rw [norm_sub_rev]
      refine (hlip x hx _ _ q4).trans (mul_le_mul_of_nonneg_left ?_ hb)
      have : ((N - j * s : ℕ) : ℝ) ≤ n + s := by exact_mod_cast q5.le
      linarith
  have hNW : (N : ℝ) + W ≤ (τ⁻¹ + 4) * r ^ 8 := by
    have : r ^ 8 / τ = τ⁻¹ * r ^ 8 := by rw [div_eq_inv_mul]
    nlinarith
  -- the two ends of the window
  have b0 : C * (N + W) / a ^ 2 ≤ 4 * C * (τ⁻¹ + 4) / τ ^ 2 / r := by
    have e1 : C * ((τ⁻¹ + 4) * r ^ 8) / a ^ 2 = 4 * C * (τ⁻¹ + 4) / τ ^ 2 / r ^ 2 := by
      rw [ha]; field_simp
      ring
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNW hC) (by positivity)).trans ?_
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) r0 p1
  have b1 : μ {x | a ≤ |Θ (N + W) x - (N + W : ℕ) * τ|}
      ≤ ENNReal.ofReal (4 * C * (τ⁻¹ + 4) / τ ^ 2 / r) := by
    refine (htΘ _ a ha0).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    exact b0
  have b2 : μ {x | a ≤ |Θ (N - W) x - (N - W : ℕ) * τ|}
      ≤ ENNReal.ofReal (4 * C * (τ⁻¹ + 4) / τ ^ 2 / r) := by
    refine (htΘ _ a ha0).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ b0))
    rw [Nat.cast_sub hWN]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  -- the grid
  have g0 : ∀ j ≤ J, C * ((j * s : ℕ) : ℝ) / e ^ 2 ≤ 16 * C / ε ^ 2 / r ^ 3 := by
    intro j hj
    have : ((j * s : ℕ) : ℝ) ≤ W := by rw [hW]; exact_mod_cast Nat.mul_le_mul_right s hj
    have e1 : C * (4 * r ^ 5) / e ^ 2 = 16 * C / ε ^ 2 / r ^ 3 := by
      rw [he]; field_simp
      ring
    rw [← e1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) (by positivity)
  have g1 : ∀ j ∈ Finset.range (J + 1), μ ({x | e ≤ ‖S (N + j * s) x - S N x‖} ∪
      {x | e ≤ ‖S N x - S (N - j * s) x‖}) ≤ ENNReal.ofReal (32 * C / ε ^ 2 / r ^ 3) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hjN : j * s ≤ N := (Nat.mul_le_mul_right s hjJ).trans (by rw [← hW]; exact hWN)
    have e2 : 32 * C / ε ^ 2 / r ^ 3 = 16 * C / ε ^ 2 / r ^ 3 + 16 * C / ε ^ 2 / r ^ 3 := by ring
    rw [e2, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (htS N (N + j * s) (Nat.le_add_right _ _) e he0).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans (le_of_eq ?_) (g0 j hjJ)
      push_cast; ring_nf
    · refine (htS (N - j * s) N (Nat.sub_le _ _) e he0).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans (le_of_eq ?_) (g0 j hjJ)
      rw [Nat.cast_sub hjN]; ring_nf
  have g2 : μ (⋃ j ∈ Finset.range (J + 1), ({x | e ≤ ‖S (N + j * s) x - S N x‖} ∪
      {x | e ≤ ‖S N x - S (N - j * s) x‖})) ≤ ENNReal.ofReal (96 * C / ε ^ 2 / r) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum g1).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((J + 1 : ℕ) : ℝ) ≤ 3 * r ^ 2 := by push_cast; linarith
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hGc : μ Gᶜ = 0 := hG
  rw [hGc, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add b1 b2)) g2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- If the number `n` of steps is such that `Θ_n = t + O(1)`, then `S_n - S_{⌊t/τ⌋} = o(√t)` in
probability. The grid of the proof of Paper `thm:lorentz` has step `t^{3/8}`, in the window
`|n - t/τ| ≤ t^{5/8}`. -/
theorem tendsto_window {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    (μ : Measure X) {S : ℕ → X → E} {Θ : ℕ → X → ℝ} {τ b c C : ℝ} {G : Set X} (hτ : 0 < τ)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hG : ∀ᵐ x ∂μ, x ∈ G) (hmono : ∀ x ∈ G, Monotone fun n => Θ n x)
    (hlip : ∀ x ∈ G, ∀ m n, m ≤ n → ‖S n x - S m x‖ ≤ b * ((n : ℝ) - m))
    (htS : ∀ m n : ℕ, m ≤ n → ∀ a > 0,
      μ {x | a ≤ ‖S n x - S m x‖} ≤ ENNReal.ofReal (C * ((n : ℝ) - m) / a ^ 2))
    (htΘ : ∀ n : ℕ, ∀ a > 0, μ {x | a ≤ |Θ n x - n * τ|} ≤ ENNReal.ofReal (C * n / a ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ => μ {x | ∃ n, |Θ n x - t| ≤ c ∧ ε * √t ≤ ‖S n x - S ⌊t / τ⌋₊ x‖}) atTop
      (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => t ^ (1 / 8 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hK : Tendsto (fun r : ℝ => ENNReal.ofReal
      ((8 * C * (τ⁻¹ + 4) / τ ^ 2 + 96 * C / ε ^ 2) / r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hK.comp hr)
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlarge : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ c + τ ≤ τ * r ^ 5 / 2 ∧ 4 * r ^ 5 + 1 ≤ r ^ 8 / τ ∧
      b * (r ^ 3 + 1) ≤ ε * r ^ 4 / 2 := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * (c + τ) / τ),
      eventually_ge_atTop (5 * τ), eventually_ge_atTop (4 * b / ε)] with r r1 r2 r3 r4
    have r0 : 0 < r := by linarith
    have q3 : 1 ≤ r ^ 3 := one_le_pow₀ r1
    have q5 : 1 ≤ r ^ 5 := one_le_pow₀ r1
    refine ⟨r1, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hτ] at r2
      have : r ≤ r ^ 5 := le_self_pow₀ r1 (by norm_num)
      nlinarith
    · rw [le_div_iff₀ hτ]
      have h1 : r ≤ r ^ 3 := le_self_pow₀ r1 (by norm_num)
      calc (4 * r ^ 5 + 1) * τ ≤ (5 * r ^ 5) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
        _ = r ^ 5 * (5 * τ) := by ring
        _ ≤ r ^ 5 * r ^ 3 := mul_le_mul_of_nonneg_left (r3.trans h1) (by positivity)
        _ = r ^ 8 := by ring
    · rw [div_le_iff₀ hε] at r4
      have h1 : b * (r ^ 3 + 1) ≤ b * (2 * r ^ 3) := mul_le_mul_of_nonneg_left (by linarith) hb
      have h2 : 4 * b * r ^ 3 ≤ r * ε * r ^ 3 := mul_le_mul_of_nonneg_right r4 (by positivity)
      have h3 : r * ε * r ^ 3 = ε * r ^ 4 := by ring
      linarith
  filter_upwards [hr.eventually hlarge, eventually_ge_atTop 0] with t ht ht0
  obtain ⟨k1, k2, k3, k4⟩ := ht
  have e8 : (t ^ (1 / 8 : ℝ)) ^ 8 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have e4 : √t = (t ^ (1 / 8 : ℝ)) ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have h := window_bound μ hτ hb hC hG hmono hlip htS htΘ hε k1 k2 k3 k4
  rw [e8, ← e4] at h
  exact h

/-- A Gaussian vector multiplied by a constant. -/
theorem gaussian_scale {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (c : ℝ) :
    (multivariateGaussian 0 S).map (fun x => c • x) = multivariateGaussian 0 (c ^ 2 • S) := by
  have : IsFiniteMeasure ((multivariateGaussian 0 S).map fun x => c • x) := inferInstance
  refine Measure.ext_of_charFun (funext fun x => ?_)
  have h := charFun_map_smul (μ := multivariateGaussian 0 S) c x
  rw [h, charFun_multivariateGaussian hS, charFun_multivariateGaussian (hS.smul (sq_nonneg c))]
  congr 1
  simp only [inner_zero_right, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.smul_mulVec,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  push_cast
  ring

/-- From `n^{-1/2} S_n → 𝒩(0,Σ)` to `t^{-1/2} S_{⌊t/τ⌋} → 𝒩(0,τ⁻¹Σ)`. -/
theorem tendsto_time_change {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {d : ℕ} {S : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (h0 : ∀ x, S 0 x = 0) {τ : ℝ} (hτ : 0 < τ)
    (h : TendstoInDistribution (fun (n : ℕ) x => (√n)⁻¹ • S n x) atTop id (fun _ => ν)
      (multivariateGaussian 0 Q)) :
    TendstoInDistribution (fun (t : ℝ) x => (√t)⁻¹ • S ⌊t / τ⌋₊ x) atTop id (fun _ => ν)
      (multivariateGaussian 0 (τ⁻¹ • Q)) := by
  have hN : Tendsto (fun t : ℝ => ⌊t / τ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hτ)
  have h1 : TendstoInDistribution (fun (t : ℝ) x => (√(⌊t / τ⌋₊ : ℝ))⁻¹ • S ⌊t / τ⌋₊ x) atTop id
      (fun _ => ν) (multivariateGaussian 0 Q) :=
    ⟨fun t => h.forall_aemeasurable _, aemeasurable_id, h.tendsto.comp hN⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t => (√t)⁻¹ * √(⌊t / τ⌋₊ : ℝ) := ⟨_, rfl⟩
  have hcl : Tendsto c atTop (𝓝 √τ⁻¹) := by
    have k := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (inv_nonneg.2 hτ.le)).sqrt
    refine k.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hc]
    simp only
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_inv_mul, div_eq_inv_mul t τ]
  have hcm : TendstoInMeasure ν (fun t (_ : Ω) => c t) atTop fun _ => √τ⁻¹ := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
    filter_upwards [(Metric.tendsto_nhds.1 hcl) ε hε] with t ht
    rw [dist_eq_norm] at ht
    rw [show {x : Ω | ε ≤ ‖c t - √τ⁻¹‖} = ∅ from eq_empty_of_forall_notMem fun _ hx =>
      absurd ht (not_lt.2 hx), measure_empty]
  have h2 := h1.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun y : EuclideanSpace ℝ (Fin d) × ℝ => y.2 • y.1) (by fun_prop) hcm
    (fun t => aemeasurable_const)
  have e : (fun (t : ℝ) x => (√t)⁻¹ • S ⌊t / τ⌋₊ x)
      = fun (t : ℝ) x => c t • (√(⌊t / τ⌋₊ : ℝ))⁻¹ • S ⌊t / τ⌋₊ x := by
    funext t x
    rw [hc, smul_smul]
    by_cases hn : ⌊t / τ⌋₊ = 0
    · rw [hn, h0, smul_zero, smul_zero]
    · have : √(⌊t / τ⌋₊ : ℝ) ≠ 0 :=
        (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
      rw [mul_assoc, mul_inv_cancel₀ this, mul_one]
  rw [e]
  refine ⟨h2.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h3 := h2.tendsto
  refine h3.trans (le_of_eq ?_)
  congr 1
  refine Subtype.ext ?_
  show (multivariateGaussian 0 Q).map (fun x => √τ⁻¹ • x) =
    (multivariateGaussian 0 (τ⁻¹ • Q)).map id
  rw [gaussian_scale hQ, Measure.map_id, Real.sq_sqrt (inv_nonneg.2 hτ.le)]

/-- `t^{-1/2} Y → 0` in probability: for a fixed `Y`, `ν{‖Y‖ ≥ ε √t} → 0`. -/
theorem tendsto_le_norm {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {Y : Ω → E}
    (hY : AEMeasurable Y ν) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ => ν {x | ε * √t ≤ ‖Y x‖}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => ε * √t) atTop atTop :=
    Tendsto.const_mul_atTop hε Real.tendsto_sqrt_atTop
  have hm : ∀ t : ℝ, NullMeasurableSet {x | t ≤ ‖Y x‖} ν := fun t =>
    nullMeasurableSet_le aemeasurable_const hY.norm
  have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun t : ℝ => {x | t ≤ ‖Y x‖}) hm
    (fun a b hab x hx => le_trans hab hx) ⟨0, measure_ne_top _ _⟩
  have e : ⋂ t : ℝ, {x | t ≤ ‖Y x‖} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := mem_iInter.1 hx (‖Y x‖ + 1)
    have : ‖Y x‖ + 1 ≤ ‖Y x‖ := this
    linarith
  rw [e, measure_empty] at h
  exact h.comp hlim

end Billiard3D

end
