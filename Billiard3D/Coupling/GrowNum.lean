module

public import Mathlib

/-!
# Paper `lem:grow`: the recursion for the gaps and the choice of the parameters
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace Billiard3D

/-- One step of the recursion for the gaps `𝔢_k`, `𝔥_k` in the proof of Paper `lem:grow`. The product
`K = ∏(1 + 3C s⁻¹ λ^i/λ')` of the paper is replaced by the bound `exp(D(1-λ^k))` of its partial products.
-/
lemma gap_step {l C G D κ E X Y e g e' g' : ℝ} {k : ℕ} (hl : 0 < l) (hl1 : l < 1)
    (hC : 0 ≤ C) (hD : D = C * G / ((1 - l) * ((1 + l) / 2))) (he : 0 ≤ e)
    (hg : g ≤ G * l ^ k + κ) (heE : e ≤ E * Real.exp (D * (1 - l ^ k)) * ((1 + l) / 2) ^ k)
    (he' : e' ≤ l * e + C * (g * e + X * e)) (hX : C * (κ + X) ≤ (1 - l) / 2)
    (hg' : g' ≤ l * g + C * Y) (hY : C * Y ≤ (1 - l) * κ) :
    e' ≤ E * Real.exp (D * (1 - l ^ (k + 1))) * ((1 + l) / 2) ^ (k + 1) ∧
      g' ≤ G * l ^ (k + 1) + κ := by
  obtain ⟨m, hm⟩ : ∃ m, m = (1 + l) / 2 := ⟨_, rfl⟩
  rw [← hm] at hD heE ⊢
  have hm0 : 0 < m := by rw [hm]; linarith
  have h1l : 0 < 1 - l := by linarith
  have hD' : C * G = D * (1 - l) * m := by rw [hD]; field_simp
  constructor
  · have h1 : e' ≤ (m + C * G * l ^ k) * e := by
      refine he'.trans ?_
      have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg he) hC
      have a2 := mul_le_mul_of_nonneg_right hX he
      have : m * e = l * e + (1 - l) / 2 * e := by rw [hm]; ring
      nlinarith
    have h2 : m + C * G * l ^ k ≤ m * Real.exp (D * (1 - l) * l ^ k) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (D * (1 - l) * l ^ k)) hm0.le
      rw [hD']; linarith
    have h3 : Real.exp (D * (1 - l ^ (k + 1))) =
        Real.exp (D * (1 - l ^ k)) * Real.exp (D * (1 - l) * l ^ k) := by
      rw [← Real.exp_add]; congr 1; ring
    calc e' ≤ m * Real.exp (D * (1 - l) * l ^ k) * e :=
          h1.trans (mul_le_mul_of_nonneg_right h2 he)
      _ ≤ m * Real.exp (D * (1 - l) * l ^ k) * (E * Real.exp (D * (1 - l ^ k)) * m ^ k) :=
          mul_le_mul_of_nonneg_left heE (by positivity)
      _ = _ := by rw [h3]; ring
  · have := mul_le_mul_of_nonneg_left hg hl.le
    calc g' ≤ l * (G * l ^ k + κ) + (1 - l) * κ := by linarith
      _ = _ := by ring

/-- The exponents `β = γ/(2+2γ)`, `1-3β > 0`, `γ(1-β) - β = γ/2`. -/
lemma bet_spec {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1 / 2) (hβ : β = γ / (2 + 2 * γ)) :
    0 < β ∧ β < 1 ∧ 0 < 1 - 3 * β ∧ γ * (1 - β) - β = γ / 2 := by
  have h : 0 < 2 + 2 * γ := by linarith
  have e : β * (2 + 2 * γ) = γ := by rw [hβ]; field_simp
  refine ⟨by rw [hβ]; positivity, by nlinarith, by nlinarith, by linarith⟩

lemma tendsto_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => r ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The conditions on `r = r_N` and `c = r^β` in the proof of Paper `lem:grow` hold for `r` small. -/
lemma eventually_small {γ β M ε : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1 / 2) (hβ : β = γ / (2 + 2 * γ))
    (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ ε ∧ r ^ β ≤ ε ∧
      r / r ^ β = r ^ (1 - β) ∧ r ^ (1 - β) ≤ ε ∧ r ≤ ε * r ^ (1 - β) ∧
      M * r / (r ^ β) ^ 3 ≤ ε ∧ (M * r ^ (1 - β)) ^ γ / r ^ β ≤ ε ∧ (M * r ^ (1 - β)) ^ γ ≤ ε := by
  obtain ⟨b0, b1, b2, b3⟩ := bet_spec hγ hγ1 hβ
  have t0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t1 := tendsto_rpow_zero b0
  have t2 := tendsto_rpow_zero (sub_pos.2 b1)
  have t3 : Tendsto (fun r : ℝ => M * r ^ (1 - 3 * β)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_zero b2).const_mul M
  have t4 : Tendsto (fun r : ℝ => M ^ γ * r ^ (γ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_zero (half_pos hγ)).const_mul (M ^ γ)
  have t5 : Tendsto (fun r : ℝ => M ^ γ * r ^ ((1 - β) * γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_zero (mul_pos (sub_pos.2 b1) hγ)).const_mul (M ^ γ)
  filter_upwards [self_mem_nhdsWithin, t0.eventually_le_const hε, t1.eventually_le_const hε,
    t2.eventually_le_const hε, t3.eventually_le_const hε, t4.eventually_le_const hε,
    t5.eventually_le_const hε] with r hr h0 h1 h2 h3 h4 h5
  have hr : 0 < r := hr
  have e1 : r / r ^ β = r ^ (1 - β) := by rw [Real.rpow_sub hr, Real.rpow_one]
  have e2 : r = r ^ β * r ^ (1 - β) := by
    rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
  have e3 : M * r / (r ^ β) ^ 3 = M * r ^ (1 - 3 * β) := by
    rw [Real.rpow_sub hr, Real.rpow_one, mul_comm 3 β, Real.rpow_mul hr.le, mul_div_assoc]
    norm_num
  have e4 : (M * r ^ (1 - β)) ^ γ = M ^ γ * r ^ ((1 - β) * γ) := by
    rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul hr.le]
  have e5 : (M * r ^ (1 - β)) ^ γ / r ^ β = M ^ γ * r ^ (γ / 2) := by
    rw [e4, mul_div_assoc, ← Real.rpow_sub hr]; congr 2; linarith
  refine ⟨hr, h0, h1, e1, h2, ?_, e3 ▸ h3, e5 ▸ h4, e4 ▸ h5⟩
  nth_rewrite 1 [e2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `r_N = A q^N → 0⁺`. -/
lemma tendsto_geom_pos {A q : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ => A * q ^ N) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun N => mul_pos hA (pow_pos hq N)⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul A

/-- `(N+1) r_N^p → 0`. -/
lemma tendsto_mul_geom {A q p : ℝ} (hA : 0 < A) (hq : 0 < q) (hq1 : q < 1) (hp : 0 < p) :
    Tendsto (fun N : ℕ => (N + 1 : ℝ) * (A * q ^ N) ^ p) atTop (𝓝 0) := by
  have h1 : q ^ p < 1 := Real.rpow_lt_one hq.le hq1 hp
  have h0 : 0 ≤ q ^ p := (Real.rpow_pos_of_pos hq p).le
  have k := ((tendsto_self_mul_const_pow_of_lt_one h0 h1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)).const_mul (A ^ p)
  simp only [add_zero, mul_zero] at k
  refine k.congr fun N => ?_
  rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, mul_comm (N : ℝ) p]
  ring

/-- `∑_{i ≤ N} q^{N-i} ≤ (1-q)⁻¹`. -/
lemma sum_geom_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), q ^ (N - i) ≤ (1 - q)⁻¹ := by
  have h := Finset.sum_range_reflect (fun i => q ^ i) (N + 1)
  simp only [add_tsub_cancel_right] at h
  rw [h, ← tsum_geometric_of_lt_one hq hq1]
  exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ fun i _ => pow_nonneg hq i

end Billiard3D
