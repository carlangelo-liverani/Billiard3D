module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Lemma

/-!
# The layers near a tangency (Paper, `sec:tang_boundary` and `lem:sum-layers`)

The sequence `c_k` of `eq:layers`: `c_0 = (2δ)^{1-γ}` and, for `k ≥ 0`, `c_{k+1} ∈ (0, c_k)` solves
`c_k - c_{k+1} = c_{k+1}^{1/(1-γ)}`. Here `γ ∈ (0,1/2)` and `0 < 2δ ≤ 1`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace Billiard3D

/-- **Paper `eq:layers`** `c` is the sequence of the layers: `c_0 = (2δ)^{1-γ}`, `c_{k+1} ∈ (0, c_k)` and
`c_k - c_{k+1} = c_{k+1}^{1/(1-γ)}`. Existence and uniqueness: `existsUnique_isLayerSeq`. -/
def IsLayerSeq (γ δ : ℝ) (c : ℕ → ℝ) : Prop :=
  c 0 = (2 * δ) ^ (1 - γ) ∧
    ∀ k, c (k + 1) ∈ Ioo 0 (c k) ∧ c k - c (k + 1) = c (k + 1) ^ (1 / (1 - γ))

section

variable {γ δ : ℝ}

/-- One step of `eq:layers`: `c_{k+1}` is well defined, since `x ↦ x + x^{1/(1-γ)}` is continuous and
strictly increasing on `[0,∞)` and vanishes at `0`. -/
lemma existsUnique_layer_step (hγ : γ < 1) {y : ℝ} (hy : 0 < y) :
    ∃! x, x ∈ Ioo 0 y ∧ y - x = x ^ (1 / (1 - γ)) := by
  have hb : 0 < 1 / (1 - γ) := one_div_pos.2 (by linarith)
  have hcont : Continuous (fun x : ℝ => x + x ^ (1 / (1 - γ))) :=
    continuous_id.add (continuous_id.rpow_const fun _ => Or.inr hb.le)
  have h0 : (0 : ℝ) ^ (1 / (1 - γ)) = 0 := Real.zero_rpow hb.ne'
  have hy' : 0 < y ^ (1 / (1 - γ)) := Real.rpow_pos_of_pos hy _
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Ioo hy.le hcont.continuousOn
    (show y ∈ Ioo ((0 : ℝ) + 0 ^ (1 / (1 - γ))) (y + y ^ (1 / (1 - γ))) by
      rw [h0]; exact ⟨by linarith, by linarith⟩)
  have hxy' : x + x ^ (1 / (1 - γ)) = y := hxy
  refine ⟨x, ⟨hx, by linarith⟩, ?_⟩
  rintro z ⟨hz, hzy⟩
  rcases lt_trichotomy z x with h | h | h
  · have := Real.rpow_lt_rpow hz.1.le h hb; linarith
  · exact h
  · have := Real.rpow_lt_rpow hx.1.le h hb; linarith

/-- **Paper `eq:layers`** (the definition makes sense): there is exactly one sequence of layers. -/
theorem existsUnique_isLayerSeq (hγ : γ < 1) (hδ : 0 < δ) : ∃! c, IsLayerSeq γ δ c := by
  choose! g hg hgu using fun (y : ℝ) (hy : 0 < y) => existsUnique_layer_step (γ := γ) hγ hy
  have hc0 : 0 < (2 * δ) ^ (1 - γ) := by positivity
  let c : ℕ → ℝ := fun k => Nat.rec ((2 * δ) ^ (1 - γ)) (fun _ y => g y) k
  have hcs : ∀ k, c (k + 1) = g (c k) := fun _ => rfl
  have hpos : ∀ k, 0 < c k := by
    intro k
    induction k with
    | zero => exact hc0
    | succ k ih => rw [hcs]; exact (hg _ ih).1.1
  refine ⟨c, ⟨rfl, fun k => by rw [hcs]; exact hg _ (hpos k)⟩, ?_⟩
  rintro d ⟨hd0, hd⟩
  funext k
  induction k with
  | zero => exact hd0
  | succ k ih =>
    have h := hd k
    rw [ih] at h
    rw [hcs]
    exact hgu _ (hpos k) _ h

namespace IsLayerSeq

variable {c : ℕ → ℝ} (h : IsLayerSeq γ δ c)
include h

lemma pos (hδ : 0 < δ) (k : ℕ) : 0 < c k := by
  cases k with
  | zero => rw [h.1]; positivity
  | succ k => exact (h.2 k).1.1

lemma strictAnti : StrictAnti c := strictAnti_nat_of_succ_lt fun k => (h.2 k).1.2

lemma le_zero (k : ℕ) : c k ≤ (2 * δ) ^ (1 - γ) := h.1 ▸ h.strictAnti.antitone (Nat.zero_le k)

/-- `(c_k - c_{k+1})^{1-γ} = c_{k+1}`. -/
lemma width_rpow (hγ : γ < 1) (k : ℕ) : (c k - c (k + 1)) ^ (1 - γ) = c (k + 1) := by
  rw [(h.2 k).2, ← Real.rpow_mul (h.2 k).1.1.le, one_div_mul_cancel (by linarith), Real.rpow_one]

/-- `c_k ≤ 2 c_{k+1}`. -/
lemma le_two_mul (hγ0 : 0 < γ) (hγ : γ < 1) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1) (k : ℕ) :
    c k ≤ 2 * c (k + 1) := by
  have h1 : 0 < 1 - γ := by linarith
  have hx := h.pos hδ (k + 1)
  have hx1 : c (k + 1) ≤ 1 := (h.le_zero _).trans (Real.rpow_le_one (by positivity) hδ1 h1.le)
  have e1 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 1 ≤ 1 / (1 - γ) by rw [le_div_iff₀ h1]; linarith)
  rw [Real.rpow_one] at e1
  linarith [(h.2 k).2]

/-- The telescoping estimate: with `e = 1 - γ/(1-γ) = (1-2γ)/(1-γ)`,
`(e/2) c_{k+1} ≤ c_k^e - c_{k+1}^e`. -/
lemma telescope (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1) (k : ℕ) :
    (1 - 2 * γ) / (1 - γ) / 2 * c (k + 1) ≤
      c k ^ ((1 - 2 * γ) / (1 - γ)) - c (k + 1) ^ ((1 - 2 * γ) / (1 - γ)) := by
  have h1 : 0 < 1 - γ := by linarith
  have hx := h.pos hδ (k + 1)
  have hy := h.pos hδ k
  have hxy := (h.2 k).1.2
  have hy2 := h.le_two_mul hγ0 (by linarith) hδ hδ1 k
  have hw := (h.2 k).2
  set x := c (k + 1)
  set y := c k
  set e := (1 - 2 * γ) / (1 - γ) with he
  have he0 : 0 < e := div_pos (by linarith) h1
  have he1 : e ≤ 1 := by rw [he, div_le_one h1]; linarith
  have hbe : 1 / (1 - γ) = 1 + (1 - e) := by rw [he]; field_simp; ring
  -- `y - x = x x^{1-e}`
  have hw' : y - x = x * x ^ (1 - e) := by rw [hw, hbe, Real.rpow_add hx, Real.rpow_one]
  -- Bernoulli (concavity of `x ↦ x^e`)
  have hB : (x / y) ^ e ≤ 1 + e * (x / y - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := x / y - 1) (by
      have : 0 < x / y := by positivity
      linarith) he0.le he1
    rwa [add_sub_cancel] at this
  have hB' : x ^ e ≤ y ^ e + e * (y ^ e * (x / y - 1)) := by
    have := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hy.le e)
    rw [Real.div_rpow hx.le hy.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy e).ne'] at this
    linarith
  -- `y^e (y - x)/y = x (x/y)^{1-e} ≥ x / 2`
  have hq : 1 / 2 ≤ (x / y) ^ (1 - e) := by
    have a1 : 1 / 2 ≤ x / y := by rw [le_div_iff₀ hy]; linarith
    have a2 : x / y ≤ 1 := by rw [div_le_one hy]; exact hxy.le
    have a3 := Real.rpow_le_rpow_of_exponent_ge (by positivity) a2 (by linarith : 1 - e ≤ 1)
    rw [Real.rpow_one] at a3
    exact a1.trans a3
  have hye : y ^ e * y ^ (1 - e) = y := by
    rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
  have hm : y ^ e * (1 - x / y) = x * (x / y) ^ (1 - e) := by
    have p2 : 0 < y ^ (1 - e) := Real.rpow_pos_of_pos hy _
    have p3 : y ^ e / y = (y ^ (1 - e))⁻¹ := by
      rw [div_eq_iff hy.ne', ← div_eq_inv_mul, eq_div_iff p2.ne', hye]
    rw [Real.div_rpow hx.le hy.le, one_sub_div hy.ne', hw']
    calc y ^ e * (x * x ^ (1 - e) / y) = x * x ^ (1 - e) * (y ^ e / y) := by ring
      _ = _ := by rw [p3]; ring
  have hfin : x * (1 / 2) ≤ y ^ e * (1 - x / y) := by
    rw [hm]; exact mul_le_mul_of_nonneg_left hq hx.le
  have := mul_le_mul_of_nonneg_left hfin he0.le
  linarith

/-- `∑_{k<n} c_{k+1} ≤ (2/e) (2δ)^{1-2γ}`, `e = (1-2γ)/(1-γ)`. -/
lemma sum_succ_le (hγ0 : 0 < γ) (hγ : γ < 1 / 2) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, c (k + 1) ≤ 2 * (1 - γ) / (1 - 2 * γ) * (2 * δ) ^ (1 - 2 * γ) := by
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < 1 - 2 * γ := by linarith
  set e := (1 - 2 * γ) / (1 - γ) with he
  have he0 : 0 < e := div_pos h2 h1
  have hsum : e / 2 * ∑ k ∈ Finset.range n, c (k + 1) ≤ c 0 ^ e := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ => h.telescope hγ0 hγ hδ hδ1 k).trans ?_
    rw [Finset.sum_range_sub' (fun k => c k ^ e)]
    linarith [Real.rpow_nonneg (h.pos hδ n).le e]
  have hc0 : c 0 ^ e = (2 * δ) ^ (1 - 2 * γ) := by
    rw [h.1, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [he]; field_simp
  have hfe : 2 * (1 - γ) / (1 - 2 * γ) = (e / 2)⁻¹ := by rw [he]; field_simp
  rw [hfe, inv_mul_eq_div, le_div_iff₀ (by positivity), ← hc0]
  linarith

end IsLayerSeq

end

/-- **Paper `lem:sum-layers`** and **Paper `eq:sumck`**. For `γ ∈ (0,1/2)` there is a constant `C` such that,
for all `δ` with `0 < 2δ ≤ 1`, the sequence `c_k` of `eq:layers` exists, is unique, decreases to zero,
satisfies `c_k ≤ 2 c_{k+1}` and `∑_k c_k ≤ C δ^{1-2γ}`. The constant depends only on `γ`. -/
theorem sum_layers {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → 2 * δ ≤ 1 →
      (∃! c, IsLayerSeq γ δ c) ∧
      ∀ c, IsLayerSeq γ δ c → StrictAnti c ∧ Tendsto c atTop (𝓝 0) ∧
        (∀ k, c k ≤ 2 * c (k + 1)) ∧ Summable c ∧ ∑' k, c k ≤ C * δ ^ (1 - 2 * γ) := by
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < 1 - 2 * γ := by linarith
  set A := 2 * (1 - γ) / (1 - 2 * γ) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨2 * (1 + A), by positivity, fun δ hδ hδ1 => ?_⟩
  refine ⟨existsUnique_isLayerSeq (by linarith) hδ, fun c h => ?_⟩
  have hs1 := h.sum_succ_le hγ0 hγ hδ hδ1
  have hpos := h.pos hδ
  have hsum1 : Summable fun k => c (k + 1) :=
    summable_of_sum_range_le (fun k => (hpos _).le) hs1
  have hsum : Summable c := (summable_nat_add_iff 1).1 hsum1
  refine ⟨h.strictAnti, hsum.tendsto_atTop_zero,
    h.le_two_mul hγ0 (by linarith) hδ hδ1, hsum, ?_⟩
  set D := (2 * δ) ^ (1 - 2 * γ) with hD
  have hD0 : 0 < D := by positivity
  have hc0 : c 0 ≤ D := by
    rw [h.1]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hδ1 (by linarith)
  have hD2 : D ≤ 2 * δ ^ (1 - 2 * γ) := by
    rw [hD, Real.mul_rpow two_pos.le hδ.le]
    gcongr
    calc (2 : ℝ) ^ (1 - 2 * γ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  rw [hsum.tsum_eq_zero_add]
  calc c 0 + ∑' k, c (k + 1) ≤ D + A * D :=
        add_le_add hc0 (hsum1.tsum_le_of_sum_range_le hs1)
    _ = (1 + A) * D := by ring
    _ ≤ (1 + A) * (2 * δ ^ (1 - 2 * γ)) := by gcongr
    _ = _ := by ring

end Billiard3D
