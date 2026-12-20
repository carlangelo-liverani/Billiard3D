module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Lemma

/-!
# The contraction lemma (Paper, `sec:decay`)

Only the sequences `(c,u)` of Paper `def:decomposition` appear here: `c_r` is the mass coupled for `r`
units of time, `u_r` the uncoupled mass of class `r`. The recursion of Paper `lem:scheme` is taken as
a *definition* (`SchemeStep`); that the billiard satisfies it is not proved here.

The norm `‖(c,u)‖_⋆` is a series of non negative terms which may diverge, also for sequences with
`∑ (c_r + u_r) = 1`. It is therefore defined with values in `[0,∞]` (`starNorm`), and the
contraction holds for all non negative sequences, without any summability hypothesis. If
`‖(c,u)‖_⋆ < ∞` then `‖(c̃,ũ)‖_⋆ < ∞` and the series are real ones
(`SchemeStep.summable`, `contraction_real`).
-/

@[expose] public section

open scoped ENNReal
open Filter Topology

noncomputable section

namespace Billiard3D

/-- The constants fixed in the paper before `lem:scheme`, and the integers given by it. The paper has
`ε_⋆ = 1/64`, `ϑ_c = max{ϑ,1/2}^{N_c} ≤ 1/2`, `0 < p_c ≤ 1/2`, `r₀ ≥ 0`, `β₁ ≥ 1`, `β₂ ≥ 0`. -/
structure SchemeConst where
  pc : ℝ
  εs : ℝ
  θc : ℝ
  r₀ : ℕ
  β₁ : ℕ
  β₂ : ℕ
  pc_pos : 0 < pc
  pc_le : pc ≤ 1 / 2
  εs_nonneg : 0 ≤ εs
  εs_le : εs ≤ 1 / 64
  θc_nonneg : 0 ≤ θc
  θc_le : θc ≤ 1 / 2
  one_le_β₁ : 1 ≤ β₁

/-- The recursion of Paper `lem:scheme`, from `(c,u)` to `(c',u') = (c̃,ũ)`, for some
`ε_r ∈ [0, ε_⋆ ϑ_c^r]`. Since `β₁ ≥ 1`, the indices `s` with `β₁ s + β₂ = r` are `≤ r`, so the sum
below is the one of the paper (it has at most one term). -/
def SchemeStep (K : SchemeConst) (c u c' u' : ℕ → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ r, 0 ≤ ε r ∧ ε r ≤ K.εs * K.θc ^ r) ∧
    c' 0 = K.pc * u 0 ∧ (∀ r, c' (r + 1) = (1 - ε r) * c r) ∧
    ∀ r, u' r = u (r + 1) + (if r = K.r₀ then (1 - K.pc) * u 0 else 0) +
      ∑ s ∈ (Finset.range (r + 1)).filter (fun s => K.β₁ * s + K.β₂ = r), ε s * c s

/-- `‖(c,u)‖_⋆ = ¼ ∑ ψ₋^r c_r + ∑ ψ₊^r u_r`, `ψ₋ = ¾`, with values in `[0,∞]`. -/
def starNorm (ψ : ℝ) (c u : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' r, ENNReal.ofReal (1 / 4 * (3 / 4) ^ r * c r) + ∑' r, ENNReal.ofReal (ψ ^ r * u r)

variable {K : SchemeConst} {c u c' u' : ℕ → ℝ}

lemma eps_le_one {ε : ℕ → ℝ} (h : ∀ r, 0 ≤ ε r ∧ ε r ≤ K.εs * K.θc ^ r) (r : ℕ) : ε r ≤ 1 := by
  have h1 : K.θc ^ r ≤ 1 := pow_le_one₀ K.θc_nonneg (by linarith [K.θc_le])
  have h2 := mul_le_mul K.εs_le h1 (pow_nonneg K.θc_nonneg r) (by norm_num)
  linarith [(h r).2]

/-- The recursion preserves non negative sequences. -/
lemma SchemeStep.nonneg (h : SchemeStep K c u c' u') (hc : ∀ r, 0 ≤ c r) (hu : ∀ r, 0 ≤ u r) :
    (∀ r, 0 ≤ c' r) ∧ ∀ r, 0 ≤ u' r := by
  obtain ⟨ε, hε, h0, h1, h2⟩ := h
  have hp := K.pc_pos
  have hp1 : 0 ≤ 1 - K.pc := by linarith [K.pc_le]
  constructor
  · rintro (_ | r)
    · rw [h0]; exact mul_nonneg hp.le (hu 0)
    · rw [h1]; exact mul_nonneg (by linarith [eps_le_one hε r]) (hc r)
  · intro r
    rw [h2]
    have a : (0 : ℝ) ≤ if r = K.r₀ then (1 - K.pc) * u 0 else 0 := by
      split_ifs
      · exact mul_nonneg hp1 (hu 0)
      · exact le_rfl
    have b := Finset.sum_nonneg (s := (Finset.range (r + 1)).filter
      (fun s => K.β₁ * s + K.β₂ = r)) fun s _ => mul_nonneg (hε s).1 (hc s)
    linarith [hu (r + 1)]

/-- Exchange of the two sums in the last term of `ũ`. -/
lemma tsum_shift (β₁ β₂ : ℕ) (h1 : 1 ≤ β₁) (g : ℕ → ℕ → ℝ≥0∞) :
    ∑' r, ∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r), g r s =
      ∑' s, g (β₁ * s + β₂) s := by
  have e : ∀ r, ∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r), g r s =
      ∑' s, if r = β₁ * s + β₂ then g r s else 0 := by
    intro r
    rw [tsum_eq_sum (s := (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r))]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [ite_eq_left (Finset.mem_filter.1 hs).2.symm]
    · intro s hs
      refine ite_eq_right fun h => hs (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h.symm⟩)
      nlinarith
  simp_rw [e]
  rw [tsum_comm]
  exact tsum_congr fun s => tsum_ite_eq _ _

/-- The three conditions on `ψ₊` in the proof of Paper `lem:contraction`. -/
lemma exists_psi (K : SchemeConst) : ∃ ψ : ℝ, 1 < ψ ∧ ψ ^ K.r₀ ≤ 1 + K.pc / 4 ∧
    ψ ^ K.β₁ ≤ 3 / 2 ∧ ψ ^ K.β₂ ≤ 2 := by
  have key : ∀ (n : ℕ) (b : ℝ), 1 < b → ∀ᶠ x : ℝ in 𝓝[>] 1, x ^ n ≤ b := by
    intro n b hb
    have : Tendsto (fun x : ℝ => x ^ n) (𝓝 1) (𝓝 (1 ^ n)) := (continuous_pow n).tendsto 1
    rw [one_pow] at this
    exact ((this.eventually_lt_const hb).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  have hev := ((key K.r₀ (1 + K.pc / 4) (by linarith [K.pc_pos])).and
    ((key K.β₁ (3 / 2) (by norm_num)).and (key K.β₂ 2 (by norm_num)))).and
      (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 1, x ∈ Set.Ioi 1)
  obtain ⟨ψ, ⟨h1, h2, h3⟩, h4⟩ := hev.exists
  exact ⟨ψ, h4, h1, h2, h3⟩

/-- The norm of `(c̃,ũ)`, rearranged as in the proof of Paper `lem:contraction`. -/
lemma starNorm_step {ψ : ℝ} (hψ : 0 ≤ ψ) (hc : ∀ r, 0 ≤ c r) (hu : ∀ r, 0 ≤ u r)
    {ε : ℕ → ℝ} (hε : ∀ r, 0 ≤ ε r ∧ ε r ≤ K.εs * K.θc ^ r)
    (h0 : c' 0 = K.pc * u 0) (h1 : ∀ r, c' (r + 1) = (1 - ε r) * c r)
    (h2 : ∀ r, u' r = u (r + 1) + (if r = K.r₀ then (1 - K.pc) * u 0 else 0) +
      ∑ s ∈ (Finset.range (r + 1)).filter (fun s => K.β₁ * s + K.β₂ = r), ε s * c s) :
    starNorm ψ c' u' =
      ENNReal.ofReal ((K.pc / 4 + ψ ^ K.r₀ * (1 - K.pc)) * u 0) +
      ∑' r, ENNReal.ofReal (ψ ^ r * u (r + 1)) +
      ∑' r, ENNReal.ofReal
        ((1 / 4 * (3 / 4) ^ (r + 1) * (1 - ε r) + ψ ^ (K.β₁ * r + K.β₂) * ε r) * c r) := by
  have hp := K.pc_pos
  have hp1 : 0 ≤ 1 - K.pc := by linarith [K.pc_le]
  have hε1 := eps_le_one hε
  have A : ∑' r, ENNReal.ofReal (1 / 4 * (3 / 4) ^ r * c' r) =
      ENNReal.ofReal (K.pc / 4 * u 0) +
        ∑' r, ENNReal.ofReal (1 / 4 * (3 / 4) ^ (r + 1) * (1 - ε r) * c r) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, h0]
    congr 1
    · congr 1; ring
    · exact tsum_congr fun r => by rw [h1]; congr 1; ring
  have B : ∑' r, ENNReal.ofReal (ψ ^ r * u' r) =
      ∑' r, ENNReal.ofReal (ψ ^ r * u (r + 1)) + ENNReal.ofReal (ψ ^ K.r₀ * (1 - K.pc) * u 0) +
        ∑' r, ENNReal.ofReal (ψ ^ (K.β₁ * r + K.β₂) * ε r * c r) := by
    have e : ∀ r, ENNReal.ofReal (ψ ^ r * u' r) = ENNReal.ofReal (ψ ^ r * u (r + 1)) +
        (if r = K.r₀ then ENNReal.ofReal (ψ ^ r * (1 - K.pc) * u 0) else 0) +
        ∑ s ∈ (Finset.range (r + 1)).filter (fun s => K.β₁ * s + K.β₂ = r),
          ENNReal.ofReal (ψ ^ r * ε s * c s) := by
      intro r
      have hr := pow_nonneg hψ r
      rw [h2, mul_add, mul_add, ENNReal.ofReal_add, ENNReal.ofReal_add, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        · congr 1
          split_ifs
          · congr 1; ring
          · simp
        · exact Finset.sum_congr rfl fun s _ => by congr 1; ring
      · exact fun s _ => mul_nonneg hr (mul_nonneg (hε s).1 (hc s))
      · exact mul_nonneg hr (hu _)
      · split_ifs
        · exact mul_nonneg hr (mul_nonneg hp1 (hu 0))
        · simp
      · refine add_nonneg (mul_nonneg hr (hu _)) ?_
        split_ifs
        · exact mul_nonneg hr (mul_nonneg hp1 (hu 0))
        · simp
      · exact mul_nonneg hr (Finset.sum_nonneg fun s _ => mul_nonneg (hε s).1 (hc s))
    simp_rw [e]
    rw [tsum_add, tsum_add, tsum_ite_eq, tsum_shift _ _ K.one_le_β₁]
  have C : ∀ r, ENNReal.ofReal
        ((1 / 4 * (3 / 4) ^ (r + 1) * (1 - ε r) + ψ ^ (K.β₁ * r + K.β₂) * ε r) * c r) =
      ENNReal.ofReal (1 / 4 * (3 / 4) ^ (r + 1) * (1 - ε r) * c r) +
        ENNReal.ofReal (ψ ^ (K.β₁ * r + K.β₂) * ε r * c r) := by
    intro r
    rw [add_mul, ENNReal.ofReal_add]
    · exact mul_nonneg (mul_nonneg (by positivity) (by linarith [hε1 r])) (hc r)
    · exact mul_nonneg (mul_nonneg (by positivity) (hε r).1) (hc r)
  have D : ENNReal.ofReal ((K.pc / 4 + ψ ^ K.r₀ * (1 - K.pc)) * u 0) =
      ENNReal.ofReal (K.pc / 4 * u 0) + ENNReal.ofReal (ψ ^ K.r₀ * (1 - K.pc) * u 0) := by
    rw [add_mul, ENNReal.ofReal_add]
    · exact mul_nonneg (by linarith) (hu 0)
    · exact mul_nonneg (mul_nonneg (by positivity) hp1) (hu 0)
  simp_rw [C]
  rw [starNorm, A, B, D, tsum_add]
  abel

/-- **Paper `lem:contraction`** There are `ψ₊ > 1` and `υ ∈ (0,1)`, which depend only on
`p_c, r₀, β₁, β₂`, such that `‖(c̃,ũ)‖_⋆ ≤ υ ‖(c,u)‖_⋆` whenever `(c̃,ũ)` is obtained from the non
negative sequences `(c,u)` by the recursion of Paper `lem:scheme`. The inequality is in `[0,∞]`: no
summability is assumed (nor `∑ (c_r + u_r) = 1`). -/
theorem contraction (K : SchemeConst) : ∃ ψ υ : ℝ, 1 < ψ ∧ 0 < υ ∧ υ < 1 ∧
    ∀ c u c' u' : ℕ → ℝ, (∀ r, 0 ≤ c r) → (∀ r, 0 ≤ u r) → SchemeStep K c u c' u' →
      starNorm ψ c' u' ≤ ENNReal.ofReal υ * starNorm ψ c u := by
  obtain ⟨ψ, hψ, h₀, h₁, h₂⟩ := exists_psi K
  have hψ0 : 0 < ψ := by linarith
  have hp := K.pc_pos
  have hp2 := K.pc_le
  obtain ⟨υ, hυ⟩ : ∃ υ, υ = max (1 - K.pc / 2) (max ψ⁻¹ (7 / 8)) := ⟨_, rfl⟩
  have hυ1 : 1 - K.pc / 2 ≤ υ := hυ ▸ le_max_left _ _
  have hυ2 : ψ⁻¹ ≤ υ := hυ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hυ3 : 7 / 8 ≤ υ := hυ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hυ0 : 0 < υ := by linarith
  refine ⟨ψ, υ, hψ, hυ0, ?_, ?_⟩
  · rw [hυ]
    exact max_lt (by linarith) (max_lt (inv_lt_one_of_one_lt₀ hψ) (by norm_num))
  rintro c u c' u' hc hu ⟨ε, hε, e0, e1, e2⟩
  rw [starNorm_step hψ0.le hc hu hε e0 e1 e2]
  -- the first bracket
  have b1 : ENNReal.ofReal ((K.pc / 4 + ψ ^ K.r₀ * (1 - K.pc)) * u 0) ≤
      ENNReal.ofReal υ * ENNReal.ofReal (ψ ^ 0 * u 0) := by
    rw [← ENNReal.ofReal_mul hυ0.le, pow_zero, one_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans ?_ hυ1) (hu 0))
    nlinarith [mul_le_mul_of_nonneg_right h₀ (by linarith : 0 ≤ 1 - K.pc)]
  have b2 : ∀ r, ENNReal.ofReal (ψ ^ r * u (r + 1)) ≤
      ENNReal.ofReal υ * ENNReal.ofReal (ψ ^ (r + 1) * u (r + 1)) := by
    intro r
    rw [← ENNReal.ofReal_mul hυ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hu _)
    have : ψ⁻¹ * ψ ^ (r + 1) = ψ ^ r := by rw [pow_succ']; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right hυ2 (by positivity)
  -- the last bracket
  have b3 : ∀ r, ENNReal.ofReal
        ((1 / 4 * (3 / 4) ^ (r + 1) * (1 - ε r) + ψ ^ (K.β₁ * r + K.β₂) * ε r) * c r) ≤
      ENNReal.ofReal υ * ENNReal.ofReal (1 / 4 * (3 / 4) ^ r * c r) := by
    intro r
    rw [← ENNReal.ofReal_mul hυ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hc r)
    have g1 : ψ ^ (K.β₁ * r + K.β₂) * ε r ≤ 1 / 32 * (3 / 4) ^ r := by
      have a1 : (ψ ^ K.β₁) ^ r * K.θc ^ r ≤ (3 / 4) ^ r := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (by positivity) K.θc_nonneg) ?_ r
        have := mul_le_mul h₁ K.θc_le K.θc_nonneg (by norm_num)
        linarith
      have a2 : ψ ^ (K.β₁ * r + K.β₂) * ε r ≤
          ψ ^ (K.β₁ * r + K.β₂) * (K.εs * K.θc ^ r) :=
        mul_le_mul_of_nonneg_left (hε r).2 (by positivity)
      have a3 : ψ ^ (K.β₁ * r + K.β₂) * (K.εs * K.θc ^ r) =
          (ψ ^ K.β₂ * K.εs) * ((ψ ^ K.β₁) ^ r * K.θc ^ r) := by
        rw [pow_add, pow_mul]; ring
      have a4 : ψ ^ K.β₂ * K.εs ≤ 1 / 32 := by
        have := mul_le_mul h₂ K.εs_le K.εs_nonneg (by norm_num)
        linarith
      rw [a3] at a2
      exact a2.trans (mul_le_mul a4 a1 (mul_nonneg (by positivity) (pow_nonneg K.θc_nonneg r))
        (by norm_num))
    have g2 : (0 : ℝ) < (3 / 4) ^ r := by positivity
    have g3 : 1 / 4 * (3 / 4 : ℝ) ^ (r + 1) * (1 - ε r) ≤ 1 / 4 * (3 / 4) ^ (r + 1) :=
      mul_le_of_le_one_right (by positivity) (by linarith [(hε r).1])
    have g4 : 7 / 8 * (1 / 4 * (3 / 4 : ℝ) ^ r) ≤ υ * (1 / 4 * (3 / 4) ^ r) :=
      mul_le_mul_of_nonneg_right hυ3 (by positivity)
    rw [pow_succ] at g3 ⊢
    linarith
  have t2 := tsum_le_tsum b2
  have t3 := tsum_le_tsum b3
  rw [ENNReal.tsum_mul_left] at t2 t3
  rw [starNorm, tsum_eq_zero_add' (f := fun r => ENNReal.ofReal (ψ ^ r * u r)) CompleteLattice.summable,
    mul_add, mul_add]
  calc _ ≤ _ := add_le_add (add_le_add b1 t2) t3
    _ = _ := by rw [add_comm]

/-! ## Finite norm: real series -/

/-- `‖(c,u)‖_⋆` as a real number. -/
def starNormR (ψ : ℝ) (c u : ℕ → ℝ) : ℝ :=
  1 / 4 * ∑' r, (3 / 4) ^ r * c r + ∑' r, ψ ^ r * u r

/-- The norm is finite iff the two real series converge. -/
lemma starNorm_lt_top_iff {ψ : ℝ} (hψ : 0 ≤ ψ) (hc : ∀ r, 0 ≤ c r) (hu : ∀ r, 0 ≤ u r) :
    starNorm ψ c u < ∞ ↔
      (Summable fun r => (3 / 4 : ℝ) ^ r * c r) ∧ Summable fun r => ψ ^ r * u r := by
  have key : ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) → (∑' r, ENNReal.ofReal (f r) < ∞ ↔ Summable f) := by
    intro f hf
    refine ⟨fun h => ?_, fun h => lt_top_iff_ne_top.2 h.tsum_ofReal_ne_top⟩
    have := ENNReal.summable_toReal h.ne
    simpa only [ENNReal.toReal_ofReal (hf _)] using this
  rw [starNorm, ENNReal.add_lt_top, key _ fun r => mul_nonneg (by positivity) (hc r),
    key _ fun r => mul_nonneg (pow_nonneg hψ r) (hu r)]
  simp_rw [mul_assoc]
  rw [summable_mul_left_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)]

lemma starNorm_eq_ofReal {ψ : ℝ} (hψ : 0 ≤ ψ) (hc : ∀ r, 0 ≤ c r) (hu : ∀ r, 0 ≤ u r)
    (h1 : Summable fun r => (3 / 4 : ℝ) ^ r * c r) (h2 : Summable fun r => ψ ^ r * u r) :
    starNorm ψ c u = ENNReal.ofReal (starNormR ψ c u) := by
  have n1 : ∀ r, 0 ≤ (3 / 4 : ℝ) ^ r * c r := fun r => mul_nonneg (by positivity) (hc r)
  have n2 : ∀ r, 0 ≤ ψ ^ r * u r := fun r => mul_nonneg (pow_nonneg hψ r) (hu r)
  rw [starNormR, ENNReal.ofReal_add (mul_nonneg (by norm_num) (tsum_nonneg n1)) (tsum_nonneg n2),
    ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (by norm_num) (n1 r))
      (h1.mul_left _), ENNReal.ofReal_tsum_of_nonneg n2 h2, starNorm]
  simp_rw [mul_assoc]

/-- The contraction for real series: if the two series of `‖(c,u)‖_⋆` converge, so do those of
`‖(c̃,ũ)‖_⋆`, and the inequality holds between real numbers. -/
theorem contraction_real (K : SchemeConst) : ∃ ψ υ : ℝ, 1 < ψ ∧ 0 < υ ∧ υ < 1 ∧
    ∀ c u c' u' : ℕ → ℝ, (∀ r, 0 ≤ c r) → (∀ r, 0 ≤ u r) → SchemeStep K c u c' u' →
      (Summable fun r => (3 / 4 : ℝ) ^ r * c r) → (Summable fun r => ψ ^ r * u r) →
      (Summable fun r => (3 / 4 : ℝ) ^ r * c' r) ∧ (Summable fun r => ψ ^ r * u' r) ∧
        starNormR ψ c' u' ≤ υ * starNormR ψ c u := by
  obtain ⟨ψ, υ, hψ, hυ0, hυ1, H⟩ := contraction K
  have hψ0 : 0 ≤ ψ := by linarith
  refine ⟨ψ, υ, hψ, hυ0, hυ1, fun c u c' u' hc hu hs h1 h2 => ?_⟩
  obtain ⟨hc', hu'⟩ := hs.nonneg hc hu
  have hle := H c u c' u' hc hu hs
  have hfin : starNorm ψ c' u' < ∞ := hle.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((starNorm_lt_top_iff hψ0 hc hu).2 ⟨h1, h2⟩))
  obtain ⟨h1', h2'⟩ := (starNorm_lt_top_iff hψ0 hc' hu').1 hfin
  refine ⟨h1', h2', ?_⟩
  have n : 0 ≤ starNormR ψ c u := add_nonneg
    (mul_nonneg (by norm_num) (tsum_nonneg fun r => mul_nonneg (by positivity) (hc r)))
    (tsum_nonneg fun r => mul_nonneg (pow_nonneg hψ0 r) (hu r))
  rw [starNorm_eq_ofReal hψ0 hc' hu' h1' h2', starNorm_eq_ofReal hψ0 hc hu h1 h2,
    ← ENNReal.ofReal_mul hυ0.le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hυ0.le n)).1 hle

/-! ## Iteration (first part of the proof of Paper `prop:two-families`) -/

/-- The norm of `c = 0`, `u₀ = 1`, `u_s = 0` for `s ≥ 1`, is one. -/
lemma starNorm_start (ψ : ℝ) : starNorm ψ (fun _ => 0) (fun r => if r = 0 then 1 else 0) = 1 := by
  have : ∀ r : ℕ, ENNReal.ofReal (ψ ^ r * if r = 0 then 1 else 0) = if r = 0 then 1 else 0 := by
    intro r
    split_ifs with h
    · simp [h]
    · simp
  rw [starNorm, tsum_congr this, tsum_ite_eq]
  simp

/-- The two bounds that the paper reads off the norm: if `‖(c,u)‖_⋆ ≤ a` then `∑ u_s ≤ a` (and the series
converges) and `∑_{s ≤ R} c_s ≤ 4 (4/3)^R a`. -/
lemma masses_le {ψ a : ℝ} (hψ : 1 ≤ ψ) (ha : 0 ≤ a) (hc : ∀ r, 0 ≤ c r) (hu : ∀ r, 0 ≤ u r)
    (h : starNorm ψ c u ≤ ENNReal.ofReal a) :
    Summable u ∧ ∑' s, u s ≤ a ∧
      ∀ R : ℕ, ∑ s ∈ Finset.range (R + 1), c s ≤ 4 * (4 / 3) ^ R * a := by
  have hψ0 : 0 ≤ ψ := by linarith
  obtain ⟨h1, h2⟩ := (starNorm_lt_top_iff hψ0 hc hu).1 (h.trans_lt ENNReal.ofReal_lt_top)
  rw [starNorm_eq_ofReal hψ0 hc hu h1 h2, ENNReal.ofReal_le_ofReal_iff ha, starNormR] at h
  have n1 : ∀ r, 0 ≤ (3 / 4 : ℝ) ^ r * c r := fun r => mul_nonneg (by positivity) (hc r)
  have n2 : ∀ r, 0 ≤ ψ ^ r * u r := fun r => mul_nonneg (pow_nonneg hψ0 r) (hu r)
  have hle : ∀ r, u r ≤ ψ ^ r * u r := fun r => le_mul_of_one_le_left (hu r) (one_le_pow₀ hψ)
  have hsu : Summable u := Summable.of_nonneg_of_le hu hle h2
  refine ⟨hsu, ?_, fun R => ?_⟩
  · have := hsu.tsum_le_tsum hle h2
    have n := tsum_nonneg (L := .unconditional ℕ) n1
    linarith
  · have hR : ∑ s ∈ Finset.range (R + 1), c s ≤
        (4 / 3) ^ R * ∑ s ∈ Finset.range (R + 1), (3 / 4 : ℝ) ^ s * c s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (hc s) ?_
      have e : (4 / 3 : ℝ) ^ s * (3 / 4) ^ s = 1 := by rw [← mul_pow]; norm_num
      calc (1 : ℝ) = (4 / 3) ^ s * (3 / 4) ^ s := e.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))) (by positivity)
    have hT := h1.sum_le_tsum (Finset.range (R + 1)) fun s _ => n1 s
    have n := tsum_nonneg (L := .unconditional ℕ) n2
    have : (4 / 3 : ℝ) ^ R * ∑ s ∈ Finset.range (R + 1), (3 / 4 : ℝ) ^ s * c s ≤
        (4 / 3) ^ R * (4 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- The bounds on the sequences in Paper `prop:two-families` (see `two_families`). The recursion applied `m` times (with numbers `ε_r` that may change
at each step) to sequences of norm `≤ 1`, for instance `c = 0`, `u = (1,0,0,…)`
(`starNorm_start`): `‖(c,u)‖_⋆ ≤ υ^m`, hence `∑ u_s ≤ υ^m` and
`∑_{s ≤ R} c_s ≤ 4 (4/3)^R υ^m` for every `R`. -/
theorem contraction_iterate (K : SchemeConst) : ∃ ψ υ : ℝ, 1 < ψ ∧ 0 < υ ∧ υ < 1 ∧
    ∀ c u : ℕ → ℕ → ℝ, (∀ r, 0 ≤ c 0 r) → (∀ r, 0 ≤ u 0 r) → ∀ m,
      (∀ k < m, SchemeStep K (c k) (u k) (c (k + 1)) (u (k + 1))) →
      starNorm ψ (c m) (u m) ≤ ENNReal.ofReal (υ ^ m) * starNorm ψ (c 0) (u 0) ∧
      (starNorm ψ (c 0) (u 0) ≤ 1 → Summable (u m) ∧ ∑' s, u m s ≤ υ ^ m ∧
        ∀ R : ℕ, ∑ s ∈ Finset.range (R + 1), c m s ≤ 4 * (4 / 3) ^ R * υ ^ m) := by
  obtain ⟨ψ, υ, hψ, hυ0, hυ1, H⟩ := contraction K
  refine ⟨ψ, υ, hψ, hυ0, hυ1, fun c u hc hu m hm => ?_⟩
  have key : (∀ r, 0 ≤ c m r) ∧ (∀ r, 0 ≤ u m r) ∧
      starNorm ψ (c m) (u m) ≤ ENNReal.ofReal (υ ^ m) * starNorm ψ (c 0) (u 0) := by
    induction m with
    | zero => exact ⟨hc, hu, by simp⟩
    | succ m ih =>
      obtain ⟨i1, i2, i3⟩ := ih fun k hk => hm k (Nat.lt_succ_of_lt hk)
      have hs := hm m (Nat.lt_succ_self m)
      obtain ⟨n1, n2⟩ := hs.nonneg i1 i2
      refine ⟨n1, n2, (H _ _ _ _ i1 i2 hs).trans ?_⟩
      rw [pow_succ', ENNReal.ofReal_mul hυ0.le, mul_assoc]
      gcongr
  refine ⟨key.2.2, fun h1 => masses_le hψ.le (by positivity) key.1 key.2.1 (key.2.2.trans ?_)⟩
  exact mul_le_of_le_one_right' h1

/-- The choice of `R` at the end of the proof of Paper `prop:two-families`: with `R` the largest
integer such that `(4/3)^R ≤ υ^{-m/2}`, both terms of the last bound are exponentially small in
`m`, with the explicit rate `υ^{α m / 2}`. -/
theorem two_families_rate {υ θ α : ℝ} (hυ0 : 0 < υ) (hυ1 : υ < 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (m : ℕ) :
    ∃ R : ℕ, 5 * (4 / 3) ^ R * υ ^ m + θ ^ (α * R) ≤ 19 / 3 * υ ^ (α * m / 2) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = υ ^ ((m : ℝ) / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.rpow_le_one hυ0.le hυ1.le (by positivity)
  have ha2 : a * a = υ ^ m := by
    rw [ha, ← Real.rpow_add hυ0, add_halves, Real.rpow_natCast]
  obtain ⟨R, hR1, hR2⟩ := exists_nat_pow_near (one_le_inv_iff₀.2 ⟨ha0, ha1⟩)
    (by norm_num : (1 : ℝ) < 4 / 3)
  refine ⟨R, ?_⟩
  have e : υ ^ (α * m / 2) = a ^ α := by
    rw [ha, ← Real.rpow_mul hυ0.le]; congr 1; ring
  have haα : a ≤ a ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hα1
  have t1 : (4 / 3 : ℝ) ^ R * υ ^ m ≤ a := by
    rw [← ha2, ← mul_assoc]
    refine mul_le_of_le_one_left ha0.le ?_
    calc (4 / 3 : ℝ) ^ R * a ≤ a⁻¹ * a := mul_le_mul_of_nonneg_right hR1 ha0.le
      _ = 1 := inv_mul_cancel₀ ha0.ne'
  have t2 : (3 / 4 : ℝ) ^ R ≤ 4 / 3 * a := by
    have e1 : (4 / 3 : ℝ) ^ (R + 1) * (3 / 4) ^ R = 4 / 3 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
    have h34 : (0 : ℝ) < (3 / 4) ^ R := by positivity
    have h := mul_le_mul_of_nonneg_right hR2.le (mul_pos h34 ha0).le
    have e2 : a⁻¹ * ((3 / 4 : ℝ) ^ R * a) = (3 / 4) ^ R := by field_simp
    have e3 : (4 / 3 : ℝ) ^ (R + 1) * ((3 / 4) ^ R * a) = 4 / 3 * a := by rw [← mul_assoc, e1]
    rwa [e2, e3] at h
  have t3 : θ ^ (α * R) ≤ 4 / 3 * a ^ α := by
    have s1 : θ ^ (α * R) ≤ (3 / 4 : ℝ) ^ (α * R) :=
      Real.rpow_le_rpow hθ0 (by linarith) (by positivity)
    have s2 : (3 / 4 : ℝ) ^ (α * R) = ((3 / 4 : ℝ) ^ R) ^ α := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have s3 : ((3 / 4 : ℝ) ^ R) ^ α ≤ (4 / 3 * a) ^ α :=
      Real.rpow_le_rpow (by positivity) t2 hα0.le
    have s4 : (4 / 3 : ℝ) ^ α ≤ 4 / 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4 / 3) hα1
    rw [Real.mul_rpow (by norm_num) ha0.le] at s3
    rw [← s2] at s3
    exact s1.trans (s3.trans (mul_le_mul_of_nonneg_right s4 (by positivity)))
  rw [e]
  linarith

end Billiard3D

end
