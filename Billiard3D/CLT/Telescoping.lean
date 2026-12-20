module

public import Mathlib

/-!
# From correlations to the Central Limit Theorem (proof of Paper `thm:CLT`, "Telescoping")

No billiard here: a sequence `g j` of bounded functions on a probability space.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

/-- `a_k = exp(i s S_k)`, `S_k = ∑_{j<k} g_j`. -/
def expSum {Ω : Type*} (g : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ) (x : Ω) : ℂ :=
  Complex.exp (Complex.I * (s * ∑ j ∈ Finset.range k, g j x : ℝ))

/-- Taylor of order one of `e^{iy}`. -/
private lemma norm_exp_I_sub_one_sub (y : ℝ) :
    ‖Complex.exp (Complex.I * y) - 1 - Complex.I * y‖ ≤ 2 * y ^ 2 := by
  have hn : ‖Complex.I * (y : ℂ)‖ = |y| := by simp
  rcases le_or_gt |y| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * y) (by rwa [hn])
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg y]
  · have h1 : ‖Complex.exp (Complex.I * y) - 1‖ ≤ |y| := Real.norm_exp_I_mul_ofReal_sub_one_le
    have h2 := norm_sub_le (Complex.exp (Complex.I * y) - 1) (Complex.I * y)
    rw [hn] at h2
    nlinarith [sq_abs y]

/-- Taylor of order two of `e^{iy}`. -/
private lemma norm_exp_I_sub_one_sub_add (y : ℝ) :
    ‖Complex.exp (Complex.I * y) - 1 - Complex.I * y + y ^ 2 / 2‖ ≤ 3 * |y| ^ 3 := by
  have hn : ‖Complex.I * (y : ℂ)‖ = |y| := by simp
  have h0 := abs_nonneg y
  rcases le_or_gt |y| 1 with h | h
  · have := Complex.exp_bound (x := Complex.I * y) (by rwa [hn]) (n := 3) (by norm_num)
    rw [hn] at this
    have e : Complex.exp (Complex.I * y) - ∑ m ∈ Finset.range 3, (Complex.I * y) ^ m / m.factorial
        = Complex.exp (Complex.I * y) - 1 - Complex.I * y + y ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, Nat.factorial]; ring
    rw [e] at this
    refine this.trans ?_
    have : 0 ≤ |y| ^ 3 := by positivity
    norm_num [Nat.factorial]
    linarith
  · have h1 := norm_exp_I_sub_one_sub y
    have h2 := norm_add_le (Complex.exp (Complex.I * y) - 1 - Complex.I * y) ((y : ℂ) ^ 2 / 2)
    have h3 : ‖(y : ℂ) ^ 2 / 2‖ = |y| ^ 2 / 2 := by simp
    rw [h3] at h2
    rw [← sq_abs y] at h1
    have : |y| ^ 2 ≤ |y| ^ 3 := pow_le_pow_right₀ h.le (by norm_num)
    have : 0 ≤ |y| ^ 3 := by positivity
    linarith

/-- The expansion of one step, at a point: `u` is the contribution of the last `m` times, `y` the
one of the present time. -/
private lemma step_pointwise (a : ℂ) (ha : ‖a‖ ≤ 1) {y u Y U : ℝ} (hy : |y| ≤ Y) (hu : |u| ≤ U) :
    ‖a * Complex.exp (Complex.I * u) * Complex.exp (Complex.I * y) - a * Complex.exp (Complex.I * u)
      - a * (Complex.I * y - y ^ 2 / 2 - u * y)‖ ≤ 2 * Y * U ^ 2 + Y ^ 2 * U + 3 * Y ^ 3 := by
  have hY := (abs_nonneg y).trans hy
  have hU := (abs_nonneg u).trans hu
  set e := Complex.exp (Complex.I * u) with he
  set f := Complex.exp (Complex.I * y)
  have e1 : a * e * f - a * e - a * (Complex.I * y - y ^ 2 / 2 - u * y) =
      a * (e * (f - 1 - Complex.I * y + y ^ 2 / 2) + Complex.I * y * (e - 1 - Complex.I * u)
        - y ^ 2 / 2 * (e - 1)) := by
    linear_combination (a * u * y) * Complex.I_sq
  have hen : ‖e‖ = 1 := by rw [he, mul_comm]; exact Complex.norm_exp_ofReal_mul_I u
  have b1 := norm_exp_I_sub_one_sub_add y
  have b2 := norm_exp_I_sub_one_sub u
  have b3 : ‖e - 1‖ ≤ |u| := Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [e1, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  have n1 : ‖Complex.I * (y : ℂ)‖ = |y| := by simp
  have n2 : ‖(y : ℂ) ^ 2 / 2‖ = |y| ^ 2 / 2 := by simp
  rw [norm_mul e, hen, one_mul, norm_mul (Complex.I * (y : ℂ)), norm_mul ((y : ℂ) ^ 2 / 2), n1, n2]
  have c1 : 3 * |y| ^ 3 ≤ 3 * Y ^ 3 := by gcongr
  have c2 : |y| * ‖e - 1 - Complex.I * u‖ ≤ Y * (2 * U ^ 2) := by
    have : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; gcongr
    exact mul_le_mul hy (b2.trans (by linarith)) (norm_nonneg _) hY
  have c3 : |y| ^ 2 / 2 * ‖e - 1‖ ≤ Y ^ 2 / 2 * U :=
    mul_le_mul (by gcongr) (b3.trans hu) (norm_nonneg _) (by positivity)
  have : 0 ≤ Y ^ 2 * U := by positivity
  have b1' : ‖f - 1 - Complex.I * y + y ^ 2 / 2‖ ≤ 3 * Y ^ 3 := b1.trans c1
  linarith

/-- Iteration of an approximate linear recursion. -/
private lemma norm_iterate_sub_le {x : ℕ → ℂ} {q : ℂ} {R : ℝ} {e : ℕ → ℝ} (hR : 1 ≤ R)
    (hq : ‖q‖ ≤ R) (h : ∀ j, ‖x (j + 1) - q * x j‖ ≤ e j) (n : ℕ) :
    ‖x n - q ^ n * x 0‖ ≤ R ^ n * ∑ j ∈ Finset.range n, e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : x (n + 1) - q ^ (n + 1) * x 0 =
        (x (n + 1) - q * x n) + q * (x n - q ^ n * x 0) := by ring
    have h0 : 0 ≤ e n := (norm_nonneg _).trans (h n)
    have h1 : ‖q * (x n - q ^ n * x 0)‖ ≤ R ^ (n + 1) * ∑ j ∈ Finset.range n, e j := by
      rw [norm_mul, pow_succ', mul_assoc]
      exact mul_le_mul hq ih (norm_nonneg _) (by linarith)
    have h2 : ‖x (n + 1) - q * x n‖ ≤ R ^ (n + 1) * e n :=
      (h n).trans (le_mul_of_one_le_left h0 (one_le_pow₀ hR))
    rw [e1, Finset.sum_range_succ, mul_add]
    refine (norm_add_le _ _).trans ?_
    linarith

/-- A sum with geometrically small terms, of which the first `M` are small. -/
private lemma sum_le_of_geometric {d : ℕ → ℝ} {D θ ε : ℝ} (hD : 0 ≤ D) (hθ : 0 < θ) (hθ1 : θ < 1)
    {M m : ℕ} (hM : M ≤ m) (h1 : ∀ l < M, d l ≤ ε) (h2 : ∀ l < m, d l ≤ D * θ ^ l) :
    ∑ l ∈ Finset.range m, d l ≤ M * ε + D * (θ ^ M / (1 - θ)) := by
  rw [← Finset.sum_range_add_sum_Ico _ hM]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun l hl => h1 l (Finset.mem_range.1 hl)).trans ?_
    simp
  · refine (Finset.sum_le_sum fun l hl => h2 l (Finset.mem_Ico.1 hl).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hθ.le hθ1) hD

/-- `n^{-1/2} (m+1)² → 0` for `m` of the order of `ln n`. -/
private lemma tendsto_log_sq (L : ℝ) :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * ((⌈L * Real.log n⌉₊ : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have h1 : (fun x : ℝ => |L| * Real.log x + 2) =o[atTop] fun x : ℝ => x ^ (1 / 4 : ℝ) := by
    refine ((isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _).add ?_
    exact Asymptotics.isLittleO_const_left.2
      (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))
  have h2 := (h1.pow two_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have e : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  simp only [Function.comp]
  rw [e, inv_mul_eq_div]
  have h3 : (⌈L * Real.log n⌉₊ : ℝ) ≤ |L| * Real.log n + 1 := by
    have h4 : ⌈L * Real.log n⌉₊ ≤ ⌈|L| * Real.log n⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self L) hl)
    have h5 := Nat.ceil_lt_add_one (a := |L| * Real.log n) (by positivity)
    have : (⌈L * Real.log n⌉₊ : ℝ) ≤ ⌈|L| * Real.log n⌉₊ := by exact_mod_cast h4
    linarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by positivity)

section

variable {Ω : Type*} {g : ℕ → Ω → ℝ} {G : ℝ}

private lemma norm_expSum (s : ℝ) (k : ℕ) (x : Ω) : ‖expSum g s k x‖ = 1 := by
  rw [expSum, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- `a_{k+m} = a_k e^{iu}`, with `u` the contribution of the times `k,…,k+m-1`. -/
private lemma expSum_add (s : ℝ) (k m : ℕ) (x : Ω) : expSum g s (k + m) x =
    expSum g s k x * Complex.exp (Complex.I * (s * ∑ i ∈ Finset.range m, g (k + i) x : ℝ)) := by
  rw [expSum, expSum, ← Complex.exp_add, Finset.sum_range_add]
  congr 1
  push_cast
  ring

private lemma abs_mul_sum_le {s : ℝ} (hs : 0 ≤ s) {x : Ω} (hx : ∀ j, |g j x| ≤ G) (k m : ℕ) :
    |s * ∑ i ∈ Finset.range m, g (k + i) x| ≤ s * (m * G) := by
  rw [abs_mul, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hs
  refine (Finset.sum_le_sum fun i _ => hx (k + i)).trans ?_
  simp

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private lemma aestronglyMeasurable_expSum (hg : ∀ j, AEMeasurable (g j) ν) (s : ℝ) (k : ℕ) :
    AEStronglyMeasurable (expSum g s k) ν := by
  have h : AEMeasurable (fun x => s * ∑ j ∈ Finset.range k, g j x) ν :=
    (Finset.aemeasurable_fun_sum _ fun j _ => hg j).const_mul s
  exact (Complex.measurable_exp.comp_aemeasurable
    ((Complex.measurable_ofReal.comp_aemeasurable h).const_mul _)).aestronglyMeasurable

private lemma integrable_expSum (hg : ∀ j, AEMeasurable (g j) ν) (s : ℝ) (k : ℕ) :
    Integrable (expSum g s k) ν :=
  Integrable.of_bound (aestronglyMeasurable_expSum hg s k) 1
    (Eventually.of_forall fun x => (norm_expSum s k x).le)

private lemma integrable_expSum_mul (hg : ∀ j, AEMeasurable (g j) ν) (s : ℝ) (k : ℕ)
    {f : Ω → ℝ} (hf : AEMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    Integrable (fun x => expSum g s k x * (f x : ℂ)) ν := by
  refine Integrable.of_bound ((aestronglyMeasurable_expSum hg s k).mul
    (Complex.measurable_ofReal.comp_aemeasurable hf).aestronglyMeasurable) B ?_
  filter_upwards [hB] with x hx
  rw [norm_mul, norm_expSum, one_mul, Complex.norm_real]
  exact hx

/-- `|φ_{k+m} - φ_k| ≤ s m G`. -/
private lemma norm_phi_sub_le (hg : ∀ j, AEMeasurable (g j) ν) (hG : ∀ j, ∀ᵐ x ∂ν, |g j x| ≤ G)
    {s : ℝ} (hs : 0 ≤ s) (k m : ℕ) :
    ‖∫ x, expSum g s (k + m) x ∂ν - ∫ x, expSum g s k x ∂ν‖ ≤ s * (m * G) := by
  rw [← integral_sub (integrable_expSum hg s _) (integrable_expSum hg s _)]
  refine (norm_integral_le_of_norm_le_const (C := s * (m * G)) ?_).trans (by simp)
  filter_upwards [ae_all_iff.2 hG] with x hx
  rw [expSum_add, ← mul_sub_one, norm_mul, norm_expSum, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (abs_mul_sum_le hs hx k m)

/-- The expansion of one step, in the mean. -/
private lemma one_step (hg : ∀ j, AEMeasurable (g j) ν) (hG : ∀ j, ∀ᵐ x ∂ν, |g j x| ≤ G)
    {s : ℝ} (hs : 0 ≤ s) (k m : ℕ) :
    ‖∫ x, expSum g s (k + m + 1) x ∂ν - ∫ x, expSum g s (k + m) x ∂ν -
      (Complex.I * s * ∫ x, expSum g s k x * g (k + m) x ∂ν -
        s ^ 2 * (1 / 2 * ∫ x, expSum g s k x * (g (k + m) x * g (k + m) x : ℝ) ∂ν +
          ∑ i ∈ Finset.range m, ∫ x, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ) ∂ν))‖ ≤
      3 * s ^ 3 * G ^ 3 * (m + 1) ^ 2 := by
  have hb : ∀ i j, ∀ᵐ x ∂ν, |g i x * g j x| ≤ G * G := fun i j => by
    filter_upwards [hG i, hG j] with x h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have i1 := integrable_expSum_mul hg s k (hg (k + m)) (hG (k + m))
  have i2 := fun i => integrable_expSum_mul hg s k ((hg i).mul (hg (k + m))) (hb i (k + m))
  simp only [Pi.mul_apply] at i2
  have i3 := integrable_finsetSum (Finset.range m) fun i _ => i2 (k + i)
  have i4 := (i2 (k + m)).const_mul (1 / 2 : ℂ)
  have i5 : Integrable (fun x => (s : ℂ) ^ 2 *
      (1 / 2 * (expSum g s k x * (g (k + m) x * g (k + m) x : ℝ)) +
        ∑ i ∈ Finset.range m, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ))) ν :=
    (i4.add i3).const_mul _
  have i6 := i1.const_mul (Complex.I * s)
  have i7 : Integrable (fun x => expSum g s (k + m + 1) x - expSum g s (k + m) x) ν :=
    (integrable_expSum hg s _).sub (integrable_expSum hg s _)
  have i8 : Integrable (fun x => Complex.I * s * (expSum g s k x * g (k + m) x) - (s : ℂ) ^ 2 *
      (1 / 2 * (expSum g s k x * (g (k + m) x * g (k + m) x : ℝ)) +
        ∑ i ∈ Finset.range m, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ))) ν := i6.sub i5
  rw [← integral_finsetSum _ fun i _ => i2 (k + i), ← integral_const_mul, ← integral_const_mul,
    ← integral_add i4 i3, ← integral_const_mul,
    ← integral_sub (integrable_expSum hg s _) (integrable_expSum hg s _),
    ← integral_sub i6 i5,
    ← integral_sub i7 i8]
  refine (norm_integral_le_of_norm_le_const (C := 3 * s ^ 3 * G ^ 3 * (m + 1) ^ 2) ?_).trans
    (by simp)
  filter_upwards [ae_all_iff.2 hG] with x hx
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hx 0)
  have hy : |s * g (k + m) x| ≤ s * G := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left (hx _) hs
  have h := step_pointwise (expSum g s k x) (norm_expSum s k x).le hy (abs_mul_sum_le hs hx k m)
  have e1 : expSum g s (k + m + 1) x =
      expSum g s (k + m) x * Complex.exp (Complex.I * (s * g (k + m) x : ℝ)) := by
    rw [expSum_add s (k + m) 1]; simp
  rw [← expSum_add, ← e1] at h
  refine (le_of_eq ?_).trans (h.trans ?_)
  · congr 1
    congr 1
    push_cast
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · have : 0 ≤ s ^ 3 * G ^ 3 := by positivity
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg this hm, mul_nonneg this (sq_nonneg (m : ℝ))]

/-- The bound of the correlations. -/
private lemma abs_corr_le {c : ℕ → ℝ} {C θ : ℝ}
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k i j, k ≤ i → i ≤ j →
      ‖∫ x, expSum g s k x * (g i x * g j x : ℝ) ∂ν‖ ≤ C * θ ^ (j - i))
    (h3 : ∀ l, ∀ ε > 0, ∃ N : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k i, k + N ≤ i →
      ‖∫ x, expSum g s k x * (g i x * g (i + l) x : ℝ) ∂ν - (∫ x, expSum g s k x ∂ν) * c l‖ ≤ ε)
    (l : ℕ) : |c l| ≤ C * θ ^ l := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := h3 l ε hε
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have a1 := hN 0 h0 0 N (by omega)
  have a2 := h2 0 h0 0 N (N + l) (by omega) (by omega)
  have e : ∫ x, expSum g 0 0 x ∂ν = 1 := by simp [expSum]
  rw [e, one_mul] at a1
  rw [Nat.add_sub_cancel_left] at a2
  have := norm_le_norm_add_norm_sub
    (∫ x, expSum g 0 0 x * (g N x * g (N + l) x : ℝ) ∂ν) (c l : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- The sum of the correlations in `eq:CLT-corr` is close to `σ²/2`, uniformly. -/
private lemma corr_sum {c : ℕ → ℝ} {C θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k i j, k ≤ i → i ≤ j →
      ‖∫ x, expSum g s k x * (g i x * g j x : ℝ) ∂ν‖ ≤ C * θ ^ (j - i))
    (h3 : ∀ l, ∀ ε > 0, ∃ N : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k i, k + N ≤ i →
      ‖∫ x, expSum g s k x * (g i x * g (i + l) x : ℝ) ∂ν - (∫ x, expSum g s k x ∂ν) * c l‖ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ m ≥ N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      ‖1 / 2 * ∫ x, expSum g s k x * (g (k + m) x * g (k + m) x : ℝ) ∂ν +
          ∑ i ∈ Finset.range m, ∫ x, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ) ∂ν -
        ((c 0 + 2 * ∑' l : ℕ, c (l + 1) : ℝ) / 2) * ∫ x, expSum g s k x ∂ν‖ ≤ δ := by
  have hc := abs_corr_le h2 h3
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hc 0); simpa using this
  have hc' : ∀ l, ‖c (l + 1)‖ ≤ C * θ ^ l := fun l => (hc (l + 1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ1.le (Nat.le_succ l)) hC)
  have hsum : Summable fun l => c (l + 1) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hθ.le hθ1).mul_left C) hc'
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  -- the cut `M`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 * C * (θ ^ M / (1 - θ)) ≤ δ / 2 := by
    have : Tendsto (fun M : ℕ => 3 * C * (θ ^ M / (1 - θ))) atTop (𝓝 (3 * C * (0 / (1 - θ)))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).div_const _).const_mul _
    rw [zero_div, mul_zero] at this
    exact (this.eventually (ge_mem_nhds (half_pos hδ))).exists
  have hε : 0 < δ / (2 * (M + 1)) := by positivity
  choose Nf hNf using fun l => h3 l _ hε
  refine ⟨M + 1 + Nf 0 + ∑ l ∈ Finset.range M, Nf (l + 1), fun m hm s hs k => ?_⟩
  set ε := δ / (2 * (M + 1)) with hεd
  set φ := ∫ x, expSum g s k x ∂ν
  have hφ : ‖φ‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun x => (norm_expSum s k x).le)).trans (by simp)
  set E : ℕ → ℂ := fun i => ∫ x, expSum g s k x * (g i x * g (k + m) x : ℝ) ∂ν with hE
  have b0 : ‖E (k + m) - φ * c 0‖ ≤ ε := hNf 0 s hs k (k + m) (by omega)
  have b1 : ∑ l ∈ Finset.range m, ‖E (k + (m - 1 - l)) - φ * c (l + 1)‖ ≤
      M * ε + 2 * C * (θ ^ M / (1 - θ)) := by
    refine sum_le_of_geometric (by positivity) hθ hθ1 (by omega) (fun l hl => ?_) fun l hl => ?_
    · have h5 : Nf (l + 1) ≤ ∑ l ∈ Finset.range M, Nf (l + 1) :=
        Finset.single_le_sum (f := fun l => Nf (l + 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hl)
      have := hNf (l + 1) s hs k (k + (m - 1 - l)) (by omega)
      rwa [show k + (m - 1 - l) + (l + 1) = k + m by omega] at this
    · have h5 := h2 s hs k (k + (m - 1 - l)) (k + m) (by omega) (by omega)
      rw [show k + m - (k + (m - 1 - l)) = l + 1 by omega] at h5
      have h6 : C * θ ^ (l + 1) ≤ C * θ ^ l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ1.le (Nat.le_succ l)) hC
      have h7 : ‖φ * c (l + 1)‖ ≤ C * θ ^ l := by
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_of_le_one_left (norm_nonneg _) hφ).trans (hc' l)
      have := norm_sub_le (E (k + (m - 1 - l))) (φ * c (l + 1))
      linarith
  have b2 : ‖((∑ l ∈ Finset.range m, c (l + 1) - ∑' l, c (l + 1) : ℝ) : ℂ)‖ ≤
      C * (θ ^ M / (1 - θ)) := by
    rw [Complex.norm_real]
    refine (norm_sub_le_of_geometric_bound_of_hasSum hθ1 hc' hsum.hasSum m).trans ?_
    rw [mul_div_assoc]
    have : θ ^ m ≤ θ ^ M := pow_le_pow_of_le_one hθ.le hθ1.le (by omega)
    gcongr
  have e : 1 / 2 * E (k + m) + ∑ i ∈ Finset.range m, E (k + i) -
        ((c 0 + 2 * ∑' l : ℕ, c (l + 1) : ℝ) / 2) * φ =
      1 / 2 * (E (k + m) - φ * c 0) +
        ∑ l ∈ Finset.range m, (E (k + (m - 1 - l)) - φ * c (l + 1)) +
        φ * (∑ l ∈ Finset.range m, c (l + 1) - ∑' l, c (l + 1) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_reflect (fun i => E (k + i)) m,
      ← Finset.mul_sum]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have b3 := norm_add_le (1 / 2 * (E (k + m) - φ * c 0))
    (∑ l ∈ Finset.range m, (E (k + (m - 1 - l)) - φ * c (l + 1)))
  have b4 := norm_sum_le (Finset.range m) fun l => E (k + (m - 1 - l)) - φ * c (l + 1)
  have b5 : ‖1 / 2 * (E (k + m) - φ * c 0)‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans b0
  have b6 : ‖φ * ((∑ l ∈ Finset.range m, c (l + 1) - ∑' l, c (l + 1) : ℝ) : ℂ)‖ ≤
      C * (θ ^ M / (1 - θ)) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hφ).trans b2
  have b7 : (M + 1) * ε = δ / 2 := by rw [hεd]; field_simp
  linarith

end

/-- The recursion for `φ_j = E(a_j)`, for `j ≥ m`. -/
private lemma recursion {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {g : ℕ → Ω → ℝ} {G : ℝ} (hg : ∀ j, AEMeasurable (g j) ν) (hG : ∀ j, ∀ᵐ x ∂ν, |g j x| ≤ G)
    {C θ σ δ s : ℝ} {k m : ℕ} (hs : 0 ≤ s)
    (h1 : ‖∫ x, expSum g s k x * g (k + m) x ∂ν‖ ≤ C * θ ^ m)
    (h2 : ‖1 / 2 * ∫ x, expSum g s k x * (g (k + m) x * g (k + m) x : ℝ) ∂ν +
        ∑ i ∈ Finset.range m, ∫ x, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ) ∂ν -
        (σ / 2 : ℂ) * ∫ x, expSum g s k x ∂ν‖ ≤ δ) :
    ‖∫ x, expSum g s (k + m + 1) x ∂ν -
        (1 - s ^ 2 * (σ / 2) : ℂ) * ∫ x, expSum g s (k + m) x ∂ν‖ ≤
      3 * s ^ 3 * G ^ 3 * (m + 1) ^ 2 + s * (C * θ ^ m) + s ^ 2 * δ +
        s ^ 2 * (|σ| * (s * (m * G))) := by
  have b1 := one_step hg hG hs k m
  have b2 := norm_phi_sub_le hg hG hs k m
  set φ₂ := ∫ x, expSum g s (k + m + 1) x ∂ν
  set φ₁ := ∫ x, expSum g s (k + m) x ∂ν
  set φ₀ := ∫ x, expSum g s k x ∂ν
  set A := ∫ x, expSum g s k x * g (k + m) x ∂ν
  set S := 1 / 2 * ∫ x, expSum g s k x * (g (k + m) x * g (k + m) x : ℝ) ∂ν +
    ∑ i ∈ Finset.range m, ∫ x, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ) ∂ν
  have e : φ₂ - (1 - s ^ 2 * (σ / 2) : ℂ) * φ₁ =
      (φ₂ - φ₁ - (Complex.I * s * A - s ^ 2 * S)) + Complex.I * s * A -
        s ^ 2 * (S - σ / 2 * φ₀) + s ^ 2 * (σ / 2 * (φ₁ - φ₀)) := by ring
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs]
  have c1 : ‖Complex.I * s * A‖ ≤ s * (C * θ ^ m) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hsn]
    exact mul_le_mul_of_nonneg_left h1 hs
  have c2 : ‖(s : ℂ) ^ 2 * (S - σ / 2 * φ₀)‖ ≤ s ^ 2 * δ := by
    rw [norm_mul, norm_pow, hsn]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have c3 : ‖(s : ℂ) ^ 2 * (σ / 2 * (φ₁ - φ₀))‖ ≤ s ^ 2 * (|σ| * (s * (m * G))) := by
    rw [norm_mul, norm_pow, hsn, norm_mul]
    have : ‖(σ / 2 : ℂ)‖ ≤ |σ| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
      linarith [abs_nonneg σ]
    gcongr
  rw [e]
  have d1 := norm_add_le ((φ₂ - φ₁ - (Complex.I * s * A - s ^ 2 * S)) + Complex.I * s * A -
    s ^ 2 * (S - σ / 2 * φ₀)) (s ^ 2 * (σ / 2 * (φ₁ - φ₀)))
  have d2 := norm_sub_le ((φ₂ - φ₁ - (Complex.I * s * A - s ^ 2 * S)) + Complex.I * s * A)
    (s ^ 2 * (S - σ / 2 * φ₀))
  have d3 := norm_add_le (φ₂ - φ₁ - (Complex.I * s * A - s ^ 2 * S)) (Complex.I * s * A)
  linarith

/-- The total error of the recursion; here `t = θ^m`, `u = m` and `v = |σ²|`. -/
private lemma error_le {G v C δ s n t u : ℝ} (hG : 0 ≤ G) (hv : 0 ≤ v) (hC : 0 ≤ C) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hns : n * s ^ 2 = 1) (ht : n * t ≤ 1) (hu : 0 ≤ u) :
    u * (s * G + s ^ 2 * v) + n * (3 * s ^ 3 * G ^ 3 * (u + 1) ^ 2 + s * (C * t) + s ^ 2 * δ +
      s ^ 2 * (v * (s * (u * G)))) ≤
      δ + (G + v + C + G * v + 3 * G ^ 3) * (s * (u + 1) ^ 2) := by
  have a2 : n * (3 * s ^ 3 * G ^ 3 * (u + 1) ^ 2 + s * (C * t) + s ^ 2 * δ +
      s ^ 2 * (v * (s * (u * G)))) = s * (3 * G ^ 3 * (u + 1) ^ 2) * (n * s ^ 2) +
        s * C * (n * t) + δ * (n * s ^ 2) + s * (v * G * u) * (n * s ^ 2) := by ring
  rw [a2, hns]
  have a3 : s * C * (n * t) ≤ s * C := mul_le_of_le_one_right (by positivity) ht
  have a4 : u * (s * G + s ^ 2 * v) ≤ s * ((G + v) * u) := by
    have h : s ^ 2 * v ≤ s * v := mul_le_mul_of_nonneg_right (by nlinarith) hv
    have := mul_le_mul_of_nonneg_left h hu
    linarith
  have m1 : u ≤ (u + 1) ^ 2 := by nlinarith
  have m2 : 1 ≤ (u + 1) ^ 2 := by nlinarith
  have a5 : (G + v) * u + 3 * G ^ 3 * (u + 1) ^ 2 + C + v * G * u ≤
      (G + v + C + G * v + 3 * G ^ 3) * (u + 1) ^ 2 := by
    have b1 := mul_le_mul_of_nonneg_left m1 (add_nonneg hG hv)
    have b2 := mul_le_mul_of_nonneg_left m2 hC
    have b3 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hv hG)
    linarith
  have a6 := mul_le_mul_of_nonneg_left a5 hs0
  linarith

/-- The comparison of `φ_n` with `(1 - σ²/(2n))^n`; here `σ` is `σ²` and `m = ⌈L ln n⌉`. -/
private lemma compare {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {g : ℕ → Ω → ℝ} {G : ℝ} (hg : ∀ j, AEMeasurable (g j) ν) (hG : ∀ j, ∀ᵐ x ∂ν, |g j x| ≤ G)
    (hG0 : 0 ≤ G) {C θ σ δ L : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hθ : 0 < θ)
    (hlθ : 0 < -Real.log θ) (hL : L = (-Real.log θ)⁻¹)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k j, k ≤ j → ‖∫ x, expSum g s k x * g j x ∂ν‖ ≤ C * θ ^ (j - k))
    {N : ℕ} (hN : ∀ m ≥ N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      ‖1 / 2 * ∫ x, expSum g s k x * (g (k + m) x * g (k + m) x : ℝ) ∂ν +
          ∑ i ∈ Finset.range m, ∫ x, expSum g s k x * (g (k + i) x * g (k + m) x : ℝ) ∂ν -
        (σ / 2 : ℂ) * ∫ x, expSum g s k x ∂ν‖ ≤ δ) :
    ∀ᶠ n : ℕ in atTop,
      ‖∫ x, expSum g (√n)⁻¹ n x ∂ν - (1 - ((√n)⁻¹ : ℝ) ^ 2 * (σ / 2) : ℂ) ^ n‖ ≤
        Real.exp |σ| * (δ + (G + |σ| + C + G * |σ| + 3 * G ^ 3) *
          ((√(n : ℝ))⁻¹ * ((⌈L * Real.log n⌉₊ : ℝ) + 1) ^ 2)) := by
  have hσ0 := abs_nonneg σ
  have hL0 : 0 < L := hL ▸ inv_pos.2 hlθ
  have hmt : Tendsto (fun n : ℕ => ⌈L * Real.log n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hL0)
  filter_upwards [hmt.eventually_ge_atTop N, eventually_ge_atTop 1] with n hmN hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈L * Real.log n⌉₊ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (√(n : ℝ))⁻¹ := ⟨_, rfl⟩
  rw [← hm] at hmN ⊢
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ by positivity
  have hs1 : s ≤ 1 := hs ▸ inv_le_one_of_one_le₀ hsq
  have hns : n * s ^ 2 = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt (by positivity)]; exact mul_inv_cancel₀ (by positivity)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- `θ^m ≤ 1/n`
  have hθm : n * θ ^ m ≤ 1 := by
    have h5 : L * Real.log n ≤ m := hm ▸ Nat.le_ceil _
    have h6 : Real.log n ≤ m * (-Real.log θ) := by
      rw [hL, inv_mul_eq_div, div_le_iff₀ hlθ] at h5; exact h5
    have h7 : (n : ℝ) * θ ^ m = Real.exp (Real.log n + m * Real.log θ) := by
      rw [Real.exp_add, Real.exp_log (by positivity), mul_comm (m : ℝ), Real.exp_mul,
        Real.exp_log hθ, Real.rpow_natCast]
    rw [h7, Real.exp_le_one_iff]
    linarith
  set x : ℕ → ℂ := fun j => ∫ y, expSum g s j y ∂ν with hx
  have hx0 : x 0 = 1 := by simp [hx, expSum]
  have hx1 : ∀ j, ‖x j‖ ≤ 1 := fun j =>
    (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun y => (norm_expSum s j y).le)).trans (by simp)
  set q : ℂ := 1 - (s : ℂ) ^ 2 * (σ / 2) with hq
  have hqn : ‖(s : ℂ) ^ 2 * (σ / 2)‖ ≤ s ^ 2 * |σ| := by
    rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_two,
      Real.norm_of_nonneg hs0, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hq1 : ‖q‖ ≤ 1 + s ^ 2 * |σ| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith
  set e₁ := 3 * s ^ 3 * G ^ 3 * (m + 1) ^ 2 + s * (C * θ ^ m) + s ^ 2 * δ +
    s ^ 2 * (|σ| * (s * (m * G))) with he₁
  set e₀ := s * G + s ^ 2 * |σ| with he₀
  have he₁0 : 0 ≤ e₁ := by positivity
  have he₀0 : 0 ≤ e₀ := by positivity
  have hstep : ∀ j, ‖x (j + 1) - q * x j‖ ≤ (if j < m then e₀ else 0) + e₁ := by
    intro j
    split_ifs with hj
    · have a1 : ‖x (j + 1) - x j‖ ≤ s * G := by
        have := norm_phi_sub_le hg hG hs0 j 1
        simpa using this
      have a2 : ‖(s : ℂ) ^ 2 * (σ / 2) * x j‖ ≤ s ^ 2 * |σ| := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hx1 j)).trans hqn
      have e : x (j + 1) - q * x j = (x (j + 1) - x j) + (s : ℂ) ^ 2 * (σ / 2) * x j := by
        rw [hq]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + m := ⟨j - m, by omega⟩
      rw [zero_add]
      have a1 := h1 s ⟨hs0, hs1⟩ k (k + m) (by omega)
      rw [Nat.add_sub_cancel_left] at a1
      have a2 := hN m hmN s ⟨hs0, hs1⟩ k
      exact recursion hg hG hs0 a1 a2
  have hR : 1 ≤ 1 + s ^ 2 * |σ| := le_add_of_nonneg_right (by positivity)
  have hit := norm_iterate_sub_le hR hq1 hstep n
  rw [hx0, mul_one] at hit
  refine hit.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun j _ => ?_) (Real.exp_pos _).le)
  · refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).trans_le (Real.add_one_le_exp (s ^ 2 * |σ|))) n).trans_eq ?_
    rw [← Real.exp_nat_mul, ← mul_assoc, hns, one_mul]
  · have a1 : ∑ j ∈ Finset.range n, (if j < m then e₀ else 0) ≤ m * e₀ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ he₀0
      have : (Finset.range n).filter (· < m) ⊆ Finset.range m := fun i hi =>
        Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      exact_mod_cast (Finset.card_le_card this).trans_eq (Finset.card_range m)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (add_le_add_left a1 _).trans (error_le hG0 hσ0 hC hs0 hs1 hns hθm hm0)
  · split_ifs <;> positivity

/-- **Paper `thm:CLT` (the telescoping argument)** If `eq:CLT-corr` holds, uniformly in `s ∈ [0,1]`,
then `E exp(i n^{-1/2} S_n) → exp(-σ²/2)`, with `σ² = c_0 + 2∑_{l≥1} c_l`, the series converges
exponentially fast and `σ² ≥ 0`. -/
theorem tendsto_expSum {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {g : ℕ → Ω → ℝ} {G : ℝ} (hg : ∀ j, AEMeasurable (g j) ν) (hG : ∀ j, ∀ᵐ x ∂ν, |g j x| ≤ G)
    {c : ℕ → ℝ} {C θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k j, k ≤ j → ‖∫ x, expSum g s k x * g j x ∂ν‖ ≤ C * θ ^ (j - k))
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k i j, k ≤ i → i ≤ j →
      ‖∫ x, expSum g s k x * (g i x * g j x : ℝ) ∂ν‖ ≤ C * θ ^ (j - i))
    (h3 : ∀ l, ∀ ε > 0, ∃ N : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k i, k + N ≤ i →
      ‖∫ x, expSum g s k x * (g i x * g (i + l) x : ℝ) ∂ν - (∫ x, expSum g s k x ∂ν) * c l‖ ≤ ε) :
    (∀ l, |c l| ≤ C * θ ^ l) ∧ 0 ≤ c 0 + 2 * ∑' l : ℕ, c (l + 1) ∧
      Tendsto (fun n : ℕ => ∫ x, expSum g (√n)⁻¹ n x ∂ν) atTop
        (𝓝 (Complex.exp (-(c 0 + 2 * ∑' l : ℕ, c (l + 1) : ℝ) / 2))) := by
  have hc := abs_corr_le h2 h3
  have hcs := fun δ (hδ : 0 < δ) => corr_sum hθ hθ1 h2 h3 (δ := δ) hδ
  set σ : ℝ := c 0 + 2 * ∑' l : ℕ, c (l + 1)
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hc 0); simpa using this
  have hG0 : 0 ≤ G := by
    obtain ⟨x, hx⟩ := (hG 0).exists
    exact (abs_nonneg _).trans hx
  obtain ⟨L, hL⟩ : ∃ L, L = (-Real.log θ)⁻¹ := ⟨_, rfl⟩
  have hlθ : 0 < -Real.log θ := neg_pos.2 (Real.log_neg hθ hθ1)
  set K : ℝ := G + |σ| + C + G * |σ| + 3 * G ^ 3
  have key : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      ‖∫ x, expSum g (√n)⁻¹ n x ∂ν - (1 - ((√n)⁻¹ : ℝ) ^ 2 * (σ / 2) : ℂ) ^ n‖ ≤
        Real.exp |σ| * (δ + K * ((√(n : ℝ))⁻¹ * ((⌈L * Real.log n⌉₊ : ℝ) + 1) ^ 2)) := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hcs δ hδ
    exact compare hg hG hG0 hC hδ hθ hlθ hL h1 hN
  -- the limit
  have hlim0 : Tendsto (fun n : ℕ => ∫ x, expSum g (√n)⁻¹ n x ∂ν -
      (1 - ((√n)⁻¹ : ℝ) ^ 2 * (σ / 2) : ℂ) ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    have hE := Real.exp_pos |σ|
    have t1 := ((tendsto_log_sq L).const_mul K).const_add (ε / (2 * Real.exp |σ|))
    have t2 := t1.const_mul (Real.exp |σ|)
    have e : Real.exp |σ| * (ε / (2 * Real.exp |σ|) + K * 0) = ε / 2 := by field_simp; ring
    rw [e] at t2
    have ev := (key _ (by positivity : 0 < ε / (2 * Real.exp |σ|))).and
      (t2.eventually (gt_mem_nhds (half_lt_self hε)))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact (hn₀ n hn.le).1.trans_lt (hn₀ n hn.le).2
  have hlim1 : Tendsto (fun n : ℕ => (1 - ((√n)⁻¹ : ℝ) ^ 2 * (σ / 2) : ℂ) ^ n) atTop
      (𝓝 (Complex.exp (-(σ : ℂ) / 2))) := by
    refine (Complex.tendsto_one_add_div_pow_exp (-(σ : ℂ) / 2)).congr fun n => ?_
    congr 1
    have : (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 = (n : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; simp
    rw [this]
    ring
  have hlim := hlim0.add hlim1
  simp only [sub_add_cancel, zero_add] at hlim
  refine ⟨hc, ?_, hlim⟩
  -- `σ² ≥ 0`
  have hle : ‖Complex.exp (-(σ : ℂ) / 2)‖ ≤ 1 := by
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun n => ?_)
    exact (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun y => (norm_expSum _ n y).le)).trans (by simp)
  rw [Complex.norm_exp, Real.exp_le_one_iff] at hle
  have : (-(σ : ℂ) / 2).re = -σ / 2 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [this] at hle
  linarith

end Billiard3D
