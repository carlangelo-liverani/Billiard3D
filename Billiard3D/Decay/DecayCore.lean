module

public import Mathlib

/-!
# From two families to the decay of correlations: the abstract part (Paper `sec:proof-main`)

The three steps at the end of the paper §10, without billiards:
* `cov_le_of_sources` (Step 1): two measures written as averages of measures that the dynamics does
  not distinguish;
* `infConv` and its properties, `cov_le_of_lipschitz` (Steps 2 and 3): from Lipschitz functions with
  values in `[1,3]` to Hölder functions;
* `cov_rate`: the choice `l = θ^{-n/2}`.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace Billiard3D

/-- Step 1. `A z`, `A' z'` are the integrals of one function with respect to the measures `ν_z`,
`ν'_{z'}`, and `m`, `m'` are the weights. -/
theorem cov_le_of_sources {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {lam : Measure Z} {lam' : Measure Z'} {m A : Z → ℝ} {m' A' : Z' → ℝ} {b : ℝ}
    (hm : ∀ z, 0 ≤ m z) (hm' : ∀ z, 0 ≤ m' z) (hi : Integrable m lam) (hi' : Integrable m' lam')
    (hA : Integrable (fun z => m z * A z) lam) (hA' : Integrable (fun z => m' z * A' z) lam')
    (h1 : ∫ z, m' z ∂lam' = 1) (hb : ∀ z z', |A z - A' z'| ≤ b) :
    |∫ z, m z * A z ∂lam - (∫ z, m' z * A' z ∂lam') * ∫ z, m z ∂lam| ≤ b * ∫ z, m z ∂lam := by
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, m' z * A' z ∂lam' := ⟨_, rfl⟩
  have key : ∀ z, |A z - a| ≤ b := fun z => by
    have e : A z - a = ∫ z', m' z' * (A z - A' z') ∂lam' := by
      have : (fun z' => m' z' * (A z - A' z')) = fun z' => m' z' * A z - m' z' * A' z' := by
        funext z'; ring
      rw [this, integral_sub (hi'.mul_const _) hA', integral_mul_const, h1, one_mul, ha]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi'.mul_const b) (ae_of_all _ fun z' => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm' z')]
      exact mul_le_mul_of_nonneg_left (hb z z') (hm' z')
    · rw [integral_mul_const, h1, one_mul]
  have e : ∫ z, m z * A z ∂lam - a * ∫ z, m z ∂lam = ∫ z, m z * (A z - a) ∂lam := by
    have : (fun z => m z * (A z - a)) = fun z => m z * A z - a * m z := by funext z; ring
    rw [this, integral_sub hA (hi.const_mul _), integral_const_mul]
  rw [← ha, e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const b) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm z)]
    exact mul_le_mul_of_nonneg_left (key z) (hm z)
  · rw [integral_mul_const, mul_comm]

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {g : X → ℝ} {G α c l : ℝ}

/-- The function `g_l(x) = inf_{y ∈ S} {g(y) + c ‖x - y‖}` of Step 3. -/
def infConv (S : Set X) (c : ℝ) (g : X → ℝ) (x : X) : ℝ := ⨅ y : S, (g y + c * dist x y)

lemma infConv_bdd (hg : ∀ x ∈ S, |g x| ≤ G) (hc : 0 ≤ c) (x : X) :
    BddBelow (range fun y : S => g y + c * dist x y) := by
  refine ⟨-G, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := (abs_le.1 (hg y y.2)).1
  have := mul_nonneg hc (dist_nonneg (x := x) (y := (y : X)))
  simp only; linarith

lemma infConv_le (hg : ∀ x ∈ S, |g x| ≤ G) (hc : 0 ≤ c) {x : X} (hx : x ∈ S) :
    infConv S c g x ≤ g x := by
  have := ciInf_le (infConv_bdd hg hc x) (⟨x, hx⟩ : S)
  simpa [infConv] using this

lemma abs_infConv_le (hg : ∀ x ∈ S, |g x| ≤ G) (hc : 0 ≤ c) {x : X} (hx : x ∈ S) :
    |infConv S c g x| ≤ G := by
  have : Nonempty S := ⟨⟨x, hx⟩⟩
  refine abs_le.2 ⟨le_ciInf fun y => ?_, (infConv_le hg hc hx).trans (abs_le.1 (hg x hx)).2⟩
  have := (abs_le.1 (hg y y.2)).1
  have := mul_nonneg hc (dist_nonneg (x := x) (y := (y : X)))
  linarith

lemma infConv_lipschitz (hS : S.Nonempty) (hg : ∀ x ∈ S, |g x| ≤ G) (hc : 0 ≤ c) (x y : X) :
    |infConv S c g x - infConv S c g y| ≤ c * dist x y := by
  have : Nonempty S := hS.to_subtype
  have key : ∀ x y : X, infConv S c g x - c * dist x y ≤ infConv S c g y := fun x y => by
    refine le_ciInf fun z => ?_
    have h1 := ciInf_le (infConv_bdd hg hc x) z
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle x y z) hc
    change infConv S c g x ≤ _ at h1
    linarith
  have h1 := key x y
  have h2 := key y x
  rw [dist_comm y x] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `s^α - l s ≤ l^{-α}` for `s ≥ 0`, `l ≥ 1`. -/
lemma rpow_sub_le (hα : 0 < α) (hα1 : α ≤ 1) (hl : 1 ≤ l) {s : ℝ} (hs : 0 ≤ s) :
    s ^ α - l * s ≤ l ^ (-α) := by
  have hl0 : 0 < l := by linarith
  have hp : 0 < l ^ (-α) := Real.rpow_pos_of_pos hl0 _
  have hp1 : l ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith)
  have e : s ^ α = l ^ (-α) * (l * s) ^ α := by
    rw [Real.mul_rpow hl0.le hs, ← mul_assoc, ← Real.rpow_add hl0, neg_add_cancel, Real.rpow_zero,
      one_mul]
  have ht : 0 ≤ l * s := by positivity
  rcases le_total (l * s) 1 with h | h
  · have : (l * s) ^ α ≤ 1 := Real.rpow_le_one ht h hα.le
    rw [e]; nlinarith
  · have : (l * s) ^ α ≤ l * s := by
      simpa using Real.rpow_le_rpow_of_exponent_le h hα1
    rw [e]; nlinarith

lemma sub_infConv_le (hG : 0 ≤ G) (hα : 0 < α) (hα1 : α ≤ 1) (hl : 1 ≤ l)
    (hh : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ G * dist x y ^ α) {x : X} (hx : x ∈ S) :
    g x - infConv S (l * G) g x ≤ G * l ^ (-α) := by
  have : Nonempty S := ⟨⟨x, hx⟩⟩
  rw [sub_le_comm]
  refine le_ciInf fun y => ?_
  have h1 := (abs_le.1 (hh x hx y y.2)).2
  have h2 := mul_le_mul_of_nonneg_left
    (rpow_sub_le hα hα1 hl (dist_nonneg (x := x) (y := (y : X)))) hG
  nlinarith

variable [MeasurableSpace X] [BorelSpace X]

/-- Steps 2 and 3. `K` is the class of the functions considered (the periodic ones), and `L(g) = ∫
h g dμ - ∫ h dμ ∫ g dμ`, with `h = f ∘ 𝓕_♭^n`. If `|L(g)| ≤ b` for the `g ∈ K` with values in
`[1,3]` and Lipschitz constant `1` on `S`, then for the Hölder functions `|L(g)|` is bounded by `G
(l b + 2 H l^{-α})`, for every `l ≥ 1`. -/
theorem cov_le_of_lipschitz {μ : Measure X} [IsProbabilityMeasure μ] (hSm : MeasurableSet S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) {K : (X → ℝ) → Prop} (hKa : ∀ g c, K g → K fun x => 2 + c * g x)
    (hKi : ∀ g c, K g → K (infConv S c g)) {h : X → ℝ} {H b : ℝ} (hh : AEStronglyMeasurable h μ)
    (hH : ∀ᵐ x ∂μ, |h x| ≤ H)
    (hb : ∀ g, K g → (∀ x ∈ S, 1 ≤ g x ∧ g x ≤ 3) → (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y) →
      |∫ x, h x * g x ∂μ - (∫ x, h x ∂μ) * ∫ x, g x ∂μ| ≤ b)
    (hα : 0 < α) (hα1 : α ≤ 1) (hg : K g) (hG : 0 < G) (hgG : ∀ x ∈ S, |g x| ≤ G)
    (hgα : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ G * dist x y ^ α) (hl : 1 ≤ l) :
    |∫ x, h x * g x ∂μ - (∫ x, h x ∂μ) * ∫ x, g x ∂μ| ≤ G * (l * b + 2 * H * l ^ (-α)) := by
  have hl0 : 0 < l := by linarith
  have hS : S.Nonempty := hμ.exists
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, h x ∂μ := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := let ⟨x, hx⟩ := hH.exists; (abs_nonneg _).trans hx
  have haH : |a| ≤ H := by
    rw [ha, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := H) hH
  have hhi : Integrable h μ := Integrable.of_bound hh H hH
  -- a bounded function, continuous on `S`, is integrable, also after multiplication by `h`
  have hint : ∀ (k : X → ℝ) (M : ℝ), ContinuousOn k S → (∀ x ∈ S, |k x| ≤ M) →
      Integrable k μ ∧ Integrable (fun x => h x * k x) μ := fun k M hk hM => by
    have k1 : AEStronglyMeasurable k μ := by
      have := hk.aestronglyMeasurable (μ := μ) hSm
      rwa [Measure.restrict_eq_self_of_ae_mem hμ] at this
    have k2 : ∀ᵐ x ∂μ, ‖k x‖ ≤ M := hμ.mono fun x hx => hM x hx
    exact ⟨Integrable.of_bound k1 M k2, (Integrable.of_bound k1 M k2).bdd_mul hh hH⟩
  have hgc : ContinuousOn g S := by
    refine Metric.continuousOn_iff.2 fun x hx ε hε => ?_
    have h0 : 0 < ε / G := by positivity
    refine ⟨(ε / G) ^ α⁻¹, Real.rpow_pos_of_pos h0 _, fun y hy hd => ?_⟩
    rw [Real.dist_eq]
    refine (hgα y hy x hx).trans_lt ?_
    have : dist y x ^ α < ε / G := by
      have := Real.rpow_lt_rpow dist_nonneg hd hα
      rwa [← Real.rpow_mul h0.le, inv_mul_cancel₀ hα.ne', Real.rpow_one] at this
    calc G * dist y x ^ α < G * (ε / G) := mul_lt_mul_of_pos_left this hG
      _ = ε := mul_div_cancel₀ _ hG.ne'
  obtain ⟨k, hk⟩ : ∃ k, k = infConv S (l * G) g := ⟨_, rfl⟩
  have hc : 0 < l * G := by positivity
  have hkL : ∀ x y, |k x - k y| ≤ l * G * dist x y := by
    rw [hk]; exact infConv_lipschitz hS hgG hc.le
  have hkG : ∀ x ∈ S, |k x| ≤ G := fun x hx => by rw [hk]; exact abs_infConv_le hgG hc.le hx
  have hkc : Continuous k := by
    refine (LipschitzWith.of_dist_le_mul (K := (l * G).toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hc.le]; exact hkL x y
  obtain ⟨g1, g2⟩ := hint g G hgc hgG
  obtain ⟨k1, k2⟩ := hint k G hkc.continuousOn hkG
  -- Step 2
  have hstep2 : |∫ x, h x * k x ∂μ - a * ∫ x, k x ∂μ| ≤ l * G * b := by
    have := hb (fun x => 2 + (l * G)⁻¹ * k x) (hKa _ _ (by rw [hk]; exact hKi _ _ hg))
      (fun x hx => by
        have h1 : |(l * G)⁻¹ * k x| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]
          exact (hkG x hx).trans (by nlinarith)
        constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2])
      (fun x _ y _ => by
        rw [show 2 + (l * G)⁻¹ * k x - (2 + (l * G)⁻¹ * k y) = (l * G)⁻¹ * (k x - k y) by ring,
          abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
        exact hkL x y)
    have e1 : ∫ x, h x * (2 + (l * G)⁻¹ * k x) ∂μ = 2 * a + (l * G)⁻¹ * ∫ x, h x * k x ∂μ := by
      have : (fun x => h x * (2 + (l * G)⁻¹ * k x)) =
          fun x => 2 * h x + (l * G)⁻¹ * (h x * k x) := by funext x; ring
      rw [this, integral_add (hhi.const_mul _) (k2.const_mul _), integral_const_mul,
        integral_const_mul, ha]
    have e2 : ∫ x, (2 + (l * G)⁻¹ * k x) ∂μ = 2 + (l * G)⁻¹ * ∫ x, k x ∂μ := by
      rw [integral_add (integrable_const _) (k1.const_mul _), integral_const_mul]
      simp
    rw [e1, e2, ← ha, show 2 * a + (l * G)⁻¹ * ∫ x, h x * k x ∂μ -
      a * (2 + (l * G)⁻¹ * ∫ x, k x ∂μ) =
      (l * G)⁻¹ * (∫ x, h x * k x ∂μ - a * ∫ x, k x ∂μ) by ring, abs_mul,
      abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc] at this
    exact this
  -- Step 3
  have hd : ∀ x ∈ S, |g x - k x| ≤ G * l ^ (-α) := fun x hx => by
    have h1 := infConv_le hgG hc.le hx
    rw [hk, abs_of_nonneg (sub_nonneg.2 h1)]
    exact sub_infConv_le hG.le hα hα1 hl hgα hx
  have hD0 : 0 ≤ G * l ^ (-α) := by positivity
  have d1 : |∫ x, h x * g x ∂μ - ∫ x, h x * k x ∂μ| ≤ H * (G * l ^ (-α)) := by
    rw [← integral_sub g2 k2, ← Real.norm_eq_abs]
    have : ∀ᵐ x ∂μ, ‖h x * g x - h x * k x‖ ≤ H * (G * l ^ (-α)) := by
      filter_upwards [hμ, hH] with x hx hx'
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hx' (hd x hx) (abs_nonneg _) hH0
    simpa using norm_integral_le_of_norm_le_const this
  have d2 : |∫ x, g x ∂μ - ∫ x, k x ∂μ| ≤ G * l ^ (-α) := by
    rw [← integral_sub g1 k1, ← Real.norm_eq_abs]
    have : ∀ᵐ x ∂μ, ‖g x - k x‖ ≤ G * l ^ (-α) := hμ.mono fun x hx => hd x hx
    simpa using norm_integral_le_of_norm_le_const this
  have d3 : |a * (∫ x, g x ∂μ - ∫ x, k x ∂μ)| ≤ H * (G * l ^ (-α)) := by
    rw [abs_mul]; exact mul_le_mul haH d2 (abs_nonneg _) hH0
  rw [← ha]
  have e : ∫ x, h x * g x ∂μ - a * ∫ x, g x ∂μ = (∫ x, h x * g x ∂μ - ∫ x, h x * k x ∂μ) -
      a * (∫ x, g x ∂μ - ∫ x, k x ∂μ) + (∫ x, h x * k x ∂μ - a * ∫ x, k x ∂μ) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hstep2).trans ?_)
  linarith

/-- The choice `l = θ^{-n/2}`: the bound of `cov_le_of_lipschitz` with `b = C θ^n` is exponentially
small, with rate `θ^{α/2}`. -/
lemma cov_rate {θ C H : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 ≤ C) (hα1 : α ≤ 1) (n : ℕ) :
    ∃ l : ℝ, 1 ≤ l ∧ l * (C * θ ^ n) + 2 * H * l ^ (-α) ≤ (C + 2 * H) * (θ ^ (α / 2)) ^ n := by
  refine ⟨θ ^ (-(n : ℝ) / 2), Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1.le
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith), ?_⟩
  have e1 : θ ^ (-(n : ℝ) / 2) * (C * θ ^ n) = C * θ ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast θ n, mul_left_comm, ← Real.rpow_add hθ]
    congr 2; ring
  have e2 : (θ ^ (-(n : ℝ) / 2)) ^ (-α) = θ ^ (α / 2 * n) := by
    rw [← Real.rpow_mul hθ.le]; congr 1; ring
  have e3 : (θ ^ (α / 2)) ^ n = θ ^ (α / 2 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
  have h : θ ^ ((n : ℝ) / 2) ≤ θ ^ (α / 2 * n) := by
    refine Real.rpow_le_rpow_of_exponent_ge hθ hθ1.le ?_
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  rw [e1, e2, e3, add_mul]
  linarith [mul_le_mul_of_nonneg_left h hC]

end Billiard3D
