module

public import Billiard3D.CLT.CLTMap
public import Billiard3D.CLT.LorentzFlow
public import Billiard3D.CLT.LorentzProb

/-! # The periodic Lorentz gas (Paper `thm:lorentz`) -/

@[expose] public section

open Set Filter Topology MeasureTheory RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- `ϰ(x) = τ(x) p`, the displacement between two collisions. -/
def disp (T : Table) (x : E3 × E3) : E3 := T.tau1 x • x.2

/-- The Liouville measure `dq dω(p)` on the states outside the obstacles, on the whole lift. -/
def liouville (T : Table) : Measure (E3 × E3) := (volume.restrict T.config).prod area

/-- The matrix `D = Σ_ϰ / μ(τ)`. -/
def diffusion (T : Table) : Matrix (Fin 3) (Fin 3) ℝ := (∫ x, T.tau1 x ∂T.mu)⁻¹ • T.covM T.disp

/-! ## `τ` and `ϰ` are adapted Hölder -/

variable {T : Table}

/-- The flight times of two states with the same next obstacle, by Paper `eq:tau-explicit`. -/
private lemma tau1_holder (hT : T.FiniteHorizon) : ∃ c ≥ 0, ∃ K ≥ 0,
    (∀ x ∈ T.Omega, T.tau1 x ≤ c) ∧ ∀ x ∈ T.Omega, ∀ y ∈ T.Omega, T.SameNext x y →
      |T.tau1 x - T.tau1 y| ≤ K * √‖x - y‖ := by
  obtain ⟨c₀, hc₀⟩ := T.exists_tau1_le hT
  obtain ⟨R₀, hR₀⟩ := Finite.bddAbove_range T.radius
  obtain ⟨c, hc⟩ : ∃ c, c = max c₀ 0 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ le_max_right _ _
  have hτ : ∀ x ∈ T.Omega, T.tau1 x ≤ c := fun x hx => by
    rw [hc]; exact (hc₀ x hx).2.trans (le_max_left _ _)
  obtain ⟨R, hR⟩ : ∃ R, R = max R₀ 0 + c := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  refine ⟨c, hc0, 1 + R + √(4 * R + 2 * R ^ 2) + c, by positivity, hτ, ?_⟩
  rintro x hx y hy ⟨i, v, h1, h2⟩
  have hfar : ∀ z ∈ T.Omega, T.IsCol z i v (T.tau1 z) → ‖z.1 - T.ctr i v‖ ≤ R := by
    intro z hz h
    have e : z.1 - T.ctr i v = (z.1 + T.tau1 z • z.2 - T.ctr i v) - T.tau1 z • z.2 := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h.2.1, norm_smul, hz.2.1, mul_one, Real.norm_eq_abs, abs_of_pos h.1, hR]
    exact add_le_add ((hR₀ ⟨i, rfl⟩).trans (le_max_left _ _)) (hτ z hz)
  have hform : ∀ z ∈ T.Omega, T.IsCol z i v (T.tau1 z) →
      T.tau1 z = -tanS (T.ctr i v) z - √(-tanH (T.ctr i v) (T.radius i) z) := by
    intro z hz h
    rw [isCol_eq_colTime h, colTime_eq_tanTau (T.radius_pos i) hz.2.1, tanTau,
      mul_tanCos (T.radius_pos i)]
  obtain ⟨d, hd⟩ : ∃ d, d = ‖x - y‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; exact norm_nonneg _
  have d1 : ‖x.1 - y.1‖ ≤ d := by rw [hd]; exact norm_fst_le (x - y)
  have d2 : ‖x.2 - y.2‖ ≤ d := by rw [hd]; exact norm_snd_le (x - y)
  have hsd := Real.sqrt_nonneg d
  have hL : 0 ≤ 4 * R + 2 * R ^ 2 := by positivity
  have hsL := Real.sqrt_nonneg (4 * R + 2 * R ^ 2)
  rw [← hd]
  rcases le_or_gt d 1 with hd1 | hd1
  · have hdd : d ≤ √d := Real.le_sqrt_of_sq_le (by nlinarith)
    have hH := abs_tanH_sub_le' (ρ := T.radius i) hx.2.1 hy.2.1 (hfar x hx h1) (hfar y hy h2) d1 d2
    have hS : |tanS (T.ctr i v) x - tanS (T.ctr i v) y| ≤ d + R * d := by
      have e : tanS (T.ctr i v) x - tanS (T.ctr i v) y =
          ⟪x.1 - y.1, x.2⟫ + ⟪y.1 - T.ctr i v, x.2 - y.2⟫ := by
        have : x.1 - y.1 = (x.1 - T.ctr i v) - (y.1 - T.ctr i v) := by abel
        rw [this, inner_sub_left, inner_sub_right, tanS, tanS]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hx.2.1, mul_one]; exact d1
      · exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hfar y hy h2) d2 (norm_nonneg _) hR0)
    have hq : |√(-tanH (T.ctr i v) (T.radius i) x) - √(-tanH (T.ctr i v) (T.radius i) y)| ≤
        √(4 * R + 2 * R ^ 2) * √d := by
      refine (abs_sqrt_sub_sqrt_le _ _).trans ?_
      rw [← Real.sqrt_mul hL]
      refine Real.sqrt_le_sqrt ?_
      rwa [neg_sub_neg, abs_sub_comm]
    rw [hform x hx h1, hform y hy h2]
    have e : ∀ a b a' b' : ℝ, -a - b - (-a' - b') = -(a - a') - (b - b') := fun _ _ _ _ => by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have k1 : d + R * d ≤ (1 + R) * √d := by
      have := mul_le_mul_of_nonneg_left hdd (by positivity : 0 ≤ 1 + R)
      linarith
    have k2 := mul_nonneg hc0 hsd
    linarith
  · have h1d : 1 ≤ √d := Real.one_le_sqrt.2 hd1.le
    have k1 : |T.tau1 x - T.tau1 y| ≤ c := abs_le.2
      ⟨by linarith [hτ y hy, T.tau1_nonneg x], by linarith [hτ x hx, T.tau1_nonneg y]⟩
    have k2 : c ≤ c * √d := le_mul_of_one_le_right hc0 h1d
    have k3 : 0 ≤ (1 + R + √(4 * R + 2 * R ^ 2)) * √d := by positivity
    linarith

private lemma measurable_disp : Measurable T.disp :=
  measurable_tau1.smul measurable_snd

private lemma measurable_coord {X : Type*} [MeasurableSpace X] {d : ℕ}
    {f : X → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (i : Fin d) :
    Measurable fun x => f x i := by fun_prop

private lemma disp_tshift (v : Fin 3 → ℤ) (x : E3 × E3) : T.disp (tshift v x) = T.disp x := by
  rw [disp, tau1_tshift]; rfl

private lemma abs_coord_le (u : E3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have := PiLp.norm_apply_le u i
  rwa [Real.norm_eq_abs] at this

/-- The time reversal commutes with the translations, also outside `𝓜`. -/
private lemma star_tshift' (v : Fin 3 → ℤ) (x : E3 × E3) :
    T.star (tshift v x) = tshift v (T.star x) := by
  have h : T.nrm (x.1 + lattice v) = T.nrm x.1 := by
    by_cases h : ∃ a : Fin T.k × (Fin 3 → ℤ), ‖x.1 - T.ctr a.1 a.2‖ = T.radius a.1
    · obtain ⟨a, ha⟩ := h
      exact nrm_add_lattice ha v
    · have h' : ¬ ∃ a : Fin T.k × (Fin 3 → ℤ),
          ‖x.1 + lattice v - T.ctr a.1 a.2‖ = T.radius a.1 := by
        rintro ⟨a, ha⟩
        refine h ⟨(a.1, a.2 - v), ?_⟩
        have e := tshift_sub_ctr (T := T) v x.1 a.1 (a.2 - v)
        rw [sub_add_cancel] at e
        rw [← e]; exact ha
      rw [nrm, nrm, dite_eq_right h, dite_eq_right h']
  simp only [star, tshift, h]

/-- `μ(ϰ) = 0`, by the time reversal. -/
private lemma integral_disp (hT : T.FiniteHorizon) (i : Fin 3) : ∫ x, T.disp x i ∂T.mu = 0 := by
  have hm := measurable_coord (measurable_disp (T := T)) i
  have h1 : ∫ x, T.disp (T.star x) i ∂T.mu = ∫ x, T.disp x i ∂T.mu :=
    integral_comp_of_periodic (φ := fun x => T.disp x i) measurable_star
      (fun A hA _ => measurePreserving_star.measure_preimage hA.nullMeasurableSet) hm
      fun v x => by rw [disp_tshift]
  have h2 : ∫ x, T.disp (T.star (T.F x)) i ∂T.mu = ∫ x, T.disp (T.star x) i ∂T.mu :=
    integral_comp_of_periodic (φ := fun x => T.disp (T.star x) i) measurable_F
      (fun A hA hp => mu_preimage_F hT hA hp) (hm.comp measurable_star)
      fun v x => by rw [star_tshift', disp_tshift]
  have h3 : ∫ x, T.disp (T.star (T.F x)) i ∂T.mu = ∫ x, -T.disp x i ∂T.mu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mu] with x hx
    have hc := hasCol_of_finiteHorizon hT (M_subset_Omega (MPos_subset_M hx))
    have e1 := (F_star_F hx hc).2.1
    have e2 : (T.star (T.F x)).2 = -x.2 := by rw [star_F hc]
    simp only [disp, e1, e2]
    simp
  rw [integral_neg] at h3
  linarith

variable (T)

/-- `τ` and `ϰ` are adapted Hölder with exponent `1/2`; `μ(ϰ) = 0`, `μ(τ) > 0`. -/
theorem disp_dyn (T : Table) (hT : T.FiniteHorizon) : ∃ F, T.DynHolderM (1 / 2) F T.tau1 ∧
    (∀ i, T.DynHolderM (1 / 2) F fun x => T.disp x i) ∧ (∀ i, ∫ x, T.disp x i ∂T.mu = 0) ∧
    0 < ∫ x, T.tau1 x ∂T.mu := by
  have := isProbabilityMeasure_mu hT
  obtain ⟨c, hc0, K, hK0, hc, hK⟩ := tau1_holder hT
  have hO : ∀ {x}, x ∈ T.MPos → x ∈ T.Omega := fun hx => M_subset_Omega (MPos_subset_M hx)
  refine ⟨K + 3 * c, ⟨measurable_tau1, tau1_tshift, fun x hx => ?_, fun x hx y hy h => ?_⟩,
    fun i => ⟨measurable_coord measurable_disp i, fun v x => by rw [disp_tshift], fun x hx => ?_,
      fun x hx y hy h => ?_⟩, integral_disp hT, ?_⟩
  · rw [abs_of_nonneg (T.tau1_nonneg x)]
    linarith [hc x (M_subset_Omega hx)]
  · rw [← Real.sqrt_eq_rpow]
    refine (hK x (hO hx) y (hO hy) h).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · refine (abs_coord_le _ i).trans ?_
    rw [disp, norm_smul, hx.1, mul_one, Real.norm_eq_abs, abs_of_nonneg (T.tau1_nonneg x)]
    linarith [hc x (M_subset_Omega hx)]
  · rw [← Real.sqrt_eq_rpow]
    have e : T.disp x - T.disp y = (T.tau1 x - T.tau1 y) • x.2 + T.tau1 y • (x.2 - y.2) := by
      simp only [disp]; module
    have h1 : |T.disp x i - T.disp y i| ≤ ‖T.disp x - T.disp y‖ :=
      abs_coord_le (T.disp x - T.disp y) i
    have h2 : ‖x.2 - y.2‖ ≤ 2 * √‖x - y‖ := by
      have d2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
      rcases le_or_gt ‖x - y‖ 1 with hd | hd
      · have : ‖x - y‖ ≤ √‖x - y‖ := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (x - y)])
        linarith [Real.sqrt_nonneg ‖x - y‖]
      · have h3 := norm_sub_le x.2 y.2
        rw [hx.1, hy.1] at h3
        linarith [Real.one_le_sqrt.2 hd.le]
    refine h1.trans ?_
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hx.1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (T.tau1_nonneg y)]
    have h4 := hK x (hO hx) y (hO hy) h
    have h5 := mul_le_mul (hc y (hO hy)) h2 (norm_nonneg _) hc0
    have h6 := mul_nonneg hc0 (Real.sqrt_nonneg ‖x - y‖)
    linarith
  · obtain ⟨τmin, hg⟩ := T.exists_gapBound hT
    have hb : ∀ᵐ x ∂T.mu, τmin ≤ T.tau1 x := by
      filter_upwards [ae_mu] with x hx
      exact hg.le_tau1 hx (hasCol_of_finiteHorizon hT (hO hx))
    have hi : Integrable T.tau1 T.mu := by
      refine Integrable.of_bound measurable_tau1.aestronglyMeasurable c ?_
      filter_upwards [ae_mu] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (T.tau1_nonneg x)]
      exact hc x (hO hx)
    have h1 := integral_mono_ae (integrable_const τmin) hi hb
    rw [integral_const, probReal_univ, one_smul] at h1
    exact hg.1.trans_le h1

/-! ## The sums along the orbit -/

section Sums

variable {T : Table}

/-- `S_n = ∑_{k<n} ϰ∘𝓕^k`. -/
private def sumD (T : Table) (n : ℕ) (x : E3 × E3) : E3 := ∑ k ∈ Finset.range n, T.disp (T.F^[k] x)

private lemma measurable_sumD (n : ℕ) : Measurable (T.sumD n) :=
  Finset.measurable_sum _ fun k _ => measurable_disp.comp (measurable_F.iterate k)

private lemma sumD_tshift (n : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    T.sumD n (tshift v x) = T.sumD n x := by
  simp only [sumD, iterate_F_tshift, disp_tshift]

private lemma sumD_sub {m n : ℕ} (h : m ≤ n) (x : E3 × E3) :
    T.sumD n x - T.sumD m x = T.sumD (n - m) (T.F^[m] x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, sumD, sumD, sumD, Finset.sum_range_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm m j, Function.iterate_add_apply]

private lemma cTime_tshift (n : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    T.cTime (tshift v x) n = T.cTime x n := by
  simp only [cTime_eq_sum, iterate_F_tshift, tau1_tshift]

private lemma measurable_cTime (n : ℕ) : Measurable fun x => T.cTime x n := by
  simp only [cTime_eq_sum]
  exact Finset.measurable_sum _ fun k _ => measurable_tau1.comp (measurable_F.iterate k)

/-- Chebyshev's inequality and the bound of the variance. -/
private lemma tail_sum (hT : T.FiniteHorizon) (hmix : T.Mixing) {F : ℝ} {g : E3 × E3 → ℝ}
    (hg : T.DynHolderM (1 / 2) F g) (hg0 : ∫ x, g x ∂T.mu = 0) : ∃ C ≥ 0, ∀ n : ℕ, ∀ a > 0,
      T.mu {x | a ≤ |∑ j ∈ Finset.range n, g (T.F^[j] x)|} ≤ ENNReal.ofReal (C * n / a ^ 2) := by
  have := isProbabilityMeasure_mu hT
  obtain ⟨-, C, hC, h⟩ := T.corr_decay_M hT hmix (by norm_num) (by norm_num) hg hg hg0
  refine ⟨C, hC, fun n a ha => ?_⟩
  have hm : Measurable fun x => ∑ j ∈ Finset.range n, g (T.F^[j] x) :=
    Finset.measurable_sum _ fun j _ => hg.meas.comp (measurable_F.iterate j)
  have hi : Integrable (fun x => (∑ j ∈ Finset.range n, g (T.F^[j] x)) ^ 2) T.mu := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((n * F) ^ 2) ?_
    filter_upwards [ae_mu] with x hx
    have h1 : |∑ j ∈ Finset.range n, g (T.F^[j] x)| ≤ n * F := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
        hg.bdd _ (iterate_F_mem_M (MPos_subset_M hx) j)).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2 := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hi
    (a ^ 2)).trans (h n)
  have h3 : T.mu {x | a ≤ |∑ j ∈ Finset.range n, g (T.F^[j] x)|} ≤
      T.mu {x | a ^ 2 ≤ (∑ j ∈ Finset.range n, g (T.F^[j] x)) ^ 2} := by
    refine measure_mono fun x hx => ?_
    show a ^ 2 ≤ _ ^ 2
    rw [← sq_abs (∑ j ∈ Finset.range n, g (T.F^[j] x))]
    exact pow_le_pow_left₀ ha.le hx 2
  refine h3.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h2

/-- The same for `S_n`. -/
private lemma tail_sumD (hT : T.FiniteHorizon) (hmix : T.Mixing) {F : ℝ}
    (hf : ∀ i, T.DynHolderM (1 / 2) F fun x => T.disp x i)
    (hf0 : ∀ i, ∫ x, T.disp x i ∂T.mu = 0) : ∃ C ≥ 0, ∀ n : ℕ, ∀ a > 0,
      T.mu {x | a ≤ ‖T.sumD n x‖} ≤ ENNReal.ofReal (C * n / a ^ 2) := by
  choose C hC h using fun i => tail_sum hT hmix (hf i) (hf0 i)
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨4 * ∑ i, C i, by positivity, fun n a ha => ?_⟩
  have e : ∀ x i, T.sumD n x i = ∑ j ∈ Finset.range n, T.disp (T.F^[j] x) i := fun x i => by
    simp [sumD]
  have hsub : {x | a ≤ ‖T.sumD n x‖} ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin 3)),
      {x | a / 2 ≤ |∑ j ∈ Finset.range n, T.disp (T.F^[j] x) i|} := by
    intro x hx
    by_contra hn
    simp only [mem_iUnion, not_exists, Finset.mem_univ, true_implies] at hn
    have h1 : ∀ i, (T.sumD n x i) ^ 2 ≤ (a / 2) ^ 2 := fun i => by
      rw [← sq_abs, e]
      exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 (hn i)).le 2
    have h2 : ‖T.sumD n x‖ ^ 2 ≤ 3 * (a / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
      simp
    have h3 : a ^ 2 ≤ ‖T.sumD n x‖ ^ 2 := pow_le_pow_left₀ ha.le hx 2
    nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => h i n (a / 2) (by positivity)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hC i; positivity]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← Finset.sum_div, ← Finset.sum_mul]
  field_simp
  ring

/-- The states for which some `n` with `T_n = t + O(1)` has `‖S_n - S_{⌊t/τ⌋}‖ ≥ ε √t`. -/
private def badT (T : Table) (τ c ε t : ℝ) : Set (E3 × E3) :=
  {x | ∃ n, |T.cTime x n - t| ≤ c ∧ ε * √t ≤ ‖T.sumD n x - T.sumD ⌊t / τ⌋₊ x‖}

private lemma measurableSet_badT (τ c ε t : ℝ) : MeasurableSet (T.badT τ c ε t) := by
  have e : T.badT τ c ε t = ⋃ n, ({x | |T.cTime x n - t| ≤ c} ∩
      {x | ε * √t ≤ ‖T.sumD n x - T.sumD ⌊t / τ⌋₊ x‖}) := by
    ext x; simp [badT]
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have h1 := measurable_cTime (T := T) n
  have h2 := (measurable_sumD (T := T) n).sub (measurable_sumD (T := T) ⌊t / τ⌋₊)
  exact (measurableSet_le (h1.sub_const t).abs measurable_const).inter
    (measurableSet_le measurable_const h2.norm)

private lemma isPeriodic_badT (τ c ε t : ℝ) : IsPeriodic (T.badT τ c ε t) := fun v x => by
  simp only [badT, mem_ofPred_eq, cTime_tshift, sumD_tshift]

/-- `μ(badT) → 0`: the change of time of Paper `thm:lorentz`. -/
private lemma tendsto_badT (hT : T.FiniteHorizon) (hmix : T.Mixing) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => T.mu (T.badT (∫ x, T.tau1 x ∂T.mu) c ε t)) atTop (𝓝 0) := by
  have := isProbabilityMeasure_mu hT
  obtain ⟨F, hF, hf, hf0, hτ⟩ := T.disp_dyn hT
  obtain ⟨b₀, hb₀⟩ := T.exists_tau1_le hT
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = ∫ x, T.tau1 x ∂T.mu := ⟨_, rfl⟩
  rw [← hτd] at hτ ⊢
  have hg : T.DynHolderM (1 / 2) (F + τ) fun x => T.tau1 x - τ := by
    refine ⟨hF.meas.sub_const τ, fun v x => by rw [tau1_tshift], fun x hx => ?_,
      fun x hx y hy h => ?_⟩
    · refine (abs_sub _ _).trans ?_
      rw [abs_of_pos hτ]
      linarith [hF.bdd x hx]
    · rw [sub_sub_sub_cancel_right]
      refine (hF.holder x hx y hy h).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hi : Integrable T.tau1 T.mu := by
    refine Integrable.of_bound hF.meas.aestronglyMeasurable F ?_
    filter_upwards [ae_mu] with x hx
    exact hF.bdd x (MPos_subset_M hx)
  have hg0 : ∫ x, (T.tau1 x - τ) ∂T.mu = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, hτd,
      sub_self]
  obtain ⟨C₁, hC₁, h1⟩ := tail_sum hT hmix hg hg0
  obtain ⟨C₂, hC₂, h2⟩ := tail_sumD hT hmix hf hf0
  refine tendsto_window (G := T.M) (b := max b₀ 0) (C := C₁ + C₂) T.mu hτ (le_max_right _ _)
    (by positivity) (ae_mu.mono fun x hx => MPos_subset_M hx) (fun x _ => ?_)
    (fun x hx m n hmn => ?_) (fun m n hmn a ha => ?_) (fun n a ha => ?_) hε
  · refine monotone_nat_of_le_succ fun n => ?_
    show T.cTime x n ≤ T.cTime x n + _
    linarith [T.tau1_nonneg (T.F^[n] x)]
  · rw [sumD_sub hmn, ← Nat.cast_sub hmn, mul_comm]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => max b₀ 0) fun j _ => ?_).trans
      (le_of_eq ?_))
    · have hj := iterate_F_mem_M (iterate_F_mem_M hx m) j
      rw [disp, norm_smul, hj.1, mul_one, Real.norm_eq_abs, abs_of_nonneg (T.tau1_nonneg _)]
      exact (hb₀ _ (M_subset_Omega hj)).2.trans (le_max_left _ _)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have e : {x | a ≤ ‖T.sumD n x - T.sumD m x‖} = T.F^[m] ⁻¹' {x | a ≤ ‖T.sumD (n - m) x‖} := by
      ext x
      show a ≤ _ ↔ a ≤ _
      rw [sumD_sub hmn]
    rw [e, mu_preimage_iterate_F hT m
      (measurableSet_le measurable_const (measurable_sumD _).norm) fun v x => by
        simp only [mem_ofPred_eq, sumD_tshift], ← Nat.cast_sub hmn]
    refine (h2 _ a ha).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  · have e : ∀ x, T.cTime x n - n * τ = ∑ j ∈ Finset.range n, (T.tau1 (T.F^[j] x) - τ) := by
      intro x
      rw [Finset.sum_sub_distrib, cTime_eq_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [e]
    refine (h1 n a ha).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith

end Sums

/-- **Paper `thm:lorentz`** The position `q(t)` of the particle of the periodic Lorentz gas, divided
by `√t`, converges in law to `𝒩(0,D)`, for every initial law absolutely continuous with respect to
the Liouville measure. -/
theorem lorentz_clt (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    T.diffusion.PosSemidef ∧ ∀ (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν], ν ≪ T.liouville →
      TendstoInDistribution (fun (t : ℝ) x => (√t)⁻¹ • (T.flow t x).1) atTop id (fun _ => ν)
        (ProbabilityTheory.multivariateGaussian 0 T.diffusion) := by
  obtain ⟨F, hF, hf, hf0, hτ⟩ := T.disp_dyn hT
  obtain ⟨hS, hclt⟩ := T.clt hT hmix (by norm_num) (by norm_num) hf hf0
  refine ⟨hS.smul (inv_nonneg.2 hτ.le), fun ν _ hν => ?_⟩
  have hO : ∀ᵐ x ∂ν, x ∈ T.Omega := hν.ae_le ae_liouville_Omega
  have hac : ν.map T.F ≪ T.liftMeasure := map_F_ac hT hν
  have hFm := measurable_F (T := T)
  have : IsProbabilityMeasure (ν.map T.F) := inferInstance
  obtain ⟨c, hc0, hc⟩ := exists_position hT
  have hSm : ∀ n, Measurable (T.sumD n) := measurable_sumD
  -- the limit along `n = ⌊t/τ⌋`, for the orbit that starts from the first collision
  have h1 := tendsto_time_change (S := T.sumD) hS (fun x => by simp [sumD]) hτ (hclt _ hac)
  have h2 : TendstoInDistribution
      (fun (t : ℝ) x => (√t)⁻¹ • T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x)) atTop id (fun _ => ν)
      (ProbabilityTheory.multivariateGaussian 0 T.diffusion) := by
    have hm : ∀ t : ℝ, Measurable fun x =>
        (√t)⁻¹ • T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x) := fun t =>
      ((hSm _).comp hFm).const_smul (√t)⁻¹
    refine ⟨fun t => (hm t).aemeasurable, aemeasurable_id, ?_⟩
    refine h1.tendsto.congr fun t => Subtype.ext ?_
    have hm' : Measurable fun x => (√t)⁻¹ • T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ x :=
      (hSm _).const_smul (√t)⁻¹
    exact Measure.map_map hm' hFm
  have hfl : ∀ t : ℝ, AEMeasurable (fun x => (√t)⁻¹ • (T.flow t x).1) ν := fun t =>
    (aemeasurable_flow hT t hO).fst.const_smul (√t)⁻¹
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ hfl
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have k1 : Tendsto (fun t => ν.map T.F (T.badT (∫ x, T.tau1 x ∂T.mu) (2 * c) (ε / 3) t)) atTop
      (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    exact tendsto_measure_periodic hT hac (fun n => measurableSet_badT _ _ _ (u n))
      (fun n => isPeriodic_badT _ _ _ (u n)) ((tendsto_badT hT hmix (2 * c) hε3).comp hu)
  have k2 := tendsto_le_norm (ν := ν) (Y := fun x => (T.F x).1) hFm.fst.aemeasurable hε3
  have k3 := k1.add k2
  rw [add_zero] at k3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop c, eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.const_mul_atTop hε3).eventually_gt_atTop c] with t t1 t0 t2
  have hst : 0 < √t := Real.sqrt_pos.2 t0
  rw [Measure.map_apply hFm (measurableSet_badT _ _ _ _)]
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [hO] with x hx hmem
  have hmem' : ε ≤ ‖(√t)⁻¹ • (T.flow t x).1 -
      (√t)⁻¹ • T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x)‖ := by
    have h : ε ≤ ‖(√t)⁻¹ • (T.flow t x).1 -
      (√t)⁻¹ • T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x) - 0‖ := hmem
    rwa [sub_zero] at h
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hst), le_inv_mul_iff₀ hst]
    at hmem'
  obtain ⟨n, n1, n2⟩ := hc x hx t t1
  have hy : T.F x ∈ T.M :=
    MPos_subset_M (post_mem_MPos (hasCol_of_finiteHorizon hT hx) hx.2.1)
  have hp : (T.F^[n] (T.F x)).1 = (T.F x).1 + T.sumD n (T.F x) := iterate_fst hT hy n
  by_cases hbad : T.F x ∈ T.badT (∫ x, T.tau1 x ∂T.mu) (2 * c) (ε / 3) t
  · exact Or.inl hbad
  · refine Or.inr ?_
    have h3 : ‖T.sumD n (T.F x) - T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x)‖ < ε / 3 * √t :=
      not_le.1 fun h => hbad ⟨n, n1, h⟩
    have e : (T.flow t x).1 - T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x) =
        ((T.flow t x).1 - (T.F^[n] (T.F x)).1) + (T.F x).1 +
          (T.sumD n (T.F x) - T.sumD ⌊t / ∫ x, T.tau1 x ∂T.mu⌋₊ (T.F x)) := by
      rw [hp]; abel
    rw [e] at hmem'
    have h4 := hmem'.trans norm_add₃_le
    show ε / 3 * √t ≤ ‖(T.F x).1‖
    linarith

end Table

end Billiard3D
