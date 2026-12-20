module

public import Billiard3D.CLT.Defs
public import Billiard3D.Equidistribution.CosLast

/-!
# From the classes `𝒰_r` to the densities in `L¹(μ^♭)` (proof of Paper `thm:CLT`, "The measures")

`Table.Setup.tendsto_ac`: let `ψ_n` be uniformly bounded periodic functions with `∫ ψ_n dν → 0` for
all the measures `ν` of the classes `𝒰_r`. Then `∫ ψ_n dν → 0` for all the probability measures
`ν ≪ μ^♭`, periodic or not.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The densities `f` with `∫ f ψ_n → 0` are closed in `L¹`, if the `ψ_n` are bounded. -/
private lemma tendsto_of_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ψ : ℕ → Ω → ℝ}
    {M : ℝ} (hψ : ∀ n, Measurable (ψ n)) (hM : ∀ n x, |ψ n x| ≤ M) {f : Ω → ℝ}
    (hf : Integrable f μ) (h : ∀ ε > 0, ∃ f' : Ω → ℝ, Integrable f' μ ∧
      ∫ x, |f x - f' x| ∂μ ≤ ε ∧ Tendsto (fun n => ∫ x, f' x * ψ n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * ψ n x ∂μ) atTop (𝓝 0) := by
  have hi : ∀ {f : Ω → ℝ}, Integrable f μ → ∀ n, Integrable (fun x => f x * ψ n x) μ :=
    fun hf n => hf.mul_bdd (hψ n).aestronglyMeasurable (.of_forall (hM n))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨f', hf', h1, h2⟩ := h (ε / (2 * (|M| + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h2 (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq, sub_zero] at h3 ⊢
  have h4 : |∫ x, f x * ψ n x ∂μ - ∫ x, f' x * ψ n x ∂μ| ≤ (|M| + 1) * ∫ x, |f x - f' x| ∂μ := by
    rw [← integral_sub (hi hf n) (hi hf' n), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae ((hi hf n).sub (hi hf' n)).abs ((hf.sub hf').abs.const_mul _)
        (.of_forall fun x => ?_))
    show |f x * ψ n x - f' x * ψ n x| ≤ (|M| + 1) * |f x - f' x|
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM n x).trans ((le_abs_self M).trans (by linarith)))
      (abs_nonneg _)
  have h5 : (|M| + 1) * ∫ x, |f x - f' x| ∂μ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have h6 := abs_sub_abs_le_abs_sub (∫ x, f x * ψ n x ∂μ) (∫ x, f' x * ψ n x ∂μ)
  linarith

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- The states of `Σ_♭` whose last contact is with an obstacle `(i,0)`: `μ^♭` lives here. -/
private def cellS (T : Table) (s : ℝ) : Set (E3 × E3) := {x ∈ T.Sigma s | ∃ i, T.LastObs s x i 0}

private lemma measurableSet_cellS (hT : T.Adm P) : MeasurableSet (cellS T P.sf) := by
  have e : cellS T P.sf = T.Sigma P.sf ∩ ⋃ i, {x | T.LastObs P.sf x i 0} := by
    ext x; simp [cellS]
  rw [e]
  refine hT.measurableSet_sigma.inter (MeasurableSet.iUnion fun i => ?_)
  have h1 := continuous_flow0 (-P.sf)
  exact (isClosed_eq (f := fun x => ‖(flow0 (-P.sf) x).1 - T.ctr i 0‖) (by fun_prop)
    continuous_const).measurableSet

private lemma ae_cellS (hT : T.Adm P) : ∀ᵐ x ∂(T.muFlat P.sf), x ∈ cellS T P.sf := by
  have hg := hT.const.sep
  have hs := P.sf_lt_τmin
  rw [muFlat_eq hg hs]
  refine (ae_map_iff (continuous_flow0 _).measurable.aemeasurable (measurableSet_cellS hT)).2 ?_
  refine Measure.ae_smul_measure ?_ _
  rw [cellMeasure, Measure.ae_sum_iff]
  refine fun i => (ae_outO (i, 0)).mono fun x hx => ⟨hg.flow0_mem_sigma hs (MPos_subset_M hx.1),
    i, ?_⟩
  rw [LastObs, flow0_flow0, add_neg_cancel, flow0_zero']
  exact hx.2

/-- The case of the periodic Lipschitz densities, bounded from below. -/
private lemma Setup.tendsto_lip (h : T.Setup P w k₀ C₀ B Nc) {ψ : ℕ → E3 × E3 → ℝ} {M : ℝ}
    (hψ : ∀ n, Measurable (ψ n)) (hper : ∀ n v x, ψ n (tshift v x) = ψ n x)
    (hM : ∀ n x, |ψ n x| ≤ M)
    (hcls : ∀ r, ∀ ν ∈ T.cls P w B Nc r, Tendsto (fun n => ∫ x, ψ n x ∂ν) atTop (𝓝 0))
    {L : ℝ} (hL : 1 ≤ L) {g : E3 × E3 → ℝ} (hg : ∀ v x, g (tshift v x) = g x)
    (hgL : ∀ x ∈ T.Sigma P.sf, L⁻¹ ≤ g x ∧ g x ≤ L)
    (hgl : ∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |g x - g y| ≤ L * ‖x - y‖) :
    Tendsto (fun n => ∫ x, g x * ψ n x ∂(T.muFlat P.sf)) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := h.sources L hL
  obtain ⟨𝒵, _, lam, m, ν, m1, m2, -, m3⟩ := hr g hg hgL hgl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have a1 := (m3 (fun _ => 1) 1 measurable_const (fun _ _ => rfl) fun _ => by simp).1
  have p1 : ∀ z, ∫ _, (1 : ℝ) ∂(ν z) = 1 := fun z => by
    have := (m2 z).1; simp
  simp only [p1, mul_one] at a1
  have e : ∀ n, ∫ x, g x * ψ n x ∂(T.muFlat P.sf) = ∫ z, m z * ∫ x, ψ n x ∂(ν z) ∂lam :=
    fun n => by
      rw [← (m3 (ψ n) M (hψ n) (hper n) (hM n)).2]
      exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  simp only [e]
  have := tendsto_integral_of_dominated_convergence (μ := lam)
    (F := fun n z => m z * ∫ x, ψ n x ∂(ν z)) (f := fun _ => 0) (fun z => m z * M)
    (fun n => (m3 (ψ n) M (hψ n) (hper n) (hM n)).1.aestronglyMeasurable) (a1.mul_const M)
    (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · simpa using this
  · have := (m2 z).1
    have k := norm_integral_le_of_norm_le_const (μ := ν z) (f := ψ n) (.of_forall (hM n))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (m1 z)]
    exact mul_le_mul_of_nonneg_left k (m1 z).le
  · simpa using (hcls r _ (m2 z)).const_mul (m z)

/-- `(1 - dist(x,K)/ρ)^+`. -/
private def bump (K : Set (E3 × E3)) (ρ : ℝ) (x : E3 × E3) : ℝ := max 0 (1 - ρ⁻¹ * infDist x K)

private lemma bump_lipschitz (K : Set (E3 × E3)) {ρ : ℝ} (hρ : 0 < ρ) (x y : E3 × E3) :
    |bump K ρ x - bump K ρ y| ≤ ρ⁻¹ * ‖x - y‖ := by
  have h1 : |infDist x K - infDist y K| ≤ ‖x - y‖ := by
    have := (lipschitz_infDist_pt K).dist_le_mul x y
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
  rw [bump, bump, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - ρ⁻¹ * infDist x K - (1 - ρ⁻¹ * infDist y K) =
    -(ρ⁻¹ * (infDist x K - infDist y K)) by ring, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hρ)]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hρ.le)

private lemma continuous_bump (K : Set (E3 × E3)) (ρ : ℝ) : Continuous (bump K ρ) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K)))

private lemma bump_mem (K : Set (E3 × E3)) {ρ : ℝ} (hρ : 0 < ρ) (x : E3 × E3) :
    0 ≤ bump K ρ x ∧ bump K ρ x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    have := mul_nonneg (inv_nonneg.2 hρ.le) (infDist_nonneg (x := x) (s := K)); linarith)⟩

/-- The periodic saturation of a set. -/
private def sat (K : Set (E3 × E3)) : Set (E3 × E3) := {y | ∃ v, ∃ k ∈ K, y = tshift v k}

private lemma bump_tshift (K : Set (E3 × E3)) (ρ : ℝ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    bump (sat K) ρ (tshift v x) = bump (sat K) ρ x := by
  have hS : ∀ v, ∀ x ∈ sat K, tshift v x ∈ sat K := by
    rintro v _ ⟨u, k, hk, rfl⟩
    exact ⟨_, k, hk, tshift_tshift _ _ _⟩
  have e : tshift v '' sat K = sat K := by
    refine Subset.antisymm ?_ fun x hx => ⟨tshift (-v) x, hS _ x hx, tshift_self_neg v x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hS v x hx
  have e2 : infDist (tshift v x) (sat K) = infDist x (sat K) := by
    conv_lhs => rw [← e]
    exact infDist_image (isometry_tshift v)
  rw [bump, bump, e2]

/-- A point of the cell outside of a closed subset `K` of the cell is far from its translates. -/
private lemma infDist_sat_pos (hT : T.Adm P) {K : Set (E3 × E3)} (hK : IsClosed K)
    (hne : K.Nonempty) (hKc : K ⊆ cellS T P.sf) {x : E3 × E3} (hx : x ∈ cellS T P.sf)
    (hxK : x ∉ K) : 0 < infDist x (sat K) := by
  have hτ : 0 < P.τmin / (1 + P.sf) :=
    div_pos (P.sf_pos.trans P.sf_lt_τmin) (by linarith [P.sf_pos])
  have hd := (hK.notMem_iff_infDist_pos hne).1 hxK
  obtain ⟨k₁, hk₁⟩ := hne
  refine (lt_min hτ hd).trans_le ((le_infDist (s := sat K) ⟨tshift 0 k₁, 0, k₁, hk₁, rfl⟩).2 ?_)
  rintro _ ⟨v, k, hk, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨-, i, hi⟩ := hx
  obtain ⟨-, j, hj⟩ := hKc hk
  have hj' : T.LastObs P.sf (tshift v k) j v := by
    rw [LastObs, flow0_tshift]
    simp only [tshift]
    rw [show T.ctr j v = T.ctr j (0 + v) by rw [zero_add], tshift_sub_ctr]
    exact hj
  have h1 := lastObs_eq_of_dist hT.const.sep P.sf_pos hi hj' (hlt.trans_le (min_le_left _ _))
  have h2 : v = 0 := (Prod.mk.inj h1).2.symm
  rw [h2, tshift_zero] at hlt
  exact absurd (hlt.trans_le (min_le_right _ _)) (not_lt.2 (infDist_le_dist_of_mem hk))

/-- The case of the indicator of a closed subset of the cell. -/
private lemma Setup.tendsto_closed (h : T.Setup P w k₀ C₀ B Nc) {ψ : ℕ → E3 × E3 → ℝ} {M : ℝ}
    (hψ : ∀ n, Measurable (ψ n)) (hper : ∀ n v x, ψ n (tshift v x) = ψ n x)
    (hM : ∀ n x, |ψ n x| ≤ M)
    (hcls : ∀ r, ∀ ν ∈ T.cls P w B Nc r, Tendsto (fun n => ∫ x, ψ n x ∂ν) atTop (𝓝 0))
    {K : Set (E3 × E3)} (hK : IsClosed K) (hKc : K ⊆ cellS T P.sf) :
    Tendsto (fun n => ∫ x, K.indicator (fun _ => (1 : ℝ)) x * ψ n x ∂(T.muFlat P.sf)) atTop
      (𝓝 0) := by
  have hT := h.adm
  have hprob := isProbabilityMeasure_muFlat (T := T) hT.const.sep P.sf_lt_τmin
    hT.const.finiteHorizon
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbi : ∀ ρ > 0, Integrable (bump (sat K) ρ) (T.muFlat P.sf) := fun ρ hρ =>
    Integrable.of_bound (continuous_bump _ _).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bump_mem _ hρ x).1]; exact (bump_mem _ hρ x).2)
  have hKi : Integrable (K.indicator fun _ => (1 : ℝ)) (T.muFlat P.sf) :=
    (integrable_const 1).indicator hK.measurableSet
  refine tendsto_of_approx hψ hM hKi fun ε hε => ?_
  -- the bumps converge to the indicator
  have hlim : Tendsto (fun n : ℕ => ∫ x, |K.indicator (fun _ => (1 : ℝ)) x -
      bump (sat K) (1 / ((n : ℝ) + 1)) x| ∂(T.muFlat P.sf)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := T.muFlat P.sf)
      (F := fun (n : ℕ) x => |K.indicator (fun _ => (1 : ℝ)) x -
        bump (sat K) (1 / ((n : ℝ) + 1)) x|) (f := fun _ => 0) (fun _ => 1)
      (fun n => (hKi.sub (hbi _ (by positivity))).abs.aestronglyMeasurable) (integrable_const 1)
      (fun n => .of_forall fun x => ?_) ?_
    · simpa using this
    · have hb := bump_mem (sat K) (by positivity : 0 < 1 / ((n : ℝ) + 1)) x
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]; constructor <;> linarith [hb.1, hb.2]
      · rw [indicator_of_notMem hx]; constructor <;> linarith [hb.1, hb.2]
    · filter_upwards [ae_cellS hT] with x hx
      by_cases hxK : x ∈ K
      · have e : ∀ n : ℕ, bump (sat K) (1 / ((n : ℝ) + 1)) x = 1 := fun n => by
          have hx0 : x ∈ sat K := ⟨0, x, hxK, (tshift_zero x).symm⟩
          rw [bump, infDist_zero_of_mem hx0]; simp
        simp only [indicator_of_mem hxK, e, sub_self, abs_zero]
        exact tendsto_const_nhds
      · have hd := infDist_sat_pos hT hK hne hKc hx hxK
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have h1 : 1 / ((n : ℝ) + 1) ≤ infDist x (sat K) :=
          (one_div_le_one_div_of_le (by positivity) (by
            have : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith)).trans hN.le
        have h2 : 1 ≤ (1 / ((n : ℝ) + 1))⁻¹ * infDist x (sat K) := by
          rw [inv_mul_eq_div, one_le_div (by positivity)]; exact h1
        rw [indicator_of_notMem hxK, bump, max_eq_left (by linarith)]
        simp
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hε).exists
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  rw [← hρe] at hn
  refine ⟨bump (sat K) ρ, hbi ρ hρ, hn, ?_⟩
  -- `bump = (1 + bump) - 1`
  have k1 := h.tendsto_lip hψ hper hM hcls (L := max 2 ρ⁻¹) (le_max_of_le_left one_le_two)
    (g := fun x => 1 + bump (sat K) ρ x) (fun v x => by simp only [bump_tshift])
    (fun x _ => by
      have hb := bump_mem (sat K) hρ x
      refine ⟨(inv_le_one_of_one_le₀ (le_max_of_le_left one_le_two)).trans (by linarith), ?_⟩
      exact (by linarith : 1 + bump (sat K) ρ x ≤ 2).trans (le_max_left _ _))
    (fun x _ y _ => by
      rw [add_sub_add_left_eq_sub]
      exact (bump_lipschitz _ hρ x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have k2 := h.tendsto_lip hψ hper hM hcls le_rfl (g := fun _ => 1) (fun _ _ => rfl)
    (fun _ _ => by norm_num) (fun x _ y _ => by rw [sub_self, abs_zero]; positivity)
  have k3 := k1.sub k2
  rw [sub_zero] at k3
  have hψi : ∀ n, Integrable (ψ n) (T.muFlat P.sf) := fun n =>
    Integrable.of_bound (hψ n).aestronglyMeasurable M (.of_forall (hM n))
  refine k3.congr fun n => ?_
  have i1 : Integrable (fun x => bump (sat K) ρ x * ψ n x) (T.muFlat P.sf) :=
    (hbi ρ hρ).mul_bdd (hψ n).aestronglyMeasurable (.of_forall (hM n))
  have e : ∀ x, (1 + bump (sat K) ρ x) * ψ n x = ψ n x + bump (sat K) ρ x * ψ n x :=
    fun x => by ring
  simp only [e, one_mul]
  rw [integral_add (hψi n) i1, add_sub_cancel_left]

/-- From the classes `𝒰_r` to the probability measures `≪ μ^♭`. -/
theorem Setup.tendsto_ac (h : T.Setup P w k₀ C₀ B Nc) {ψ : ℕ → E3 × E3 → ℝ} {M : ℝ}
    (hψ : ∀ n, Measurable (ψ n)) (hper : ∀ n v x, ψ n (tshift v x) = ψ n x)
    (hM : ∀ n x, |ψ n x| ≤ M)
    (hcls : ∀ r, ∀ ν ∈ T.cls P w B Nc r, Tendsto (fun n => ∫ x, ψ n x ∂ν) atTop (𝓝 0))
    (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν] (hν : ν ≪ T.muFlat P.sf) :
    Tendsto (fun n => ∫ x, ψ n x ∂ν) atTop (𝓝 0) := by
  have hT := h.adm
  have hprob := isProbabilityMeasure_muFlat (T := T) hT.const.sep P.sf_lt_τmin
    hT.const.finiteHorizon
  have hi : ∀ {f : E3 × E3 → ℝ}, Integrable f (T.muFlat P.sf) → ∀ n,
      Integrable (fun x => f x * ψ n x) (T.muFlat P.sf) :=
    fun hf n => hf.mul_bdd (hψ n).aestronglyMeasurable (.of_forall (hM n))
  have key : ∀ ⦃f : E3 × E3 → ℝ⦄, Integrable f (T.muFlat P.sf) →
      Tendsto (fun n => ∫ x, f x * ψ n x ∂(T.muFlat P.sf)) atTop (𝓝 0) := by
    refine Integrable.induction (fun f => Tendsto (fun n => ∫ x, f x * ψ n x ∂(T.muFlat P.sf))
      atTop (𝓝 0)) (fun c A hA _ => ?_) (fun f g _ hf hg h1 h2 => ?_) ?_
      (fun f g hfg _ h1 => ?_)
    · -- indicators: inner regularity
      have h1 : Tendsto (fun n => ∫ x, A.indicator (fun _ => (1 : ℝ)) x * ψ n x
          ∂(T.muFlat P.sf)) atTop (𝓝 0) := by
        refine tendsto_of_approx hψ hM ((integrable_const 1).indicator hA) fun ε hε => ?_
        obtain ⟨K, hKA, hK, hd⟩ := (hA.inter (measurableSet_cellS hT)).exists_isClosed_sdiff_lt
          (μ := T.muFlat P.sf) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
        refine ⟨K.indicator fun _ => 1, (integrable_const 1).indicator hK.measurableSet, ?_,
          h.tendsto_closed hψ hper hM hcls hK (hKA.trans inter_subset_right)⟩
        have hm := (hA.inter (measurableSet_cellS hT)).diff hK.measurableSet
        have e : (fun x => |A.indicator (fun _ => (1 : ℝ)) x - K.indicator (fun _ => 1) x|)
            =ᵐ[T.muFlat P.sf] ((A ∩ cellS T P.sf) \ K).indicator fun _ => 1 := by
          filter_upwards [ae_cellS hT] with x hx
          by_cases h1 : x ∈ K
          · have h2 := (hKA h1).1
            simp [h1, h2]
          · by_cases h2 : x ∈ A <;> simp [h1, h2, hx]
        rw [integral_congr_ae e, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
        exact ENNReal.toReal_le_of_le_ofReal hε.le hd.le
      have h2 := h1.const_mul c
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ A <;> simp [hx]
    · have h3 := h1.add h2
      rw [add_zero] at h3
      refine h3.congr fun n => ?_
      rw [← integral_add (hi hf n) (hi hg n)]
      exact integral_congr_ae (.of_forall fun x => by simp only [Pi.add_apply]; ring)
    · refine isClosed_of_closure_subset fun f hf => ?_
      refine tendsto_of_approx hψ hM (L1.integrable_coeFn f) fun ε hε => ?_
      obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hf ε hε
      refine ⟨f', L1.integrable_coeFn f', ?_, hf'⟩
      rw [L1.dist_eq_integral_dist] at hd
      simpa only [Real.dist_eq] using hd.le
    · refine h1.congr fun n => integral_congr_ae ?_
      filter_upwards [hfg] with x hx
      rw [hx]
  refine (key (Measure.integrable_toReal_rnDeriv (μ := ν))).congr fun n => ?_
  simpa only [smul_eq_mul] using integral_rnDeriv_smul (f := ψ n) hν

end Table

end Billiard3D
