module

public import Billiard3D.CLT.Defs
public import Billiard3D.CLT.RegularBalls

/-! # Equidistribution of the classes `𝒰_r` (Paper `lem:CLT-equi`)

* `Table.Setup.equi_holder`: Hölder functions, with a bound linear in the Hölder constant;
* `Table.muFlat_near_singS`: `μ^♭{dist(·,𝔖_s) ≤ r} ≤ C r`;
* `Table.Setup.equi_dyn`, `Table.Setup.equi_cont`: Paper `lem:CLT-equi` (`eq:CLT-equi`, second statement), by a cut-off near
  the singular set.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## The cut-off -/

section Cut

variable {S : Set (E3 × E3)} {ρ : ℝ} {x y : E3 × E3}

/-- The cut-off `χ_ρ(x) = min {1, (ρ⁻¹ dist(x,S) - 1)⁺}`. -/
private def cut (S : Set (E3 × E3)) (ρ : ℝ) (x : E3 × E3) : ℝ :=
  min 1 (max 0 (ρ⁻¹ * infDist x S - 1))

private lemma cut_nonneg : 0 ≤ cut S ρ x := le_min zero_le_one (le_max_left _ _)

private lemma cut_le_one : cut S ρ x ≤ 1 := min_le_left _ _

private lemma abs_cut_le : |cut S ρ x| ≤ 1 := by
  rw [abs_of_nonneg cut_nonneg]; exact cut_le_one

private lemma continuous_cut : Continuous (cut S ρ) :=
  continuous_const.min (continuous_const.max
    ((continuous_const.mul (continuous_infDist_pt S)).sub continuous_const))

private lemma cut_eq_zero (hρ : 0 < ρ) (h : infDist x S ≤ ρ) : cut S ρ x = 0 := by
  have : ρ⁻¹ * infDist x S ≤ 1 := by rwa [inv_mul_le_iff₀ hρ, mul_one]
  rw [cut, max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma cut_eq_one (hρ : 0 < ρ) (h : 2 * ρ ≤ infDist x S) : cut S ρ x = 1 := by
  have : 2 ≤ ρ⁻¹ * infDist x S := by rw [le_inv_mul_iff₀ hρ]; linarith
  rw [cut, max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma cut_sub_le (hρ : 0 < ρ) : |cut S ρ x - cut S ρ y| ≤ ρ⁻¹ * ‖x - y‖ := by
  have h1 : |infDist x S - infDist y S| ≤ ‖x - y‖ := by
    rw [← dist_eq_norm, abs_le]
    constructor
    · have := infDist_le_infDist_add_dist (s := S) (x := y) (y := x)
      rw [dist_comm y x] at this; linarith
    · have := infDist_le_infDist_add_dist (s := S) (x := x) (y := y)
      linarith
  have h2 : |ρ⁻¹ * infDist x S - 1 - (ρ⁻¹ * infDist y S - 1)| ≤ ρ⁻¹ * ‖x - y‖ := by
    rw [show ρ⁻¹ * infDist x S - 1 - (ρ⁻¹ * infDist y S - 1) =
      ρ⁻¹ * (infDist x S - infDist y S) by ring, abs_mul, abs_of_pos (inv_pos.2 hρ)]
    exact mul_le_mul_of_nonneg_left h1 (inv_pos.2 hρ).le
  have h0 : 0 ≤ ρ⁻¹ * ‖x - y‖ := by positivity
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h0) ?_)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h0) h2)

private lemma cut_tshift (hS : IsPeriodic S) (v : Fin 3 → ℤ) :
    cut S ρ (tshift v x) = cut S ρ x := by
  have e : tshift v '' S = S := by
    ext y
    refine ⟨?_, fun hy => ⟨tshift (-v) y, (hS _ _).2 hy, tshift_self_neg v y⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (hS v z).2 hz
  have : infDist (tshift v x) S = infDist x S := by
    conv_lhs => rw [← e]
    exact infDist_image (isometry_tshift v)
  rw [cut, cut, this]

/-- `∫ (1 - χ_ρ) dμ` is at most the measure of the `2ρ`-neighbourhood of `S`. -/
private lemma integral_one_sub_cut {μ : Measure (E3 × E3)} [IsProbabilityMeasure μ]
    {A : Set (E3 × E3)} (hA : MeasurableSet A) (hμ : ∀ᵐ x ∂μ, x ∈ A) (hρ : 0 < ρ) :
    ∫ x, (1 - cut S ρ x) ∂μ ≤ μ.real {x ∈ A | infDist x S ≤ 2 * ρ} := by
  have hm : MeasurableSet {x ∈ A | infDist x S ≤ 2 * ρ} :=
    hA.inter (measurableSet_le (continuous_infDist_pt S).measurable measurable_const)
  rw [← integral_indicator_one hm]
  refine integral_mono_ae ?_ ((integrable_const (1 : ℝ)).indicator hm) ?_
  · exact (integrable_const _).sub (Integrable.of_bound
      continuous_cut.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => abs_cut_le))
  · filter_upwards [hμ] with x hx
    by_cases h : infDist x S ≤ 2 * ρ
    · rw [indicator_of_mem (show x ∈ {x ∈ A | infDist x S ≤ 2 * ρ} from ⟨hx, h⟩)]
      have := cut_nonneg (S := S) (ρ := ρ) (x := x)
      simp only [Pi.one_apply]; linarith
    · have h' : x ∉ {x ∈ A | infDist x S ≤ 2 * ρ} := fun h' => h h'.2
      rw [indicator_of_notMem h', cut_eq_one hρ (not_le.1 h).le, sub_self]

/-- Paper `eq:CLT-cut`: the comparison of two measures through a cut-off. -/
private lemma compare_cut {m μ : Measure (E3 × E3)} [IsProbabilityMeasure m]
    [IsProbabilityMeasure μ] {A : Set (E3 × E3)} (hm : ∀ᵐ x ∂m, x ∈ A) (hμ : ∀ᵐ x ∂μ, x ∈ A)
    {g : E3 × E3 → ℝ} {G : ℝ} (hg : Measurable g) (hG : ∀ x ∈ A, |g x| ≤ G) (hG0 : 0 ≤ G) :
    |∫ x, g x ∂m - ∫ x, g x ∂μ| ≤ |∫ x, g x * cut S ρ x ∂m - ∫ x, g x * cut S ρ x ∂μ| +
      G * |∫ x, cut S ρ x ∂m - ∫ x, cut S ρ x ∂μ| + 2 * G * ∫ x, (1 - cut S ρ x) ∂μ := by
  have key : ∀ m : Measure (E3 × E3), IsProbabilityMeasure m → (∀ᵐ x ∂m, x ∈ A) →
      |∫ x, g x ∂m - ∫ x, g x * cut S ρ x ∂m| ≤ G * (1 - ∫ x, cut S ρ x ∂m) ∧
        ∫ x, (1 - cut S ρ x) ∂m = 1 - ∫ x, cut S ρ x ∂m := fun m _ hm => by
    have i1 : Integrable (cut S ρ) m := Integrable.of_bound
      continuous_cut.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => abs_cut_le)
    have i2 : Integrable g m := Integrable.of_bound hg.aestronglyMeasurable G (hm.mono hG)
    have i3 : Integrable (fun x => g x * cut S ρ x) m := by
      refine Integrable.of_bound (hg.mul continuous_cut.measurable).aestronglyMeasurable G
        (hm.mono fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) abs_cut_le).trans (hG x hx)
    have e : ∫ x, (1 - cut S ρ x) ∂m = 1 - ∫ x, cut S ρ x ∂m := by
      rw [integral_sub (integrable_const _) i1]; simp
    refine ⟨?_, e⟩
    rw [← integral_sub i2 i3, ← e, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).sub i1).const_mul G)
      (hm.mono fun x hx => ?_)
    have h1 := cut_le_one (S := S) (ρ := ρ) (x := x)
    rw [Real.norm_eq_abs, show g x - g x * cut S ρ x = g x * (1 - cut S ρ x) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 h1)]
    exact mul_le_mul_of_nonneg_right (hG x hx) (sub_nonneg.2 h1)
  obtain ⟨a1, -⟩ := key m inferInstance hm
  obtain ⟨b1, b2⟩ := key μ inferInstance hμ
  rw [b2]
  generalize ∫ x, g x ∂m = a at *
  generalize ∫ x, g x ∂μ = b at *
  generalize ∫ x, g x * cut S ρ x ∂m = a' at *
  generalize ∫ x, g x * cut S ρ x ∂μ = b' at *
  generalize ∫ x, cut S ρ x ∂m = u at *
  generalize ∫ x, cut S ρ x ∂μ = v at *
  have c1 := mul_le_mul_of_nonneg_left (neg_le_abs (u - v)) hG0
  have c2 := abs_le.1 a1
  have c3 := abs_le.1 b1
  have c4 := abs_le.1 (le_refl |a' - b'|)
  rw [abs_le]
  constructor <;> linarith [c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]

end Cut

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-! ## The neighbourhoods of `𝔖_s` -/

section Sing

variable (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)

include hT hg hs in
/-- `μ^♭{c_- ≤ r} ≤ C r`. -/
private lemma muFlat_cm_le : ∃ C ≥ 0, ∀ r ≥ 0,
    T.muFlat s {x | T.cm s x ≤ r} ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨E, hE⟩ : ∃ E : Fin T.k → ℝ≥0∞, E = fun i =>
    ENNReal.ofReal (T.radius i ^ 2) * area univ * area univ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (T.cellMeasure univ)⁻¹ * ∑' i, E i := ⟨_, rfl⟩
  have hDfin : D ≠ ∞ := by
    rw [hD, tsum_fintype, hE]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (cell_ne_zero hT)) (ENNReal.sum_ne_top.2
      fun i _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) (measure_ne_top _ _))
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun r hr => ?_⟩
  have hcm : Measurable (T.cm s) := by
    have h1 : Measurable fun z : E3 × E3 => T.nrm (flow0 (-s) z).1 :=
      measurable_nrm.comp (measurable_fst.comp (continuous_flow0 (-s)).measurable)
    exact measurable_snd.inner h1
  have hA : MeasurableSet {x | T.cm s x ≤ r} := measurableSet_le hcm measurable_const
  have hA' := (continuous_flow0 s).measurable hA
  have key : ∀ i, T.outO (i, 0) (flow0 s ⁻¹' {x | T.cm s x ≤ r}) ≤ ENNReal.ofReal r * E i := by
    intro i
    rw [← lintegral_indicator_one hA',
      lintegral_outMeasure (T.radius_pos i) (measurable_one.indicator hA')]
    have h1 : ∀ p : E3, ∫⁻ n, (flow0 s ⁻¹' {x | T.cm s x ≤ r}).indicator 1
        (T.ctr i 0 + T.radius i • n, p) * ENNReal.ofReal ⟪p, n⟫ ∂area ≤
        ENNReal.ofReal r * area univ := fun p => by
      rw [← lintegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_area] with n hn
      by_cases hx : (T.ctr i 0 + T.radius i • n, p) ∈ flow0 s ⁻¹' {x | T.cm s x ≤ r}
      · rw [indicator_of_mem hx, Pi.one_apply, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : T.cm s (flow0 s (T.ctr i 0 + T.radius i • n, p)) ≤ r := hx
        have h3 : ‖T.ctr i 0 + T.radius i • n - T.ctr i 0‖ = T.radius i := by
          rw [add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs,
            abs_of_pos (T.radius_pos i)]
        rw [cm, flow0_neg_flow0] at h2
        simp only [nrm_eq h3, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ (T.radius_pos i).ne', one_smul] at h2
        exact h2
      · rw [indicator_of_notMem hx, zero_mul]; exact zero_le
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (T.radius i ^ 2) * (ENNReal.ofReal r * area univ) ∂area :=
          lintegral_mono fun p => mul_le_mul_right (h1 p) _
      _ = _ := by rw [lintegral_const, hE]; ring
  rw [muFlat_apply hg hs hA, ← lintegral_indicator_one hA', lintegral_mu,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hDfin, hD, mul_assoc,
    mul_comm (∑' i, E i), ← ENNReal.tsum_mul_left (a := ENNReal.ofReal r)]
  refine mul_le_mul_right (tsum_le_tsum fun i => ?_) _
  rw [lintegral_indicator_one hA']
  exact key i

include hT hg h0 hs in
/-- **Paper `eq:per-sing`** `μ^♭{dist(·,𝔖_s) ≤ r} ≤ C r`. -/
theorem muFlat_near_singS : ∃ C ≥ 0, ∀ r > 0,
    T.muFlat s {x ∈ T.Sigma s | infDist x (T.SingS s) ≤ r} ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨C₁, hC₁, h1⟩ := muFlat_cthickening_sing hT
  obtain ⟨C₂, hC₂, h2⟩ := muFlat_cm_le hT hg hs
  obtain ⟨L, hL, hLip⟩ := cm_lipschitz hg h0 hs
  refine ⟨C₁ + C₂ * L, by positivity, fun r hr => ?_⟩
  have hsub : {x ∈ T.Sigma s | infDist x (T.SingS s) ≤ r} ⊆
      cthickening r (T.Sing s (-1)) ∪ {x | T.cm s x ≤ L * r} := by
    rintro x ⟨hx, hd⟩
    obtain ⟨z, hz, -⟩ := exists_sing_near hT hg h0 hs hx
    obtain ⟨y, hy, he⟩ := (singS_closed hT hg h0 hs).exists_infDist_eq_dist ⟨z, Or.inl hz⟩ x
    rw [he] at hd
    rcases hy with hy | ⟨hy, hy0⟩
    · exact Or.inl (mem_cthickening_of_dist_le x y r _ hy hd)
    · refine Or.inr ?_
      have := (abs_le.1 (hLip x hx y hy)).2
      rw [hy0, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left hd hL.le)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (h1 τmin s hg h0 hs r hr) (h2 (L * r) (by positivity))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

include hT hg h0 hs in
private lemma muFlat_singS : T.muFlat s (T.SingS s) = 0 := by
  obtain ⟨C, hC, h⟩ := muFlat_near_singS hT hg h0 hs
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r)) (𝓝 0) (𝓝 (ENNReal.ofReal (C * 0))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine (measure_mono fun x hx => ?_).trans (h r hr)
  refine ⟨?_, (infDist_zero_of_mem hx).trans_le (le_of_lt hr)⟩
  rcases hx with hx | hx
  · exact hx.1
  · exact hx.1

include hT hg h0 hs in
private lemma singS_periodic : IsPeriodic (T.SingS s) := fun v x =>
  ⟨fun h => by
    have := (singS_compact hT hg h0 hs).2.1 (-v) _ h
    rwa [tshift_neg_self] at this, (singS_compact hT hg h0 hs).2.1 v x⟩

include hg hs in
/-- A point of `Σ_♭` with `c_- > 0` is in `Φ_s(𝓜⁺)`. -/
private lemma mem_sigPos {x : E3 × E3} (hx : x ∈ T.Sigma s) (hc : 0 < T.cm s x) :
    x ∈ T.SigPos s :=
  ⟨flow0 (-s) x, mem_MPos_iff.2 ⟨(hg.mem_sigma_iff hs).1 hx, hc⟩, flow0_flow0_neg x⟩

end Sing

/-! ## Hölder functions -/

/-- `𝒰_r ⊂ 𝒰_{r+j}`. -/
private lemma Setup.cls_add (h : T.Setup P w k₀ C₀ B Nc) (r j : ℕ) :
    T.cls P w B Nc r ⊆ T.cls P w B Nc (r + j) := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    exact ih.trans (cls_succ h.adm h.evolves h.one_le_k₀ h.C₀_pos h.B_ge h.Nc_ge)

/-- The case of Hölder functions of Paper `lem:CLT-equi`; the bound is linear in the constant. -/
theorem Setup.equi_holder (h : T.Setup P w k₀ C₀ B Nc) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (f : E3 × E3 → ℝ) (F : ℝ), Measurable f →
      HolderOn (T.Sigma P.sf) α F f → ∀ r : ℕ, ∀ ν ∈ T.cls P w B Nc r, ∀ n : ℕ,
        |∫ x, f ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, f x ∂(T.muFlat P.sf)| ≤
          C * F * θ ^ ((n : ℝ) - r * Nc) := by
  have hT := h.adm
  have hg := hT.const.sep
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hg hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hg hs hT.const.finiteHorizon
  obtain ⟨C₂, hC₂, θ, hθ, hθ1, h2⟩ := h.two α hα hα1
  obtain ⟨r₁, hr₁⟩ := h.sources 1 le_rfl
  refine ⟨C₂ * θ ^ (-((r₁ : ℝ) * Nc)), mul_pos hC₂ (Real.rpow_pos_of_pos hθ _), θ, hθ, hθ1,
    fun f F hfm hf r ν hν n => ?_⟩
  obtain ⟨x₀, hx₀⟩ : (T.Sigma P.sf).Nonempty := hae.exists
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hf.bound x₀ hx₀)
  -- a bounded version of `f ∘ 𝓕_♭^n`
  obtain ⟨f', hf'⟩ : ∃ f' : E3 × E3 → ℝ, f' = fun x => max (-F) (min F (f x)) := ⟨_, rfl⟩
  have e0 : ∀ x ∈ T.Sigma P.sf, f' x = f x := fun x hx => by
    have := abs_le.1 (hf.bound x hx)
    rw [hf']; simp only
    rw [min_eq_right this.2, max_eq_right this.1]
  have hfm' : Measurable f' := by
    rw [hf']; exact measurable_const.max (measurable_const.min hfm)
  have hfp : ∀ v x, f' (tshift v x) = f' x := fun v x => by rw [hf']; simp only [hf.periodic]
  have hfb : ∀ x, |f' x| ≤ F := fun x => by
    rw [hf', abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨k, hk⟩ : ∃ k : E3 × E3 → ℝ, k = fun x => f' ((T.Fbs P.sf)^[n] x) := ⟨_, rfl⟩
  have hkm : Measurable k := hk ▸ hfm'.comp (measurable_Fbs.iterate n)
  have hkp : ∀ v x, k (tshift v x) = k x := fun v x => by
    have : ∀ j, (T.Fbs P.sf)^[j] (tshift v x) = tshift v ((T.Fbs P.sf)^[j] x) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, Fbs_tshift,
          Function.iterate_succ_apply']
    rw [hk]; simp only [this, hfp]
  have hkb : ∀ x, |k x| ≤ F := fun x => by rw [hk]; exact hfb _
  have e1 : ∀ x ∈ T.Sigma P.sf, k x = f ((T.Fb P.sf)^[n] x) := fun x hx => by
    rw [hk]; simp only
    rw [iterate_Fbs_eq hT.const.finiteHorizon hg P.sf_pos hs hx]
    exact e0 _ (Fb_iterate_mem hT.const.finiteHorizon hg P.sf_pos hs hx n)
  have e2 : ∫ x, k x ∂(T.muFlat P.sf) = ∫ x, f x ∂(T.muFlat P.sf) := by
    rw [integral_congr_ae (hae.mono e1), integral_iterate_Fb hT hfm hf.periodic]
  have hcong : ∀ r, ∀ ν ∈ T.cls P w B Nc r,
      ∫ x, k x ∂ν = ∫ x, f ((T.Fb P.sf)^[n] x) ∂ν := fun r ν hν =>
    integral_congr_ae (hν.2.1.mono e1)
  -- `μ^♭` as an integral of measures of `𝒰_{r₁}`
  obtain ⟨𝒵, _, lam, m, ν', m1, m2, -, m3⟩ := hr₁ (fun _ => 1) (fun _ _ => rfl)
    (fun _ _ => by norm_num) fun x _ y _ => by
      rw [sub_self, abs_zero]; positivity
  obtain ⟨a1, a2⟩ := m3 k F hkm hkp hkb
  obtain ⟨a3, a4⟩ := m3 (fun _ => 1) 1 measurable_const (fun _ _ => rfl) fun _ => by simp
  have p1 : ∀ z, ∫ _, (1 : ℝ) ∂(ν' z) = 1 := fun z => by
    have := (m2 z).1; simp
  simp only [p1, mul_one, integral_const, probReal_univ, smul_eq_mul] at a3 a4
  simp only [mul_one] at a2
  have key := cov_le_of_sources (lam := Measure.dirac ()) (lam' := lam) (m := fun _ => 1)
    (m' := m) (A := fun _ => ∫ x, k x ∂ν) (A' := fun z => ∫ x, k x ∂(ν' z))
    (b := C₂ * F * θ ^ ((n : ℝ) - (r + r₁ : ℕ) * Nc)) (fun _ => zero_le_one) (fun z => (m1 z).le)
    (integrable_const _) a3 (integrable_const _) a1 a4.symm fun _ z => by
      rw [hcong _ _ hν, hcong _ _ (m2 z)]
      refine h2 (r + r₁) n _ (h.cls_add r r₁ hν) _ ?_ f F hf
      rw [add_comm]; exact h.cls_add r₁ r (m2 z)
  rw [← a2, e2] at key
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at key
  rw [hcong _ _ hν] at key
  refine key.trans_eq ?_
  have : θ ^ ((n : ℝ) - (r + r₁ : ℕ) * Nc) =
      θ ^ (-((r₁ : ℝ) * Nc)) * θ ^ ((n : ℝ) - r * Nc) := by
    rw [← Real.rpow_add hθ]; congr 1; push_cast; ring
  rw [this]; ring

/-- The image of a measure of `𝒰_r` under `𝓕_♭^n`. -/
private lemma Setup.push (h : T.Setup P w k₀ C₀ B Nc) {r : ℕ} {ν : Measure (E3 × E3)}
    (hν : ν ∈ T.cls P w B Nc r) (n : ℕ) : ∃ m : Measure (E3 × E3), IsProbabilityMeasure m ∧
      (∀ᵐ x ∂m, x ∈ T.Sigma P.sf) ∧ ∀ f : E3 × E3 → ℝ, Measurable f →
        ∫ x, f ((T.Fb P.sf)^[n] x) ∂ν = ∫ x, f x ∂m := by
  obtain ⟨k1, k2⟩ := h.adm.iterate_Fb_ae hν.2.1 n
  exact ⟨_, (Measure.isProbabilityMeasure_map_iff k1).2 hν.1, k2, fun f hf =>
    (integral_map k1 hf.aestronglyMeasurable).symm⟩

/-! ## Adapted Hölder functions -/

/-- `1 ≤ a⁻¹ t^α` for `t ≥ a`, if `a ≤ 1`. -/
private lemma rpow_aux {a t α : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : a ≤ t) : 1 ≤ a⁻¹ * t ^ α := by
  rw [le_inv_mul_iff₀ ha, mul_one]
  calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    _ ≤ a ^ α := Real.rpow_le_rpow_of_exponent_ge ha ha1 hα1
    _ ≤ t ^ α := Real.rpow_le_rpow ha.le ht hα.le

/-- The cut-off is Hölder, with constant `ρ⁻¹`. -/
private lemma holderOn_cut {S A : Set (E3 × E3)} (hS : IsPeriodic S) {ρ α : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1) : HolderOn A α ρ⁻¹ (cut S ρ) := by
  have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
  refine ⟨fun v x => cut_tshift hS v, fun x _ => abs_cut_le.trans h1, fun x _ y _ => ?_⟩
  rcases le_total ‖x - y‖ 1 with h | h
  · refine (cut_sub_le hρ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hα.le hα1
  · refine (abs_sub_le_iff.2 ⟨?_, ?_⟩).trans (rpow_aux hρ hρ1 hα hα1 (hρ1.trans h))
    · linarith [cut_le_one (S := S) (ρ := ρ) (x := x), cut_nonneg (S := S) (ρ := ρ) (x := y)]
    · linarith [cut_le_one (S := S) (ρ := ρ) (x := y), cut_nonneg (S := S) (ρ := ρ) (x := x)]

/-- An adapted Hölder function, cut off near `𝔖_s`, is Hölder with constant `C G ρ⁻¹`. -/
private lemma holderOn_mul_cut (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin)
    (h0 : 0 < s) (hs : s < τmin) {cr : ℝ} (hcr : 0 < cr) (hcr1 : cr ≤ 1) (hR : T.RegBalls s cr)
    {α G ρ : ℝ} {g : E3 × E3 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hgd : T.DynHolder s α G g)
    (hG0 : 0 ≤ G) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    HolderOn (T.Sigma s) α (2 * G * cr⁻¹ * ρ⁻¹) fun x => g x * cut (T.SingS s) ρ x := by
  have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
  have h2 : 1 ≤ cr⁻¹ := (one_le_inv₀ hcr).2 hcr1
  have h3 : 1 ≤ cr⁻¹ * ρ⁻¹ := one_le_mul_of_one_le_of_one_le h2 h1
  have hcρ : cr * ρ ≤ 1 := (mul_le_of_le_one_left hρ.le hcr1).trans hρ1
  have hb : ∀ x ∈ T.Sigma s, |g x * cut (T.SingS s) ρ x| ≤ G := fun x hx => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) abs_cut_le).trans (hgd.bdd x hx)
  -- the case in which `x` is not close to the singular set
  have key : ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s, ρ < infDist x (T.SingS s) →
      |g x * cut (T.SingS s) ρ x - g y * cut (T.SingS s) ρ y| ≤
        2 * G * cr⁻¹ * ρ⁻¹ * ‖x - y‖ ^ α := by
    intro x hx y hy hd
    have hta : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    rcases lt_or_ge ‖x - y‖ (cr * ρ) with hl | hl
    · have hd0 : 0 < infDist x (T.SingS s) := hρ.trans hd
      have hcd : cr * ρ < cr * infDist x (T.SingS s) := mul_lt_mul_of_pos_left hd hcr
      have hyx : dist y x < cr * infDist x (T.SingS s) := by
        rw [dist_comm, dist_eq_norm]; exact hl.trans hcd
      have hxx : dist x x < cr * infDist x (T.SingS s) := by
        rw [dist_self]; exact mul_pos hcr hd0
      obtain ⟨⟨-, a1⟩, a2, -⟩ := hR x hx hd0 y hy y hy hyx hyx
      obtain ⟨⟨-, a3⟩, -⟩ := hR x hx hd0 x hx x hx hxx hxx
      have hpos := mul_pos hcr hd0
      have b1 := hgd.holder x (mem_sigPos hg hs hx (hpos.trans_le a3)) y
        (mem_sigPos hg hs hy (hpos.trans_le a1)) a2
      have ht1 : ‖x - y‖ ≤ 1 := hl.le.trans hcρ
      have ht : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) ht1 hα.le hα1
      have b2 : |g x * cut (T.SingS s) ρ x - g y * cut (T.SingS s) ρ y| ≤
          |g x - g y| * 1 + |g y| * (ρ⁻¹ * ‖x - y‖) := by
        rw [show g x * cut (T.SingS s) ρ x - g y * cut (T.SingS s) ρ y =
          (g x - g y) * cut (T.SingS s) ρ x +
            g y * (cut (T.SingS s) ρ x - cut (T.SingS s) ρ y) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left abs_cut_le (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cut_sub_le hρ) (abs_nonneg _)
      have b3 : |g y| * (ρ⁻¹ * ‖x - y‖) ≤ G * (ρ⁻¹ * ‖x - y‖ ^ α) :=
        mul_le_mul (hgd.bdd y hy) (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
          hG0
      have b4 : G * ‖x - y‖ ^ α * 1 ≤ G * ‖x - y‖ ^ α * (cr⁻¹ * ρ⁻¹) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have b5 : G * (ρ⁻¹ * ‖x - y‖ ^ α) * 1 ≤ G * (ρ⁻¹ * ‖x - y‖ ^ α) * cr⁻¹ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc _ ≤ _ := b2
        _ ≤ G * ‖x - y‖ ^ α * (cr⁻¹ * ρ⁻¹) + G * (ρ⁻¹ * ‖x - y‖ ^ α) * cr⁻¹ := by linarith
        _ = _ := by ring
    · have a1 := rpow_aux (mul_pos hcr hρ) hcρ hα hα1 hl
      have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 2 * G)
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * G * 1 := by linarith [hb x hx, hb y hy]
        _ ≤ _ := a2
        _ = _ := by rw [mul_inv]; ring
  refine ⟨fun v x => ?_, fun x hx => (hb x hx).trans ?_, fun x hx y hy => ?_⟩
  · simp only [hgd.periodic, cut_tshift (singS_periodic hT hg h0 hs)]
  · have := mul_le_mul_of_nonneg_left h3 hG0
    calc G ≤ G * (cr⁻¹ * ρ⁻¹) * 1 := by linarith
      _ ≤ G * (cr⁻¹ * ρ⁻¹) * 2 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  · rcases lt_or_ge ρ (infDist x (T.SingS s)) with h | h
    · exact key x hx y hy h
    rcases lt_or_ge ρ (infDist y (T.SingS s)) with h' | h'
    · rw [abs_sub_comm, norm_sub_rev]; exact key y hy x hx h'
    · simp only [cut_eq_zero hρ h, cut_eq_zero hρ h', mul_zero, sub_self, abs_zero]
      positivity

/-- **Paper `lem:CLT-equi`** (`eq:CLT-equi`) -/
theorem Setup.equi_dyn (h : T.Setup P w k₀ C₀ B Nc) {α G : ℝ} {g : E3 × E3 → ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hg : T.DynHolder P.sf α G g) : ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ r : ℕ, ∀ ν ∈ T.cls P w B Nc r, ∀ n : ℕ,
        |∫ x, g ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, g x ∂(T.muFlat P.sf)| ≤
          C * θ ^ ((n : ℝ) - r * Nc) := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  obtain ⟨x₀, hx₀⟩ : (T.Sigma P.sf).Nonempty := hae.exists
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hg.bdd x₀ hx₀)
  obtain ⟨cr, hcr, hcr1, hR⟩ := reg_balls hT hsep h0 hs
  obtain ⟨Cm, hCm, hnear⟩ := muFlat_near_singS hT hsep h0 hs
  obtain ⟨C, hC, θ, hθ, hθ1, hH⟩ := h.equi_holder hα hα1
  refine ⟨C * (2 * G * cr⁻¹) + G * C + 4 * G * Cm + 2 * G, by positivity, θ ^ (1 / 2 : ℝ),
    Real.rpow_pos_of_pos hθ _, Real.rpow_lt_one hθ.le hθ1 (by norm_num), fun r ν hν n => ?_⟩
  obtain ⟨m, hm, hmS, hmf⟩ := h.push hν n
  rw [hmf g hg.meas]
  obtain ⟨t, ht⟩ : ∃ t, t = θ ^ ((n : ℝ) - r * Nc) := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = (θ ^ (1 / 2 : ℝ)) ^ ((n : ℝ) - r * Nc) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρd ▸ Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hθ _) _
  have hρt : ρ⁻¹ * t = ρ := by
    have : t = ρ * ρ := by
      rw [ht, hρd, ← Real.rpow_mul hθ.le, ← Real.rpow_add hθ]; congr 1; ring
    rw [this, inv_mul_cancel_left₀ hρ.ne']
  rw [← hρd]
  rcases le_or_gt ρ 1 with hρ1 | hρ1
  · have hgc : Measurable fun x => g x * cut (T.SingS P.sf) ρ x :=
      hg.meas.mul continuous_cut.measurable
    have k1 := hH _ _ hgc
      (holderOn_mul_cut hT hsep h0 hs hcr hcr1 hR hα hα1 hg hG0 hρ hρ1) r ν hν n
    have k2 := hH _ _ continuous_cut.measurable
      (holderOn_cut (singS_periodic hT hsep h0 hs) hρ hρ1 hα hα1) r ν hν n
    rw [hmf _ hgc, ← ht] at k1
    rw [hmf _ continuous_cut.measurable, ← ht] at k2
    have k3 : ∫ x, (1 - cut (T.SingS P.sf) ρ x) ∂(T.muFlat P.sf) ≤ Cm * (2 * ρ) :=
      (integral_one_sub_cut h.adm.measurableSet_sigma hae hρ).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) (hnear (2 * ρ) (by positivity)))
    refine (compare_cut (S := T.SingS P.sf) (ρ := ρ) hmS hae hg.meas hg.bdd hG0).trans ?_
    have k4 := mul_le_mul_of_nonneg_left k2 hG0
    have k5 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * G)
    have e1 : C * (2 * G * cr⁻¹ * ρ⁻¹) * t = C * (2 * G * cr⁻¹) * ρ := by
      calc _ = C * (2 * G * cr⁻¹) * (ρ⁻¹ * t) := by ring
        _ = _ := by rw [hρt]
    have e2 : G * (C * ρ⁻¹ * t) = G * C * ρ := by
      rw [mul_assoc C, hρt]; ring
    rw [e1] at k1
    rw [e2] at k4
    have : 0 ≤ 2 * G * ρ := by positivity
    linarith
  · have k : ∀ m : Measure (E3 × E3), IsProbabilityMeasure m → (∀ᵐ x ∂m, x ∈ T.Sigma P.sf) →
        |∫ x, g x ∂m| ≤ G := fun m _ hm => by
      simpa using norm_integral_le_of_norm_le_const (μ := m) (f := g) (hm.mono hg.bdd)
    have k1 := (abs_sub _ _).trans (add_le_add (k m hm hmS) (k _ hprob hae))
    have k2 : 2 * G * 1 ≤ 2 * G * ρ := mul_le_mul_of_nonneg_left hρ1.le (by positivity)
    have k3 : 0 ≤ (C * (2 * G * cr⁻¹) + G * C + 4 * G * Cm) * ρ := by positivity
    linarith

/-! ## Continuous functions -/

/-- A periodic function continuous on `Σ_♭` is uniformly continuous on `Σ_♭`. -/
private lemma unifCont_sigma {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
    {f : E3 × E3 → ℝ} (hf : ContinuousOn f (T.Sigma s)) (hper : ∀ v x, f (tshift v x) = f x)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s, dist x y < δ →
      |f x - f y| < ε := by
  obtain ⟨⟨K, -, hK, hcov⟩, -⟩ := sigma_compact hg h0 hs
  have hK' : IsCompact (cthickening 1 K ∩ T.Sigma s) :=
    hK.cthickening.inter_right (hg.isClosed_sigma hs)
  have huc := hK'.uniformContinuousOn_of_continuous (hf.mono inter_subset_right)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x hx y hy hd => ?_⟩
  obtain ⟨v, hv⟩ := hcov x hx
  have e : dist (tshift v x) (tshift v y) = dist x y := (isometry_tshift v).dist_eq x y
  have := h (tshift v x) ⟨self_subset_cthickening _ hv, hg.sigma_tshift hs hx⟩ (tshift v y)
    ⟨mem_cthickening_of_dist_le _ _ 1 _ hv (by
      rw [dist_comm, e]; exact (hd.trans_le (min_le_right _ _)).le), hg.sigma_tshift hs hy⟩
    (by rw [e]; exact hd.trans_le (min_le_left _ _))
  rwa [hper, hper, Real.dist_eq] at this

/-- Periodic functions continuous on `Σ_♭` are uniform limits of periodic Lipschitz functions. -/
private lemma exists_lipschitz_approx {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) {f : E3 × E3 → ℝ} (hf : ContinuousOn f (T.Sigma s))
    (hper : ∀ v x, f (tshift v x) = f x) {G : ℝ} (hG : ∀ x ∈ T.Sigma s, |f x| ≤ G)
    (hne : (T.Sigma s).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : E3 × E3 → ℝ) (F : ℝ), Continuous k ∧ HolderOn (T.Sigma s) 1 F k ∧
      ∀ x ∈ T.Sigma s, |f x - k x| ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := unifCont_sigma hg h0 hs hf hper hε
  have hG0 : 0 ≤ G := let ⟨x, hx⟩ := hne; (abs_nonneg _).trans (hG x hx)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * G / δ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hL := infConv_lipschitz (S := T.Sigma s) (g := f) hne hG hc0
  refine ⟨infConv (T.Sigma s) c f, max G c, ?_, ⟨fun v x => ?_, fun x hx => ?_,
    fun x _ y _ => ?_⟩, fun x hx => ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ hc0]; exact hL x y
  · exact infConv_periodic (fun v x hx => hg.sigma_tshift hs hx) hper v x
  · exact (abs_infConv_le hG hc0 hx).trans (le_max_left _ _)
  · rw [Real.rpow_one, ← dist_eq_norm]
    exact (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · have h1 := infConv_le hG hc0 hx
    rw [abs_of_nonneg (sub_nonneg.2 h1), sub_le_comm]
    have : Nonempty (T.Sigma s) := ⟨⟨x, hx⟩⟩
    refine le_ciInf fun y => ?_
    rcases lt_or_ge (dist x y) δ with hd | hd
    · have a1 := (abs_lt.1 (hu x hx y y.2 hd)).2
      have a2 := mul_nonneg hc0 (dist_nonneg (x := x) (y := (y : E3 × E3)))
      linarith
    · have a1 := mul_le_mul_of_nonneg_left hd hc0
      have a2 : c * δ = 2 * G := by rw [hc]; field_simp
      linarith [(abs_le.1 (hG x hx)).2, (abs_le.1 (hG y y.2)).1]

/-- Paper `lem:CLT-equi` (second statement) for functions continuous on `Σ_♭`. -/
private lemma Setup.equi_contOn (h : T.Setup P w k₀ C₀ B Nc) {G : ℝ} {f : E3 × E3 → ℝ}
    (hfm : Measurable f) (hper : ∀ v x, f (tshift v x) = f x)
    (hG : ∀ x ∈ T.Sigma P.sf, |f x| ≤ G) (hf : ContinuousOn f (T.Sigma P.sf)) (r : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ ν ∈ T.cls P w B Nc r, ∀ n ≥ N,
      |∫ x, f ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, f x ∂(T.muFlat P.sf)| ≤ ε := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  obtain ⟨k, F, hk, hkF, hfk⟩ := exists_lipschitz_approx hsep P.sf_pos hs hf hper hG hae.exists
    (by positivity : 0 < ε / 3)
  obtain ⟨C, hC, θ, hθ, hθ1, hH⟩ := h.equi_holder one_pos le_rfl
  have hlim : Tendsto (fun n : ℕ => C * F * θ ^ ((n : ℝ) - r * Nc)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).const_mul
      (C * F * θ ^ (-((r : ℝ) * Nc)))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [mul_assoc, ← Real.rpow_natCast θ n, ← Real.rpow_add hθ]
    congr 2; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_const (by positivity : 0 < ε / 3))
  refine ⟨N, fun ν hν n hn => ?_⟩
  have a1 := (hH k F hk.measurable hkF r ν hν n).trans (hN n hn)
  obtain ⟨m, hm, hmS, hmf⟩ := h.push hν n
  rw [hmf f hfm]
  rw [hmf k hk.measurable] at a1
  have key : ∀ m : Measure (E3 × E3), IsProbabilityMeasure m → (∀ᵐ x ∂m, x ∈ T.Sigma P.sf) →
      |∫ x, f x ∂m - ∫ x, k x ∂m| ≤ ε / 3 := fun m _ hm => by
    rw [← integral_sub (Integrable.of_bound hfm.aestronglyMeasurable G (hm.mono hG))
      (Integrable.of_bound hk.measurable.aestronglyMeasurable F (hm.mono hkF.bound))]
    simpa using norm_integral_le_of_norm_le_const (μ := m) (f := fun x => f x - k x)
      (hm.mono hfk)
  have a2 := abs_le.1 (key m hm hmS)
  have a3 := abs_le.1 (key _ hprob hae)
  have a4 := abs_le.1 a1
  rw [abs_le]
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **Paper `lem:CLT-equi`** (second statement) -/
theorem Setup.equi_cont (h : T.Setup P w k₀ C₀ B Nc) {G : ℝ} {g : E3 × E3 → ℝ} {S : Set (E3 × E3)}
    (hg : Measurable g) (hper : ∀ v x, g (tshift v x) = g x) (hG : ∀ x ∈ T.Sigma P.sf, |g x| ≤ G)
    (hS : IsClosed S) (hSper : IsPeriodic S) (hS0 : T.muFlat P.sf S = 0)
    (hc : ∀ x ∈ T.Sigma P.sf \ S, ContinuousWithinAt g (T.Sigma P.sf) x) (r : ℕ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ ν ∈ T.cls P w B Nc r, ∀ n ≥ N,
      |∫ x, g ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, g x ∂(T.muFlat P.sf)| ≤ ε := by
  intro ε hε
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  obtain ⟨x₀, hx₀⟩ : (T.Sigma P.sf).Nonempty := hae.exists
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x₀ hx₀)
  -- a larger set, which is not empty
  obtain ⟨S', hS'⟩ : ∃ S', S' = S ∪ T.SingS P.sf := ⟨_, rfl⟩
  have hSc : IsClosed S' := hS' ▸ hS.union (singS_closed hT hsep h0 hs)
  have hSp : IsPeriodic S' := fun v x => by
    rw [hS', mem_union, mem_union, hSper v x, singS_periodic hT hsep h0 hs v x]
  have hSn : S'.Nonempty := by
    obtain ⟨z, hz, -⟩ := exists_sing_near hT hsep h0 hs hx₀
    exact ⟨z, hS' ▸ Or.inr (Or.inl hz)⟩
  have hSz : T.muFlat P.sf S' = 0 := by
    rw [hS']; exact measure_union_null hS0 (muFlat_singS hT hsep h0 hs)
  -- the choice of `ρ`
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ > 0, 2 * G *
      ∫ x, (1 - cut S' ρ x) ∂(T.muFlat P.sf) ≤ ε / 3 := by
    have h1 := tendsto_measure_cthickening_of_isClosed (μ := T.muFlat P.sf) (s := S')
      ⟨1, one_pos, measure_ne_top _ _⟩ hSc
    rw [hSz] at h1
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_le_const
      (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / (3 * (2 * G + 1)))))
    refine ⟨η / 4, by positivity, ?_⟩
    have h3 := h2 (y := 2 * (η / 4)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have h4 : ∫ x, (1 - cut S' (η / 4) x) ∂(T.muFlat P.sf) ≤ ε / (3 * (2 * G + 1)) := by
      refine (integral_one_sub_cut h.adm.measurableSet_sigma hae (by positivity)).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans h3))
      rintro x ⟨-, hx⟩
      obtain ⟨y, hy, he⟩ := hSc.exists_infDist_eq_dist hSn x
      exact mem_cthickening_of_dist_le x y _ _ hy (he ▸ hx)
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the function `g χ_ρ` is continuous on `Σ_♭`
  have hcont : ContinuousOn (fun x => g x * cut S' ρ x) (T.Sigma P.sf) := by
    intro x hx
    by_cases hxS : x ∈ S'
    · have h1 : (fun x => g x * cut S' ρ x) =ᶠ[𝓝[T.Sigma P.sf] x] fun _ => 0 := by
        have h2 : ∀ᶠ y in 𝓝 x, infDist y S' < ρ :=
          (continuous_infDist_pt S').continuousAt.eventually_lt_const
            (by simpa only [infDist_zero_of_mem hxS] using hρ)
        filter_upwards [nhdsWithin_le_nhds h2] with y hy
        rw [cut_eq_zero hρ hy.le, mul_zero]
      exact continuousWithinAt_const.congr_of_eventuallyEq h1
        (by rw [cut_eq_zero hρ ((infDist_zero_of_mem hxS).trans_le hρ.le), mul_zero])
    · exact (hc x ⟨hx, fun h' => hxS (hS' ▸ Or.inl h')⟩).mul
        continuous_cut.continuousWithinAt
  have hgc : Measurable fun x => g x * cut S' ρ x := hg.mul continuous_cut.measurable
  obtain ⟨N₁, hN₁⟩ := h.equi_contOn (G := G) hgc
    (fun v x => by simp only [hper, cut_tshift hSp]) (fun x hx => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) abs_cut_le).trans (hG x hx)) hcont r
    (by positivity : 0 < ε / 3)
  obtain ⟨N₂, hN₂⟩ := h.equi_contOn (G := 1) (f := cut S' ρ) continuous_cut.measurable
    (fun v x => cut_tshift hSp v) (fun x _ => abs_cut_le) continuous_cut.continuousOn r
    (by positivity : 0 < ε / (3 * (G + 1)))
  refine ⟨max N₁ N₂, fun ν hν n hn => ?_⟩
  have a1 := hN₁ ν hν n ((le_max_left _ _).trans hn)
  have a2 := hN₂ ν hν n ((le_max_right _ _).trans hn)
  obtain ⟨m, hm, hmS, hmf⟩ := h.push hν n
  rw [hmf _ hgc] at a1
  rw [hmf _ continuous_cut.measurable] at a2
  rw [hmf g hg]
  refine (compare_cut (S := S') (ρ := ρ) hmS hae hg hG hG0).trans ?_
  have a3 : G * (ε / (3 * (G + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 hG0
  linarith

end Table

end Billiard3D
