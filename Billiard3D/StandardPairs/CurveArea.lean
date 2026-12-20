module

public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.TypeStar

/-!
# Length and change of variables on Lipschitz curves

Tools for the normal of `∂D` (file `BoundaryNormal`), not in Mathlib: for a Lipschitz curve
`σ : ℝ → V`, with `V = ℝ²` or `V = ℝ`,

* `reg σ`: the regular points; the image of the other points is `ℋ¹`-null
  (`hausdorff_image_crit`);
* `exists_pieces`: `reg σ` is a countable disjoint union of Borel sets on which `σ` has a left
  inverse, which is the restriction of a Lipschitz function;
* `hausdorff_image_eq_lintegral`, `lintegral_image_curve`: `ℋ¹(σ(E)) = ∫_E ‖σ'‖` and
  `∫_{σ(E)} f dℋ¹ = ∫_E f(σ) ‖σ'‖` if `σ` is injective on `E`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Function

noncomputable section

namespace Billiard3D

/-! ## Derivatives along subsets of the line -/

/-- Almost every point of a subset of `ℝ` is an accumulation point of it. -/
lemma ae_accPt (S : Set ℝ) : ∀ᵐ t, t ∈ S → AccPt t (𝓟 S) := by
  have h := (countable_setOfPred_isolated_right_within (s := S)).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with t ht htS
  simp only [not_and] at ht
  rw [accPt_principal_iff_nhdsWithin]
  have h2 : NeBot (𝓝[S ∩ Ioi t] t) := ⟨ht htS⟩
  exact h2.mono (nhdsWithin_mono _ fun y hy => ⟨hy.1, (ne_of_gt hy.2 : y ≠ t)⟩)

section Curves

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two functions that agree on `S` have the same derivative at its accumulation points. -/
lemma deriv_eq_of_eqOn {f g : ℝ → V} {a b : V} {S : Set ℝ} {t : ℝ} (hS : AccPt t (𝓟 S))
    (htS : t ∈ S) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (h : EqOn f g S) : a = b :=
  hS.uniqueDiffWithinAt.eq_deriv _ hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr h (h htS))

lemma disjoint_image_of_injOn {α β : Type*} {f : α → β} {E F F' : Set α} (h : InjOn f E)
    (hF : F ⊆ E) (hF' : F' ⊆ E) (hd : Disjoint F F') : Disjoint (f '' F) (f '' F') := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact disjoint_left.1 hd hx (h (hF hx) (hF' hy) hxy.symm ▸ hy)

/-- The regular points of a curve. -/
def reg (σ : ℝ → V) : Set ℝ := {t | DifferentiableAt ℝ σ t ∧ deriv σ t ≠ 0}

/-- If `σ` is close to the linear map `t ↦ t a` on `F`, its derivative is close to `a`. -/
lemma ae_norm_deriv_sub_le {σ : ℝ → V} {A : ℝ →L[ℝ] V} {F : Set ℝ} {ε : ℝ≥0}
    (h : ApproximatesLinearOn σ A F ε) :
    ∀ᵐ t, t ∈ F → DifferentiableAt ℝ σ t → ‖deriv σ t - A 1‖ ≤ ε := by
  filter_upwards [ae_accPt F] with t ht htF hd
  have hne : NeBot (𝓝[F \ {t}] t) := accPt_principal_iff_nhdsWithin.1 (ht htF)
  have h1 : Tendsto (slope σ t) (𝓝[F \ {t}] t) (𝓝 (deriv σ t)) :=
    hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivAt.hasDerivWithinAt
  refine le_of_tendsto (h1.sub_const (A 1)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyt : y - t ≠ 0 := sub_ne_zero.2 hy.2
  have h2 := h y hy.1 t htF
  have h3 : slope σ t y - A 1 = (y - t)⁻¹ • (σ y - σ t - A (y - t)) := by
    have : A (y - t) = (y - t) • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, smul_sub _ (σ y - σ t), smul_smul, inv_mul_cancel₀ hyt, one_smul, slope_def_module]
  rw [h3, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hyt), mul_comm]
  exact h2

/-- If `σ` is `ε`-close to `t ↦ t a` on `F`, then `‖σ x - σ y‖ ≥ (‖a‖ - ε) |x - y|`. -/
lemma approx_lower {σ : ℝ → V} {A : ℝ →L[ℝ] V} {F : Set ℝ} {ε : ℝ≥0}
    (h : ApproximatesLinearOn σ A F ε) {x y : ℝ} (hx : x ∈ F) (hy : y ∈ F) :
    (‖A 1‖ - ε) * |x - y| ≤ ‖σ x - σ y‖ := by
  have h2 := h x hx y hy
  have : A (x - y) = (x - y) • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h3 : ‖A (x - y)‖ = |x - y| * ‖A 1‖ := by rw [this, norm_smul, Real.norm_eq_abs]
  have h4 := norm_sub_norm_le (A (x - y)) (σ x - σ y)
  rw [norm_sub_rev (A (x - y))] at h4
  rw [Real.norm_eq_abs] at h2
  linarith

omit [NormedSpace ℝ V] in
/-- A left inverse on `F`, Lipschitz on the whole space. -/
lemma exists_leftInv {σ : ℝ → V} {F : Set ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ F, ∀ y ∈ F, c * |x - y| ≤ ‖σ x - σ y‖) :
    ∃ p : V → ℝ, LipschitzWith (Real.toNNReal c⁻¹) p ∧ ∀ t ∈ F, p (σ t) = t := by
  have hinj : InjOn σ F := fun x hx y hy hxy => by
    have := h x hx y hy
    rw [hxy, sub_self, norm_zero] at this
    have h2 : |x - y| ≤ 0 := nonpos_of_mul_nonpos_right this hc
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have hL : LipschitzOnWith (Real.toNNReal c⁻¹) (Function.invFunOn σ F) (σ '' F) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, Real.dist_eq, dist_eq_norm,
      Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact h x hx y hy
  obtain ⟨p, hp, he⟩ := hL.extend_real
  exact ⟨p, hp, fun t ht => (he (mem_image_of_mem σ ht)).symm.trans (hinj.leftInvOn_invFunOn ht)⟩

variable [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

lemma measurableSet_reg (σ : ℝ → V) : MeasurableSet (reg σ) :=
  (measurableSet_of_differentiableAt ℝ σ).inter
    ((measurable_deriv σ) (measurableSet_singleton 0).compl)

/-- The regular points of a curve are a countable disjoint union of Borel sets on which the curve
has a Lipschitz left inverse. -/
lemma exists_pieces (σ : ℝ → V) : ∃ (P : ℕ → Set ℝ) (p : ℕ → V → ℝ),
    (∀ m, MeasurableSet (P m)) ∧ Pairwise (Disjoint on P) ∧ (⋃ m, P m) = reg σ ∧
    (∀ m, ∃ K, LipschitzWith K (p m)) ∧ ∀ m, ∀ t ∈ P m, p m (σ t) = t := by
  classical
  obtain ⟨T, A, h1, h2, h3, h4, h5⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    σ (reg σ) (fun t => fderiv ℝ σ t) (fun t ht => ht.1.hasFDerivAt.hasFDerivWithinAt)
    (fun A => if A 1 = 0 then 1 else ‖A 1‖₊ / 2) (fun A => by
      split_ifs with h
      · exact one_ne_zero
      · exact div_ne_zero (nnNorm_ne_zero_iff.2 h) two_ne_zero)
  have key : ∀ m, ∃ p : V → ℝ, (∃ K, LipschitzWith K p) ∧ ∀ t ∈ reg σ ∩ T m, p (σ t) = t := by
    intro m
    rcases (reg σ).eq_empty_or_nonempty with he | hne
    · exact ⟨fun _ => 0, ⟨0, LipschitzWith.const 0⟩, fun t ht => by simp [he] at ht⟩
    · obtain ⟨y, hy, hA⟩ := h5 hne m
      have hA1 : A m 1 ≠ 0 := by rw [hA, fderiv_apply_one_eq_deriv]; exact hy.2
      have h6 := h4 m
      rw [ite_eq_right hA1] at h6
      obtain ⟨p, hp, hpe⟩ := exists_leftInv (F := reg σ ∩ T m) (c := ‖A m 1‖ / 2)
        (half_pos (norm_pos_iff.2 hA1)) fun x hx y hy => by
          have := approx_lower h6 hx hy
          rw [NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, sub_half] at this
          exact this
      exact ⟨p, ⟨_, hp⟩, hpe⟩
  choose p hp hpe using key
  refine ⟨fun m => reg σ ∩ T m, p, fun m => (measurableSet_reg σ).inter (h2 m),
    fun i j hij => (h1 hij).mono inter_subset_right inter_subset_right, ?_, hp, hpe⟩
  rw [← inter_iUnion, inter_eq_left.2 h3]

/-- The image of the set of the critical points of a Lipschitz curve is `ℋ¹`-null. -/
lemma hausdorff_image_crit [FiniteDimensional ℝ V] {σ : ℝ → V} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) : μH[1] (σ '' (reg σ)ᶜ) = 0 := by
  -- points of non differentiability
  have hN : μH[1] (σ '' {t | ¬ DifferentiableAt ℝ σ t}) = 0 := by
    have h := hσ.hausdorffMeasure_image_le zero_le_one {t | ¬ DifferentiableAt ℝ σ t}
    rw [hausdorffMeasure_real, ae_iff.1 hσ.ae_differentiableAt_real, mul_zero] at h
    exact le_antisymm h bot_le
  -- points of zero derivative, in a bounded set
  have hZ : ∀ R : ℕ, μH[1] (σ '' ({t | DifferentiableAt ℝ σ t ∧ deriv σ t = 0} ∩
      Icc (-R : ℝ) R)) = 0 := by
    intro R
    set S := {t | DifferentiableAt ℝ σ t ∧ deriv σ t = 0} ∩ Icc (-R : ℝ) R with hS
    have hSm : MeasurableSet S := ((measurableSet_of_differentiableAt ℝ σ).inter
      ((measurable_deriv σ) (measurableSet_singleton 0))).inter measurableSet_Icc
    have hSv : volume S ≠ ∞ := ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have key : ∀ ε : ℝ≥0, ε ≠ 0 → μH[1] (σ '' S) ≤ ε * volume S := by
      intro ε hε
      obtain ⟨T, A, h1, h2, h3, h4, h5⟩ :=
        exists_partition_approximatesLinearOn_of_hasFDerivWithinAt σ S (fun t => fderiv ℝ σ t)
        (fun t ht => ht.1.1.hasFDerivAt.hasFDerivWithinAt) (fun _ => ε) (fun _ => hε)
      have hA : ∀ m, S.Nonempty → A m = 0 := fun m hne => by
        obtain ⟨y, hy, hA⟩ := h5 hne m
        ext
        rw [hA, fderiv_apply_one_eq_deriv]
        simpa using hy.1.2
      have hle : ∀ m, μH[1] (σ '' (S ∩ T m)) ≤ ε * volume (S ∩ T m) := by
        intro m
        rcases S.eq_empty_or_nonempty with he | hne
        · simp [he]
        · have h6 := h4 m
          rw [hA m hne] at h6
          have h7 : LipschitzOnWith ε σ (S ∩ T m) := by
            have := ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.1 h6
            simpa using this
          have h8 := h7.hausdorffMeasure_image_le (d := 1) zero_le_one
          rwa [hausdorffMeasure_real, ENNReal.rpow_one] at h8
      calc μH[1] (σ '' S) = μH[1] (⋃ m, σ '' (S ∩ T m)) := by
            rw [← image_iUnion, ← inter_iUnion, inter_eq_left.2 h3]
        _ ≤ ∑' m, μH[1] (σ '' (S ∩ T m)) := measure_iUnion_le _
        _ ≤ ∑' m, ε * volume (S ∩ T m) := tsum_le_tsum hle
        _ = ε * volume (⋃ m, S ∩ T m) := by
            rw [ENNReal.tsum_mul_left, measure_iUnion
              (fun i j hij => (h1 hij).mono inter_subset_right inter_subset_right)
              fun m => hSm.inter (h2 m)]
        _ = ε * volume S := by rw [← inter_iUnion, inter_eq_left.2 h3]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
    rw [zero_add]
    obtain ⟨ε, hε, hε'⟩ := ENNReal.exists_nnreal_pos_mul_lt hSv (ENNReal.coe_ne_zero.2 hη.ne')
    exact (key ε hε.ne').trans hε'.le
  refine measure_mono_null (t := σ '' {t | ¬ DifferentiableAt ℝ σ t} ∪ ⋃ R : ℕ,
    σ '' ({t | DifferentiableAt ℝ σ t ∧ deriv σ t = 0} ∩ Icc (-R : ℝ) R)) ?_
    (measure_union_null hN (measure_iUnion_null hZ))
  rintro _ ⟨t, ht, rfl⟩
  by_cases hd : DifferentiableAt ℝ σ t
  · right
    obtain ⟨R, hR⟩ := exists_nat_ge |t|
    refine mem_iUnion.2 ⟨R, mem_image_of_mem σ ⟨⟨hd, ?_⟩, abs_le.1 hR⟩⟩
    by_contra h0
    exact ht ⟨hd, h0⟩
  · exact Or.inl (mem_image_of_mem σ hd)

/-- The length of an injective arc: `ℋ¹(σ(E)) = ∫_E ‖σ'‖`. -/
theorem hausdorff_image_eq_lintegral {σ : ℝ → V} {K : ℝ≥0} (hσ : LipschitzWith K σ) {E : Set ℝ}
    (hE : MeasurableSet E) (hd : ∀ t ∈ E, DifferentiableAt ℝ σ t) (hinj : InjOn σ E) :
    μH[1] (σ '' E) = ∫⁻ t in E, ‖deriv σ t‖ₑ := by
  have himg : ∀ {F : Set ℝ}, MeasurableSet F → F ⊆ E → MeasurableSet (σ '' F) := fun hF hFE =>
    hF.image_of_continuousOn_injOn hσ.continuous.continuousOn (hinj.mono hFE)
  -- sets of finite measure
  have main : ∀ F ⊆ E, MeasurableSet F → volume F ≠ ∞ →
      μH[1] (σ '' F) = ∫⁻ t in F, ‖deriv σ t‖ₑ := by
    intro F hFE hF hFv
    have key : ∀ ε : ℝ≥0, ε ≠ 0 →
        μH[1] (σ '' F) ≤ (∫⁻ t in F, ‖deriv σ t‖ₑ) + 2 * (ε * volume F) ∧
        (∫⁻ t in F, ‖deriv σ t‖ₑ) ≤ μH[1] (σ '' F) + 2 * (ε * volume F) := by
      intro ε hε
      obtain ⟨T, A, h1, h2, h3, h4, -⟩ :=
        exists_partition_approximatesLinearOn_of_hasFDerivWithinAt σ F (fun t => fderiv ℝ σ t)
        (fun t ht => (hd t (hFE ht)).hasFDerivAt.hasFDerivWithinAt) (fun _ => ε) (fun _ => hε)
      have hFT : ⋃ m, F ∩ T m = F := by rw [← inter_iUnion, inter_eq_left.2 h3]
      have hdisj : Pairwise (Disjoint on fun m => F ∩ T m) := fun i j hij =>
        (h1 hij).mono inter_subset_right inter_subset_right
      have hm : ∀ m, MeasurableSet (F ∩ T m) := fun m => hF.inter (h2 m)
      have hdisj' : Pairwise (Disjoint on fun m => σ '' (F ∩ T m)) := fun i j hij =>
        disjoint_image_of_injOn hinj (inter_subset_left.trans hFE)
          (inter_subset_left.trans hFE) (hdisj hij)
      have e1 : μH[1] (σ '' F) = ∑' m, μH[1] (σ '' (F ∩ T m)) := by
        conv_lhs => rw [← hFT, image_iUnion]
        exact measure_iUnion hdisj' fun m => himg (hm m) (inter_subset_left.trans hFE)
      have e2 : ∫⁻ t in F, ‖deriv σ t‖ₑ = ∑' m, ∫⁻ t in F ∩ T m, ‖deriv σ t‖ₑ := by
        conv_lhs => rw [← hFT]
        exact lintegral_iUnion hm hdisj _
      have e3 : volume F = ∑' m, volume (F ∩ T m) := by
        conv_lhs => rw [← hFT]
        exact measure_iUnion hdisj hm
      -- the estimates on one piece
      have a1 : ∀ m, μH[1] (σ '' (F ∩ T m)) ≤ (‖A m 1‖ₑ + ε) * volume (F ∩ T m) := fun m => by
        have hL : LipschitzOnWith (‖A m 1‖₊ + ε) σ (F ∩ T m) := by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          have k1 := h4 m x hx y hy
          have k2 : A m (x - y) = (x - y) • A m 1 := by rw [← map_smul, smul_eq_mul, mul_one]
          have k3 := norm_sub_norm_le (σ x - σ y) (A m (x - y))
          rw [k2, norm_smul] at k3
          rw [k2] at k1
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, coe_nnNorm]
          linarith
        have := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
        rwa [hausdorffMeasure_real, ENNReal.rpow_one, ENNReal.coe_add] at this
      have a2 : ∀ m, ‖A m 1‖ₑ * volume (F ∩ T m) ≤
          μH[1] (σ '' (F ∩ T m)) + ε * volume (F ∩ T m) := fun m => by
        rcases le_or_gt ‖A m 1‖₊ ε with hle | hlt
        · refine le_trans ?_ le_add_self
          gcongr
          exact ENNReal.coe_le_coe.2 hle
        · have hc : 0 < ‖A m 1‖ - ε := sub_pos.2 hlt
          obtain ⟨p, hp, hpe⟩ := exists_leftInv (F := F ∩ T m) hc fun x hx y hy =>
            approx_lower (h4 m) hx hy
          have k1 : volume (F ∩ T m) ≤
              ENNReal.ofReal (‖A m 1‖ - ε)⁻¹ * μH[1] (σ '' (F ∩ T m)) := by
            have k2 := hp.hausdorffMeasure_image_le zero_le_one (σ '' (F ∩ T m))
            rw [hausdorffMeasure_real, ENNReal.rpow_one] at k2
            refine le_trans (measure_mono ?_) k2
            intro t ht
            exact ⟨σ t, mem_image_of_mem σ ht, hpe t ht⟩
          have k3 : ‖A m 1‖ₑ = ENNReal.ofReal (‖A m 1‖ - ε) + ε := by
            rw [← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add hc.le ε.coe_nonneg,
              sub_add_cancel, ofReal_norm]
          rw [k3, add_mul]
          gcongr
          calc ENNReal.ofReal (‖A m 1‖ - ε) * volume (F ∩ T m)
              ≤ ENNReal.ofReal (‖A m 1‖ - ε) *
                (ENNReal.ofReal (‖A m 1‖ - ε)⁻¹ * μH[1] (σ '' (F ∩ T m))) := by gcongr
            _ = μH[1] (σ '' (F ∩ T m)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
                ENNReal.ofReal_one, one_mul]
      have a3 : ∀ m, ∀ᵐ t, t ∈ F ∩ T m → ‖deriv σ t - A m 1‖ ≤ ε := fun m => by
        filter_upwards [ae_norm_deriv_sub_le (h4 m)] with t ht htF
        exact ht htF (hd t (hFE htF.1))
      have a4 : ∀ m, ∫⁻ t in F ∩ T m, ‖deriv σ t‖ₑ ≤ (‖A m 1‖ₑ + ε) * volume (F ∩ T m) :=
        fun m => by
        rw [← setLIntegral_const]
        refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
        filter_upwards [a3 m] with t ht htF
        have k := norm_sub_norm_le (deriv σ t) (A m 1)
        have : ‖deriv σ t‖₊ ≤ ‖A m 1‖₊ + ε := by
          rw [← NNReal.coe_le_coe]; push_cast; linarith [ht htF]
        exact (ENNReal.coe_le_coe.2 this).trans_eq (ENNReal.coe_add _ _)
      have a5 : ∀ m, ‖A m 1‖ₑ * volume (F ∩ T m) ≤
          (∫⁻ t in F ∩ T m, ‖deriv σ t‖ₑ) + ε * volume (F ∩ T m) := fun m => by
        rw [← setLIntegral_const, ← setLIntegral_const,
          ← lintegral_add_right _ measurable_const]
        refine setLIntegral_mono_ae
          ((measurable_deriv σ).eNorm.add measurable_const).aemeasurable ?_
        filter_upwards [a3 m] with t ht htF
        have k := norm_sub_norm_le (A m 1) (deriv σ t)
        rw [norm_sub_rev] at k
        have : ‖A m 1‖₊ ≤ ‖deriv σ t‖₊ + ε := by
          rw [← NNReal.coe_le_coe]; push_cast; linarith [ht htF]
        exact (ENNReal.coe_le_coe.2 this).trans_eq (ENNReal.coe_add _ _)
      rw [e1, e2, e3, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add,
        ← tsum_add]
      refine ⟨tsum_le_tsum fun m => ?_, tsum_le_tsum fun m => ?_⟩
      · refine (a1 m).trans ?_
        rw [add_mul, two_mul, ← add_assoc]
        gcongr
        exact a5 m
      · refine (a4 m).trans ?_
        rw [add_mul, two_mul, ← add_assoc]
        gcongr
        exact a2 m
    have small : ∀ η : ℝ≥0, 0 < η → ∃ ε : ℝ≥0, ε ≠ 0 ∧ 2 * (ε * volume F) ≤ η := by
      intro η hη
      obtain ⟨ε, hε, hε'⟩ := ENNReal.exists_nnreal_pos_mul_lt hFv
        (ENNReal.coe_ne_zero.2 (half_pos hη).ne')
      refine ⟨ε, hε.ne', ?_⟩
      calc 2 * (ε * volume F) ≤ 2 * ((η / 2 : ℝ≥0) : ℝ≥0∞) := by gcongr
        _ = η := by exact_mod_cast mul_div_cancel₀ η two_ne_zero
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
      (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
    · obtain ⟨ε, hε, hε'⟩ := small η hη
      exact (key ε hε).1.trans (by gcongr)
    · obtain ⟨ε, hε, hε'⟩ := small η hη
      exact (key ε hε).2.trans (by gcongr)
  -- the general case
  set I : ℤ → Set ℝ := fun m => Ioc (m : ℝ) (m + 1) with hI
  have hIu : ⋃ m, E ∩ I m = E := by
    rw [← inter_iUnion, iUnion_Ioc_intCast, inter_univ]
  have hdisj : Pairwise (Disjoint on fun m => E ∩ I m) := fun i j hij =>
    (pairwise_disjoint_Ioc_intCast ℝ hij).mono inter_subset_right inter_subset_right
  have hm : ∀ m, MeasurableSet (E ∩ I m) := fun m => hE.inter measurableSet_Ioc
  conv_lhs => rw [← hIu, image_iUnion]
  conv_rhs => rw [← hIu]
  rw [lintegral_iUnion hm hdisj, measure_iUnion (fun i j hij =>
    disjoint_image_of_injOn hinj inter_subset_left inter_subset_left (hdisj hij))
    fun m => himg (hm m) inter_subset_left]
  refine tsum_congr fun m => main _ inter_subset_left (hm m) ?_
  exact ((measure_mono inter_subset_right).trans_lt (by
    rw [hI, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne

/-- Change of variables on an injective arc: `∫_{σ(E)} f dℋ¹ = ∫_E f(σ(t)) ‖σ'(t)‖ dt`. -/
theorem lintegral_image_curve {σ : ℝ → V} {K : ℝ≥0} (hσ : LipschitzWith K σ) {E : Set ℝ}
    (hE : MeasurableSet E) (hd : ∀ t ∈ E, DifferentiableAt ℝ σ t) (hinj : InjOn σ E)
    {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in σ '' E, f x ∂μH[1] = ∫⁻ t in E, f (σ t) * ‖deriv σ t‖ₑ := by
  have hm : Measurable fun t => ‖deriv σ t‖ₑ := (measurable_deriv σ).eNorm
  have e : (μH[1] : Measure V).restrict (σ '' E) =
      Measure.map σ ((volume.restrict E).withDensity fun t => ‖deriv σ t‖ₑ) := by
    ext B hB
    have hB' : MeasurableSet (σ ⁻¹' B) := hσ.continuous.measurable hB
    rw [Measure.restrict_apply hB, Measure.map_apply hσ.continuous.measurable hB,
      withDensity_apply _ hB', Measure.restrict_restrict hB', inter_comm B, ← image_inter_preimage,
      inter_comm E]
    exact hausdorff_image_eq_lintegral hσ (hB'.inter hE) (fun t ht => hd t ht.2)
      (hinj.mono inter_subset_right)
  rw [e, lintegral_map hf hσ.continuous.measurable,
    show (fun t => f (σ t)) = f ∘ σ from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hm (hf.comp hσ.continuous.measurable)]
  exact lintegral_congr fun t => mul_comm _ _

end Curves

end Billiard3D

end
