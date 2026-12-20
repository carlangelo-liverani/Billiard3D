module

public import Billiard3D.StandardPairs.BoundaryNormal
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The image of a plane curve under a `𝒞¹` injective map

`lintegral_image_normal`: if `f` is `𝒞¹` and injective on the open set `s ⊂ ℝ²`, and `A ⊂ s` is a Borel
subset of a countable union of Lipschitz curves, with unit normal `n` (`IsUnitNormal`) and unit
tangent `t̂ = n^⊥`, then, for `g ≥ 0`,

`∫_{f(A)} g dℋ¹ = ∫_A g(f(x)) ‖Df(x) t̂(x)‖ dℋ¹`.

This is the change of variables behind Paper `eq:curve-weight`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Function

noncomputable section

namespace Billiard3D

/-- A set at whose points `f` is `𝒞¹` is covered by countably many open sets on which `f` coincides with
a Lipschitz map of the plane. -/
lemma exists_lipschitz_cover {f : E2 → E2} {s : Set E2}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ (U : ℕ → Set E2) (G : ℕ → E2 → E2), (∀ j, IsOpen (U j)) ∧
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (G j)) ∧ (∀ j, EqOn f (G j) (U j)) ∧ s ⊆ ⋃ j, U j := by
  have key : ∀ x ∈ s, ∃ (U : Set E2) (G : E2 → E2), IsOpen U ∧ x ∈ U ∧
      (∃ K : ℝ≥0, LipschitzWith K G) ∧ EqOn f G U := by
    intro x hx
    obtain ⟨K, t, ht, hL⟩ := (hf x hx).exists_lipschitzOnWith
    obtain ⟨G, hG, hfG⟩ := hL.extend_finite_dimension
    obtain ⟨U, hUt, hU, hxU⟩ := mem_nhds_iff.1 ht
    exact ⟨U, G, hU, hxU, ⟨_, hG⟩, hfG.mono hUt⟩
  choose! U G h1 h2 h3 h4 using key
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := s)
    fun x hx => mem_nhdsWithin_of_mem_nhds ((h1 x hx).mem_nhds (h2 x hx))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ _ => 0, fun _ => isOpen_empty, fun _ => ⟨0, LipschitzWith.const _⟩,
      fun _ => eqOn_empty _ _, hcov.trans (by simp)⟩
  · obtain ⟨g, hg⟩ := htc.exists_eq_range hne
    have hgs : ∀ j, g j ∈ s := fun j => hts (hg ▸ mem_range_self j)
    refine ⟨fun j => U (g j), fun j => G (g j), fun j => h1 _ (hgs j), fun j => h3 _ (hgs j),
      fun j => h4 _ (hgs j), hcov.trans ?_⟩
    rw [hg, biUnion_range]

/-- The image of an `ℋ¹`-null subset of `s` is `ℋ¹`-null. -/
lemma hausdorff_image_null_of_c1 {f : E2 → E2} {s : Set E2}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) {N : Set E2} (hNs : N ⊆ s) (hN : μH[1] N = 0) :
    μH[1] (f '' N) = 0 := by
  obtain ⟨U, G, -, h2, h3, h4⟩ := exists_lipschitz_cover hf
  refine measure_mono_null (t := ⋃ j, G j '' N) ?_ (measure_iUnion_null fun j =>
    let ⟨_, hK⟩ := h2 j; hausdorff_image_null hK hN)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h4 (hNs hx))
  exact mem_iUnion.2 ⟨j, x, hx, (h3 j hj).symm⟩

/-- The change of variables for a curve (see the header). -/
theorem lintegral_image_normal {f : E2 → E2} {s : Set E2} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hinj : InjOn f s) {A : Set E2} (hA : MeasurableSet A)
    (hAs : A ⊆ s) (hc : CurveCovered A) {n : E2 → E2} (hn : IsUnitNormal A n) {g : E2 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y in f '' A, g y ∂μH[1] =
      ∫⁻ x in A, g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ ∂μH[1] := by
  classical
  obtain ⟨C⟩ := exists_curveParam hA hc
  obtain ⟨U, G, hU, hG, hfG, hcov⟩ := exists_lipschitz_cover hf
  -- disjoint pieces
  set V : ℕ → Set E2 := disjointed U with hV
  have hVm : ∀ j, MeasurableSet (V j) := MeasurableSet.disjointed fun j => (hU j).measurableSet
  have hVU : ∀ j, V j ⊆ U j := disjointed_subset U
  have hVd : Pairwise (Disjoint on V) := disjoint_disjointed U
  have hVs : s ⊆ ⋃ j, V j := by rw [hV, iUnion_disjointed]; exact hcov
  set E : ℕ × ℕ → Set ℝ := fun p => C.F p.1 ∩ C.σ p.1 ⁻¹' V p.2 with hE
  have hEm : ∀ p, MeasurableSet (E p) := fun p =>
    (C.meas p.1).inter ((C.continuous p.1).measurable (hVm p.2))
  have hσA : ∀ k, ∀ t ∈ C.F k, C.σ k t ∈ A := fun k t ht => C.sub (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
  have hEF : ∀ p, E p ⊆ C.F p.1 := fun p => inter_subset_left
  -- the pieces of `A`
  set S : ℕ × ℕ → Set E2 := fun p => C.σ p.1 '' E p with hS
  have hSA : ∀ p, S p ⊆ A := fun p => by rintro _ ⟨t, ht, rfl⟩; exact hσA _ t ht.1
  have hSm : ∀ p, MeasurableSet (S p) := fun p => C.measurableSet_image (hEm p) (hEF p)
  have hSd : Pairwise (Disjoint on S) := by
    intro p q hpq
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hut⟩
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      have hu2 : C.σ p.1 t ∈ V q.2 := by rw [← hut]; exact hu.2
      exact disjoint_left.1 (hVd h2) ht.2 hu2
    · exact disjoint_left.1 (C.disj h1) ⟨t, ht.1, rfl⟩ ⟨u, hu.1, hut⟩
  have hSu : (⋃ p, S p) = ⋃ k, C.σ k '' C.F k := by
    refine Subset.antisymm (iUnion_subset fun p => ?_) (iUnion_subset fun k => ?_)
    · exact (image_mono (hEF p)).trans (subset_iUnion (fun k => C.σ k '' C.F k) p.1)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hVs (hAs (hσA k t ht)))
      exact mem_iUnion.2 ⟨(k, j), t, ⟨ht, hj⟩, rfl⟩
  have hN : μH[1] (A \ ⋃ p, S p) = 0 := by rw [hSu]; exact C.null
  -- the maps `f ∘ σ_k` on the pieces
  have hdσ : ∀ k, ∀ t ∈ C.F k, HasDerivAt (C.σ k) (deriv (C.σ k) t) t := fun k t ht =>
    (C.sub_reg k ht).1.hasDerivAt
  have hder : ∀ p, ∀ t ∈ E p, HasDerivAt (fun t => G p.2 (C.σ p.1 t))
      (fderiv ℝ f (C.σ p.1 t) (deriv (C.σ p.1) t)) t := by
    intro p t ht
    have h1 : HasFDerivAt (G p.2) (fderiv ℝ f (C.σ p.1 t)) (C.σ p.1 t) := by
      refine (((hf _ (hAs (hσA _ t ht.1))).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [(hU p.2).mem_nhds (hVU _ ht.2)] with y hy using (hfG p.2 hy).symm
    exact h1.comp_hasDerivAt t (hdσ _ t ht.1)
  have himg : ∀ p, f '' S p = (fun t => G p.2 (C.σ p.1 t)) '' E p := fun p => by
    rw [hS, image_image]
    exact image_congr fun t ht => hfG p.2 (hVU _ ht.2)
  have hinjE : ∀ p, InjOn (fun t => G p.2 (C.σ p.1 t)) (E p) := fun p t ht u hu htu => by
    have h1 : f (C.σ p.1 t) = f (C.σ p.1 u) := by
      rw [hfG p.2 (hVU _ ht.2), hfG p.2 (hVU _ hu.2)]; exact htu
    exact C.injOn p.1 ht.1 hu.1 (hinj (hAs (hσA _ t ht.1)) (hAs (hσA _ u hu.1)) h1)
  have hLip : ∀ p : ℕ × ℕ, ∃ K : ℝ≥0, LipschitzWith K fun t => G p.2 (C.σ p.1 t) := fun p =>
    let ⟨_, h1⟩ := hG p.2; let ⟨_, h2⟩ := C.lip p.1; ⟨_, h1.comp h2⟩
  have himm : ∀ p, MeasurableSet (f '' S p) := fun p => by
    obtain ⟨K, hK⟩ := hLip p
    rw [himg p]
    exact (hEm p).image_of_continuousOn_injOn hK.continuous.continuousOn (hinjE p)
  have himd : Pairwise (Disjoint on fun p => f '' S p) := fun p q hpq =>
    disjoint_image_of_injOn hinj ((hSA p).trans hAs) ((hSA q).trans hAs) (hSd hpq)
  -- the tangent
  have htan : ∀ p, ∀ᵐ t, t ∈ E p →
      ‖fderiv ℝ f (C.σ p.1 t) (deriv (C.σ p.1) t)‖ₑ =
        ‖fderiv ℝ f (C.σ p.1 t) (rot90 (n (C.σ p.1 t)))‖ₑ * ‖deriv (C.σ p.1) t‖ₑ := by
    intro p
    obtain ⟨K, hK⟩ := C.lip p.1
    filter_upwards [hn.orthogonal _ K hK] with t ht htE
    have h1 := eq_smul_rot90 (hn.norm_eq_one _) (ht (hσA _ t htE.1))
    set c := ⟪rot90 (n (C.σ p.1 t)), deriv (C.σ p.1) t⟫
    have h2 : ‖deriv (C.σ p.1) t‖ = ‖c‖ := by
      rw [h1, norm_smul, norm_rot90, hn.norm_eq_one, mul_one]
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), h2]
    conv_lhs => rw [h1]
    rw [map_smul, norm_smul, mul_comm]
  -- the integrand on `A`, extended by `0`
  have hfm : Measurable (A.indicator fun x => g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ) := by
    have h1 : Measurable (s.piecewise f fun _ => 0) :=
      (ContinuousOn.measurable_piecewise (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
        continuousOn_const hs.measurableSet)
    have h2 : Measurable fun x => fderiv ℝ f x (rot90 (n x)) := by
      have e : (fun x => fderiv ℝ f x (rot90 (n x))) = fun x =>
          -(n x 1) • fderiv ℝ f x (EuclideanSpace.single 0 1) +
            (n x 0) • fderiv ℝ f x (EuclideanSpace.single 1 1) := by
        funext x
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        ext j; fin_cases j <;> simp [rot90]
      rw [e]
      have m0 : Measurable fun x => n x 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp hn.measurable
      have m1 : Measurable fun x => n x 1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp hn.measurable
      exact (m1.neg.smul (measurable_fderiv_apply_const ℝ f _)).add
        (m0.smul (measurable_fderiv_apply_const ℝ f _))
    have h3 : (A.indicator fun x => g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ) =
        A.indicator fun x => g (s.piecewise f (fun _ => 0) x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ := by
      refine indicator_congr fun x hx => ?_
      rw [piecewise_eq_of_mem _ _ _ (hAs hx)]
    rw [h3]
    exact ((hg.comp h1).mul h2.eNorm).indicator hA
  have hR : ∫⁻ x in A, g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ ∂μH[1] =
      ∑' p, ∫⁻ x in S p, g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ ∂μH[1] := by
    rw [← lintegral_iUnion hSm hSd]
    refine setLIntegral_congr (ae_eq_set.2 ⟨hN, ?_⟩)
    rw [sdiff_eq_empty.2 (iUnion_subset hSA), measure_empty]
  have hL : ∫⁻ y in f '' A, g y ∂μH[1] = ∑' p, ∫⁻ y in f '' S p, g y ∂μH[1] := by
    rw [← lintegral_iUnion himm himd, ← image_iUnion]
    refine setLIntegral_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (t := f '' (A \ ⋃ p, S p)) ?_
        (hausdorff_image_null_of_c1 hf (sdiff_subset.trans hAs) hN)
      rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun h => hy ⟨x, h, rfl⟩⟩, rfl⟩
    · rw [sdiff_eq_empty.2 (image_mono (iUnion_subset hSA)), measure_empty]
  rw [hL, hR]
  refine tsum_congr fun p => ?_
  obtain ⟨K, hK⟩ := hLip p
  obtain ⟨K', hK'⟩ := C.lip p.1
  rw [himg p, lintegral_image_curve hK (hEm p) (fun t ht => (hder p t ht).differentiableAt)
    (hinjE p) hg]
  have e1 : ∫⁻ x in S p, g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ ∂μH[1] =
      ∫⁻ x in S p, A.indicator (fun x => g (f x) * ‖fderiv ℝ f x (rot90 (n x))‖ₑ) x ∂μH[1] :=
    setLIntegral_congr_fun (hSm p) fun x hx => by rw [indicator_of_mem (hSA p hx)]
  rw [e1, hS, lintegral_image_curve hK' (hEm p) (fun t ht => (hdσ _ t ht.1).differentiableAt)
    ((C.injOn p.1).mono (hEF p)) hfm]
  refine lintegral_congr_ae ((ae_restrict_iff' (hEm p)).2 ?_)
  filter_upwards [htan p] with t ht htE
  rw [(hder p t htE).deriv, ht htE, indicator_of_mem (hσA _ t htE.1), hfG p.2 (hVU _ htE.2),
    mul_assoc]

end Billiard3D
