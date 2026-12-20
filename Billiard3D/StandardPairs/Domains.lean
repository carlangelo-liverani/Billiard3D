module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Billiard3D.StandardPairs.BoundaryDensity
public import Aesop

/-!
# Admissible domains (Paper `lem:domains`)

* `ae_hasDensity_frontier`: item (b), from `ae_hasDensity` and `ae_not_hasDensity_zero`;
* `ae_frontier_le`: item (c), disjoint connected pieces of a set without slits;
* `noSlits_of_level`: item (d);
* `frontier_image`, `admissible_image`, `noSlits_image`: item (e);
* `domains`: the complete statement; item (a) is `isConnected_frontier`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Elementary properties of densities -/

lemma HasDensity.unique {E : Set E2} {x : E2} {s t : ℝ} (h : HasDensity E x s)
    (h' : HasDensity E x t) : s = t := tendsto_nhds_unique h h'

lemma volume_inter_ball_ne_top (E : Set E2) (x : E2) (r : ℝ) : volume (E ∩ ball x r) ≠ ∞ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)

lemma HasDensity.mono {E E' : Set E2} {x : E2} {s t : ℝ} (h : HasDensity E x s)
    (h' : HasDensity E' x t) (hE : E ⊆ E') : s ≤ t :=
  le_of_tendsto_of_tendsto' h h' fun r => by
    have := Real.pi_pos
    refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hE)
      (volume_inter_ball_ne_top E' x r)) (by positivity)

lemma HasDensity.union {E E' : Set E2} {x : E2} {s t : ℝ} (h : HasDensity E x s)
    (h' : HasDensity E' x t) (hE' : MeasurableSet E') (hd : Disjoint E E') :
    HasDensity (E ∪ E') x (s + t) := by
  refine (h.add h').congr fun r => ?_
  rw [union_inter_distrib_right, measureReal_union (hd.mono inter_subset_left inter_subset_left)
    (hE'.inter measurableSet_ball) (volume_inter_ball_ne_top E x r)
    (volume_inter_ball_ne_top E' x r), add_div]

/-- A set that contains a set of density one at `x` has density one at `x`. -/
lemma HasDensity.one_of_subset {E E' : Set E2} {x : E2} (h : HasDensity E x 1) (hE : E ⊆ E') :
    HasDensity E' x 1 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h
    (hasDensity_one_of_mem isOpen_univ (mem_univ x)) (fun r => ?_) (fun r => ?_)
  · have := Real.pi_pos
    exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hE)
      (volume_inter_ball_ne_top E' x r)) (by positivity)
  · have := Real.pi_pos
    exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ (subset_univ E'))
      (volume_inter_ball_ne_top univ x r)) (by positivity)

lemma HasDensity.le_one {E : Set E2} {x : E2} {s : ℝ} (h : HasDensity E x s) : s ≤ 1 :=
  h.mono (hasDensity_one_of_mem isOpen_univ (mem_univ x)) (subset_univ E)

/-! ## Items (b) and (c) -/

/-- Paper `lem:domains` (b). -/
theorem ae_hasDensity_frontier {V : Set E2} (hV : Admissible V) (hc : IsPreconnected V) :
    ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ frontier V → HasDensity V x (1 / 2) ∨ HasDensity V x 1 := by
  filter_upwards [ae_hasDensity hV, ae_not_hasDensity_zero hV hc] with x h1 h2 hx
  exact h1.resolve_left (h2 hx)

/-- Paper `lem:domains` (c). -/
theorem ae_frontier_le {V : Set E2} (hV : Admissible V) (hs : NoSlits V) {ι : Type*} [Countable ι]
    {U : ι → Set E2} (hU : ∀ i, Admissible (U i)) (hc : ∀ i, IsPreconnected (U i))
    (hUV : ∀ i, U i ⊆ V) (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∀ᵐ x ∂(μH[1] : Measure E2),
      (x ∈ frontier V → ∀ i j, x ∈ frontier (U i) → x ∈ frontier (U j) → i = j) ∧
      (x ∈ V → ∀ i j k, x ∈ frontier (U i) → x ∈ frontier (U j) → x ∈ frontier (U k) →
        i = j ∨ i = k ∨ j = k) := by
  have h1 : ∀ᵐ x ∂(μH[1] : Measure E2), ∀ i, x ∈ frontier (U i) →
      HasDensity (U i) x (1 / 2) ∨ HasDensity (U i) x 1 :=
    ae_all_iff.2 fun i => ae_hasDensity_frontier (hU i) (hc i)
  filter_upwards [h1, ae_hasDensity hV, measure_eq_zero_iff_ae_notMem.1 hs] with x h1 h2 h3
  have h4 : ∀ i, x ∈ frontier (U i) → ∃ t : ℝ, 1 / 2 ≤ t ∧ HasDensity (U i) x t := fun i hi => by
    rcases h1 i hi with h | h
    · exact ⟨_, le_rfl, h⟩
    · exact ⟨_, by norm_num, h⟩
  have hm : ∀ i, MeasurableSet (U i) := fun i => (hU i).isOpen.measurableSet
  refine ⟨fun hx i j hi hj => ?_, fun _ i j k hi hj hk => ?_⟩
  · by_contra hij
    obtain ⟨s, hs, hsd⟩ := h4 i hi
    obtain ⟨t, ht, htd⟩ := h4 j hj
    have h5 := hsd.union htd (hm j) (hd hij)
    have h6 := union_subset (hUV i) (hUV j)
    rcases h2 with h | h | h
    · linarith [h5.mono h h6]
    · linarith [h5.mono h h6]
    · exact h3 ⟨hx, h⟩
  · by_contra! hne
    obtain ⟨hij, hik, hjk⟩ := hne
    obtain ⟨s, hs, hsd⟩ := h4 i hi
    obtain ⟨t, ht, htd⟩ := h4 j hj
    obtain ⟨u, hu, hud⟩ := h4 k hk
    have h5 := (hsd.union htd (hm j) (hd hij)).union hud (hm k)
      (disjoint_union_left.2 ⟨hd hik, hd hjk⟩)
    linarith [h5.le_one]

/-! ## Item (d) -/

/-- If, near `x`, the set `U` is contained in `{g < g(x)}`, where `g` is differentiable at `x` with
non zero gradient, then `x` is not a point of density one of `U`. -/
lemma not_hasDensity_one_of_level {U : Set E2} {x v : E2} {g : E2 → ℝ} (hg : HasGradientAt g v x)
    (hv : v ≠ 0) (h : ∀ᶠ y in 𝓝 x, y ∈ U → g y < g x) : ¬ HasDensity U x 1 := by
  intro hd
  have hπ := Real.pi_pos
  have hvn := norm_pos_iff.2 hv
  have h1 := (hasGradientAt_iff_isLittleO.1 hg).def (c := ‖v‖ / 6) (by positivity)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and h)
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real (U ∩ ball x r) / (Real.pi * r ^ 2) ≤ 15 / 16 := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    have hr0 : 0 < r := hr.1
    set c : E2 := x + (r / 2) • (‖v‖⁻¹ • v) with hc
    have hcx : dist c x = r / 2 := by
      rw [dist_eq_norm, hc, add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvn.ne', mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsub : ball c (r / 4) ⊆ ball x r := fun y hy => by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle y c x]
    have hout : ∀ y ∈ ball c (r / 4), y ∉ U := by
      intro y hy hyU
      rw [mem_ball] at hy
      have hyx : dist y x ≤ 3 / 4 * r := by linarith [dist_triangle y c x]
      obtain ⟨h4, h5⟩ := h2 (y := y) (by linarith [hr.2])
      have h6 := h5 hyU
      rw [Real.norm_eq_abs, ← dist_eq_norm] at h4
      have h7 : ⟪v, y - x⟫ = ‖v‖ * (r / 2) + ⟪v, y - c⟫ := by
        have : y - x = (r / 2) • (‖v‖⁻¹ • v) + (y - c) := by rw [hc]; abel
        rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
      have h8 : |⟪v, y - c⟫| ≤ ‖v‖ * (r / 4) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [← dist_eq_norm]; gcongr
      have h9 := (abs_le.1 h8).1
      have h10 := (abs_le.1 h4).1
      have h11 : ‖v‖ / 6 * dist y x ≤ ‖v‖ / 6 * (3 / 4 * r) := by gcongr
      have h12 : 0 < ‖v‖ * r := by positivity
      nlinarith
    have h4 : U ∩ ball x r ⊆ ball x r \ ball c (r / 4) := fun y hy =>
      ⟨hy.2, fun h => hout y h hy.1⟩
    have h5 := measureReal_mono h4 (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (μ := volume) sdiff_subset))
    rw [measureReal_sdiff hsub measurableSet_ball, volume_real_ball x hr0,
      volume_real_ball c (by positivity)] at h5
    rw [div_le_iff₀ (by positivity)]
    refine h5.trans (le_of_eq (by ring))
  have := le_of_tendsto hd h3
  norm_num at this

/-- Paper `lem:domains` (d). -/
theorem noSlits_of_level {U V : Set E2} (hs : NoSlits V) (hV : IsOpen V)
    (hUV : U ⊆ V)
    (h : ∀ x ∈ V ∩ frontier U, ∃ g : E2 → ℝ, DifferentiableAt ℝ g x ∧ ∇ g x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ U → g y < g x) : NoSlits U := by
  refine measure_mono_null ?_ hs
  rintro x ⟨hx, hd⟩
  have hxV : x ∉ V := fun hxV => by
    obtain ⟨g, h1, h2, h3⟩ := h x ⟨hxV, hx⟩
    exact not_hasDensity_one_of_level h1.hasGradientAt h2 h3 hd
  refine ⟨?_, ?_⟩
  · rw [hV.frontier_eq]
    exact ⟨closure_mono hUV (frontier_subset_closure hx), hxV⟩
  · exact hd.one_of_subset hUV

/-! ## Item (e) -/

/-- Lipschitz maps of the plane and area. -/
lemma volume_image_le {f : E2 → E2} {S : Set E2} {L : ℝ≥0} (hf : LipschitzOnWith L f S) :
    volume (f '' S) ≤ (L : ℝ≥0∞) ^ 2 * volume S := by
  have : Measure.IsAddHaarMeasure (μH[(2 : ℕ)] : Measure E2) := by
    simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E2)
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure E2) μH[(2 : ℕ)]
  have h1 := hf.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (by positivity)
  rw [h, smul_apply, smul_apply, mul_smul_comm]
  rw [ENNReal.rpow_natCast] at h1
  exact smul_le_smul_of_nonneg_left h1 zero_le

/-- `x` is a point of density one if the complement has density zero, in the form that is used. -/
lemma hasDensity_one_of_compl {E : Set E2} (hE : MeasurableSet E) {x : E2}
    (h : Tendsto (fun r : ℝ => volume.real (ball x r \ E) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    HasDensity E x 1 := by
  have h1 := h.const_sub 1
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (0 : ℝ) < r := hr
  have hπ := Real.pi_pos
  have h2 := measureReal_inter_add_sdiff (μ := volume) (s := ball x r) hE measure_ball_lt_top.ne
  rw [volume_real_ball x hr', inter_comm] at h2
  have h3 : volume.real (E ∩ ball x r) = Real.pi * r ^ 2 - volume.real (ball x r \ E) := by
    rw [← h2]; ring
  rw [h3, sub_div, div_self (by positivity)]

lemma HasDensity.compl {E : Set E2} (hE : MeasurableSet E) {x : E2} (h : HasDensity E x 1) :
    Tendsto (fun r : ℝ => volume.real (ball x r \ E) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := h.const_sub 1
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (0 : ℝ) < r := hr
  have hπ := Real.pi_pos
  have h2 := measureReal_inter_add_sdiff (μ := volume) (s := ball x r) hE measure_ball_lt_top.ne
  rw [volume_real_ball x hr', inter_comm] at h2
  have h3 : volume.real (ball x r \ E) = Real.pi * r ^ 2 - volume.real (E ∩ ball x r) := by
    rw [← h2]; ring
  rw [h3, sub_div, div_self (by positivity)]

/-- Near each point of `∂V`, the map `F` is the restriction to `closure V` of a `𝒞¹` diffeomorphism
between open sets. -/
def LocalDiffeo (V : Set E2) (F : E2 → E2) : Prop :=
  ∀ x ∈ frontier V, ∃ Ψ : OpenPartialHomeomorph E2 E2, x ∈ Ψ.source ∧
    ContDiffOn ℝ 1 Ψ Ψ.source ∧ ContDiffOn ℝ 1 Ψ.symm Ψ.target ∧ EqOn Ψ F (Ψ.source ∩ closure V)

section Image

variable {V : Set E2} {F : E2 → E2}

/-- Paper `lem:domains` (e), first part. -/
theorem frontier_image (hb : Bornology.IsBounded V) (hV : IsOpen V) (hFc : ContinuousOn F (closure V))
    (hFi : InjOn F (closure V)) (hFV : IsOpen (F '' V)) : frontier (F '' V) = F '' frontier V := by
  have hK : IsCompact (closure V) := hb.isCompact_closure
  have hcl : closure (F '' V) = F '' closure V :=
    subset_antisymm ((hK.image_of_continuousOn hFc).isClosed.closure_subset_iff.2
      (image_mono subset_closure)) hFc.image_closure
  rw [hFV.frontier_eq, hcl, hV.frontier_eq]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun h => hy ⟨x, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨x', hx', he⟩
    exact hxV (hFi (subset_closure hx') hx he ▸ hx')

lemma CurveCovered.empty : CurveCovered (∅ : Set E2) :=
  ⟨fun _ _ => 0, fun _ => ⟨0, LipschitzWith.const 0⟩, empty_subset _⟩

lemma CurveCovered.union {A B : Set E2} (hA : CurveCovered A) (hB : CurveCovered B) :
    CurveCovered (A ∪ B) := by
  have h := CurveCovered.iUnion (A := fun i : ℕ => if i = 0 then A else B) fun i => by
    by_cases hi : i = 0
    · simpa [hi] using hA
    · simpa [hi] using hB
  refine h.mono (union_subset ?_ ?_)
  · exact subset_iUnion_of_subset 0 (by simp)
  · exact subset_iUnion_of_subset 1 (by simp)

/-- A Lipschitz map sends sets covered by curves to sets covered by curves. -/
lemma CurveCovered.image {A : Set E2} (hA : CurveCovered A) {K : ℝ≥0} (hF : LipschitzOnWith K F A) :
    CurveCovered (F '' A) := by
  obtain ⟨σ, hσ, hcov⟩ := hA
  choose K' hK' using hσ
  have h1 : ∀ n, LipschitzOnWith (K * K' n) (F ∘ σ n) (σ n ⁻¹' A) := fun n =>
    hF.comp (hK' n).lipschitzOnWith fun t ht => ht
  choose g hg hgF using fun n => (h1 n).extend_finite_dimension
  refine ⟨g, fun n => ⟨_, hg n⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨n, t, rfl⟩ := mem_iUnion.1 (hcov hy)
  exact mem_iUnion.2 ⟨n, t, (hgF n (show t ∈ σ n ⁻¹' A from hy)).symm⟩

/-- Length, rectifiability and null sets of the image of the boundary. -/
lemma image_frontier_props (hV : Admissible V) (hF : LocalDiffeo V F) :
    μH[1] (F '' frontier V) < ∞ ∧ CurveCovered (F '' frontier V) ∧
      ∀ N ⊆ frontier V, μH[1] N = 0 → μH[1] (F '' N) = 0 := by
  have hK : IsCompact (frontier V) :=
    hV.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have key := hK.induction_on (p := fun s => μH[1] (F '' (s ∩ frontier V)) < ∞ ∧
      CurveCovered (F '' (s ∩ frontier V)) ∧
      ∀ N ⊆ s ∩ frontier V, μH[1] N = 0 → μH[1] (F '' N) = 0) ?_ ?_ ?_ ?_
  · rwa [inter_self] at key
  · refine ⟨by simp, by simpa using CurveCovered.empty, fun N hN _ => ?_⟩
    have : N = ∅ := subset_empty_iff.1 (hN.trans (by simp))
    simp [this]
  · rintro s t hst ⟨h1, h2, h3⟩
    have h4 : s ∩ frontier V ⊆ t ∩ frontier V := inter_subset_inter_left _ hst
    exact ⟨(measure_mono (image_mono h4)).trans_lt h1, h2.mono (image_mono h4),
      fun N hN => h3 N (hN.trans h4)⟩
  · rintro s t ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    rw [union_inter_distrib_right, image_union]
    refine ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h1'⟩), h2.union h2',
      fun N hN hN0 => ?_⟩
    have e : N = N ∩ (s ∩ frontier V) ∪ N ∩ (t ∩ frontier V) := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hN]
    rw [e, image_union]
    exact measure_union_null (h3 _ inter_subset_right (measure_mono_null inter_subset_left hN0))
      (h3' _ inter_subset_right (measure_mono_null inter_subset_left hN0))
  · intro x hx
    obtain ⟨Ψ, hxs, hΨ, -, hΨF⟩ := hF x hx
    obtain ⟨K, t, ht, hlip⟩ := (hΨ.contDiffAt (Ψ.open_source.mem_nhds hxs)).exists_lipschitzOnWith
      (𝕂 := ℝ)
    have hlipF : LipschitzOnWith K F ((t ∩ Ψ.source) ∩ frontier V) := by
      intro y hy z hz
      rw [← hΨF ⟨hy.1.2, frontier_subset_closure hy.2⟩, ← hΨF ⟨hz.1.2, frontier_subset_closure hz.2⟩]
      exact hlip hy.1.1 hz.1.1
    refine ⟨t ∩ Ψ.source, mem_nhdsWithin_of_mem_nhds
      (inter_mem ht (Ψ.open_source.mem_nhds hxs)), ?_, ?_, fun N hN hN0 => ?_⟩
    · refine (hlipF.hausdorffMeasure_image_le zero_le_one).trans_lt (ENNReal.mul_lt_top ?_ ?_)
      · rw [ENNReal.rpow_one]; exact ENNReal.coe_lt_top
      · exact (measure_mono inter_subset_right).trans_lt hV.length_lt_top
    · exact (hV.curveCovered.mono inter_subset_right).image hlipF
    · have := (hlipF.mono hN).hausdorffMeasure_image_le zero_le_one
      rw [hN0, mul_zero] at this
      exact le_antisymm this bot_le

/-- A point of density one of `F(V)` on the boundary is the image of a point of density one. -/
lemma hasDensity_one_of_image (hb : Bornology.IsBounded V) (hV : IsOpen V)
    (hFc : ContinuousOn F (closure V)) (hFi : InjOn F (closure V)) (hFV : IsOpen (F '' V))
    (hF : LocalDiffeo V F) {x : E2} (hx : x ∈ frontier V) (h : HasDensity (F '' V) (F x) 1) :
    HasDensity V x 1 := by
  obtain ⟨Ψ, hxs, hΨ, hΨ', hΨF⟩ := hF x hx
  have hxc := frontier_subset_closure hx
  have hFx : F x = Ψ x := (hΨF ⟨hxs, hxc⟩).symm
  have hy : Ψ x ∈ Ψ.target := Ψ.map_source hxs
  obtain ⟨K, t, ht, hlip⟩ := (hΨ.contDiffAt (Ψ.open_source.mem_nhds hxs)).exists_lipschitzOnWith
    (𝕂 := ℝ)
  obtain ⟨L, t', ht', hlip'⟩ := (hΨ'.contDiffAt
    (Ψ.open_target.mem_nhds hy)).exists_lipschitzOnWith (𝕂 := ℝ)
  have hΨc : ContinuousAt Ψ x := Ψ.continuousAt hxs
  -- near `x` the complement of `V` is sent into the complement of `F(V)`
  have hC : IsCompact (F '' (closure V \ Ψ.source)) :=
    (hb.isCompact_closure.diff Ψ.open_source).image_of_continuousOn (hFc.mono sdiff_subset)
  have hyC : Ψ x ∉ F '' (closure V \ Ψ.source) := by
    rintro ⟨w, ⟨hw, hws⟩, he⟩
    rw [← hFx] at he
    exact hws (hFi hw hxc he ▸ hxs)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ t ∧ z ∈ Ψ.source ∧ Ψ z ∈ t' ∧
      Ψ z ∉ F '' (closure V \ Ψ.source) :=
    (eventually_mem_set.2 ht).and ((Ψ.open_source.eventually_mem hxs).and
      ((hΨc.eventually_mem ht').and (hΨc.eventually_mem (hC.isClosed.isOpen_compl.mem_nhds hyC))))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hout : ∀ z, dist z x < ρ → z ∉ V → Ψ z ∉ F '' V := by
    rintro z hz hzV ⟨w, hw, he⟩
    obtain ⟨-, hzs, -, hzC⟩ := hball hz
    have hws : w ∈ Ψ.source := by
      by_contra hws
      exact hzC ⟨w, ⟨subset_closure hw, hws⟩, he⟩
    have e1 : Ψ w = Ψ z := (hΨF ⟨hws, subset_closure hw⟩).trans he
    exact hzV (Ψ.injOn hws hzs e1 ▸ hw)
  set k : ℝ := K + 1 with hk
  have hk0 : 0 < k := by positivity
  have hmain : ∀ r ∈ Ioo 0 ρ, volume.real (ball x r \ V) ≤
      (L : ℝ) ^ 2 * volume.real (ball (Ψ x) (k * r) \ F '' V) := by
    intro r hr
    have hbt : ∀ z ∈ ball x r, dist z x < ρ := fun z hz => (mem_ball.1 hz).trans hr.2
    have h1 : Ψ '' (ball x r \ V) ⊆ ball (Ψ x) (k * r) \ F '' V := by
      rintro _ ⟨z, ⟨hz, hzV⟩, rfl⟩
      refine ⟨?_, hout z (hbt z hz) hzV⟩
      have h2 := hlip.dist_le_mul z (hball (hbt z hz)).1 x (mem_of_mem_nhds ht)
      rw [mem_ball] at hz ⊢
      have h3 : (K : ℝ) * dist z x ≤ K * r := mul_le_mul_of_nonneg_left hz.le K.2
      have h4 : k * r = K * r + r := by rw [hk]; ring
      linarith [hr.1]
    have h2 : ball x r \ V ⊆ Ψ.symm '' (Ψ '' (ball x r \ V)) := fun z hz =>
      ⟨Ψ z, mem_image_of_mem _ hz, Ψ.left_inv (hball (hbt z hz.1)).2.1⟩
    have h3 : LipschitzOnWith L Ψ.symm (Ψ '' (ball x r \ V)) := hlip'.mono (by
      rintro _ ⟨z, hz, rfl⟩; exact (hball (hbt z hz.1)).2.2.1)
    have h4 : volume (ball x r \ V) ≤ (L : ℝ≥0∞) ^ 2 * volume (ball (Ψ x) (k * r) \ F '' V) :=
      (measure_mono h2).trans ((volume_image_le h3).trans (by gcongr))
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness)
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset))) h4
    simpa [ENNReal.toReal_mul, measureReal_def] using h5
  refine hasDensity_one_of_compl hV.measurableSet ?_
  rw [hFx] at h
  have h1 := h.compl hFV.measurableSet
  have hkt : Tendsto (fun r : ℝ => k * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => k * r) (𝓝 0) (𝓝 (k * 0)) := (continuous_const_mul k).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hk0 hr
  have h2 := (h1.comp hkt).const_mul ((L : ℝ) ^ 2 * k ^ 2)
  rw [mul_zero] at h2
  have hπ := Real.pi_pos
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h2
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hr0 := hr.1
  rw [Function.comp_apply, div_le_iff₀ (by positivity)]
  refine (hmain r hr).trans (le_of_eq ?_)
  field_simp

/-- Paper `lem:domains` (e), second part. -/
theorem admissible_image (hV : Admissible V) (hFc : ContinuousOn F (closure V))
    (hFi : InjOn F (closure V)) (hFV : IsOpen (F '' V)) (hF : LocalDiffeo V F) :
    Admissible (F '' V) := by
  obtain ⟨h1, h2, -⟩ := image_frontier_props hV hF
  rw [← frontier_image hV.isBounded hV.isOpen hFc hFi hFV] at h1 h2
  exact ⟨((hV.isBounded.isCompact_closure.image_of_continuousOn hFc).isBounded).subset
    (image_mono subset_closure), hFV, h1, h2⟩

/-- Paper `lem:domains` (e), third part. -/
theorem noSlits_image (hV : Admissible V) (hs : NoSlits V) (hFc : ContinuousOn F (closure V))
    (hFi : InjOn F (closure V)) (hFV : IsOpen (F '' V)) (hF : LocalDiffeo V F) :
    NoSlits (F '' V) := by
  obtain ⟨-, -, h3⟩ := image_frontier_props hV hF
  refine measure_mono_null ?_ (h3 _ (sep_subset _ _) hs)
  rintro y ⟨hy, hd⟩
  rw [frontier_image hV.isBounded hV.isOpen hFc hFi hFV] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, ⟨hx, hasDensity_one_of_image hV.isBounded hV.isOpen hFc hFi hFV hF hx hd⟩, rfl⟩

end Image

/-! ## The complete statement -/

/-- **Paper `lem:domains`** Let `V ⊂ ℝ²` be admissible.
(a) If `V` is simply connected, then `∂V` is connected.
(b) If `V` is connected, then `ℋ¹`-almost every point of `∂V` is a point of density `1/2` or `1`.
(c) If `V` has no slits and the `U i` are countably many pairwise disjoint, connected, admissible
subsets of `V`, then `ℋ¹`-almost every point of `∂V` belongs to `∂(U i)` for at most one `i`, and
`ℋ¹`-almost every point of `V` for at most two.
(d) Let `V` have no slits and let `U ⊆ V` be open and admissible. If each `x ∈ V ∩ ∂U` has a
neighbourhood `B` and a function `g ∈ 𝒞¹(B)` with `∇g(x) ≠ 0` and `U ∩ B ⊆ {g < g(x)}`, then `U` has
no slits.
(e) Let `V` have no slits and let `F : closure V → ℝ²` be continuous and injective, with `F(V)` open.
If near each `x ∈ ∂V` the map `F` is the restriction to `closure V` of a `𝒞¹` diffeomorphism between
open sets, then `∂F(V) = F(∂V)`, and `F(V)` is admissible and has no slits. -/
theorem domains {V : Set E2} (hV : Admissible V) :
    (IsSimplyConnected V → IsConnected (frontier V)) ∧
    (IsConnected V → ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ frontier V →
      HasDensity V x (1 / 2) ∨ HasDensity V x 1) ∧
    (NoSlits V → ∀ (ι : Type) [Countable ι] (U : ι → Set E2), (∀ i, Admissible (U i)) →
      (∀ i, IsConnected (U i)) → (∀ i, U i ⊆ V) → (Pairwise fun i j => Disjoint (U i) (U j)) →
      ∀ᵐ x ∂(μH[1] : Measure E2),
        (x ∈ frontier V → ∀ i j, x ∈ frontier (U i) → x ∈ frontier (U j) → i = j) ∧
        (x ∈ V → ∀ i j k, x ∈ frontier (U i) → x ∈ frontier (U j) → x ∈ frontier (U k) →
          i = j ∨ i = k ∨ j = k)) ∧
    (NoSlits V → ∀ U ⊆ V, Admissible U →
      (∀ x ∈ V ∩ frontier U, ∃ B ∈ 𝓝 x, ∃ g : E2 → ℝ, ContDiffOn ℝ 1 g B ∧ ∇ g x ≠ 0 ∧
        U ∩ B ⊆ {y | g y < g x}) → NoSlits U) ∧
    (NoSlits V → ∀ F : E2 → E2, ContinuousOn F (closure V) → InjOn F (closure V) →
      IsOpen (F '' V) → LocalDiffeo V F →
      frontier (F '' V) = F '' frontier V ∧ Admissible (F '' V) ∧ NoSlits (F '' V)) := by
  refine ⟨isConnected_frontier hV.isOpen hV.isBounded,
    fun hc => ae_hasDensity_frontier hV hc.isPreconnected,
    fun hs ι _ U h1 h2 h3 h4 => ae_frontier_le hV hs h1 (fun i => (h2 i).isPreconnected) h3 h4,
    fun hs U hUV _ h => noSlits_of_level hs hV.isOpen hUV fun x hx => ?_,
    fun hs F h1 h2 h3 h4 => ⟨frontier_image hV.isBounded hV.isOpen h1 h2 h3,
      admissible_image hV h1 h2 h3 h4, noSlits_image hV hs h1 h2 h3 h4⟩⟩
  obtain ⟨B, hB, g, hg, hg0, hgB⟩ := h x hx
  refine ⟨g, (hg.contDiffAt hB).differentiableAt one_ne_zero, hg0, ?_⟩
  filter_upwards [hB] with y hy hyU using hgB ⟨hyU, hy⟩

end Billiard3D

end
