module

public import Billiard3D.StandardPairs.CurveArea
public import Billiard3D.StandardPairs.StandardPair

/-!
# The unit normal to a rectifiable plane set and the crossing formula (Paper, `eq:crossing`)

The paper takes the unit normal `n` to `∂D` from Mattila (Thm. 15.19): `∂D` has an approximate tangent
line at `ℋ¹`-almost every point. Mathlib has no approximate tangents, so here `n` is defined by the
property that is used in practice: `IsUnitNormal A n` says that `n` is a Borel field of unit
vectors such that, for EVERY Lipschitz curve `σ`, `⟪n(σ(t)), σ'(t)⟫ = 0` for almost every `t` with
`σ(t) ∈ A`. If `A` is a Borel subset of a countable union of Lipschitz curves
(`CurveCovered A`), such a field

* exists (`exists_isUnitNormal`);
* is unique up to the sign, `ℋ¹`-a.e. on `A` (`IsUnitNormal.ae_eq_or_eq_neg`);
* is also a normal of the subsets of `A` (`IsUnitNormal.mono`);
* satisfies the crossing formula `eq:crossing` (`IsUnitNormal.crossing`).

So `|⟪n,u⟫|` is well defined `ℋ¹`-a.e. on `A`, and nothing is assumed. `unitNormal A` is a choice of
such a field. For a set contained in a level set of a function `h` the normal is `∇h/‖∇h‖`
(`IsUnitNormal.of_level`). Not proved: that `n` is orthogonal to the approximate tangent line of
`A`, which is not defined here.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Function

noncomputable section

namespace Billiard3D

/-! ## Plane linear algebra -/

/-- The rotation by `π/2`. -/
def rot90 (v : E2) : E2 := !₂[-v 1, v 0]

@[simp] lemma rot90_zero (v : E2) : rot90 v 0 = -v 1 := rfl
@[simp] lemma rot90_one (v : E2) : rot90 v 1 = v 0 := rfl

lemma inner_E2 (v w : E2) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]; ring

@[simp] lemma inner_rot90_self (v : E2) : ⟪rot90 v, v⟫ = 0 := by
  rw [inner_E2]; simp; ring

@[simp] lemma norm_rot90 (v : E2) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_E2, norm_sq_E2]; simp; ring

lemma continuous_rot90 : Continuous rot90 := by unfold rot90; fun_prop

/-- A vector orthogonal to the unit vector `n` is a multiple of `rot90 n`. -/
lemma eq_smul_rot90 {n w : E2} (hn : ‖n‖ = 1) (h : ⟪n, w⟫ = 0) :
    w = ⟪rot90 n, w⟫ • rot90 n := by
  have h1 := norm_sq_E2 n
  rw [hn] at h1
  rw [inner_E2] at h
  ext i
  fin_cases i
  · simp [inner_E2]; linear_combination w 0 * h1 + n 0 * h
  · simp [inner_E2]; linear_combination w 1 * h1 + n 1 * h

/-- If `n ⟂ w` and `u ⟂ v`, with `n, u, v` unit vectors, then `|⟪n,u⟫| ‖w‖ = |⟪w,v⟫|`. -/
lemma abs_inner_mul_norm {n u v w : E2} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (hnw : ⟪n, w⟫ = 0) : |⟪n, u⟫| * ‖w‖ = |⟪w, v⟫| := by
  have h1 := eq_smul_rot90 hn hnw
  have h2 := eq_smul_rot90 hu huv
  set s := ⟪rot90 n, w⟫
  set t := ⟪rot90 u, v⟫
  have ht : |t| = 1 := by
    have := congrArg norm h2
    rw [norm_smul, norm_rot90, hu, hv, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  have e : ⟪rot90 n, rot90 u⟫ = ⟪n, u⟫ := by simp [inner_E2]; ring
  have hw : ‖w‖ = |s| := by
    rw [h1, norm_smul, norm_rot90, hn, mul_one, Real.norm_eq_abs]
  rw [hw]
  conv_rhs => rw [h1, h2, real_inner_smul_left, real_inner_smul_right, e, abs_mul, abs_mul, ht]
  ring

/-- Two unit vectors orthogonal to the same non zero vector are equal up to the sign. -/
lemma eq_or_eq_neg_of_inner_eq_zero {n n' w : E2} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hw : w ≠ 0)
    (h : ⟪n, w⟫ = 0) (h' : ⟪n', w⟫ = 0) : n' = n ∨ n' = -n := by
  have h1 := eq_smul_rot90 hn h
  have hs : ⟪rot90 n, w⟫ ≠ 0 := fun h0 => hw (by rw [h1, h0, zero_smul])
  rw [h1, real_inner_smul_right, mul_eq_zero, or_iff_right hs, real_inner_comm] at h'
  have hr : ‖rot90 n‖ = 1 := (norm_rot90 n).trans hn
  have h2 := eq_smul_rot90 hr h'
  set s := ⟪rot90 (rot90 n), n'⟫
  have e : rot90 (rot90 n) = -n := by ext i; fin_cases i <;> simp
  rw [e] at h2
  have hs1 : |s| = 1 := by
    have := congrArg norm h2
    rw [norm_smul, norm_neg, hn, hn', mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq hs1 with h3 | h3
  · right; rw [h2, h3, one_smul]
  · left; rw [h2, h3, neg_one_smul, neg_neg]

/-! ## Sets covered by curves and their parametrisations -/

/-- `A` is contained in a countable union of Lipschitz curves (as in `Admissible`). -/
def CurveCovered (A : Set E2) : Prop :=
  ∃ σ : ℕ → ℝ → E2, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (σ n)) ∧ A ⊆ ⋃ n, range (σ n)

lemma CurveCovered.mono {A B : Set E2} (h : CurveCovered A) (hBA : B ⊆ A) : CurveCovered B :=
  let ⟨σ, h1, h2⟩ := h; ⟨σ, h1, hBA.trans h2⟩

lemma Admissible.curveCovered {D : Set E2} (h : Admissible D) : CurveCovered (frontier D) :=
  h.rectifiable

/-- The union of countably many sets covered by curves is covered by curves. -/
lemma CurveCovered.iUnion {A : ℕ → Set E2} (h : ∀ i, CurveCovered (A i)) :
    CurveCovered (⋃ i, A i) := by
  choose σ h1 h2 using h
  refine ⟨fun k => σ k.unpair.1 k.unpair.2, fun k => h1 _ _, iUnion_subset fun i x hx => ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 (h2 i hx)
  exact mem_iUnion.2 ⟨Nat.pair i m, by simpa using hm⟩

/-- A decomposition of `A`, up to an `ℋ¹`-null set, in countably many disjoint arcs `σ_k(F_k)`,
where `F_k` consists of regular points of `σ_k` and `σ_k` has a Lipschitz left inverse `p_k`. -/
structure CurveParam (A : Set E2) where
  σ : ℕ → ℝ → E2
  F : ℕ → Set ℝ
  p : ℕ → E2 → ℝ
  lip : ∀ k, ∃ K : ℝ≥0, LipschitzWith K (σ k)
  meas : ∀ k, MeasurableSet (F k)
  sub_reg : ∀ k, F k ⊆ reg (σ k)
  lip_p : ∀ k, ∃ K : ℝ≥0, LipschitzWith K (p k)
  leftInv : ∀ k, ∀ t ∈ F k, p k (σ k t) = t
  disj : Pairwise (Disjoint on fun k => σ k '' F k)
  sub : (⋃ k, σ k '' F k) ⊆ A
  null : μH[1] (A \ ⋃ k, σ k '' F k) = 0

/-- Lipschitz maps send `ℋ¹`-null sets to `ℋ¹`-null sets. -/
lemma hausdorff_image_null {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) {N : Set X} (hN : μH[1] N = 0) : μH[1] (f '' N) = 0 := by
  have := hf.hausdorffMeasure_image_le zero_le_one N
  rw [hN, mul_zero] at this
  exact le_antisymm this bot_le

lemma exists_curveParam {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A) :
    Nonempty (CurveParam A) := by
  obtain ⟨σ, hσ, hcov⟩ := hc
  choose P p h1 h2 h3 h4 h5 using fun n => exists_pieces (σ n)
  -- enumerate the pieces
  let τ : ℕ → ℝ → E2 := fun k => σ k.unpair.1
  let E : ℕ → Set ℝ := fun k => P k.unpair.1 k.unpair.2 ∩ τ k ⁻¹' A
  let B : ℕ → Set E2 := fun k => τ k '' E k
  have hτ : ∀ k, ∃ K : ℝ≥0, LipschitzWith K (τ k) := fun k => hσ _
  have hτc : ∀ k, Continuous (τ k) := fun k => let ⟨_, h⟩ := hτ k; h.continuous
  have hE : ∀ k, MeasurableSet (E k) := fun k => (h1 _ _).inter ((hτc k).measurable hA)
  have hinv : ∀ k, ∀ t ∈ E k, p k.unpair.1 k.unpair.2 (τ k t) = t := fun k t ht => h5 _ _ t ht.1
  have hinj : ∀ k, InjOn (τ k) (E k) := fun k x hx y hy hxy => by
    rw [← hinv k x hx, hxy, hinv k y hy]
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    (hE k).image_of_continuousOn_injOn (hτc k).continuousOn (hinj k)
  have himg : ∀ k, τ k '' (E k ∩ τ k ⁻¹' disjointed B k) = disjointed B k := fun k => by
    rw [image_inter_preimage]; exact inter_eq_right.2 (disjointed_subset B k)
  refine ⟨⟨τ, fun k => E k ∩ τ k ⁻¹' disjointed B k, fun k => p k.unpair.1 k.unpair.2, hτ,
    fun k => (hE k).inter ((hτc k).measurable (MeasurableSet.disjointed hB k)), fun k t ht => ?_,
    fun k => h4 _ _, fun k t ht => hinv k t ht.1, ?_, ?_, ?_⟩⟩
  · have : t ∈ ⋃ m, P k.unpair.1 m := mem_iUnion.2 ⟨_, ht.1.1⟩
    rwa [h3] at this
  · simp only [himg]; exact disjoint_disjointed B
  · simp only [himg, iUnion_disjointed]
    refine iUnion_subset fun k => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ht.2
  · simp only [himg, iUnion_disjointed]
    refine measure_mono_null (t := ⋃ n, σ n '' (reg (σ n))ᶜ) ?_
      (measure_iUnion_null fun n => let ⟨_, h⟩ := hσ n; hausdorff_image_crit h)
    rintro x ⟨hxA, hx⟩
    obtain ⟨n, t, rfl⟩ := mem_iUnion.1 (hcov hxA)
    refine mem_iUnion.2 ⟨n, mem_image_of_mem _ fun ht => hx ?_⟩
    rw [← h3 n] at ht
    obtain ⟨m, hm⟩ := mem_iUnion.1 ht
    refine mem_iUnion.2 ⟨Nat.pair n m, t, ⟨?_, ?_⟩, ?_⟩
    · simpa using hm
    · simpa [τ] using hxA
    · simp [τ]

namespace CurveParam

variable {A : Set E2} (C : CurveParam A)
include C

lemma continuous (k : ℕ) : Continuous (C.σ k) := let ⟨_, h⟩ := C.lip k; h.continuous

lemma injOn (k : ℕ) : InjOn (C.σ k) (C.F k) := fun x hx y hy hxy => by
  rw [← C.leftInv k x hx, hxy, C.leftInv k y hy]

lemma measurableSet_image {k : ℕ} {E : Set ℝ} (hE : MeasurableSet E) (h : E ⊆ C.F k) :
    MeasurableSet (C.σ k '' E) :=
  hE.image_of_continuousOn_injOn (C.continuous k).continuousOn ((C.injOn k).mono h)

/-- `∫_A f dℋ¹` as a sum of integrals on subsets of the line. -/
lemma lintegral_eq {f : E2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in A, f x ∂μH[1] = ∑' k, ∫⁻ t in C.F k, f (C.σ k t) * ‖deriv (C.σ k) t‖ₑ := by
  have h1 : (μH[1] : Measure E2).restrict A = (μH[1]).restrict (⋃ k, C.σ k '' C.F k) := by
    refine Measure.restrict_congr_set ?_
    refine (ae_eq_set.2 ⟨C.null, ?_⟩)
    rw [sdiff_eq_empty.2 C.sub, measure_empty]
  rw [h1, lintegral_iUnion (fun k => C.measurableSet_image (C.meas k) subset_rfl) C.disj]
  refine tsum_congr fun k => ?_
  obtain ⟨K, hK⟩ := C.lip k
  exact lintegral_image_curve hK (C.meas k) (fun t ht => (C.sub_reg k ht).1) (C.injOn k) hf

/-- A property that holds at almost every parameter holds `ℋ¹`-a.e. on `A`. -/
lemma ae_of_param {Q : E2 → Prop} (h : ∀ k, ∀ᵐ t, t ∈ C.F k → Q (C.σ k t)) :
    ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ A → Q x := by
  rw [ae_iff]
  refine measure_mono_null (t := (A \ ⋃ k, C.σ k '' C.F k) ∪
    ⋃ k, C.σ k '' {t | ¬ (t ∈ C.F k → Q (C.σ k t))}) ?_
    (measure_union_null C.null (measure_iUnion_null fun k => ?_))
  · intro x hx
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    by_cases hxU : x ∈ ⋃ k, C.σ k '' C.F k
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hxU
      exact Or.inr (mem_iUnion.2 ⟨k, t, by simpa using ⟨ht, hx.2⟩, rfl⟩)
    · exact Or.inl ⟨hx.1, hxU⟩
  · obtain ⟨K, hK⟩ := C.lip k
    refine hausdorff_image_null hK ?_
    rw [hausdorffMeasure_real]
    exact ae_iff.1 (h k)

end CurveParam

/-- A Lipschitz curve meets an `ℋ¹`-null set, with non zero velocity, for almost no `t`. -/
lemma ae_notMem_reg_of_null {N : Set E2} (hN : μH[1] N = 0) {σ : ℝ → E2} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) : ∀ᵐ t, σ t ∈ N → t ∉ reg σ := by
  obtain ⟨P, p, h1, -, h3, -, h5⟩ := exists_pieces σ
  set N' := toMeasurable μH[1] N
  have hN' : μH[1] N' = 0 := by rw [measure_toMeasurable, hN]
  have key : ∀ m, ∀ᵐ t, t ∈ P m ∩ σ ⁻¹' N' → False := by
    intro m
    set E := P m ∩ σ ⁻¹' N' with hE
    have hEm : MeasurableSet E :=
      (h1 m).inter (hσ.continuous.measurable (measurableSet_toMeasurable _ _))
    have hreg : ∀ t ∈ E, t ∈ reg σ := fun t ht => h3 ▸ mem_iUnion.2 ⟨m, ht.1⟩
    have e := hausdorff_image_eq_lintegral hσ hEm (fun t ht => (hreg t ht).1)
      (fun x hx y hy hxy => by rw [← h5 m x hx.1, hxy, h5 m y hy.1])
    have e0 : μH[1] (σ '' E) = 0 :=
      measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) hN'
    rw [e0, eq_comm, lintegral_eq_zero_iff (measurable_deriv σ).eNorm] at e
    filter_upwards [(ae_restrict_iff' hEm).1 e] with t ht htE
    have := ht htE
    simp only [Pi.zero_apply, eNorm_eq_zero] at this
    exact (hreg t htE).2 this
  filter_upwards [ae_all_iff.2 key] with t ht htN htr
  rw [← h3] at htr
  obtain ⟨m, hm⟩ := mem_iUnion.1 htr
  exact ht m ⟨hm, subset_toMeasurable _ _ htN⟩

/-! ## The unit normal -/

/-- `n` is a unit normal to `A`: a Borel field of unit vectors such that, along each Lipschitz
curve, `n` is orthogonal to the velocity at almost all the times at which the curve is in `A`. -/
structure IsUnitNormal (A : Set E2) (n : E2 → E2) : Prop where
  measurable : Measurable n
  norm_eq_one : ∀ x, ‖n x‖ = 1
  orthogonal : ∀ (σ : ℝ → E2) (K : ℝ≥0), LipschitzWith K σ →
    ∀ᵐ t, σ t ∈ A → ⟪n (σ t), deriv σ t⟫ = 0

/-- A normal to `A` is a normal to its subsets. -/
lemma IsUnitNormal.mono {A B : Set E2} {n : E2 → E2} (h : IsUnitNormal A n) (hBA : B ⊆ A) :
    IsUnitNormal B n :=
  ⟨h.measurable, h.norm_eq_one, fun σ K hσ => by
    filter_upwards [h.orthogonal σ K hσ] with t ht htB using ht (hBA htB)⟩

/-- The normal to a subset `A` of a level set of `h`: it suffices that `h` is differentiable at the
points `x` of `A` and that `n(x)` is orthogonal to the kernel of `Dh(x)`, e.g.
`n(x) = ∇h(x)/‖∇h(x)‖` if `∇h(x) ≠ 0`. -/
lemma IsUnitNormal.of_level {A : Set E2} {n : E2 → E2} (hn : Measurable n) (hn1 : ∀ x, ‖n x‖ = 1)
    {h : E2 → ℝ} {c : ℝ} (hc : ∀ x ∈ A, h x = c) (hd : ∀ x ∈ A, DifferentiableAt ℝ h x)
    (hker : ∀ x ∈ A, ∀ w, fderiv ℝ h x w = 0 → ⟪n x, w⟫ = 0) : IsUnitNormal A n := by
  refine ⟨hn, hn1, fun σ K hσ => ?_⟩
  filter_upwards [hσ.ae_differentiableAt_real, ae_accPt (σ ⁻¹' A)] with t ht hacc htA
  refine hker _ htA _ ?_
  have h1 : HasDerivAt (fun s => h (σ s)) (fderiv ℝ h (σ t) (deriv σ t)) t :=
    (hd _ htA).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
  exact deriv_eq_of_eqOn (hacc htA) htA h1 (hasDerivAt_const t c) fun s hs => hc _ hs

/-- **Existence of the normal** to a Borel set contained in a countable union of Lipschitz
curves. -/
theorem exists_isUnitNormal {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A) :
    ∃ n, IsUnitNormal A n := by
  classical
  obtain ⟨C⟩ := exists_curveParam hA hc
  have hpm : ∀ k, Measurable (C.p k) := fun k =>
    let ⟨_, h⟩ := C.lip_p k; h.continuous.measurable
  -- the normal on the `k`-th arc
  let w : ℕ → E2 → E2 := fun k x => rot90 (deriv (C.σ k) (C.p k x))
  have hw : ∀ k, Measurable (w k) := fun k =>
    continuous_rot90.measurable.comp ((measurable_deriv _).comp (hpm k))
  obtain ⟨f, hf, hfe⟩ := exists_measurable_piecewise (fun k => C.σ k '' C.F k)
    (fun k => C.measurableSet_image (C.meas k) subset_rfl) w hw
    (C.disj.mono fun i j h => by simp only [h.inter_eq, eqOn_empty])
  let e : E2 := EuclideanSpace.single 0 1
  let n : E2 → E2 := fun x => if f x = 0 then e else ‖f x‖⁻¹ • f x
  have hn : Measurable n := Measurable.ite (hf (measurableSet_singleton 0)) measurable_const
    (hf.norm.inv.smul hf)
  refine ⟨n, hn, fun x => ?_, fun σ K hσ => ?_⟩
  · by_cases h : f x = 0
    · simp [n, h, e]
    · simp only [n, ite_eq_right h, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)
  · have hdk : ∀ k, ∀ᵐ t, DifferentiableAt ℝ (fun t => C.p k (σ t)) t := fun k => by
      obtain ⟨L, hL⟩ := C.lip_p k
      exact (hL.comp hσ).ae_differentiableAt_real
    filter_upwards [hσ.ae_differentiableAt_real, ae_notMem_reg_of_null C.null hσ,
      ae_all_iff.2 fun k => ae_accPt (σ ⁻¹' (C.σ k '' C.F k)), ae_all_iff.2 hdk]
      with t h1 h2 h3 h4 htA
    by_cases hU : σ t ∈ ⋃ k, C.σ k '' C.F k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hU
      obtain ⟨s, hs, hst⟩ := hk
      have hps : C.p k (σ t) = s := by rw [← hst, C.leftInv k s hs]
      have hd : DifferentiableAt ℝ (C.σ k) (C.p k (σ t)) := hps ▸ (C.sub_reg k hs).1
      have h5 : HasDerivAt (fun r => C.σ k (C.p k (σ r)))
          (deriv (fun t => C.p k (σ t)) t • deriv (C.σ k) (C.p k (σ t))) t :=
        hd.hasDerivAt.scomp t (h4 k).hasDerivAt
      have h6 := deriv_eq_of_eqOn (h3 k ⟨s, hs, hst⟩) ⟨s, hs, hst⟩ h1.hasDerivAt h5 (by
        rintro r ⟨s', hs', hr⟩
        simp only
        rw [← hr, C.leftInv k s' hs'])
      have h7 : f (σ t) = rot90 (deriv (C.σ k) (C.p k (σ t))) := hfe k ⟨s, hs, hst⟩
      have h8 : f (σ t) ≠ 0 := by
        rw [h7, ← norm_ne_zero_iff, norm_rot90, hps]
        exact norm_ne_zero_iff.2 (C.sub_reg k hs).2
      simp only [n, ite_eq_right h8]
      rw [h7, h6, real_inner_smul_left, real_inner_smul_right, inner_rot90_self, mul_zero, mul_zero]
    · have : deriv σ t = 0 := by
        by_contra h0
        exact h2 ⟨htA, hU⟩ ⟨h1, h0⟩
      rw [this, inner_zero_right]

/-- **Uniqueness of the normal**, up to the sign, `ℋ¹`-a.e. on `A`. -/
theorem IsUnitNormal.ae_eq_or_eq_neg {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A)
    {n n' : E2 → E2} (h : IsUnitNormal A n) (h' : IsUnitNormal A n') :
    ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ A → n' x = n x ∨ n' x = -n x := by
  obtain ⟨C⟩ := exists_curveParam hA hc
  refine C.ae_of_param fun k => ?_
  obtain ⟨K, hK⟩ := C.lip k
  filter_upwards [h.orthogonal _ K hK, h'.orthogonal _ K hK] with t h1 h2 ht
  have htA : C.σ k t ∈ A := C.sub (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
  exact eq_or_eq_neg_of_inner_eq_zero (h.norm_eq_one _) (h'.norm_eq_one _) (C.sub_reg k ht).2
    (h1 htA) (h2 htA)

lemma IsUnitNormal.ae_abs_inner_eq {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A)
    {n n' : E2 → E2} (h : IsUnitNormal A n) (h' : IsUnitNormal A n') :
    ∀ᵐ x ∂(μH[1] : Measure E2).restrict A, ∀ u, |⟪n' x, u⟫| = |⟪n x, u⟫| := by
  rw [ae_restrict_iff' hA]
  filter_upwards [h.ae_eq_or_eq_neg hA hc h'] with x hx hxA u
  rcases hx hxA with e | e
  · rw [e]
  · rw [e, inner_neg_left, abs_neg]

/-! ## The crossing formula -/

/-- Change of variables on a set where `h : ℝ → ℝ` has the left inverse `q`. -/
lemma lintegral_piece {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {q : ℝ → ℝ}
    (hq : Measurable q) {E : Set ℝ} (hE : MeasurableSet E) (hd : ∀ t ∈ E, DifferentiableAt ℝ h t)
    (hinv : ∀ t ∈ E, q (h t) = t) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t in E, G t * ‖deriv h t‖ₑ = ∫⁻ r, (h '' E).indicator (fun r => G (q r)) r := by
  have hinj : InjOn h E := fun x hx y hy hxy => by rw [← hinv x hx, hxy, hinv y hy]
  have hm : MeasurableSet (h '' E) :=
    hE.image_of_continuousOn_injOn hh.continuous.continuousOn hinj
  have e := lintegral_image_curve hh hE hd hinj (hG.comp hq)
  rw [hausdorffMeasure_real] at e
  rw [lintegral_indicator hm]
  refine Eq.trans ?_ e.symm
  refine setLIntegral_congr_fun hE fun t ht => ?_
  simp only [Function.comp_apply, hinv t ht]

/-- **Paper `eq:crossing`** For a Borel set `A ⊂ ℝ²` contained in a countable union of Lipschitz
curves (e.g. `A = ∂D` with `D` admissible), with unit normal `n` (`IsUnitNormal`, see
the introduction of this file), orthogonal unit vectors `u`, `v`
and a Borel function `g ≥ 0`, `∫_A g |⟨n,u⟩| dℋ¹ = ∫_ℝ ∑_{x ∈ A, ⟨x,v⟩ = r} g(x) dr`. -/
theorem IsUnitNormal.crossing {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A)
    {n : E2 → E2} (hn : IsUnitNormal A n) {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) {g : E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in A, g x * ‖⟪n x, u⟫‖ₑ ∂μH[1] = ∫⁻ r, ∑' x : {x | x ∈ A ∧ ⟪x, v⟫ = r}, g x := by
  obtain ⟨C⟩ := exists_curveParam hA hc
  have hπ : LipschitzWith 1 fun x : E2 => ⟪x, v⟫ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm, NNReal.coe_one, one_mul]
    simpa [hv] using abs_real_inner_le_norm (x - y) v
  -- the projected curves and their pieces
  let h : ℕ → ℝ → ℝ := fun k t => ⟪C.σ k t, v⟫
  have hh : ∀ k, ∃ K : ℝ≥0, LipschitzWith K (h k) := fun k =>
    let ⟨K, hK⟩ := C.lip k; ⟨1 * K, hπ.comp hK⟩
  have hder : ∀ k, ∀ t ∈ C.F k, HasDerivAt (h k) ⟪deriv (C.σ k) t, v⟫ t := fun k t ht => by
    have := (C.sub_reg k ht).1.hasDerivAt.inner ℝ (hasDerivAt_const t v)
    simpa [h] using this
  choose Q q h1 h2 h3 h4 h5 using fun k => exists_pieces (h k)
  have hqm : ∀ k m, Measurable (q k m) := fun k m =>
    let ⟨_, hq⟩ := h4 k m; hq.continuous.measurable
  let E : ℕ × ℕ → Set ℝ := fun j => C.F j.1 ∩ Q j.1 j.2
  have hE : ∀ j, MeasurableSet (E j) := fun j => (C.meas _).inter (h1 _ _)
  let S : ℕ × ℕ → Set E2 := fun j => C.σ j.1 '' E j
  have hSdisj : ∀ i j x, x ∈ S i → x ∈ S j → i = j := by
    rintro ⟨k, m⟩ ⟨k', m'⟩ x ⟨t, ht, htx⟩ ⟨t', ht', htx'⟩
    have hk : k = k' := by
      by_contra hne
      exact disjoint_left.1 (C.disj hne) ⟨t, ht.1, htx⟩ ⟨t', ht'.1, htx'⟩
    subst hk
    have htt : t = t' := C.injOn k ht.1 ht'.1 (htx.trans htx'.symm)
    subst htt
    have hm : m = m' := by
      by_contra hne
      exact disjoint_left.1 (h2 k hne) ht.2 ht'.2
    rw [hm]
  -- the integral on `A`
  have hL : ∫⁻ x in A, g x * ‖⟪n x, u⟫‖ₑ ∂μH[1] =
      ∑' j : ℕ × ℕ, ∫⁻ t in E j, g (C.σ j.1 t) * ‖deriv (h j.1) t‖ₑ := by
    have hmeas : Measurable fun x => g x * ‖⟪n x, u⟫‖ₑ :=
      hg.mul (((continuous_id.inner continuous_const).measurable.comp hn.measurable).eNorm)
    rw [C.lintegral_eq hmeas, tsum_prod']
    refine tsum_congr fun k => ?_
    obtain ⟨K, hK⟩ := C.lip k
    have e1 : ∫⁻ t in C.F k, g (C.σ k t) * ‖⟪n (C.σ k t), u⟫‖ₑ * ‖deriv (C.σ k) t‖ₑ =
        ∫⁻ t in C.F k, g (C.σ k t) * ‖deriv (h k) t‖ₑ := by
      refine setLIntegral_congr_fun_ae (C.meas k) ?_
      filter_upwards [hn.orthogonal _ K hK] with t ht htF
      have htA : C.σ k t ∈ A := C.sub (mem_iUnion.2 ⟨k, t, htF, rfl⟩)
      have e := abs_inner_mul_norm (hn.norm_eq_one (C.σ k t)) hu hv huv (ht htA)
      rw [mul_assoc, (hder k t htF).deriv]
      congr 1
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact congrArg _ e
    have hEu : ⋃ m, E (k, m) = C.F k ∩ reg (h k) := by
      rw [← h3 k, inter_iUnion]
    have e2 : C.F k = (⋃ m, E (k, m)) ∪ (C.F k \ reg (h k)) := by
      rw [hEu, inter_union_sdiff]
    have hEd : Pairwise (Disjoint on fun m => E (k, m)) := fun i j hij =>
      (h2 k hij).mono inter_subset_right inter_subset_right
    have e3 : ∫⁻ t in C.F k \ reg (h k), g (C.σ k t) * ‖deriv (h k) t‖ₑ = 0 := by
      rw [setLIntegral_congr_fun (MeasurableSet.diff (C.meas k) (measurableSet_reg _))
        (g := fun _ => 0)]
      · simp
      · intro t ht
        have : deriv (h k) t = 0 := by
          by_contra h0
          exact ht.2 ⟨(hder k t ht.1).differentiableAt, h0⟩
        simp [this]
    rw [e1]
    conv_lhs => rw [e2]
    rw [lintegral_union (MeasurableSet.diff (C.meas k) (measurableSet_reg _)), e3, add_zero,
      lintegral_iUnion (fun m => hE (k, m)) hEd]
    rw [hEu]
    exact disjoint_sdiff_right.mono_left inter_subset_right
  -- the sum on a line, for one piece
  have hfib : ∀ j r, ∑' x, (S j ∩ {x | ⟪x, v⟫ = r}).indicator g x =
      (h j.1 '' E j).indicator (fun r => g (C.σ j.1 (q j.1 j.2 r))) r := by
    intro j r
    by_cases hr : r ∈ h j.1 '' E j
    · obtain ⟨t, ht, rfl⟩ := hr
      rw [indicator_of_mem (mem_image_of_mem _ ht), h5 _ _ t ht.2, tsum_eq_single (C.σ j.1 t),
        indicator_of_mem (show C.σ j.1 t ∈ S j ∩ {x | ⟪x, v⟫ = h j.1 t} from
          ⟨mem_image_of_mem _ ht, rfl⟩)]
      intro y hy
      refine indicator_of_notMem ?_ _
      rintro ⟨⟨s, hs, rfl⟩, hsv⟩
      apply hy
      have : h j.1 s = h j.1 t := hsv
      rw [← h5 _ _ s hs.2, this, h5 _ _ t ht.2]
    · rw [indicator_of_notMem hr, tsum_eq_zero_iff]
      intro y
      refine indicator_of_notMem ?_ _
      rintro ⟨⟨s, hs, rfl⟩, hsv⟩
      exact hr ⟨s, hs, hsv⟩
  -- the rest of `A` has a null projection
  have hnull : volume ((fun x : E2 => ⟪x, v⟫) '' (A \ ⋃ j, S j)) = 0 := by
    rw [← hausdorffMeasure_real]
    refine measure_mono_null (t := (fun x : E2 => ⟪x, v⟫) '' (A \ ⋃ k, C.σ k '' C.F k) ∪
      ⋃ k, h k '' (reg (h k))ᶜ) ?_ (measure_union_null (hausdorff_image_null hπ C.null)
      (measure_iUnion_null fun k => let ⟨_, hK⟩ := hh k; hausdorff_image_crit hK))
    rintro _ ⟨x, ⟨hxA, hx⟩, rfl⟩
    by_cases hU : x ∈ ⋃ k, C.σ k '' C.F k
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hU
      refine Or.inr (mem_iUnion.2 ⟨k, t, fun hreg => hx ?_, rfl⟩)
      rw [← h3 k] at hreg
      obtain ⟨m, hm⟩ := mem_iUnion.1 hreg
      exact mem_iUnion.2 ⟨(k, m), t, ⟨ht, hm⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hxA, hU⟩, rfl⟩
  have hR : ∫⁻ r, ∑' x : {x | x ∈ A ∧ ⟪x, v⟫ = r}, g x =
      ∫⁻ r, ∑' j, (h j.1 '' E j).indicator (fun r => g (C.σ j.1 (q j.1 j.2 r))) r := by
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with r hr
    simp only [← hfib]
    rw [tsum_comm, tsum_subtype {x | x ∈ A ∧ ⟪x, v⟫ = r} g]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A ∧ ⟪x, v⟫ = r
    · have hxS : x ∈ ⋃ j, S j := by
        by_contra hxS
        exact hr ⟨x, ⟨hx.1, hxS⟩, hx.2⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxS
      rw [indicator_of_mem (show x ∈ {x | x ∈ A ∧ ⟪x, v⟫ = r} from hx), tsum_eq_single j,
        indicator_of_mem (show x ∈ S j ∩ {x | ⟪x, v⟫ = r} from ⟨hj, hx.2⟩)]
      intro i hi
      refine indicator_of_notMem ?_ _
      rintro ⟨hxi, -⟩
      exact hi (hSdisj i j x hxi hj)
    · rw [indicator_of_notMem (show x ∉ {x | x ∈ A ∧ ⟪x, v⟫ = r} from hx), eq_comm,
        tsum_eq_zero_iff]
      intro j
      refine indicator_of_notMem ?_ _
      rintro ⟨⟨t, ht, rfl⟩, hxv⟩
      exact hx ⟨C.sub (mem_iUnion.2 ⟨j.1, t, ht.1, rfl⟩), hxv⟩
  rw [hL, hR, lintegral_tsum fun j => ?_]
  · refine tsum_congr fun j => ?_
    obtain ⟨K, hK⟩ := hh j.1
    exact lintegral_piece hK (hqm _ _) (hE j) (fun t ht => (hder _ t ht.1).differentiableAt)
      (fun t ht => h5 _ _ t ht.2) (hg.comp (C.continuous j.1).measurable)
  · obtain ⟨K, hK⟩ := hh j.1
    have hm : MeasurableSet (h j.1 '' E j) :=
      (hE j).image_of_continuousOn_injOn hK.continuous.continuousOn
        fun x hx y hy hxy => by rw [← h5 _ _ x hx.2, hxy, h5 _ _ y hy.2]
    exact (((hg.comp (C.continuous j.1).measurable).comp (hqm _ _)).indicator hm).aemeasurable

/-! ## A choice of the normal -/

open Classical in
/-- A unit normal to `A`, if it exists (see `isUnitNormal_unitNormal`); a constant field
otherwise. -/
def unitNormal (A : Set E2) : E2 → E2 :=
  if h : ∃ n, IsUnitNormal A n then h.choose else fun _ => EuclideanSpace.single 0 1

lemma isUnitNormal_unitNormal {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A) :
    IsUnitNormal A (unitNormal A) := by
  have h := exists_isUnitNormal hA hc
  rw [unitNormal, dite_eq_left h]
  exact h.choose_spec

lemma norm_unitNormal (A : Set E2) (x : E2) : ‖unitNormal A x‖ = 1 := by
  by_cases h : ∃ n, IsUnitNormal A n
  · rw [unitNormal, dite_eq_left h]; exact h.choose_spec.norm_eq_one x
  · rw [unitNormal, dite_eq_right h]; simp

lemma measurable_unitNormal (A : Set E2) : Measurable (unitNormal A) := by
  by_cases h : ∃ n, IsUnitNormal A n
  · rw [unitNormal, dite_eq_left h]; exact h.choose_spec.measurable
  · rw [unitNormal, dite_eq_right h]; exact measurable_const

end Billiard3D

end
