import Billiard3D.Persistence.CouplesCos
import Billiard3D.Persistence.PartnerJac
import Billiard3D.Persistence.PartnerBack

/-!
# The functions on the pairs of the second family (for Paper `prop:persistence`)

Let `q i j`, `V i j` be the couples of a level. The image under the partner maps of the measures
`q i j dμ_i` is `q' j dμ'_j`, where `q' j` is Hölder with the same constant as `q i j`, up to a factor.
-/

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `∫_B g d(ρ dξ)` for `B ⊂ D` measurable and any `g`. -/
lemma Params.IsGenStdPair.setLIntegral_chart {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ)
    {B : Set E2} (hB : MeasurableSet B) (hBD : B ⊆ ℓ.D) (g : E2 → ℝ≥0∞) :
    ∫⁻ ξ in B, g ξ ∂ℓ.chartMeas = ∫⁻ ξ in B, ENNReal.ofReal (ℓ.ρ ξ) * g ξ := by
  have h1 : AEMeasurable (fun z => ENNReal.ofReal (ℓ.ρ z)) (volume.restrict ℓ.D) :=
    (h.integrableOn_ρ.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have e : (volume.restrict ℓ.D).restrict B = volume.restrict B := by
    rw [Measure.restrict_restrict hB, inter_eq_left.2 hBD]
  rw [StdPair.chartMeas, restrict_withDensity hB, e,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      (h1.mono_measure (Measure.restrict_mono hBD le_rfl)) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

lemma Params.IsGenStdPair.chartMeas_ball_pos {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ)
    {B : Set E2} (hB : IsOpen B) (hne : B.Nonempty) (hBD : B ⊆ ℓ.D) : 0 < ℓ.chartMeas B := by
  have k := h.setLIntegral_chart hB.measurableSet hBD 1
  simp only [Pi.one_apply, mul_one, lintegral_one, Measure.restrict_apply_univ] at k
  rw [k, pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff'
    ((h.integrableOn_ρ.mono_set hBD).aestronglyMeasurable.aemeasurable).ennreal_ofReal] at h0
  have h1 : ∀ᵐ ξ ∂(volume.restrict B), False := by
    filter_upwards [h0, ae_restrict_mem hB.measurableSet] with ξ h1 h2
    exact (ENNReal.ofReal_pos.2 (h.ρ_pos ξ (hBD h2))).ne' h1
  have h2 := Measure.restrict_eq_zero.1 (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h1))
  exact (hB.measure_pos volume hne).ne' h2

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' : Coll} {e h H Hp M M' : ℝ}

/-- The points with `q i j > 0`. -/
def Couples.supp (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (i : 𝒢.ι) (j : 𝒢'.ι) : Set E2 :=
  {ξ ∈ (𝒢.pair i).D | 0 < K.q i j ξ}

/-- The density at `V ξ` of the image of the measure of the pair `i`, with respect to that of the pair
`j`. -/
def Couples.fac (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (i : 𝒢.ι) (j : 𝒢'.ι) (ξ : E2) : ℝ :=
  𝒢.p i * (𝒢.pair i).ρ ξ /
    (𝒢'.p j * (𝒢'.pair j).ρ (K.V i j ξ) * |(fderiv ℝ (K.V i j) ξ).det|)

open Classical in
/-- The function `𝔮'` on the pair `j` of `𝒢'`. -/
def Couples.q' (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (j : 𝒢'.ι) (y : E2) : ℝ :=
  if h : ∃ x : 𝒢.ι × E2, x.2 ∈ K.supp x.1 j ∧ K.V x.1 j x.2 = y then
    K.q h.choose.1 j h.choose.2 * K.fac h.choose.1 j h.choose.2 else 0

/-- The partner maps are injective and differentiable. -/
structure Couples.Smooth (K : T.Couples P 𝒢 𝒢' e h H Hp M M') : Prop where
  gen : ∀ i, P.IsGenStdPair (𝒢.pair i)
  gen' : ∀ j, P.IsGenStdPair (𝒢'.pair j)
  isOpen : ∀ i j, IsOpen (K.supp i j)
  inj : ∀ i j, InjOn (K.V i j) (K.supp i j)
  deriv : ∀ i j, ∀ ξ ∈ K.supp i j, HasFDerivAt (K.V i j) (fderiv ℝ (K.V i j) ξ) ξ ∧
    (fderiv ℝ (K.V i j) ξ).det ≠ 0

namespace Couples.Smooth

variable {K : T.Couples P 𝒢 𝒢' e h H Hp M M'} (hK : K.Smooth) {i : 𝒢.ι} {j : 𝒢'.ι} {ξ : E2}
include hK

omit hK in
lemma mem' (hξ : ξ ∈ K.supp i j) : K.V i j ξ ∈ (𝒢'.pair j).D :=
  ((K.part i j).partner ξ hξ.1 hξ.2).mem

lemma fac_pos (hξ : ξ ∈ K.supp i j) : 0 < K.fac i j ξ := by
  have h1 := (hK.gen i).ρ_pos ξ hξ.1
  have h2 := (hK.gen' j).ρ_pos _ (mem' hξ)
  have h3 := abs_pos.2 (hK.deriv i j ξ hξ).2
  have h4 := 𝒢.p_pos i
  have h5 := 𝒢'.p_pos j
  unfold fac; positivity

lemma q'_eq (hξ : ξ ∈ K.supp i j) : K.q' j (K.V i j ξ) = K.q i j ξ * K.fac i j ξ := by
  have h : ∃ x : 𝒢.ι × E2, x.2 ∈ K.supp x.1 j ∧ K.V x.1 j x.2 = K.V i j ξ := ⟨(i, ξ), hξ, rfl⟩
  have e : K.q' j (K.V i j ξ) =
    K.q h.choose.1 j h.choose.2 * K.fac h.choose.1 j h.choose.2 := dif_pos h
  rw [e]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = x at h1 h2
  obtain ⟨i', ξ'⟩ := x
  obtain rfl : i' = i := K.inj i' i j ξ' h1.1 ξ hξ.1 h1.2 hξ.2 h2
  obtain rfl : ξ' = ξ := hK.inj i' j h1 hξ h2
  rfl

omit hK in
lemma q'_zero {y : E2} (h : ¬ ∃ x : 𝒢.ι × E2, x.2 ∈ K.supp x.1 j ∧ K.V x.1 j x.2 = y) :
    K.q' j y = 0 := dif_neg h

lemma q'_nonneg (y : E2) : 0 ≤ K.q' j y := by
  by_cases h : ∃ x : 𝒢.ι × E2, x.2 ∈ K.supp x.1 j ∧ K.V x.1 j x.2 = y
  · obtain ⟨x, hx, rfl⟩ := h
    rw [hK.q'_eq hx]
    exact mul_nonneg hx.2.le (hK.fac_pos hx).le
  · rw [q'_zero h]

lemma continuousOn : ContinuousOn (K.V i j) (K.supp i j) := fun ξ hξ =>
  (hK.deriv i j ξ hξ).1.continuousAt.continuousWithinAt

lemma measurableSet_image {B : Set E2} (hB : MeasurableSet B) (hBS : B ⊆ K.supp i j) :
    MeasurableSet (K.V i j '' B) :=
  hB.image_of_continuousOn_injOn (hK.continuousOn.mono hBS) ((hK.inj i j).mono hBS)

/-- The change of variables. -/
lemma lintegral_image {B : Set E2} (hB : MeasurableSet B) (hBS : B ⊆ K.supp i j) {f : E2 → ℝ}
    {F : E2 → ℝ≥0∞} (hF : ∀ ξ ∈ B, F (K.V i j ξ) = ENNReal.ofReal (f ξ * K.fac i j ξ)) :
    ENNReal.ofReal (𝒢'.p j) * ∫⁻ y in K.V i j '' B, F y ∂(𝒢'.pair j).chartMeas =
      ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ in B, ENNReal.ofReal (f ξ) ∂(𝒢.pair i).chartMeas := by
  have hBD : B ⊆ (𝒢.pair i).D := fun ξ hξ => (hBS hξ).1
  have hVD : K.V i j '' B ⊆ (𝒢'.pair j).D := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact mem' (hBS hξ)
  rw [(hK.gen' j).setLIntegral_chart (hK.measurableSet_image hB hBS) hVD,
    (hK.gen i).setLIntegral_chart hB hBD,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
      (fun ξ hξ => (hK.deriv i j ξ (hBS hξ)).1.hasFDerivWithinAt) ((hK.inj i j).mono hBS),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hB fun ξ hξ => ?_
  have h1 := (hK.gen i).ρ_pos ξ (hBD hξ)
  have h2 := (hK.gen' j).ρ_pos _ (mem' (hBS hξ))
  have h3 := abs_pos.2 (hK.deriv i j ξ (hBS hξ)).2
  have h4 := 𝒢.p_pos i
  have h5 := 𝒢'.p_pos j
  simp only [hF ξ hξ]
  rw [← ENNReal.ofReal_mul h2.le, ← ENNReal.ofReal_mul h3.le, ← ENNReal.ofReal_mul h5.le,
    ← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul h4.le]
  congr 1
  unfold fac
  field_simp

/-- The image of the measures `q i j dμ_i` is `q' j dμ'_j`: in the paper,
`(𝔳_k)_*(𝔮_k μ_k) = 𝔮'_k μ'_k`. -/
theorem push_eq (j : 𝒢'.ι) {A : Set E2} (hA : MeasurableSet A) :
    ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A}, ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas =
      ENNReal.ofReal (𝒢'.p j) * ∫⁻ y in A, ENNReal.ofReal (K.q' j y) ∂(𝒢'.pair j).chartMeas := by
  obtain ⟨B, hB⟩ : ∃ B : 𝒢.ι → Set E2, ∀ i, B i = K.supp i j ∩ K.V i j ⁻¹' A := ⟨_, fun _ => rfl⟩
  have hBS : ∀ i, B i ⊆ K.supp i j := fun i => by rw [hB]; exact inter_subset_left
  have hBm : ∀ i, MeasurableSet (B i) := fun i => by
    rw [hB]; exact measurableSet_inter_preimage hK.continuousOn (hK.isOpen i j).measurableSet hA
  have hWm := fun i => hK.measurableSet_image (hBm i) (hBS i)
  have e1 : ∀ i, ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A},
      ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas =
      ∫⁻ ξ in B i, ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas := fun i => by
    have hE : K.supp i j ∩ {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A} = B i := by
      rw [hB]; ext ξ
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1.1, h2⟩
    rw [← hE, ← setLIntegral_indicator (hK.isOpen i j).measurableSet]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(hK.gen i).ae_chartMeas] with ξ hξ
    by_cases h0 : 0 < K.q i j ξ
    · rw [indicator_of_mem (show ξ ∈ K.supp i j from ⟨hξ, h0⟩)]
    · rw [indicator_of_notMem (show ξ ∉ K.supp i j from fun h => h0 h.2), ENNReal.ofReal_of_nonpos (not_lt.1 h0)]
  rw [tsum_congr fun i => by rw [e1 i, ← hK.lintegral_image (hBm i) (hBS i)
    (F := fun y => ENNReal.ofReal (K.q' j y)) fun ξ hξ => by rw [hK.q'_eq (hBS i hξ)]],
    ENNReal.tsum_mul_left]
  congr 1
  have hdis : Pairwise (Function.onFun Disjoint fun i => K.V i j '' B i) := fun i i' hne => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨ξ, hξ, rfl⟩ ⟨ζ, hζ, he⟩
    exact hne (K.inj i i' j ξ (hBS i hξ).1 ζ (hBS i' hζ).1 (hBS i hξ).2 (hBS i' hζ).2 he.symm)
  rw [← lintegral_iUnion hWm hdis]
  have hU : (⋃ i, K.V i j '' B i) ⊆ A := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [hB] at hξ; exact hξ.2
  have hUm := MeasurableSet.iUnion hWm
  rw [← inter_union_diff A (⋃ i, K.V i j '' B i), inter_eq_right.2 hU,
    lintegral_union (hA.diff hUm) disjoint_sdiff_right]
  have e2 : ∫⁻ y in A \ ⋃ i, K.V i j '' B i, ENNReal.ofReal (K.q' j y) ∂(𝒢'.pair j).chartMeas =
      ∫⁻ y in A \ ⋃ i, K.V i j '' B i, 0 ∂(𝒢'.pair j).chartMeas := by
    refine setLIntegral_congr_fun (hA.diff hUm) fun y hy => ?_
    rw [q'_zero, ENNReal.ofReal_zero]
    rintro ⟨⟨i, ξ⟩, h1, rfl⟩
    exact hy.2 (mem_iUnion.2 ⟨i, ξ, by rw [hB]; exact ⟨h1, hy.1⟩, rfl⟩)
  rw [e2, lintegral_zero, add_zero]

/-- The densities are at most `G`, if the partner maps multiply the measures by at most `G`. -/
theorem fac_le {G : ℝ} (hG : 0 ≤ G) (hd : K.Dens G)
    (hc : ∀ i j, ∀ ξ ∈ K.supp i j, ContinuousAt (K.fac i j) ξ) (hξ : ξ ∈ K.supp i j) :
    K.fac i j ξ ≤ G := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, h1, h2⟩ := exists_between hlt
  have ht : 0 < t := hG.trans_lt h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ((hK.isOpen i j).mem_nhds hξ)
    ((hc i j ξ hξ).eventually (lt_mem_nhds h2)))
  obtain ⟨B, hB⟩ : ∃ B, B = Metric.ball ξ ε := ⟨_, rfl⟩
  rw [← hB] at hball
  have hBS : B ⊆ K.supp i j := fun x hx => (hball hx).1
  have hBD : B ⊆ (𝒢.pair i).D := fun x hx => (hBS hx).1
  have hBm : MeasurableSet B := hB ▸ measurableSet_ball
  have hBpos := (hK.gen i).chartMeas_ball_pos (hB ▸ Metric.isOpen_ball)
    (hB ▸ ⟨ξ, Metric.mem_ball_self hε⟩) hBD
  have hBfin : (𝒢.pair i).chartMeas B ≠ ∞ := by
    refine ((measure_mono (subset_univ B)).trans_lt ?_).ne
    rw [(hK.gen i).chartMeas_univ]; exact ENNReal.one_lt_top
  have hWm := hK.measurableSet_image hBm hBS
  have hp := 𝒢.p_pos i
  have k1 : ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas B ≤
      ENNReal.ofReal (G * 𝒢'.p j) * (𝒢'.pair j).chartMeas (K.V i j '' B) := by
    refine le_trans ?_ ((ENNReal.le_tsum i).trans (hd j _ hWm))
    have hsub : B ⊆ {x ∈ (𝒢.pair i).D | 0 < K.q i j x ∧ K.V i j x ∈ K.V i j '' B} :=
      fun x hx => ⟨hBD hx, (hBS hx).2, mem_image_of_mem _ hx⟩
    exact mul_le_mul_right (measure_mono hsub) _
  have k2 := hK.lintegral_image hBm hBS (F := 1) (f := fun x => (K.fac i j x)⁻¹) fun x hx => by
    rw [inv_mul_cancel₀ (hK.fac_pos (hBS hx)).ne', ENNReal.ofReal_one]; rfl
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] at k2
  have k3 : ∫⁻ x in B, ENNReal.ofReal (K.fac i j x)⁻¹ ∂(𝒢.pair i).chartMeas ≤
      ENNReal.ofReal t⁻¹ * (𝒢.pair i).chartMeas B := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal
      (inv_anti₀ ht (hball hx).2.le)
  rw [ENNReal.ofReal_mul hG, mul_assoc, k2] at k1
  have k4 := k1.trans (mul_le_mul_right (mul_le_mul_right k3 _) _)
  have k5 : ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas B ≤
      ENNReal.ofReal (G * t⁻¹) * (ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas B) := by
    refine k4.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hG]; ring
  have hx0 : ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas B ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hp).ne' hBpos.ne'
  have hxt : ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
  have k6 : ENNReal.ofReal (G * t⁻¹) < 1 := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    rw [← div_eq_mul_inv, div_lt_one ht]; exact h1
  have k7 := ENNReal.mul_lt_mul_left hx0 hxt k6
  rw [one_mul] at k7
  exact absurd k5 (not_le.2 k7)

end Couples.Smooth

end Table

end Billiard3D
