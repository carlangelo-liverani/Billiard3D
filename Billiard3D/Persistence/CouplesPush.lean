module

public import Billiard3D.Persistence.CouplesStep

/-!
# The couples after one collision: the images of the measures (for Paper `prop:persistence`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

/-- A sum over the descendants of all the pairs. -/
lemma Gen.tsum_lintegral {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2} (hG : T.Gen P 𝒢 𝒢₁ π Y)
    (hT : T.Adm P) {g : 𝒢.ι → E2 → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∑' U, ENNReal.ofReal (𝒢₁.p U) * ∫⁻ w, g (π U) (Y U w) ∂(𝒢₁.pair U).chartMeas =
      ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, g i ξ ∂(𝒢.pair i).chartMeas := by
  rw [← (Equiv.sigmaFiberEquiv π).tsum_eq, tsum_sigma']
  refine tsum_congr fun i => ?_
  rw [← hG.lintegral hT i (hg i)]
  refine tsum_congr fun j => ?_
  obtain ⟨j, rfl⟩ := j
  rfl

lemma measurable_indicator_ofReal {f : E2 → ℝ} {E : Set E2} (hE : MeasurableSet E)
    (hf : ContinuousOn f E) : Measurable (E.indicator fun ξ => ENNReal.ofReal (f ξ)) := by
  classical
  have k : Measurable (E.piecewise (fun ξ => ENNReal.ofReal (f ξ)) 0) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hf).measurable_piecewise continuousOn_const hE
  rwa [piecewise_eq_indicator] at k

namespace Step

variable (S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h H Hp M M' C C₀)

lemma continuousOn_hat (i : 𝒢.ι) (j : 𝒢'.ι) : ContinuousOn (S.K.hat C i j) (𝒢.pair i).D :=
  continuousOn_update (S.K.part i j) ((S.gen.pairs i).continuousOn_xf S.adm)

lemma isOpen_pos (i : 𝒢.ι) (j : 𝒢'.ι) : IsOpen {ξ ∈ (𝒢.pair i).D | 0 < S.K.hat C i j ξ} :=
  (S.continuousOn_hat i j).isOpen_inter_preimage (t := Ioi 0)
    (S.gen.pairs i).std.isGen.graph.isOpen isOpen_Ioi

lemma continuousOn_V₁ (i : 𝒢.ι) (j : 𝒢'.ι) :
    ContinuousOn (S.V₁ i j) {ξ ∈ (𝒢.pair i).D | 0 < S.K.hat C i j ξ} := fun ξ hξ => by
  obtain ⟨-, -, -, -, L, -, hL, -⟩ := S.hat.key i j ξ hξ.1 hξ.2
  exact hL.continuousWithinAt

/-- The points where the update is positive and the partner is in `B`. -/
def toSet (i : 𝒢.ι) (j : 𝒢'.ι) (B : Set E2) : Set E2 :=
  {ξ ∈ (𝒢.pair i).D | 0 < S.K.hat C i j ξ} ∩ S.V₁ i j ⁻¹' B

lemma measurableSet_toSet (i : 𝒢.ι) (j : 𝒢'.ι) {B : Set E2} (hB : MeasurableSet B) :
    MeasurableSet (S.toSet i j B) :=
  measurableSet_inter_preimage (S.continuousOn_V₁ i j) (S.isOpen_pos i j).measurableSet hB

/-- The update on the points with the partner in `B`. -/
def toFun (i : 𝒢.ι) (j : 𝒢'.ι) (B : Set E2) : E2 → ℝ≥0∞ :=
  (S.toSet i j B).indicator fun ξ => ENNReal.ofReal (S.K.hat C i j ξ)

lemma measurable_toFun (i : 𝒢.ι) (j : 𝒢'.ι) {B : Set E2} (hB : MeasurableSet B) :
    Measurable (S.toFun i j B) :=
  measurable_indicator_ofReal (S.measurableSet_toSet i j hB)
    ((S.continuousOn_hat i j).mono fun _ hξ => hξ.1.1)

/-- The mass of the updates with the partner in `B`, for a pair `j` of `𝒢'`. -/
lemma tsum_toFun_le' (j : 𝒢'.ι) {B : Set E2} (hB : MeasurableSet B) :
    ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, S.toFun i j B ξ ∂(𝒢.pair i).chartMeas ≤
      ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ B},
        ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas := by
  refine tsum_le_tsum fun i => ?_
  refine mul_le_mul_right ?_ _
  unfold toFun
  rw [lintegral_indicator (S.measurableSet_toSet i j hB)]
  have hsub : S.toSet i j B ⊆ {ξ ∈ (𝒢.pair i).D | S.V₁ i j ξ ∈ B} := fun ξ hξ => ⟨hξ.1.1, hξ.2⟩
  exact (lintegral_mono_set hsub).trans (S.hat.push i j B hB)

lemma tsum_toFun_le (j : 𝒢'.ι) {B : Set E2} (hB : MeasurableSet B) :
    ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, S.toFun i j B ξ ∂(𝒢.pair i).chartMeas ≤
      ENNReal.ofReal (M' * 𝒢'.p j) * (𝒢'.pair j).chartMeas B :=
  (S.tsum_toFun_le' j hB).trans (S.K.push j B hB)

/-- The points of `U` with the update positive and the partner in the subset `A` of `U'`. -/
def Into (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (A : Set E2) : Set E2 :=
  {w ∈ (𝒢₁.pair U).D | 0 < S.f U U' w ∧ ∃ w' ∈ A, S.Rel U U' w w'}

variable {S}

lemma into_eq {U : 𝒢₁.ι} {U' : 𝒢₁'.ι} {A : Set E2} (hA : A ⊆ (𝒢₁'.pair U').D) :
    S.Into U U' A = (𝒢₁.pair U).D ∩ S.Y U ⁻¹' S.toSet (S.π U) (S.π' U') (S.Y' U' '' A) := by
  ext w
  constructor
  · rintro ⟨h1, h2, w', h3, h4⟩
    exact ⟨h1, ⟨S.gen.mem h1, h2⟩, ⟨w', h3, h4.2⟩⟩
  · rintro ⟨h1, ⟨-, h2⟩, ⟨w', h3, h4⟩⟩
    exact ⟨h1, h2, w', h3, hA h3, h4⟩

lemma measurableSet_into {U : 𝒢₁.ι} {U' : 𝒢₁'.ι} {A : Set E2} (hA : A ⊆ (𝒢₁'.pair U').D)
    (hAm : MeasurableSet A) : MeasurableSet (S.Into U U' A) := by
  rw [into_eq hA]
  exact measurableSet_inter_preimage (S.gen.continuousOn U)
    (S.gen.pairs₁ U).std.isGen.graph.isOpen.measurableSet
    (S.measurableSet_toSet _ _ (S.gen'.chartMeas_image S.adm U' hAm hA).1)

variable (S)

/-- The image of the updates on a piece `U'` is at most the image at the level before. -/
theorem tsum_into_le' (U' : 𝒢₁'.ι) {A : Set E2} (hA : A ⊆ (𝒢₁'.pair U').D)
    (hAm : MeasurableSet A) : ∑' U, ENNReal.ofReal (𝒢₁.p U) *
        ∫⁻ w in S.Into U U' A, ENNReal.ofReal (S.f U U' w) ∂(𝒢₁.pair U).chartMeas ≤
      ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i (S.π' U') ξ ∈ S.Y' U' '' A},
          ENNReal.ofReal (S.K.q i (S.π' U') ξ) ∂(𝒢.pair i).chartMeas := by
  obtain ⟨hm, himg⟩ := S.gen'.chartMeas_image S.adm U' hAm hA
  have k1 := S.tsum_toFun_le' (S.π' U') hm
  rw [← S.gen.tsum_lintegral S.adm fun i => S.measurable_toFun i _ hm] at k1
  refine le_trans (tsum_le_tsum fun U => ?_) k1
  refine mul_le_mul_right ?_ _
  rw [← lintegral_indicator (measurableSet_into hA hAm)]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ S.Into U U' A
  · rw [indicator_of_mem hw]
    rw [into_eq hA] at hw
    unfold toFun
    rw [indicator_of_mem (show S.Y U w ∈ _ from hw.2)]
    exact le_rfl
  · rw [indicator_of_notMem hw]; exact zero_le

/-- The image of the updates on a piece `U'` is at most `M'` times the measure of `U'`. -/
theorem tsum_into_le (hM' : 0 ≤ M') (U' : 𝒢₁'.ι) {A : Set E2} (hA : A ⊆ (𝒢₁'.pair U').D)
    (hAm : MeasurableSet A) : ∑' U, ENNReal.ofReal (𝒢₁.p U) *
        ∫⁻ w in S.Into U U' A, ENNReal.ofReal (S.f U U' w) ∂(𝒢₁.pair U).chartMeas ≤
      ENNReal.ofReal (M' * 𝒢₁'.p U') * (𝒢₁'.pair U').chartMeas A := by
  obtain ⟨hm, himg⟩ := S.gen'.chartMeas_image S.adm U' hAm hA
  have k1 := (S.tsum_into_le' U' hA hAm).trans (S.K.push (S.π' U') _ hm)
  rwa [ENNReal.ofReal_mul hM', mul_assoc, himg, ← mul_assoc, ← ENNReal.ofReal_mul hM'] at k1

/-- The image of the measure at the next level is at most the image at the level before: this is
`eq:pers-monotone` of Paper `prop:persistence` for `𝔮'`. -/
theorem push_rel {r : ℝ} (hr : 0 < r) (U' : 𝒢₁'.ι) (A : Set E2)
    (hA : MeasurableSet A) : ∑' U, ENNReal.ofReal (𝒢₁.p U) *
        ∫⁻ w in {w ∈ (𝒢₁.pair U).D | S.V U U' w ∈ A},
          ENNReal.ofReal (S.q r U U' w) ∂(𝒢₁.pair U).chartMeas ≤
      ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i (S.π' U') ξ ∈ S.Y' U' '' (A ∩ (𝒢₁'.pair U').D)},
          ENNReal.ofReal (S.K.q i (S.π' U') ξ) ∂(𝒢.pair i).chartMeas := by
  have hD' := (S.gen'.pairs₁ U').std.isGen.graph.isOpen.measurableSet
  refine le_trans (tsum_le_tsum fun U => ?_)
    (S.tsum_into_le' U' (inter_subset_right (s := A)) (hA.inter hD'))
  refine mul_le_mul_right ?_ _
  have hm := measurableSet_into (S := S) (U := U) (U' := U') subset_rfl hD'
  obtain ⟨B, hB⟩ : ∃ B, B = {w ∈ (𝒢₁.pair U).D | S.V U U' w ∈ A} := ⟨_, rfl⟩
  rw [← hB]
  have e1 : ∫⁻ w in B, ENNReal.ofReal (S.q r U U' w) ∂(𝒢₁.pair U).chartMeas =
      ∫⁻ w in B, (S.Into U U' (𝒢₁'.pair U').D).indicator
        (fun w => ENNReal.ofReal (S.q r U U' w)) w ∂(𝒢₁.pair U).chartMeas := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(S.gen.pairs₁ U).std.isGen.ae_chartMeas] with w hw
    by_cases hg : S.Good U U' w
    · have hmem : w ∈ S.Into U U' (𝒢₁'.pair U').D := ⟨hw, hg.1, _, hg.rel.1, hg.rel⟩
      rw [indicator_of_mem hmem]
    · have : S.q r U U' w = 0 := ite_eq_right hg
      rw [indicator_of_notMem, this, ENNReal.ofReal_zero]
      exact fun hmem => hg ⟨hmem.2.1, let ⟨w', _, h⟩ := hmem.2.2; ⟨w', h⟩⟩
  rw [e1, lintegral_indicator hm, Measure.restrict_restrict hm]
  have hsub : S.Into U U' (𝒢₁'.pair U').D ∩ B ⊆ S.Into U U' (A ∩ (𝒢₁'.pair U').D) := by
    rintro w ⟨⟨h1, h2, w', h3, h4⟩, h5⟩
    rw [hB] at h5
    exact ⟨h1, h2, w', ⟨h4.V_eq ▸ h5.2, h3⟩, h4⟩
  refine (lintegral_mono_set hsub).trans ?_
  refine setLIntegral_mono' (measurableSet_into inter_subset_right (hA.inter hD')) fun w hw => ?_
  exact ENNReal.ofReal_le_ofReal (S.q_le hr hw.1)

/-- The inequality for the images of the measures, at the next level. -/
theorem push_next {r : ℝ} (hr : 0 < r) (hM' : 0 ≤ M') (U' : 𝒢₁'.ι) (A : Set E2)
    (hA : MeasurableSet A) : ∑' U, ENNReal.ofReal (𝒢₁.p U) *
        ∫⁻ w in {w ∈ (𝒢₁.pair U).D | S.V U U' w ∈ A},
          ENNReal.ofReal (S.q r U U' w) ∂(𝒢₁.pair U).chartMeas ≤
      ENNReal.ofReal (M' * 𝒢₁'.p U') * (𝒢₁'.pair U').chartMeas A := by
  have hD' := (S.gen'.pairs₁ U').std.isGen.graph.isOpen.measurableSet
  have hAD : A ∩ (𝒢₁'.pair U').D ⊆ (𝒢₁'.pair U').D := inter_subset_right
  obtain ⟨hm, himg⟩ := S.gen'.chartMeas_image S.adm U' (hA.inter hD') hAD
  have k1 := (S.push_rel hr U' A hA).trans (S.K.push (S.π' U') _ hm)
  rw [ENNReal.ofReal_mul hM', mul_assoc, himg, ← mul_assoc, ← ENNReal.ofReal_mul hM'] at k1
  exact k1.trans (mul_le_mul_right (measure_mono inter_subset_left) _)

/-- The partner maps multiply the measures by at most `G`, on the points with `q > 0`. -/
def _root_.Billiard3D.Table.Couples.Dens (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (G : ℝ) : Prop :=
  ∀ j, ∀ A : Set E2, MeasurableSet A → ∑' i, ENNReal.ofReal (𝒢.p i) *
    (𝒢.pair i).chartMeas {ξ ∈ (𝒢.pair i).D | 0 < K.q i j ξ ∧ K.V i j ξ ∈ A} ≤
      ENNReal.ofReal (G * 𝒢'.p j) * (𝒢'.pair j).chartMeas A

/-- The factor `G` at the next level. -/
theorem dens_next {G r : ℝ} (hG : 0 ≤ G) (hK : S.K.Dens G) (U' : 𝒢₁'.ι) (A : Set E2)
    (hA : MeasurableSet A) : ∑' U, ENNReal.ofReal (𝒢₁.p U) *
      (𝒢₁.pair U).chartMeas {w ∈ (𝒢₁.pair U).D | 0 < S.q r U U' w ∧ S.V U U' w ∈ A} ≤
        ENNReal.ofReal (Real.exp (dbar P C e h) * G * 𝒢₁'.p U') * (𝒢₁'.pair U').chartMeas A := by
  have hD' := (S.gen'.pairs₁ U').std.isGen.graph.isOpen.measurableSet
  have hA'D : A ∩ (𝒢₁'.pair U').D ⊆ (𝒢₁'.pair U').D := inter_subset_right
  obtain ⟨hm, himg⟩ := S.gen'.chartMeas_image S.adm U' (hA.inter hD') hA'D
  obtain ⟨B, hB⟩ : ∃ B, B = S.Y' U' '' (A ∩ (𝒢₁'.pair U').D) := ⟨_, rfl⟩
  rw [← hB] at hm himg
  have hE := (Real.exp_pos (dbar P C e h)).le
  have k1 : ∑' i, ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas (S.toSet i (S.π' U') B) ≤
      ENNReal.ofReal (Real.exp (dbar P C e h) * G * 𝒢₁'.p U') * (𝒢₁'.pair U').chartMeas A := by
    calc _ ≤ ∑' i, ENNReal.ofReal (Real.exp (dbar P C e h)) * (ENNReal.ofReal (𝒢.p i) *
          (𝒢.pair i).chartMeas {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i (S.π' U') ξ ∧
            S.K.V i (S.π' U') ξ ∈ B}) := by
          refine tsum_le_tsum fun i => ?_
          rw [mul_left_comm]
          refine mul_le_mul_right ((measure_mono fun ξ hξ => ?_).trans (S.hat.dens i _ B hm)) _
          exact ⟨hξ.1.1, hξ.1.2, hξ.2⟩
      _ ≤ ENNReal.ofReal (Real.exp (dbar P C e h)) *
          (ENNReal.ofReal (G * 𝒢'.p (S.π' U')) * (𝒢'.pair (S.π' U')).chartMeas B) := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (hK _ B hm) _
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hG, mul_assoc, himg, mul_assoc (Real.exp _),
            ENNReal.ofReal_mul hE, ENNReal.ofReal_mul hG, mul_assoc, mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
            (measure_mono inter_subset_left) _) _) _
  refine le_trans ?_ k1
  have k2 := S.gen.tsum_lintegral S.adm (g := fun i => (S.toSet i (S.π' U') B).indicator 1)
    fun i => measurable_one.indicator (S.measurableSet_toSet i _ hm)
  simp_rw [lintegral_indicator_one (S.measurableSet_toSet _ _ hm)] at k2
  rw [← k2]
  refine tsum_le_tsum fun U => mul_le_mul_right ?_ _
  have hI := measurableSet_into (S := S) (U := U) (U' := U') hA'D (hA.inter hD')
  refine (measure_mono (t := S.Into U U' (A ∩ (𝒢₁'.pair U').D)) ?_).trans ?_
  · rintro w ⟨h1, h2, h3⟩
    have hg := S.good_of_pos h2
    exact ⟨h1, hg.1, _, ⟨h3, hg.rel.1⟩, hg.rel⟩
  · rw [← lintegral_indicator_one hI]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ S.Into U U' (A ∩ (𝒢₁'.pair U').D)
    · rw [indicator_of_mem hw]
      rw [into_eq hA'D, ← hB] at hw
      rw [indicator_of_mem (show S.Y U w ∈ _ from hw.2)]
      exact le_rfl
    · rw [indicator_of_notMem hw]; exact zero_le

end Step

end Table

end Billiard3D
