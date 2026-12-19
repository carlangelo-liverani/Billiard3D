import Billiard3D.Persistence.CouplesPush
import Billiard3D.Persistence.Loss

/-!
# The couples after one collision: the mass that is lost (for Paper `prop:persistence`)
-/

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- A sum with at most one term different from zero. -/
lemma tsum_le_of_unique {ι : Type*} {g : ι → ℝ≥0∞} {B : ℝ≥0∞} (h : ∀ j, g j ≤ B)
    (h1 : ∀ j j', g j ≠ 0 → g j' ≠ 0 → j = j') : ∑' j, g j ≤ B := by
  by_cases h0 : ∃ j, g j ≠ 0
  · obtain ⟨j, hj⟩ := h0
    rw [tsum_eq_single j fun j' hne => by_contra fun h => hne (h1 _ _ h hj)]
    exact h j
  · simp only [not_exists, not_not] at h0
    simp [h0]

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

/-- The mass of a family of functions `q i j`. -/
def massOf (𝒢 𝒢' : Coll) (q : 𝒢.ι → 𝒢'.ι → E2 → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (𝒢.p i) * ∑' j, ∫⁻ ξ, ENNReal.ofReal (q i j ξ) ∂(𝒢.pair i).chartMeas

/-- `∑ p_i μ_i(N_i)`. -/
def massIn (𝒢 : Coll) (N : StdPair → Set E2) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (𝒢.p i) * (𝒢.pair i).chartMeas (N (𝒢.pair i))

lemma Coll.sum_p_eq {𝒢 : Coll} (h : P.IsGenFamily 𝒢) : ∑' i, ENNReal.ofReal (𝒢.p i) = 1 := by
  rw [← h.mass_eq_one]
  exact tsum_congr fun j => (mul_one _).symm

namespace Step

variable (S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h H Hp M M' C C₀)

lemma continuousOn_q (i : 𝒢.ι) (j : 𝒢'.ι) : ContinuousOn (S.K.q i j) (𝒢.pair i).D :=
  (S.K.part i j).continuousOn ((S.gen.pairs i).continuousOn_xf S.adm)

lemma aemeasurable_chart {ℓ : StdPair} (hℓ : T.IsPair P ℓ) {g : E2 → ℝ} (hg : ContinuousOn g ℓ.D) :
    AEMeasurable (fun ξ => ENNReal.ofReal (g ξ)) ℓ.chartMeas :=
  ((hg.aemeasurable hℓ.std.isGen.graph.isOpen.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)).ennreal_ofReal

/-- The mass lost in the update, for one couple. -/
lemma lintegral_q_le (i : 𝒢.ι) (j : 𝒢'.ι) {N₁ N₂ : Set E2}
    (hN : ∀ ξ ∈ (𝒢.pair i).D, dbar P C e h * S.K.q i j ξ + epsStar P C e H <
      S.K.q i j ξ - S.K.hat C i j ξ → ξ ∈ N₁ ∪ {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ N₂}) :
    ∫⁻ ξ, ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas ≤
      ∫⁻ ξ, ENNReal.ofReal (S.K.hat C i j ξ) ∂(𝒢.pair i).chartMeas +
      ENNReal.ofReal (dbar P C e h) * ∫⁻ ξ, ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas +
      ENNReal.ofReal (epsStar P C e H) *
        (𝒢.pair i).chartMeas {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i j ξ} +
      (∫⁻ ξ in N₁, ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas +
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ N₂},
          ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas) := by
  have hp := S.gen.pairs i
  have hD := hp.std.isGen.graph.isOpen
  have hC : 0 ≤ C := by linarith [S.C_ge]
  have hd := dbar_nonneg (P := P) hC S.e_pos S.h_nonneg
  have hε := epsStar_nonneg (P := P) hC S.e_pos (S.K.part i j).holder_nonneg
  have hq := S.continuousOn_q i j
  have hh := S.continuousOn_hat i j
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (𝒢.pair i).chartMeas := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i j ξ} := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i j ξ - S.K.hat C i j ξ -
    (dbar P C e h * S.K.q i j ξ + epsStar P C e H)} := ⟨_, rfl⟩
  have hQm : MeasurableSet Q := by
    rw [hQ]; exact (hq.isOpen_inter_preimage (t := Ioi 0) hD isOpen_Ioi).measurableSet
  have hLm : MeasurableSet L := by
    rw [hL]
    have hg := (hq.sub hh).sub ((continuousOn_const (c := dbar P C e h)).mul hq |>.add
      (continuousOn_const (c := epsStar P C e H)))
    exact (hg.isOpen_inter_preimage (t := Ioi 0) hD isOpen_Ioi).measurableSet
  have hLD : L ⊆ (𝒢.pair i).D := by rw [hL]; exact fun _ hξ => hξ.1
  have hmL := measurable_indicator_ofReal hLm (hq.mono hLD)
  have hmQ : Measurable (Q.indicator fun _ => ENNReal.ofReal (epsStar P C e H)) :=
    measurable_const.indicator hQm
  have hmq := aemeasurable_chart hp hq
  rw [← hQ, ← hμ]
  rw [← hμ] at hmq
  have k1 : ∫⁻ ξ in L, ENNReal.ofReal (S.K.q i j ξ) ∂μ ≤
      ∫⁻ ξ in N₁, ENNReal.ofReal (S.K.q i j ξ) ∂μ +
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ N₂}, ENNReal.ofReal (S.K.q i j ξ) ∂μ := by
    refine (lintegral_mono_set fun ξ hξ => ?_).trans (lintegral_union_le _ _ _)
    rw [hL] at hξ
    exact hN ξ hξ.1 (sub_pos.1 hξ.2)
  refine le_trans ?_ (add_le_add le_rfl k1)
  rw [← lintegral_indicator hLm, ← lintegral_const_mul'' _ hmq,
    ← setLIntegral_const, ← lintegral_indicator hQm, ← lintegral_add_right' _ (hmq.const_mul _),
    ← lintegral_add_right _ hmQ, ← lintegral_add_right _ hmL]
  refine lintegral_mono_ae ?_
  rw [hμ]
  filter_upwards [hp.std.isGen.ae_chartMeas] with ξ hξ
  obtain ⟨a1, a2⟩ := S.hat_le i j hξ
  have a0 := a1.trans a2
  by_cases hξL : ξ ∈ L
  · rw [indicator_of_mem hξL]
    exact le_add_self
  rw [indicator_of_notMem hξL, add_zero]
  by_cases hξQ : ξ ∈ Q
  · rw [indicator_of_mem hξQ, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add a1 (by positivity),
      ← ENNReal.ofReal_add (by positivity) hε]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    refine hξL ?_
    rw [hL]
    exact ⟨hξ, by linarith [not_le.1 hlt]⟩
  · have : S.K.q i j ξ ≤ 0 := by
      by_contra hlt
      exact hξQ (by rw [hQ]; exact ⟨hξ, not_le.1 hlt⟩)
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le

/-- The mass lost in the update. -/
theorem mass_le_hat (h𝒢 : P.IsGenFamily 𝒢) (hM' : 0 ≤ M') {N₁ N₂ : StdPair → Set E2}
    (hN₂ : ∀ j, MeasurableSet (N₂ (𝒢'.pair j)))
    (hN : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, dbar P C e h * S.K.q i j ξ + epsStar P C e H <
      S.K.q i j ξ - S.K.hat C i j ξ →
        ξ ∈ N₁ (𝒢.pair i) ∪ {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ N₂ (𝒢'.pair j)}) :
    massOf 𝒢 𝒢' S.K.q ≤ massOf 𝒢 𝒢' (S.K.hat C) +
      ENNReal.ofReal (dbar P C e h) * massOf 𝒢 𝒢' S.K.q + ENNReal.ofReal (epsStar P C e H) +
      (ENNReal.ofReal M * massIn 𝒢 N₁ + ENNReal.ofReal M' * massIn 𝒢' N₂) := by
  have := 𝒢'.countable
  -- the sum over `j`
  have key : ∀ i, ∑' j, ∫⁻ ξ, ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas ≤
      ∑' j, ∫⁻ ξ, ENNReal.ofReal (S.K.hat C i j ξ) ∂(𝒢.pair i).chartMeas +
      ENNReal.ofReal (dbar P C e h) *
        ∑' j, ∫⁻ ξ, ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas +
      ENNReal.ofReal (epsStar P C e H) +
      (ENNReal.ofReal M * (𝒢.pair i).chartMeas (N₁ (𝒢.pair i)) +
        ∑' j, ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ N₂ (𝒢'.pair j)},
          ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas) := fun i => by
    have hp := S.gen.pairs i
    have hprob := hp.std.isGen.chartMeas_univ
    refine (ENNReal.tsum_le_tsum fun j => S.lintegral_q_le i j (hN i j)).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine add_le_add (add_le_add le_rfl ?_) (add_le_add ?_ le_rfl)
    · refine mul_le_of_le_one_right' ?_
      have hm : ∀ j, MeasurableSet {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i j ξ} := fun j =>
        ((S.continuousOn_q i j).isOpen_inter_preimage (t := Ioi 0) hp.std.isGen.graph.isOpen
          isOpen_Ioi).measurableSet
      rw [← hprob]
      have hdis : ∀ j j', j ≠ j' → Disjoint {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i j ξ}
          {ξ ∈ (𝒢.pair i).D | 0 < S.K.q i j' ξ} := fun j j' hne =>
        disjoint_left.2 fun ξ h1 h2 => hne (S.K.disj i j j' ξ h1.1 h1.2 h2.2)
      exact (tsum_meas_le_meas_iUnion_of_disjoint₀ _ (fun j => (hm j).nullMeasurableSet)
        (fun j j' hne => (hdis j j' hne).aedisjoint)).trans (measure_mono (subset_univ _))
    · rw [← lintegral_tsum fun j => (aemeasurable_chart hp (S.continuousOn_q i j)).restrict,
        ← setLIntegral_const]
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [hp.std.isGen.ae_chartMeas] with ξ hξ
      refine tsum_le_of_unique (fun j => ENNReal.ofReal_le_ofReal (S.K.le i j ξ hξ))
        fun j j' h1 h2 => S.K.disj i j j' ξ hξ ?_ ?_
      · exact not_le.1 fun k => h1 (ENNReal.ofReal_of_nonpos k)
      · exact not_le.1 fun k => h2 (ENNReal.ofReal_of_nonpos k)
  have hpsh : ∑' i, ENNReal.ofReal (𝒢.p i) *
      ∑' j, ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | S.K.V i j ξ ∈ N₂ (𝒢'.pair j)},
        ENNReal.ofReal (S.K.q i j ξ) ∂(𝒢.pair i).chartMeas ≤ ENNReal.ofReal M' * massIn 𝒢' N₂ := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, massIn, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => (S.K.push j _ (hN₂ j)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hM', mul_assoc]
  refine (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (key i) _).trans ?_
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
  refine add_le_add (add_le_add (add_le_add le_rfl (le_of_eq ?_)) (le_of_eq ?_))
    (add_le_add (le_of_eq ?_) hpsh)
  · rw [massOf, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => mul_left_comm _ _ _
  · rw [ENNReal.tsum_mul_right, Coll.sum_p_eq h𝒢, one_mul]
  · rw [massIn, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => mul_left_comm _ _ _

/-- The points of the pair `j` of `𝒢'` with the image in a piece of the next level. -/
def cover (j : 𝒢'.ι) : Set E2 := ⋃ U' : {U' // S.π' U' = j}, S.Y' U' '' (𝒢₁'.pair U').D

lemma measurableSet_cover (j : 𝒢'.ι) : MeasurableSet (S.cover j) := by
  have := 𝒢₁'.countable
  exact MeasurableSet.iUnion fun U' => (S.gen'.chartMeas_image S.adm U'
    (S.gen'.pairs₁ U').std.isGen.graph.isOpen.measurableSet subset_rfl).1

/-- The pieces cover the image of the pair, up to a null set. -/
lemma chartMeas_compl_cover (j : 𝒢'.ι) : (𝒢'.pair j).chartMeas (S.cover j)ᶜ = 0 := by
  have k := S.gen'.lintegral S.adm j (g := (S.cover j)ᶜ.indicator 1)
    (measurable_one.indicator (S.measurableSet_cover j).compl)
  rw [lintegral_indicator_one (S.measurableSet_cover j).compl] at k
  have h0 : ∑' U' : {U' // S.π' U' = j}, ENNReal.ofReal (𝒢₁'.p U') *
      ∫⁻ ζ, (S.cover j)ᶜ.indicator 1 (S.Y' U' ζ) ∂(𝒢₁'.pair U').chartMeas = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun U' => ?_
    have : ∫⁻ ζ, (S.cover j)ᶜ.indicator 1 (S.Y' U' ζ) ∂(𝒢₁'.pair U').chartMeas = 0 := by
      rw [← lintegral_zero (μ := (𝒢₁'.pair U').chartMeas)]
      refine lintegral_congr_ae ?_
      filter_upwards [(S.gen'.pairs₁ U').std.isGen.ae_chartMeas] with ζ hζ
      have hc : S.Y' U' ζ ∈ S.cover j := mem_iUnion.2 ⟨U', ζ, hζ, rfl⟩
      exact indicator_of_notMem (show S.Y' U' ζ ∉ (S.cover j)ᶜ from fun hn => hn hc) _
    rw [this, mul_zero]
  rw [h0] at k
  rcases mul_eq_zero.1 k.symm with h1 | h1
  · exact absurd h1 (ENNReal.ofReal_pos.2 (𝒢'.p_pos j)).ne'
  · exact h1

/-- The update on the points of `U` with the partner in `U'`. -/
def F (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) : E2 → ℝ≥0∞ :=
  (S.Into U U' (𝒢₁'.pair U').D).indicator fun w => ENNReal.ofReal (S.f U U' w)

lemma continuousOn_f (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) : ContinuousOn (S.f U U') (𝒢₁.pair U).D :=
  (S.continuousOn_hat _ _).comp (S.gen.continuousOn U) fun _ hw => S.gen.mem hw

lemma measurable_into (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) {A : Set E2} (hA : A ⊆ (𝒢₁'.pair U').D)
    (hAm : MeasurableSet A) :
    Measurable ((S.Into U U' A).indicator fun w => ENNReal.ofReal (S.f U U' w)) :=
  measurable_indicator_ofReal (measurableSet_into hA hAm)
    ((S.continuousOn_f U U').mono fun _ hw => hw.1)

lemma measurable_F (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) : Measurable (S.F U U') :=
  S.measurable_into U U' subset_rfl (S.gen'.pairs₁ U').std.isGen.graph.isOpen.measurableSet

/-- The mass of the updates is carried by the couples of the next level. -/
lemma massOf_hat_le : massOf 𝒢 𝒢' (S.K.hat C) ≤
    ∑' U, ENNReal.ofReal (𝒢₁.p U) * ∑' U', ∫⁻ w, S.F U U' w ∂(𝒢₁.pair U).chartMeas := by
  have := 𝒢'.countable
  have := 𝒢₁'.countable
  -- the points with the partner in no piece
  have h1 : ∀ i j, ∫⁻ ξ, ENNReal.ofReal (S.K.hat C i j ξ) ∂(𝒢.pair i).chartMeas ≤
      ∫⁻ ξ, S.toFun i j (S.cover j) ξ ∂(𝒢.pair i).chartMeas +
      ∫⁻ ξ, S.toFun i j (S.cover j)ᶜ ξ ∂(𝒢.pair i).chartMeas := fun i j => by
    rw [← lintegral_add_right _ (S.measurable_toFun i j (S.measurableSet_cover j).compl)]
    refine lintegral_mono_ae ?_
    filter_upwards [(S.gen.pairs i).std.isGen.ae_chartMeas] with ξ hξ
    unfold toFun
    rcases (S.hat_le i j hξ).1.eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.ofReal_zero]; exact zero_le
    by_cases hc : S.V₁ i j ξ ∈ S.cover j
    · rw [indicator_of_mem (show ξ ∈ S.toSet i j (S.cover j) from ⟨⟨hξ, h0⟩, hc⟩)]
      exact le_self_add
    · rw [indicator_of_mem (show ξ ∈ S.toSet i j (S.cover j)ᶜ from ⟨⟨hξ, h0⟩, hc⟩)]
      exact le_add_self
  have h2 : ∀ j, ∑' i, ENNReal.ofReal (𝒢.p i) *
      ∫⁻ ξ, S.toFun i j (S.cover j)ᶜ ξ ∂(𝒢.pair i).chartMeas = 0 := fun j => by
    have k := S.tsum_toFun_le j (S.measurableSet_cover j).compl
    rw [S.chartMeas_compl_cover j, mul_zero] at k
    exact le_antisymm k zero_le
  calc massOf 𝒢 𝒢' (S.K.hat C)
      = ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
          ∫⁻ ξ, ENNReal.ofReal (S.K.hat C i j ξ) ∂(𝒢.pair i).chartMeas := by
        unfold massOf
        simp_rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
          ∫⁻ ξ, S.toFun i j (S.cover j) ξ ∂(𝒢.pair i).chartMeas := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (ENNReal.tsum_le_tsum fun i => mul_le_mul_right (h1 i j) _).trans ?_
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, h2 j, add_zero]
    _ = ∑' U, ENNReal.ofReal (𝒢₁.p U) * ∑' j,
          ∫⁻ w, S.toFun (S.π U) j (S.cover j) (S.Y U w) ∂(𝒢₁.pair U).chartMeas := by
        simp_rw [← ENNReal.tsum_mul_left]
        refine Eq.trans ?_ ENNReal.tsum_comm
        exact tsum_congr fun j => (S.gen.tsum_lintegral S.adm fun i =>
          S.measurable_toFun i j (S.measurableSet_cover j)).symm
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun U => mul_le_mul_right ?_ _
        rw [← (Equiv.sigmaFiberEquiv S.π').tsum_eq, ENNReal.tsum_sigma']
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← lintegral_tsum fun U' => (S.measurable_F U _).aemeasurable]
        refine lintegral_mono_ae ?_
        filter_upwards [(S.gen.pairs₁ U).std.isGen.ae_chartMeas] with w hw
        by_cases hm : S.Y U w ∈ S.toSet (S.π U) j (S.cover j)
        · have hm' := hm
          obtain ⟨⟨-, h0⟩, hc⟩ := hm'
          obtain ⟨⟨U', rfl⟩, w', hw', he⟩ := mem_iUnion.1 hc
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ⟨U', rfl⟩)
          have hin : w ∈ S.Into U U' (𝒢₁'.pair U').D := ⟨hw, h0, w', hw', hw', he⟩
          unfold toFun
          rw [indicator_of_mem hm]
          have hF : S.F U U' w = ENNReal.ofReal (S.f U U' w) := indicator_of_mem hin _
          exact hF.symm
        · unfold toFun
          rw [indicator_of_notMem hm]; exact zero_le

/-- The mass removed by the cutoffs near the boundaries of the pieces. -/
theorem hat_le_mass {r : ℝ} (hr : 0 < r) (hM' : 0 ≤ M') : massOf 𝒢 𝒢' (S.K.hat C) ≤
    massOf 𝒢₁ 𝒢₁' (S.q r) + (ENNReal.ofReal M * massIn 𝒢₁ (fun ℓ => ℓ.layer r) +
      ENNReal.ofReal M' * massIn 𝒢₁' fun ℓ => ℓ.layer r) := by
  have := 𝒢₁'.countable
  refine S.massOf_hat_le.trans ?_
  have hL : ∀ U', MeasurableSet ((𝒢₁'.pair U').layer r) := fun U' =>
    (S.gen'.pairs₁ U').std.toIsStdPair.toIsGenStdPair.measurableSet_layer r
  have hL₁ : ∀ U, MeasurableSet ((𝒢₁.pair U).layer r) := fun U =>
    (S.gen.pairs₁ U).std.toIsStdPair.toIsGenStdPair.measurableSet_layer r
  have hLD : ∀ U', (𝒢₁'.pair U').layer r ⊆ (𝒢₁'.pair U').D := fun U' ξ hξ => hξ.1
  have hFM : ∀ U, ∀ w ∈ (𝒢₁.pair U).D, ∑' U', S.F U U' w ≤ ENNReal.ofReal M := fun U w hw => by
    have hne : ∀ U', S.F U U' w ≠ 0 → S.Good U U' w := fun U' h0 => by
      have := mem_of_indicator_ne_zero h0
      exact ⟨this.2.1, let ⟨w', _, h⟩ := this.2.2; ⟨w', h⟩⟩
    refine tsum_le_of_unique (fun U' => ?_) fun U' U'' h1 h2 => (hne U' h1).disj hw (hne U'' h2)
    refine (indicator_le_self _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (S.f_le hw).trans (S.K.le _ _ _ (S.gen.mem hw))
  -- pointwise
  have h1 : ∀ U U', ∫⁻ w, S.F U U' w ∂(𝒢₁.pair U).chartMeas ≤
      ∫⁻ w, ENNReal.ofReal (S.q r U U' w) ∂(𝒢₁.pair U).chartMeas +
      (∫⁻ w in (𝒢₁.pair U).layer r, S.F U U' w ∂(𝒢₁.pair U).chartMeas +
        ∫⁻ w in S.Into U U' ((𝒢₁'.pair U').layer r),
          ENNReal.ofReal (S.f U U' w) ∂(𝒢₁.pair U).chartMeas) := fun U U' => by
    have m1 := (S.measurable_F U U').indicator (hL₁ U)
    have m2 := S.measurable_into U U' (hLD U') (hL U')
    have m3 : Measurable fun w => ((𝒢₁.pair U).layer r).indicator (S.F U U') w +
        (S.Into U U' ((𝒢₁'.pair U').layer r)).indicator
          (fun w => ENNReal.ofReal (S.f U U' w)) w := m1.add m2
    rw [← lintegral_indicator (hL₁ U), ← lintegral_indicator (measurableSet_into (hLD U') (hL U')),
      ← lintegral_add_right _ m2, ← lintegral_add_right _ m3]
    refine lintegral_mono_ae ?_
    filter_upwards [(S.gen.pairs₁ U).std.isGen.ae_chartMeas] with w hw
    by_cases hin : w ∈ S.Into U U' (𝒢₁'.pair U').D
    swap
    · have : S.F U U' w = 0 := indicator_of_notMem hin _
      rw [this]; exact zero_le
    have hF : S.F U U' w = ENNReal.ofReal (S.f U U' w) := indicator_of_mem hin _
    have hg : S.Good U U' w := ⟨hin.2.1, let ⟨w', _, h⟩ := hin.2.2; ⟨w', h⟩⟩
    by_cases c1 : w ∈ (𝒢₁.pair U).layer r
    · rw [indicator_of_mem c1]
      exact le_self_add.trans le_add_self
    by_cases c2 : S.V U U' w ∈ (𝒢₁'.pair U').layer r
    · rw [indicator_of_mem (show w ∈ S.Into U U' ((𝒢₁'.pair U').layer r) from
        ⟨hw, hg.1, _, c2, hg.rel⟩), hF]
      exact le_add_self.trans le_add_self
    · have : S.q r U U' w = S.f U U' w := by
        have e1 : S.q r U U' w = (𝒢₁.pair U).edge r w *
          (𝒢₁'.pair U').edge r (S.V U U' w) * S.f U U' w := if_pos hg
        rw [e1, StdPair.edge_eq_one hr hw c1, StdPair.edge_eq_one hr hg.rel.1 c2, one_mul, one_mul]
      rw [this, hF]
      exact le_self_add
  refine (ENNReal.tsum_le_tsum fun U => mul_le_mul_right (ENNReal.tsum_le_tsum (h1 U)) _).trans ?_
  simp_rw [ENNReal.tsum_add, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · rw [massIn, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun U => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_tsum fun U' => (S.measurable_F U U').aemeasurable, ← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [(S.gen.pairs₁ U).std.isGen.ae_chartMeas] with w hw using hFM U w hw
  · simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, massIn, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun U' =>
      (S.tsum_into_le hM' U' (hLD U') (hL U')).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hM', mul_assoc]

end Step

end Table

end Billiard3D
