import Billiard3D.Persistence.Persistence
import Billiard3D.Decay.Scheme

/-!
# The two tracks given by persistence (from Paper `prop:persistence` to `def:coupled-mass`)

`Couples.tot` is the sum over `j` of the functions `q i j` of a level, which has at most one term
different from zero. `exists_paired` is Paper `prop:persistence` in the form used in `sec:decay`: two
tracks (`Table.Paired`), whose level `k` is the level `k + 1` of the couples.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' : Coll} {e h H Hp M M' L : ℝ}

namespace Couples

variable (K : T.Couples P 𝒢 𝒢' e h H Hp M M')

/-- The sum of the functions `q i j` over the partner pairs. -/
def tot (i : 𝒢.ι) (ξ : E2) : ℝ := ∑' j, K.q i j ξ

variable {K} {i : 𝒢.ι} {ξ ζ : E2}

lemma q_eq_zero {j : 𝒢'.ι} (hξ : ξ ∈ (𝒢.pair i).D) (h0 : ¬ 0 < K.q i j ξ) : K.q i j ξ = 0 :=
  le_antisymm (not_lt.1 h0) ((K.part i j).nonneg ξ hξ)

lemma tot_eq {j : 𝒢'.ι} (hξ : ξ ∈ (𝒢.pair i).D) (h0 : 0 < K.q i j ξ) : K.tot i ξ = K.q i j ξ :=
  tsum_eq_single j fun j' hne => q_eq_zero hξ fun h => hne (K.disj i j' j ξ hξ h h0)

lemma tot_zero (hξ : ξ ∈ (𝒢.pair i).D) (h0 : ¬ ∃ j, 0 < K.q i j ξ) : K.tot i ξ = 0 := by
  rw [tot, tsum_congr fun j => q_eq_zero hξ fun h => h0 ⟨j, h⟩, tsum_zero]

lemma tot_mem (hM : 0 ≤ M) (hξ : ξ ∈ (𝒢.pair i).D) : 0 ≤ K.tot i ξ ∧ K.tot i ξ ≤ M := by
  by_cases h0 : ∃ j, 0 < K.q i j ξ
  · obtain ⟨j, hj⟩ := h0
    rw [tot_eq hξ hj]
    exact ⟨hj.le, K.le i j ξ hξ⟩
  · rw [tot_zero hξ h0]; exact ⟨le_rfl, hM⟩

lemma q_le_tot (hM : 0 ≤ M) (j : 𝒢'.ι) (hξ : ξ ∈ (𝒢.pair i).D) : K.q i j ξ ≤ K.tot i ξ := by
  by_cases h0 : 0 < K.q i j ξ
  · rw [tot_eq hξ h0]
  · exact (not_lt.1 h0).trans (tot_mem hM hξ).1

lemma tot_holder {N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hol : ∀ j, ∀ ξ ∈ (𝒢.pair i).D,
      ∀ ζ ∈ (𝒢.pair i).D, |K.q i j ξ - K.q i j ζ| ≤
        N * ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ^ P.γ)
    (hξ : ξ ∈ (𝒢.pair i).D) (hζ : ζ ∈ (𝒢.pair i).D) :
    |K.tot i ξ - K.tot i ζ| ≤ N * ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ^ P.γ := by
  have key : ∀ {ξ ζ : E2}, ξ ∈ (𝒢.pair i).D → ζ ∈ (𝒢.pair i).D → K.tot i ξ - K.tot i ζ ≤
      N * ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ^ P.γ := fun {ξ ζ} hξ hζ => by
    by_cases h0 : ∃ j, 0 < K.q i j ξ
    · obtain ⟨j, hj⟩ := h0
      rw [tot_eq hξ hj]
      have := (le_abs_self _).trans (hol j ξ hξ ζ hζ)
      linarith [q_le_tot (K := K) hM j hζ]
    · rw [tot_zero hξ h0]
      have := mul_nonneg hN (Real.rpow_nonneg (norm_nonneg
        ((𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ)) P.γ)
      linarith [(tot_mem (K := K) hM hζ).1]
  refine abs_le.2 ⟨?_, key hξ hζ⟩
  have := key hζ hξ
  rw [norm_sub_rev] at this
  linarith

lemma ofReal_tot (hξ : ξ ∈ (𝒢.pair i).D) :
    ENNReal.ofReal (K.tot i ξ) = ∑' j, ENNReal.ofReal (K.q i j ξ) := by
  by_cases h0 : ∃ j, 0 < K.q i j ξ
  · obtain ⟨j, hj⟩ := h0
    rw [tot_eq hξ hj, tsum_eq_single j fun j' hne => ?_]
    rw [q_eq_zero hξ fun h => hne (K.disj i j' j ξ hξ h hj), ENNReal.ofReal_zero]
  · rw [tot_zero hξ h0, tsum_congr fun j => by
      rw [q_eq_zero hξ fun h => h0 ⟨j, h⟩, ENNReal.ofReal_zero], tsum_zero, ENNReal.ofReal_zero]

lemma continuousOn_tot (hp : ∀ i, T.IsPair P (𝒢.pair i)) (hM : 0 ≤ M) (hHp : 0 ≤ Hp) (i : 𝒢.ι) :
    ContinuousOn (K.tot i) (𝒢.pair i).D :=
  (hp i).continuousOn_of_holder hHp fun ξ hξ ζ hζ =>
    tot_holder hM hHp (fun j => K.hol i j) hξ hζ

/-- The measure of the functions `tot`, tested with `g`. -/
lemma lintegral_tot (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) (hM : 0 ≤ M) (hHp : 0 ≤ Hp)
    (hL : 0 ≤ L) {g : E3 × E3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(T.wMeas P 𝒢 fun i ξ => L * K.tot i ξ) =
      ENNReal.ofReal L * ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * g (T.xf P.sf (𝒢.pair i).toStdGraph ξ)
          ∂(𝒢.pair i).chartMeas := by
  have hc : ∀ i, ContinuousOn (K.tot i) (𝒢.pair i).D := continuousOn_tot hp hM hHp
  rw [wMeas_mul hT hp hc hL, lintegral_smul_measure, smul_eq_mul, lintegral_wMeas hT hp hc hg,
    ENNReal.tsum_comm]
  congr 1
  refine tsum_congr fun i => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  refine (lintegral_congr_ae ?_).trans (lintegral_tsum fun j => (Step.aemeasurable_chart (hp i)
    ((K.part i j).continuousOn ((hp i).continuousOn_xf hT))).mul
      (hg.comp_aemeasurable ((hp i).flatMeas_map hT).1))
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
  rw [ofReal_tot hξ, ← ENNReal.tsum_mul_right]

/-- `(𝔳_k)_*(𝔮_k μ_k) = 𝔮'_k μ'_k`, tested with a function. -/
theorem Smooth.lintegral_push (hK : K.Smooth) (j : 𝒢'.ι) {g : E2 → ℝ≥0∞} (hg : Measurable g)
    (hqc : ∀ i, AEMeasurable (fun ξ => ENNReal.ofReal (K.q i j ξ)) (𝒢.pair i).chartMeas)
    (hqc' : AEMeasurable (fun y => ENNReal.ofReal (K.q' j y)) (𝒢'.pair j).chartMeas) :
    ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * g (K.V i j ξ) ∂(𝒢.pair i).chartMeas =
      ENNReal.ofReal (𝒢'.p j) *
        ∫⁻ y, ENNReal.ofReal (K.q' j y) * g y ∂(𝒢'.pair j).chartMeas := by
  have hSm := fun i => (hK.isOpen i j).measurableSet
  have hV : ∀ i, AEMeasurable (K.V i j) ((𝒢.pair i).chartMeas.restrict (K.supp i j)) := fun i =>
    hK.continuousOn.aemeasurable (hSm i)
  have hqr := fun i => (hqc i).mono_measure (Measure.restrict_le_self (s := K.supp i j))
  have hVd : ∀ i, AEMeasurable (K.V i j) (((𝒢.pair i).chartMeas.restrict
      (K.supp i j)).withDensity fun ξ => ENNReal.ofReal (K.q i j ξ)) := fun i =>
    (hV i).mono_ac (withDensity_absolutelyContinuous _ _)
  -- the integrals are on the set `q > 0`
  have hsupp : ∀ i (F : E2 → ℝ≥0∞), ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * F ξ ∂(𝒢.pair i).chartMeas =
      ∫⁻ ξ in K.supp i j, ENNReal.ofReal (K.q i j ξ) * F ξ ∂(𝒢.pair i).chartMeas := fun i F => by
    rw [← lintegral_indicator (hSm i)]
    refine lintegral_congr_ae ?_
    filter_upwards [(hK.gen i).ae_chartMeas] with ξ hξ
    by_cases h0 : 0 < K.q i j ξ
    · rw [indicator_of_mem (show ξ ∈ K.supp i j from ⟨hξ, h0⟩)]
    · rw [indicator_of_notMem (show ξ ∉ K.supp i j from fun h => h0 h.2),
        ENNReal.ofReal_of_nonpos (not_lt.1 h0), zero_mul]
  have hmeas : (Measure.sum fun i => ENNReal.ofReal (𝒢.p i) • Measure.map (K.V i j)
      (((𝒢.pair i).chartMeas.restrict (K.supp i j)).withDensity
        fun ξ => ENNReal.ofReal (K.q i j ξ))) =
      ENNReal.ofReal (𝒢'.p j) • (𝒢'.pair j).chartMeas.withDensity
        fun y => ENNReal.ofReal (K.q' j y) := by
    ext A hA
    rw [Measure.sum_apply _ hA, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul,
      ← hK.push_eq j hA]
    refine tsum_congr fun i => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable (hVd i) hA,
      withDensity_apply₀ _ ((hV i).nullMeasurableSet_preimage hA),
      Measure.restrict_restrict' (hSm i)]
    congr 1
    have hE : K.supp i j ∩ {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A} = K.V i j ⁻¹' A ∩ K.supp i j := by
      ext ξ
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h2.1, h1⟩
    rw [← hE, ← setLIntegral_indicator (hSm i)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(hK.gen i).ae_chartMeas] with ξ hξ
    by_cases h0 : 0 < K.q i j ξ
    · rw [indicator_of_mem (show ξ ∈ K.supp i j from ⟨hξ, h0⟩)]
    · rw [indicator_of_notMem (show ξ ∉ K.supp i j from fun h => h0 h.2),
        ENNReal.ofReal_of_nonpos (not_lt.1 h0)]
  have k := congrArg (fun μ => ∫⁻ y, g y ∂μ) hmeas
  simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul] at k
  rw [lintegral_withDensity_eq_lintegral_mul₀ hqc' hg.aemeasurable] at k
  refine Eq.trans (tsum_congr fun i => ?_) k
  rw [lintegral_map' hg.aemeasurable (hVd i), hsupp i fun ξ => g (K.V i j ξ)]
  congr 1
  exact (lintegral_withDensity_eq_lintegral_mul₀ (hqr i) (hg.comp_aemeasurable (hV i))).symm

/-- The mass of the functions `tot`. -/
lemma tot_univ (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) (hM : 0 ≤ M) (hHp : 0 ≤ Hp)
    (hL : 0 ≤ L) : T.wMeas P 𝒢 (fun i ξ => L * K.tot i ξ) univ =
      ENNReal.ofReal L * massOf 𝒢 𝒢' K.q := by
  have k := lintegral_tot (K := K) hT hp hM hHp hL (g := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_one] at k
  rw [k, ENNReal.tsum_comm, massOf]
  congr 1
  exact tsum_congr fun i => ENNReal.tsum_mul_left

/-- The measure of the functions `q'`, tested with `g`. -/
lemma Smooth.lintegral_q' (hK : K.Smooth) (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i))
    (hp' : ∀ j, T.IsPair P (𝒢'.pair j)) (hc : ∀ j, ContinuousOn (K.q' j) (𝒢'.pair j).D)
    (hL : 0 ≤ L) {g : E3 × E3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(T.wMeas P 𝒢' fun j y => L * K.q' j y) =
      ENNReal.ofReal L * ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * g (T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ))
          ∂(𝒢.pair i).chartMeas := by
  rw [wMeas_mul hT hp' hc hL, lintegral_smul_measure, smul_eq_mul, lintegral_wMeas hT hp' hc hg]
  congr 1
  refine tsum_congr fun j => ?_
  have hD := (hp' j).std.isGen.graph.measurableSet
  -- a measurable version of `g` on the pair
  obtain ⟨g', hg'⟩ : ∃ g' : E2 → ℝ≥0∞, g' = (𝒢'.pair j).D.indicator
    fun y => g (T.xf P.sf (𝒢'.pair j).toStdGraph y) := ⟨_, rfl⟩
  have e : ∀ y ∈ (𝒢'.pair j).D, g' y = g (T.xf P.sf (𝒢'.pair j).toStdGraph y) := fun y hy => by
    rw [hg', indicator_of_mem hy]
  have hgm : Measurable g' := by
    refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
    · have e' : (𝒢'.pair j).D.domRestrict g' = g ∘
          (𝒢'.pair j).D.domRestrict (T.xf P.sf (𝒢'.pair j).toStdGraph) :=
        funext fun y => e y y.2
      rw [e']
      exact hg.comp (continuousOn_iff_continuous_domRestrict.1 ((hp' j).continuousOn_xf hT)).measurable
    · have e' : (𝒢'.pair j).Dᶜ.domRestrict g' = fun _ => 0 := funext fun y => by
        rw [domRestrict_apply, hg', indicator_of_notMem y.2]
      rw [e']; exact measurable_const
  have k := hK.lintegral_push j hgm (fun i => Step.aemeasurable_chart (hp i)
    ((K.part i j).continuousOn ((hp i).continuousOn_xf hT))) (Step.aemeasurable_chart (hp' j) (hc j))
  have e1 : ∫⁻ y, ENNReal.ofReal (K.q' j y) * g (T.xf P.sf (𝒢'.pair j).toStdGraph y)
      ∂(𝒢'.pair j).chartMeas = ∫⁻ y, ENNReal.ofReal (K.q' j y) * g' y ∂(𝒢'.pair j).chartMeas := by
    refine lintegral_congr_ae ?_
    filter_upwards [(hp' j).std.isGen.ae_chartMeas] with y hy
    rw [e y hy]
  rw [e1, ← k]
  refine tsum_congr fun i => ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
  by_cases h0 : 0 < K.q i j ξ
  · rw [e _ ((K.part i j).partner ξ hξ h0).mem]
  · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0), zero_mul, zero_mul]

/-- Two functions that are close at the points with `q > 0`. -/
lemma sum_le_of_close (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {c : ℝ≥0∞}
    {F F' : 𝒢.ι → 𝒢'.ι → E2 → ℝ≥0∞} (hF : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.q i j ξ →
      F i j ξ ≤ F' i j ξ + c) :
    ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * F i j ξ ∂(𝒢.pair i).chartMeas ≤
      ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * F' i j ξ ∂(𝒢.pair i).chartMeas +
          c * massOf 𝒢 𝒢' K.q := by
  have e : c * massOf 𝒢 𝒢' K.q = ∑' j, ∑' i, ENNReal.ofReal (𝒢.p i) *
      ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) * c ∂(𝒢.pair i).chartMeas := by
    rw [ENNReal.tsum_comm, massOf, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [ENNReal.tsum_mul_left, mul_left_comm, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    rw [lintegral_mul_const'' _ (Step.aemeasurable_chart (hp i)
      ((K.part i j).continuousOn ((hp i).continuousOn_xf hT))), mul_comm]
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_add_right' _ ((Step.aemeasurable_chart (hp i)
    ((K.part i j).continuousOn ((hp i).continuousOn_xf hT))).mul_const c)]
  refine lintegral_mono_ae ?_
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
  by_cases h0 : 0 < K.q i j ξ
  · rw [← mul_add]; exact mul_le_mul_right (hF i j ξ hξ h0) _
  · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0), zero_mul, zero_mul, zero_mul, zero_add]

end Couples

end Table

end Billiard3D
