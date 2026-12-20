module

public import Billiard3D.Persistence.Persistence
public import Billiard3D.Decay.PairedSeq
public import Billiard3D.Coupling.InitialCoupling

/-!
# Paper `prop:persistence`, for an initial coupling

`persistence_initial` is the statement of the paper: an initial coupling (Paper `def:initial`) is updated
at every collision. The pieces of `𝓕_♭^k(ℓ^♭)` are the pairs of the family `𝒜 k` of an evolution that
starts from the single pair `ℓ`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- A finite measure `ν ≤ c μ` has a density with respect to `μ` with values in `[0,c]`. -/
lemma exists_density_of_le {μ ν : Measure E2} [IsFiniteMeasure μ] {c : ℝ}
    (h : ∀ A : Set E2, MeasurableSet A → ν A ≤ ENNReal.ofReal c * μ A) :
    ∃ f : E2 → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ max c 0) ∧ ∀ A : Set E2, MeasurableSet A →
      ν A = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ := by
  have hle : ν ≤ ENNReal.ofReal c • μ := Measure.le_iff.2 fun A hA => by
    simpa using h A hA
  have hfin : IsFiniteMeasure ν := ⟨(h univ MeasurableSet.univ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have hac : ν ≪ μ := (Measure.absolutelyContinuous_of_le hle).trans
    (Measure.smul_absolutelyContinuous)
  have hL : ν.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hd := Measure.withDensity_rnDeriv_eq ν μ hac
  have hb : ν.rnDeriv μ ≤ᵐ[μ] fun _ => ENNReal.ofReal c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν μ)
      fun A hA _ => ?_
    rw [← withDensity_apply _ hA, hd, setLIntegral_const]
    exact h A hA
  refine ⟨fun y => min (ν.rnDeriv μ y).toReal (max c 0), fun y =>
    ⟨le_min ENNReal.toReal_nonneg (le_max_right _ _), min_le_right _ _⟩, fun A hA => ?_⟩
  have e : ν A = ∫⁻ y in A, ν.rnDeriv μ y ∂μ := by rw [← withDensity_apply _ hA, hd]
  rw [e]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hb] with y hy
  have h1 : (ν.rnDeriv μ y).toReal ≤ max c 0 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal']
  rw [min_eq_left h1, ENNReal.ofReal_toReal (hy.trans_lt ENNReal.ofReal_lt_top).ne]

namespace Table

variable {T : Table} {P : Params}

/-- The partner map is continuous at the points whose partners are at flight time at most `s_♭/4`. -/
lemma partner_continuousOn (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ →
    P.δ ≤ δ₀ → T.Adm P → ∀ ℓ ℓ' : StdPair, T.IsPair P ℓ → T.IsPair P ℓ' → ∀ (S : Set E2)
    (V : E2 → E2) (u : E2 → ℝ), S ⊆ ℓ.D → (∀ ξ ∈ S, |u ξ| ≤ P.sf / 4 ∧
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) (V ξ) (u ξ)) → ContinuousOn V S := by
  obtain ⟨C, r₀, hC, hr₀, hnear⟩ := partner_near T P₀.toTableConst P₀.a_pos P₀.b_pos P₀.Z_pos P₀.γ_pos
  obtain ⟨δ₀, hδ₀, huniq⟩ := partner_unique T P₀
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ ℓ' h h' S V u hS hV ξ hξ => ?_⟩
  have hun := huniq P hP hδ hT ℓ' h'
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hP
  have hC0 : 0 < C := by linarith
  obtain ⟨hu, hp⟩ := hV ξ hξ
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h'.std.isGen.graph.isOpen _ hp.mem
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨d, hd, hd1, hd2, hd3⟩ : ∃ d, 0 < d ∧ C * d ≤ r₀ ∧ C * d ≤ ρ ∧ C * d < ε := by
    obtain ⟨m, hm⟩ : ∃ m, m = min r₀ (min ρ (ε / 2)) := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ lt_min hr₀ (lt_min hρ (by linarith))
    have e : C * (m / C) = m := by field_simp
    refine ⟨m / C, by positivity, ?_, ?_, ?_⟩ <;> rw [e, hm]
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hx := (h.continuousOn_xf hT).mono hS ξ hξ
  filter_upwards [self_mem_nhdsWithin, hx (Metric.ball_mem_nhds _ hd)] with ζ hζ hζd
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hζd
  have h1 : ‖(T.xf P.sf ℓ.toStdGraph ξ).1 - (T.xf P.sf ℓ.toStdGraph ζ).1‖ ≤ d := by
    rw [norm_sub_rev, ← Prod.fst_sub]
    exact (norm_fst_le _).trans hζd.le
  obtain ⟨ζ', v, k1, k2⟩ := hnear P ℓ' c1 c2 c3 c4 c5 hT h' _ _ _ _ d hp hu hd hd1 h1
    ((Metric.ball_subset_ball hd2).trans hball)
  rw [← (hun _ _ _ _ _ (hV ζ hζ).2 k1).1] at k2
  rw [dist_eq_norm]
  exact k2.trans_lt hd3

/-- **The couples given by an initial coupling**, between the families with the single pairs `ℓ`, `ℓ'`. -/
lemma IsInitialCoupling.exists_couples (T : Table) (c : TableConst) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : ∃ D₀, 1 ≤ D₀ ∧ ∀ (P : Params) {K₀ η e : ℝ} {ℓ ℓ' : StdPair} {q : E2 → ℝ}
    {V : E2 → E2} {u : E2 → ℝ}, P.toTableConst = c → P.a = a → P.b = b → T.Adm P → T.IsPair P ℓ →
    T.IsPair P ℓ' → 1 ≤ K₀ → 0 ≤ η → 0 < e → T.IsInitialCoupling P K₀ η e ℓ ℓ' q V u → ∀ C D, 0 ≤ C →
    D₀ ≤ D → ∀ m, m = ∫ ξ, q ξ ∂ℓ.chartMeas →
    ∃ K : T.Couples P (.single ℓ) (.single ℓ') (P.ek e 0) (P.hk C e η 0) (D * P.Hk D (K₀ * m) e 0)
      (P.Hk D (K₀ * m) e 0) (K₀ * m) (K₀ * (K₀ * m)), (K.q = fun _ _ => q) ∧ (K.V = fun _ _ => V) ∧
      (K.u = fun _ _ => u) ∧ K.Dens K₀ := by
  obtain ⟨Cf, hCf, hchart⟩ := T.flat_chart c ha hb
  refine ⟨Cf, hCf, ?_⟩
  rintro P K₀ η e ℓ ℓ' q V u rfl rfl rfl hT hp hp' hK₀ hη he h C D hC hD m hm
  have hD1 : 1 ≤ D := hCf.trans hD
  have hD0 : 0 ≤ D := by linarith
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = K₀ * m := ⟨_, rfl⟩
  have hsM : sSup (q '' ℓ.D) ≤ M := by rw [hM, hm]; exact h.sup_le
  have hM0 : 0 < M := h.sup_pos.trans_le hsM
  rw [← hM]
  have eek : P.ek e 0 = e := by simp [Params.ek]
  have hhk : η ≤ P.hk C e η 0 := by
    have := P.cH_nonneg hC
    have := Real.rpow_pos_of_pos he P.al
    simp only [Params.hk, pow_zero, one_mul]
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = e ^ (-(2 * P.bet * P.γ)) := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Real.rpow_pos_of_pos he _
  have eHk : P.Hk D M e 0 = P.cA D * M * N := by
    rw [Params.Hk, eek, hN, ← Real.rpow_mul he.le, Real.rpow_neg he.le]
  have hcA := P.le_cA hD0
  have hHk0 : 0 ≤ P.Hk D M e 0 := P.Hk_nonneg hD0 hM0.le he
  have hol : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |q ξ - q ζ| ≤
      N * M * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ^ P.γ := fun ξ hξ ζ hζ =>
    (h.holder ξ hξ ζ hζ).trans (mul_le_mul_of_nonneg_right
      (hN ▸ mul_le_mul_of_nonneg_left hsM hN0.le) (Real.rpow_nonneg (norm_nonneg _) _))
  have hNM : 0 ≤ N * M := by positivity
  have hflight : ∀ ξ ∈ ℓ.D, 0 < q ξ → |u ξ| ≤ e ^ (2 * P.bet) := fun ξ hξ h0 => by
    have h1 := (h.partner ξ hξ h0).1
    refine le_trans ?_ ((norm_fst_le _).trans (h.gap ξ hξ h0).2)
    rw [Prod.fst_sub, ← h1.pos]
    change |u ξ| ≤ ‖(T.xf P.sf ℓ'.toStdGraph (V ξ)).1 + u ξ • ℓ'.vel (V ξ) -
      (T.xf P.sf ℓ'.toStdGraph (V ξ)).1‖
    rw [add_sub_cancel_left, norm_smul, StdGraph.norm_vel, mul_one, Real.norm_eq_abs]
  have hqM : ∀ ξ ∈ ℓ.D, q ξ ≤ M := fun ξ hξ => (h.le_sup hξ).trans hsM
  have hqc : ContinuousOn q ℓ.D := continuousOn_of_flat_holder P.γ_pos
    (fun ξ hξ ζ hζ => (hchart P ℓ rfl rfl rfl hT hp ξ hξ ζ hζ).2.2) hol
  have hS : MeasurableSet {ζ ∈ ℓ.D | 0 < q ζ} :=
    (hqc.isOpen_inter_preimage (t := Ioi 0) hp.std.isGen.graph.isOpen isOpen_Ioi).measurableSet
  have tsing : ∀ (ℓ : StdPair) (f : (Coll.single ℓ).ι → ℝ≥0∞), ∑' i, f i = f () := fun ℓ f => by
    have h : ∑' i : Unit, f i = f () := tsum_eq_single () fun b hb => absurd rfl hb
    exact h
  refine ⟨{
    q := fun _ _ => q
    V := fun _ _ => V
    u := fun _ _ => u
    part := fun _ _ => {
      nonneg := fun ξ hξ => (h.mem_Icc ξ hξ).1
      le_one := fun ξ hξ => (h.mem_Icc ξ hξ).2
      holder_nonneg := mul_nonneg hD0 hHk0
      holder := fun ξ hξ ζ hζ => (hol ξ hξ ζ hζ).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (norm_nonneg _) _))
      partner := fun ξ hξ h0 => (h.partner ξ hξ h0).1
      gap_le := fun ξ hξ h0 => eek.symm ▸ (h.gap ξ hξ h0).1
      gapB_le := fun ξ hξ h0 => (h.partner ξ hξ h0).2.trans hhk }
    le := fun _ _ => hqM
    hol := fun _ _ ξ hξ ζ hζ => (hol ξ hξ ζ hζ).trans ?_
    near := fun _ _ ξ hξ h0 => eek.symm ▸ hflight ξ hξ h0
    disj := fun _ _ _ _ _ _ _ => rfl
    inj := fun _ _ _ _ _ _ _ _ _ _ => rfl
    push := fun _ A hA => ?_ }, rfl, rfl, rfl, fun _ A hA => ?_⟩
  · calc N * M ≤ D * (D * M * N) := by
          have k : 1 ≤ D * D := one_le_mul_of_one_le_of_one_le hD1 hD1
          nlinarith [mul_le_mul_of_nonneg_right k hNM]
      _ ≤ _ := by rw [eHk]; gcongr
  · obtain ⟨x, hx⟩ : ∃ x, x = ‖ℓ.pos ξ - ℓ.pos ζ‖ := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := hx ▸ norm_nonneg _
    have k1 : ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ Cf * x :=
      (hchart P ℓ rfl rfl rfl hT hp ξ hξ ζ hζ).2.2.trans (mul_le_mul_of_nonneg_left
        (hx ▸ ℓ.norm_sub_le_norm_pos_sub _ _) (by linarith))
    have hγ1 : P.γ ≤ 1 := by linarith [P.γ_lt]
    have k2 := (Real.rpow_le_rpow (norm_nonneg _) k1 P.γ_pos.le).trans (rpow_mul_le hCf hx0 hγ1)
    have hxγ := Real.rpow_nonneg hx0 P.γ
    change _ ≤ P.Hk D M e 0 * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ
    rw [← hx, eHk]
    calc _ ≤ N * M * (Cf * x ^ P.γ) := mul_le_mul_of_nonneg_left k2 hNM
      _ ≤ N * M * (P.cA D * x ^ P.γ) := by gcongr; exact hD.trans hcA
      _ = _ := by ring
  · rw [tsing]
    change ENNReal.ofReal 1 * ∫⁻ ζ in {ζ ∈ ℓ.D | V ζ ∈ A}, ENNReal.ofReal (q ζ) ∂ℓ.chartMeas ≤
      ENNReal.ofReal (K₀ * M * 1) * ℓ'.chartMeas A
    rw [ENNReal.ofReal_one, one_mul, mul_one, mul_comm K₀, ENNReal.ofReal_mul hM0.le, mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (h.push A hA) _)
    obtain ⟨B, hB⟩ : ∃ B, B = {ζ ∈ ℓ.D | V ζ ∈ A} := ⟨_, rfl⟩
    rw [← hB]
    calc ∫⁻ ζ in B, ENNReal.ofReal (q ζ) ∂ℓ.chartMeas
        ≤ ∫⁻ ζ in B, ENNReal.ofReal M * {ζ ∈ ℓ.D | 0 < q ζ}.indicator 1 ζ ∂ℓ.chartMeas := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hp.std.isGen.ae_chartMeas] with ζ hζ
          by_cases h0 : 0 < q ζ
          · rw [indicator_of_mem (show ζ ∈ {ζ ∈ ℓ.D | 0 < q ζ} from ⟨hζ, h0⟩), Pi.one_apply, mul_one]
            exact ENNReal.ofReal_le_ofReal (hqM ζ hζ)
          · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)]; exact zero_le
      _ = ENNReal.ofReal M * ℓ.chartMeas ({ζ ∈ ℓ.D | 0 < q ζ} ∩ B) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hS,
            Measure.restrict_apply hS]
      _ ≤ _ := mul_le_mul_right (measure_mono fun ζ hζ => by
          rw [hB] at hζ; exact ⟨hζ.1.1, hζ.1.2, hζ.2.2⟩) _
  · rw [tsing]
    change ENNReal.ofReal 1 * ℓ.chartMeas {ζ ∈ ℓ.D | 0 < q ζ ∧ V ζ ∈ A} ≤
      ENNReal.ofReal (K₀ * 1) * ℓ'.chartMeas A
    rw [ENNReal.ofReal_one, one_mul, mul_one]
    exact h.push A hA

namespace Couples

variable {𝒢 𝒢' : Coll} {e h H Hp M M' : ℝ} {K : T.Couples P 𝒢 𝒢' e h H Hp M M'}

/-- The integral of a function `f ≤ 0` outside `S`. -/
lemma setLIntegral_supp {ℓ : StdPair} (hp : P.IsGenStdPair ℓ) {f : E2 → ℝ} {S E : Set E2}
    (hS : MeasurableSet S) (hf : ∀ ξ ∈ ℓ.D, ξ ∉ S → f ξ ≤ 0) :
    ∫⁻ ξ in E, ENNReal.ofReal (f ξ) ∂ℓ.chartMeas =
      ∫⁻ ξ in S ∩ E, ENNReal.ofReal (f ξ) ∂ℓ.chartMeas := by
  rw [← setLIntegral_indicator hS]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hp.ae_chartMeas] with ξ hξ
  by_cases h0 : ξ ∈ S
  · rw [indicator_of_mem h0]
  · rw [indicator_of_notMem h0, ENNReal.ofReal_of_nonpos (hf ξ hξ h0)]

open Classical in
/-- The partner map of all the couples of the pair `i` together: the index of the pair of `𝒢'` that
contains the partner, and the partner. -/
def pt (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (j₀ : 𝒢'.ι) (i : 𝒢.ι) (ξ : E2) : 𝒢'.ι × E2 :=
  if h : ∃ j, 0 < K.q i j ξ then (h.choose, K.V i h.choose ξ) else (j₀, K.V i j₀ ξ)

lemma pt_eq {j₀ : 𝒢'.ι} {i : 𝒢.ι} {j : 𝒢'.ι} {ξ : E2} (hξ : ξ ∈ (𝒢.pair i).D)
    (h0 : 0 < K.q i j ξ) : K.pt j₀ i ξ = (j, K.V i j ξ) := by
  have h : ∃ j, 0 < K.q i j ξ := ⟨j, h0⟩
  have e : h.choose = j := K.disj i _ _ ξ hξ h.choose_spec h0
  rw [pt, dite_eq_left h, e]

/-- The image of the measure of the functions `𝔮 = tot` under the partner map `pt`. -/
lemma push_tot (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) (hM : 0 ≤ M) (hHp : 0 ≤ Hp)
    (hV : ∀ i j, ContinuousOn (K.V i j) (K.supp i j)) (j₀ j : 𝒢'.ι) (i : 𝒢.ι) {A : Set E2}
    (hA : MeasurableSet A) :
    ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | (K.pt j₀ i ξ).1 = j ∧ (K.pt j₀ i ξ).2 ∈ A},
        ENNReal.ofReal (K.tot i ξ) ∂(𝒢.pair i).chartMeas =
      ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A}, ENNReal.ofReal (K.q i j ξ)
        ∂(𝒢.pair i).chartMeas := by
  have hg := (hp i).std.isGen.toIsGenStdPair
  have hS : MeasurableSet (K.supp i j) := (((K.part i j).continuousOn
    ((hp i).continuousOn_xf hT)).isOpen_inter_preimage (t := Ioi 0) hg.graph.isOpen isOpen_Ioi).measurableSet
  have hS' : MeasurableSet {ξ ∈ (𝒢.pair i).D | 0 < K.tot i ξ} :=
    ((continuousOn_tot (K := K) hp hM hHp i).isOpen_inter_preimage (t := Ioi 0) hg.graph.isOpen isOpen_Ioi).measurableSet
  have hB : MeasurableSet (K.supp i j ∩ K.V i j ⁻¹' A) :=
    measurableSet_inter_preimage (hV i j) hS hA
  rw [setLIntegral_supp hg hS' fun ξ hξ h0 => not_lt.1 fun h1 => h0 ⟨hξ, h1⟩,
    setLIntegral_supp hg hS fun ξ hξ h0 => not_lt.1 fun h1 => h0 ⟨hξ, h1⟩]
  have e1 : {ξ ∈ (𝒢.pair i).D | 0 < K.tot i ξ} ∩
      {ξ ∈ (𝒢.pair i).D | (K.pt j₀ i ξ).1 = j ∧ (K.pt j₀ i ξ).2 ∈ A} =
        K.supp i j ∩ K.V i j ⁻¹' A := by
    ext ξ
    constructor
    · rintro ⟨⟨hξ, h1⟩, -, h2, h3⟩
      obtain ⟨j', h4⟩ : ∃ j', 0 < K.q i j' ξ := by
        by_contra h5
        rw [tot_zero hξ h5] at h1
        exact lt_irrefl _ h1
      rw [pt_eq hξ h4] at h2 h3
      obtain rfl : j' = j := h2
      exact ⟨⟨hξ, h4⟩, h3⟩
    · rintro ⟨⟨hξ, h1⟩, h2⟩
      refine ⟨⟨hξ, by rw [tot_eq hξ h1]; exact h1⟩, hξ, ?_⟩
      rw [pt_eq hξ h1]
      exact ⟨rfl, h2⟩
  have e2 : K.supp i j ∩ {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A} = K.supp i j ∩ K.V i j ⁻¹' A := by
    ext ξ
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  rw [e1, e2]
  exact setLIntegral_congr_fun hB fun ξ hξ => by rw [tot_eq hξ.1.1 hξ.1.2]

/-- The image of the measures of the couples has a density `𝔮' ≤ M'`. -/
lemma exists_q' (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i))
    (hp' : ∀ j, T.IsPair P (𝒢'.pair j)) (hM' : 0 ≤ M')
    (hV : ∀ i j, ContinuousOn (K.V i j) (K.supp i j)) : ∃ q' : 𝒢'.ι → E2 → ℝ,
      ∀ j, (∀ y, 0 ≤ q' j y ∧ q' j y ≤ M') ∧ ∀ A : Set E2, MeasurableSet A →
        ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A},
            ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas =
          ENNReal.ofReal (𝒢'.p j) * ∫⁻ y in A, ENNReal.ofReal (q' j y) ∂(𝒢'.pair j).chartMeas := by
  have key : ∀ j, ∃ f : E2 → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ M') ∧ ∀ A : Set E2, MeasurableSet A →
        ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A},
            ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas =
          ENNReal.ofReal (𝒢'.p j) * ∫⁻ y in A, ENNReal.ofReal (f y) ∂(𝒢'.pair j).chartMeas := by
    intro j
    have hS : ∀ i, MeasurableSet (K.supp i j) := fun i => (((K.part i j).continuousOn
      ((hp i).continuousOn_xf hT)).isOpen_inter_preimage (t := Ioi 0)
        (hp i).std.isGen.graph.isOpen isOpen_Ioi).measurableSet
    obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (𝒢'.p j) := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := hc ▸ (ENNReal.ofReal_pos.2 (𝒢'.p_pos j)).ne'
    have hct : c ≠ ∞ := hc ▸ ENNReal.ofReal_ne_top
    obtain ⟨ν, hν⟩ : ∃ ν : Measure E2, ν = c⁻¹ • Measure.sum fun i => ENNReal.ofReal (𝒢.p i) •
        Measure.map (K.V i j) (((𝒢.pair i).chartMeas.restrict (K.supp i j)).withDensity
          fun ξ => ENNReal.ofReal (K.q i j ξ)) := ⟨_, rfl⟩
    have hνA : ∀ A : Set E2, MeasurableSet A → c * ν A =
        ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A},
            ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas := fun A hA => by
      rw [hν, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul,
        Measure.sum_apply _ hA]
      refine tsum_congr fun i => ?_
      have hB : MeasurableSet (K.supp i j ∩ K.V i j ⁻¹' A) :=
        measurableSet_inter_preimage (hV i j) (hS i) hA
      have hm : AEMeasurable (K.V i j) (((𝒢.pair i).chartMeas.restrict (K.supp i j)).withDensity
          fun ξ => ENNReal.ofReal (K.q i j ξ)) :=
        ((hV i j).aemeasurable (hS i)).mono_ac (withDensity_absolutelyContinuous _ _)
      rw [smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hm hA,
        setLIntegral_supp (hp i).std.isGen.toIsGenStdPair (hS i)
          fun ξ hξ h0 => not_lt.1 fun h1 => h0 ⟨hξ, h1⟩]
      congr 1
      have e2 : K.supp i j ∩ {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A} =
          K.supp i j ∩ K.V i j ⁻¹' A := by
        ext ξ
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
      rw [e2, ← restrict_withDensity (hS i)]
      rw [Measure.restrict_apply' (hS i), inter_comm, withDensity_apply _ hB]
    have hfin : IsFiniteMeasure (𝒢'.pair j).chartMeas := ⟨by
      rw [(hp' j).std.isGen.chartMeas_univ]; exact ENNReal.one_lt_top⟩
    obtain ⟨f, h1, h2⟩ := exists_density_of_le (μ := (𝒢'.pair j).chartMeas) (ν := ν) (c := M')
      fun A hA => by
        have k := K.push j A hA
        rw [← hνA A hA, ENNReal.ofReal_mul hM', ← hc, mul_comm (ENNReal.ofReal M'), mul_assoc] at k
        exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 k
    refine ⟨f, fun y => ⟨(h1 y).1, (h1 y).2.trans_eq (max_eq_left hM')⟩, fun A hA => ?_⟩
    rw [← hνA A hA, h2 A hA, hc]
  choose q' hq' using key
  exact ⟨q', hq'⟩

/-- The coupled mass of a level, in terms of `𝔮 = tot`. -/
lemma massOf_eq (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) : massOf 𝒢 𝒢' K.q =
    ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, ENNReal.ofReal (K.tot i ξ) ∂(𝒢.pair i).chartMeas := by
  have := 𝒢'.countable
  refine tsum_congr fun i => congrArg (_ * ·) ?_
  rw [← lintegral_tsum fun j => Step.aemeasurable_chart (hp i)
    ((K.part i j).continuousOn ((hp i).continuousOn_xf hT))]
  refine lintegral_congr_ae ?_
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ using (ofReal_tot hξ).symm

end Couples

/-- **Paper `prop:persistence`** Let `(ℓ,ℓ',𝔮_0)` be an initial coupling (Paper `def:initial`) with constants
`K₀`, `η`, `e` (Paper: `ē`), with partner map `V`, and `m₀ = ∫ 𝔮_0 dμ^♭_ℓ`. The families `𝒜 k`, `𝒜' k` are the
pieces of `𝓕_♭^k(ℓ^♭)` and `𝓕_♭^k(ℓ'^♭)`: evolutions (Paper `lem:counts`) that start from the single pairs `ℓ`, `ℓ'`.
The piece `U` of `𝒜 (k+1)` descends from the piece `π k U` of `𝒜 k`, and `Y k U` is `𝓕_♭⁻¹` in the charts of the
two pieces (`Table.Gen`). Then there are functions `𝔮_k = Q k` and `𝔮'_k = Q' k` on the pieces and maps
`𝔳_k = v k`, which give the piece that contains the image of a point and the image in the chart of this
piece, such that `(𝔳_k)_*(𝔮_k μ_k) = 𝔮'_k μ'_k`, `𝔮_0` and `𝔳_0` are the given ones, and `eq:pers-close`–`eq:pers-mass` hold with
`ϑ = P.th`, which depends only on `γ`, the table and the cone. The constant `CP` depends on `K₀` but not on
`η` and `e`. -/
theorem persistence_initial (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → (0 < P.th ∧ P.th < 1) ∧ ∃ η₀ > 0, ∃ e₀ > 0,
    ∀ (w : WParams) (k₀ : ℕ) (C₁ K₀ : ℝ), 0 ≤ C₁ → 1 ≤ K₀ → ∃ CP ≥ 1,
    ∀ η e, 0 < η → η ≤ η₀ → 0 < e → e ≤ e₀ → ∀ (ℓ ℓ' : StdPair) (q : E2 → ℝ) (V : E2 → E2)
    (u : E2 → ℝ) (m₀ : ℝ), T.IsPair P ℓ → T.IsPair P ℓ' → T.IsInitialCoupling P K₀ η e ℓ ℓ' q V u →
    m₀ = ∫ ξ, q ξ ∂ℓ.chartMeas → ∀ 𝒜 𝒜' : ℕ → Coll, T.Evolution P w k₀ C₁ 𝒜 →
    T.Evolution P w k₀ C₁ 𝒜' → 𝒜 0 = .single ℓ → 𝒜' 0 = .single ℓ' →
    ∃ (π : ∀ k, (𝒜 (k + 1)).ι → (𝒜 k).ι) (Y : ∀ k, (𝒜 (k + 1)).ι → E2 → E2)
      (π' : ∀ k, (𝒜' (k + 1)).ι → (𝒜' k).ι) (Y' : ∀ k, (𝒜' (k + 1)).ι → E2 → E2)
      (Q : ∀ k, (𝒜 k).ι → E2 → ℝ) (Q' : ∀ k, (𝒜' k).ι → E2 → ℝ)
      (v : ∀ k, (𝒜 k).ι → E2 → (𝒜' k).ι × E2),
      (∀ k, T.Gen P (𝒜 k) (𝒜 (k + 1)) (π k) (Y k)) ∧
      (∀ k, T.Gen P (𝒜' k) (𝒜' (k + 1)) (π' k) (Y' k)) ∧
      (∀ i, Q 0 i = q) ∧ (∀ i ξ, (v 0 i ξ).2 = V ξ) ∧
      -- `(𝔳_k)_*(𝔮_k μ_k) = 𝔮'_k μ'_k`
      (∀ k j, ∀ A : Set E2, MeasurableSet A → ∑' i, ENNReal.ofReal ((𝒜 k).p i) *
          ∫⁻ ξ in {ξ ∈ ((𝒜 k).pair i).D | (v k i ξ).1 = j ∧ (v k i ξ).2 ∈ A},
            ENNReal.ofReal (Q k i ξ) ∂((𝒜 k).pair i).chartMeas =
        ENNReal.ofReal ((𝒜' k).p j) *
          ∫⁻ y in A, ENNReal.ofReal (Q' k j y) ∂((𝒜' k).pair j).chartMeas) ∧
      -- `eq:pers-close`; the point `𝔳_k(x)` is the partner of `x`
      (∀ k i, ∀ ξ ∈ ((𝒜 k).pair i).D, 0 < Q k i ξ →
        (∃ t, T.IsPartner P.sf ((𝒜' k).pair (v k i ξ).1).toStdGraph
          (T.xf P.sf ((𝒜 k).pair i).toStdGraph ξ) (v k i ξ).2 t) ∧
        ‖T.xf P.sf ((𝒜' k).pair (v k i ξ).1).toStdGraph (v k i ξ).2 -
          T.xf P.sf ((𝒜 k).pair i).toStdGraph ξ‖ ≤ P.th ^ k) ∧
      -- `eq:pers-monotone`
      ((∀ k U, ∀ w ∈ ((𝒜 (k + 1)).pair U).D, Q (k + 1) U w ≤ Q k (π k U) (Y k U w)) ∧
        (∀ k U', ∀ A : Set E2, MeasurableSet A → A ⊆ ((𝒜' (k + 1)).pair U').D →
          ENNReal.ofReal ((𝒜' (k + 1)).p U') *
              ∫⁻ y in A, ENNReal.ofReal (Q' (k + 1) U' y) ∂((𝒜' (k + 1)).pair U').chartMeas ≤
            ENNReal.ofReal ((𝒜' k).p (π' k U')) * ∫⁻ y in Y' k U' '' A,
              ENNReal.ofReal (Q' k (π' k U') y) ∂((𝒜' k).pair (π' k U')).chartMeas) ∧
        ∀ k, 1 ≤ k → ∀ U', ∀ w ∈ ((𝒜' (k + 1)).pair U').D,
          Q' (k + 1) U' w ≤ Q' k (π' k U') (Y' k U' w)) ∧
      -- `eq:pers-reg`
      ((∀ k i, ∀ ξ ∈ ((𝒜 k).pair i).D, (0 ≤ Q k i ξ ∧ Q k i ξ ≤ CP * m₀) ∧
          ∀ ζ ∈ ((𝒜 k).pair i).D, |Q k i ξ - Q k i ζ| ≤ CP * (e ^ P.bet)⁻¹ * (P.th ^ k)⁻¹ * m₀ *
            ‖((𝒜 k).pair i).pos ξ - ((𝒜 k).pair i).pos ζ‖ ^ P.γ) ∧
        (∀ k j y, 0 ≤ Q' k j y ∧ Q' k j y ≤ CP * m₀) ∧
        ∀ k, 1 ≤ k → ∀ j, ∀ y ∈ ((𝒜' k).pair j).D, ∀ y₂ ∈ ((𝒜' k).pair j).D,
          |Q' k j y - Q' k j y₂| ≤ CP * (e ^ P.bet)⁻¹ * (P.th ^ k)⁻¹ * m₀ *
            ‖((𝒜' k).pair j).pos y - ((𝒜' k).pair j).pos y₂‖ ^ P.γ) ∧
      -- `eq:pers-mass`
      ∀ k, ∑' i, ENNReal.ofReal ((𝒜 k).p i) *
          ∫⁻ ξ, ENNReal.ofReal (Q k i ξ) ∂((𝒜 k).pair i).chartMeas ≤
        ∑' i, ENNReal.ofReal ((𝒜 (k + 1)).p i) *
          ∫⁻ ξ, ENNReal.ofReal (Q (k + 1) i ξ) ∂((𝒜 (k + 1)).pair i).chartMeas +
        ENNReal.ofReal (CP * P.th ^ k * (η + e ^ P.bet) * m₀) := by
  obtain ⟨D₀, hD₀, hinit⟩ := IsInitialCoupling.exists_couples T P₀.toTableConst P₀.a_pos P₀.b_pos
  obtain ⟨C, hC, D, hD, δ₁, hδ₁, hper⟩ := persistence T P₀ hD₀
  obtain ⟨δ₂, hδ₂, hcont⟩ := partner_continuousOn T P₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT => ⟨⟨P.th_pos, P.th_lt_one⟩, ?_⟩⟩
  obtain ⟨B, hB, η₀, hη₀, e₁, he₁, hper⟩ := hper P hP (hδ.trans (min_le_left _ _)) hT
  have hcont := hcont P hP (hδ.trans (min_le_right _ _)) hT
  have hβ := P.bet_pos
  have hsf := P.sf_pos
  have hs4 : 0 < P.sf / 4 := by linarith
  refine ⟨η₀, hη₀, min e₁ ((P.sf / 4) ^ (2 * P.bet)⁻¹), lt_min he₁ (Real.rpow_pos_of_pos hs4 _),
    fun w k₀ C₁ K₀ hC₁ hK₀ => ?_⟩
  have hδi := inv_pos.2 P.δ_pos
  have hΛ := w.one_add_Λ_pos
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = ((1 + w.Λ) * K₀ + C₁) * P.δ⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hB0 : 0 < B := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = K₀ ^ 2 * (1 + (1 + K₀) * W) := ⟨_, rfl⟩
  have hKK : K₀ ≤ K₀ ^ 2 := by nlinarith
  have hX1 : K₀ ^ 2 ≤ X := by
    rw [hX]; exact le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg hK0.le hW0])
  have hX2 : 1 ≤ X := by nlinarith
  have hBX : X ≤ B * X := le_mul_of_one_le_left (by linarith) hB
  refine ⟨2 * B * X, by nlinarith, ?_⟩
  intro η e hη hηη he hee ℓ ℓ' q V u m₀ hp hp' hI hm 𝒜 𝒜' hE hE' h0 h0'
  obtain ⟨c1, c2, c3, -⟩ := id hP
  have hm0 : 0 < m₀ := by
    have k := hI.sup_pos.trans_le hI.sup_le
    rw [← hm] at k
    exact (mul_pos_iff_of_pos_left hK0).1 k
  have hex : ∃ K : T.Couples P (.single ℓ) (.single ℓ') (P.ek e 0) (P.hk C e η 0)
      (D * P.Hk D (K₀ * m₀) e 0) (P.Hk D (K₀ * m₀) e 0) (K₀ * m₀) (K₀ * (K₀ * m₀)),
      (∀ i j, K.q i j = q) ∧ (∀ i j, K.V i j = V) ∧ K.Dens K₀ := by
    obtain ⟨K, k1, k2, -, k4⟩ := hinit P c1 c2 c3 hT hp hp' hK₀ hη.le he hI C D (by linarith) hD
      m₀ hm
    exact ⟨K, fun i j => by rw [k1], fun i j => by rw [k2], k4⟩
  rw [← h0, ← h0'] at hex
  have hM0 : 0 < K₀ * m₀ := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = K₀ * m₀ := ⟨_, rfl⟩
  rw [← hM] at hex hM0
  obtain ⟨Ki, hKq, hKV, hKd⟩ := hex
  have hW1 : ∀ {𝒜 : ℕ → Coll} {ℓ : StdPair}, 𝒜 0 = .single ℓ → T.IsPair P ℓ →
      ℓ.bdry ≤ K₀ * P.δ⁻¹ → (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W :=
    fun {𝒜 ℓ} h0 hp hb => by
      have hg := hp.std.isGen.toIsGenStdPair
      rw [h0, Coll.W_single, ← ENNReal.ofReal_add (w.pairW_nonneg hg) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 := (w.pairW_le hg).trans (mul_le_mul_of_nonneg_left hb hΛ.le)
      rw [hW]; linarith
  obtain ⟨π, Y, π', Y', K, hKi, g1, g2, ha, hb, hc⟩ := hper η e hη.le hηη he
    (hee.trans (min_le_left _ _)) w k₀ C₁ 𝒜 𝒜' hE hE' _ _ K₀ W hM0.le (by positivity) hK0.le hW0
    (hW1 h0 hp hI.bdry.1) (hW1 h0' hp' hI.bdry.2) Ki hKd
  have hth := P.th_pos
  have hp1 := hE.pairs
  have hp1' := hE'.pairs
  have heβ := Real.rpow_pos_of_pos he P.bet
  have hHk : ∀ k, 0 ≤ P.Hk D M e k := fun k => P.Hk_nonneg (by linarith) hM0.le he
  have hne : ∀ k, Nonempty (𝒜' k).ι := fun k => by
    by_contra h
    rw [not_nonempty_iff] at h
    have := Coll.sum_p_eq (hE'.family k)
    rw [tsum_empty] at this
    exact zero_ne_one this
  have hVc : ∀ k i j, ContinuousOn ((K k).V i j) ((K k).supp i j) := fun k i j =>
    hcont _ _ (hp1 k i) (hp1' k j) _ _ ((K k).u i j) (fun ξ hξ => hξ.1) fun ξ hξ => by
      refine ⟨((K k).near i j ξ hξ.1 hξ.2).trans ?_, ((K k).part i j).partner ξ hξ.1 hξ.2⟩
      refine (Real.rpow_le_rpow (P.ek_pos he).le ((P.ek_le he).trans (hee.trans (min_le_right _ _)))
        (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul hs4.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  choose q0 hq0 using fun k => Couples.exists_q' (K := K k) hT (hp1 k) (hp1' k) (by positivity)
    (hVc k)
  obtain ⟨Q', hQ0, hQ1⟩ : ∃ Q' : ∀ k, (𝒜' k).ι → E2 → ℝ, (∀ j, Q' 0 j = q0 0 j) ∧
      ∀ k, 0 < k → ∀ j, Q' k j = (K k).q' j :=
    ⟨fun k j => if k = 0 then q0 k j else (K k).q' j, fun j => ite_eq_left rfl,
      fun k hk j => ite_eq_right hk.ne'⟩
  -- the bounds of `𝔮'_k` and the image of the measure
  have hQ' : ∀ k j, (∀ y, 0 ≤ Q' k j y ∧ Q' k j y ≤ 2 * K₀ * M) ∧ ∀ A : Set E2, MeasurableSet A →
      ∑' i, ENNReal.ofReal ((𝒜 k).p i) * ∫⁻ ξ in {ξ ∈ ((𝒜 k).pair i).D | (K k).V i j ξ ∈ A},
          ENNReal.ofReal ((K k).q i j ξ) ∂((𝒜 k).pair i).chartMeas =
        ENNReal.ofReal ((𝒜' k).p j) *
          ∫⁻ y in A, ENNReal.ofReal (Q' k j y) ∂((𝒜' k).pair j).chartMeas := fun k j => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hQ0]
      refine ⟨fun y => ⟨((hq0 0 j).1 y).1, ((hq0 0 j).1 y).2.trans ?_⟩, (hq0 0 j).2⟩
      have : 0 ≤ K₀ * M := by positivity
      linarith
    · rw [hQ1 k hk]
      exact ⟨((hc k (.inl hk)).2 j).2.1, ((hc k (.inl hk)).2 j).1⟩
  have hpos : ∀ {k i ξ}, ξ ∈ ((𝒜 k).pair i).D → 0 < (K k).tot i ξ → ∃ j, 0 < (K k).q i j ξ :=
    fun {k i ξ} hξ h => by
      by_contra h5
      rw [Couples.tot_zero hξ h5] at h
      exact lt_irrefl _ h
  -- the constants
  have b1 : M ≤ 2 * B * X * m₀ := by
    rw [hM]
    exact mul_le_mul_of_nonneg_right (by linarith [hKK.trans hX1]) hm0.le
  have b2 : 2 * K₀ * M ≤ 2 * B * X * m₀ := by
    calc _ = 2 * K₀ ^ 2 * m₀ := by rw [hM]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hX1.trans hBX]) hm0.le
  have hBX0 : 0 ≤ B * X := by positivity
  have b3 : B * M ≤ 2 * B * X * m₀ := by
    calc _ = B * K₀ * m₀ := by rw [hM]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left (hKK.trans hX1) hB0.le]) hm0.le
  have b4 : B * K₀ * M ≤ 2 * B * X * m₀ := by
    calc _ = B * K₀ ^ 2 * m₀ := by rw [hM]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hX1 hB0.le]) hm0.le
  have hol : ∀ k {b : ℝ}, b ≤ 2 * B * X * m₀ → b * (P.th ^ k * e ^ P.bet)⁻¹ ≤
      2 * B * X * (e ^ P.bet)⁻¹ * (P.th ^ k)⁻¹ * m₀ := fun k b hb => by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans (le_of_eq ?_)
    rw [mul_inv]; ring
  refine ⟨π, Y, π', Y', fun k => (K k).tot, Q', fun k => (K k).pt (hne k).some, g1, g2,
    fun i => ?_, fun i ξ => ?_, fun k j A hA => ?_, fun k i ξ hξ h => ?_,
    ⟨fun k U w hw => ?_, fun k U' A hA hAD => ?_, fun k hk U' w hw => ?_⟩,
    ⟨fun k i ξ hξ => ⟨⟨(Couples.tot_mem hM0.le hξ).1, (Couples.tot_mem hM0.le hξ).2.trans b1⟩,
      fun ζ hζ => ?_⟩, fun k j y => ⟨((hQ' k j).1 y).1, ((hQ' k j).1 y).2.trans b2⟩,
      fun k hk j y hy y₂ hy₂ => ?_⟩, fun k => ?_⟩
  · -- `𝔮_0` is the given function
    have e1 : ∀ j, (K 0).q i j = q := fun j => by rw [hKi]; exact hKq i j
    have hc1 : Unique (𝒜' 0).ι := by rw [h0']; exact inferInstanceAs (Unique Unit)
    funext ξ
    show ∑' j, (K 0).q i j ξ = q ξ
    rw [tsum_congr fun j => congrFun (e1 j) ξ, tsum_fintype]
    simp
  · show ((K 0).pt (hne 0).some i ξ).2 = V ξ
    have e1 : ∀ j, (K 0).V i j = V := fun j => by rw [hKi]; exact hKV i j
    unfold Couples.pt
    split_ifs
    · exact congrFun (e1 _) ξ
    · exact congrFun (e1 _) ξ
  · rw [← (hQ' k j).2 A hA]
    exact tsum_congr fun i => congrArg (_ * ·)
      (Couples.push_tot hT (hp1 k) hM0.le (hHk k) (hVc k) _ j i hA)
  · obtain ⟨j, hj⟩ := hpos hξ h
    beta_reduce
    rw [Couples.pt_eq hξ hj]
    refine ⟨⟨_, ((K k).part i j).partner ξ hξ hj⟩, ?_⟩
    rw [norm_sub_rev]
    exact (ha k i j ξ hξ).1 hj
  · show (K (k + 1)).tot U w ≤ (K k).tot (π k U) (Y k U w)
    have hYw := (g1 k).mem hw
    by_cases h : ∃ j, 0 < (K (k + 1)).q U j w
    · obtain ⟨j, hj⟩ := h
      rw [Couples.tot_eq hw hj]
      exact ((hb k).1.le U j w hw).trans (Couples.q_le_tot hM0.le _ hYw)
    · rw [Couples.tot_zero hw h]; exact (Couples.tot_mem hM0.le hYw).1
  · have hm1 := ((g2 k).chartMeas_image hT U' hA hAD).1
    rw [← (hQ' (k + 1) U').2 A hA, ← (hQ' k (π' k U')).2 _ hm1]
    have := (hb k).1.push U' A hA
    rwa [inter_eq_left.2 hAD] at this
  · rw [hQ1 _ (Nat.succ_pos k), hQ1 k hk]
    exact ((hc k (.inl hk)).2 _).2.2.2 U' rfl w hw
  · refine (Couples.tot_holder hM0.le (by positivity)
      (fun j ξ hξ ζ hζ => ((ha k i j ξ hξ).2.2 ζ hζ)) hξ hζ).trans ?_
    exact mul_le_mul_of_nonneg_right (hol k b3) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [hQ1 k hk]
    exact (((hc k (.inl hk)).2 j).2.2.1 y hy y₂ hy₂).trans
      (mul_le_mul_of_nonneg_right (hol k b4) (Real.rpow_nonneg (norm_nonneg _) _))
  · rw [← Couples.massOf_eq (K := K k) hT (hp1 k),
      ← Couples.massOf_eq (K := K (k + 1)) hT (hp1 (k + 1))]
    refine (hb k).2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have hx : 0 ≤ P.th ^ k * (η + e ^ P.bet) := by positivity
    have hKW : 0 ≤ 1 + (1 + K₀) * W := by positivity
    have k1 : K₀ * (1 + (1 + K₀) * W) ≤ X := by
      rw [hX]; exact mul_le_mul_of_nonneg_right hKK hKW
    calc _ = B * (K₀ * (1 + (1 + K₀) * W)) * ((P.th ^ k * (η + e ^ P.bet)) * m₀) := by
          rw [hM]; ring
      _ ≤ 2 * B * X * ((P.th ^ k * (η + e ^ P.bet)) * m₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hx hm0.le)
          linarith [mul_le_mul_of_nonneg_left k1 hB0.le]
      _ = _ := by ring

end Table

end Billiard3D
