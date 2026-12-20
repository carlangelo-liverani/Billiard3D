module

public import Billiard3D.Equidistribution.FamilyTools
public import Billiard3D.Equidistribution.ReadyPieces
public import Billiard3D.Persistence.CouplesSeq
public import Billiard3D.FirstEncounter.TangencyMass

/-!
# The mass of the regular points (Paper `sec:proof-E`, "The pieces", `eq:good-mass`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair}

/-- The centres of the pieces: the points at distance at least `r` from the boundary, such that the
points `𝓕_♭^j x`, `j ≤ M + 1`, are `σ`-regular. -/
def centreSet (T : Table) (P : Params) (σ r : ℝ) (ℓ : StdPair) : Set E2 :=
  {c ∈ ℓ.D | Metric.ball c r ⊆ ℓ.D ∧ ∀ j ≤ P.M + 1, ∀ w ∈ T.Sing P.sf (-1),
    σ ≤ dist ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)) w}

lemma IsPair.measurableSet_xf_preimage (hT : T.Adm P) (hℓ : T.IsPair P ℓ) {S : Set (E3 × E3)}
    (hS : MeasurableSet S) : MeasurableSet {c ∈ ℓ.D | T.xf P.sf ℓ.toStdGraph c ∈ S} := by
  have hD := hℓ.std.isGen.graph.measurableSet
  have h := (continuousOn_iff_continuous_domRestrict.1 (hℓ.continuousOn_xf hT)).measurable hS
  have e : {c ∈ ℓ.D | T.xf P.sf ℓ.toStdGraph c ∈ S} =
      Subtype.val '' ((ℓ.D.domRestrict (T.xf P.sf ℓ.toStdGraph)) ⁻¹' S) := by
    ext c
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨c, h1⟩, h2, rfl⟩
    · rintro ⟨⟨c, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩
  rw [e]
  exact hD.subtype_image h

lemma measurableSet_centreSet (hT : T.Adm P) (hℓ : T.IsPair P ℓ) (σ r : ℝ) :
    MeasurableSet (T.centreSet P σ r ℓ) := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h1 : MeasurableSet {c : E2 | Metric.ball c r ⊆ ℓ.D} := by
    have e : {c : E2 | Metric.ball c r ⊆ ℓ.D} = (⋃ y ∈ ℓ.Dᶜ, Metric.ball y r)ᶜ := by
      ext c
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, subset_def, Metric.mem_ball,
        exists_prop, not_and]
      refine forall_congr' fun y => ?_
      rw [dist_comm y c]
      tauto
    rw [e]
    exact (isOpen_biUnion fun y _ => Metric.isOpen_ball).measurableSet.compl
  have h2 : ∀ j, MeasurableSet {c ∈ ℓ.D | T.xf P.sf ℓ.toStdGraph c ∈
      (T.Fbs P.sf)^[j] ⁻¹' {z | ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist z w}} := fun j => by
    refine hℓ.measurableSet_xf_preimage hT ((measurable_Fbs.iterate j) ?_)
    have e : {z : E3 × E3 | ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist z w} =
        ⋂ w ∈ T.Sing P.sf (-1), {z | σ ≤ dist z w} := by ext z; simp
    rw [e]
    exact (isClosed_biInter fun w _ => isClosed_le continuous_const
      (continuous_id.dist continuous_const)).measurableSet
  have e : T.centreSet P σ r ℓ = (ℓ.D ∩ {c : E2 | Metric.ball c r ⊆ ℓ.D}) ∩
      ⋂ j ∈ Finset.range (P.M + 2), {c ∈ ℓ.D | T.xf P.sf ℓ.toStdGraph c ∈
        (T.Fbs P.sf)^[j] ⁻¹' {z | ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist z w}} := by
    ext c
    simp only [centreSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_preimage]
    constructor
    · rintro ⟨k1, k2, k3⟩
      refine ⟨⟨k1, k2⟩, fun j hj => ⟨k1, ?_⟩⟩
      rw [iterate_Fbs_eq hF hg P.sf_pos P.sf_lt_τmin (hℓ.isPre.xf_mem hT k1)]
      exact k3 j (by omega)
    · rintro ⟨⟨k1, k2⟩, k3⟩
      refine ⟨k1, k2, fun j hj => ?_⟩
      have := (k3 j (by omega)).2
      rwa [iterate_Fbs_eq hF hg P.sf_pos P.sf_lt_τmin (hℓ.isPre.xf_mem hT k1)] at this
  rw [e]
  exact (hℓ.std.isGen.graph.measurableSet.inter h1).inter (Finset.measurableSet_biInter _ fun j _ => h2 j)

/-- `𝓕_♭` is Lipschitz near the regular points. -/
lemma regular_lip (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) : ∃ η > 0, ∃ L ≥ 1,
    ∀ z ∈ T.Sigma P.sf, ∀ z' ∈ T.Sigma P.sf, (∀ w ∈ T.Sing P.sf (-1), σ ≤ dist z w) →
      ‖z' - z‖ ≤ η → ‖T.Fb P.sf z' - T.Fb P.sf z‖ ≤ L * ‖z' - z‖ := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨Ch, hCh, hn⟩ := near_tangency hF hg h0 hs
  obtain ⟨a, ha⟩ : ∃ a, a = σ / (2 * Ch) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha2 : Ch * (a + a) = σ := by rw [ha]; field_simp; ring
  obtain ⟨L, hL, h⟩ := hT.Fb_lipschitz (Real.sqrt_pos.2 ha0)
  refine ⟨a, ha0, L, hL, fun z hz z' hz' hreg hzz => ?_⟩
  obtain ⟨i, v, -, k⟩ := hn a (√a) ha0 (Real.sqrt_pos.2 ha0) z hz fun w hw => by
    rw [Real.sq_sqrt ha0.le, ha2]
    exact (hreg w hw).trans (dist_le_add_norm _ _)
  obtain ⟨a1, a2⟩ := k z hz (by rw [sub_self, norm_zero]; exact ha0.le)
    (by rw [sub_self, norm_zero]; exact ha0.le)
  obtain ⟨b1, b2⟩ := k z' hz' ((norm_fst_le (z' - z)).trans hzz) ((norm_snd_le (z' - z)).trans hzz)
  refine h z' hz' z hz i v b1 a1 ?_ ?_
  · rw [cp_eq_hit hF hg h0 hs hz' b1]; exact b2
  · rw [cp_eq_hit hF hg h0 hs hz a1]; exact a2

/-- The iterates stay close as long as the orbit is regular. -/
lemma iterate_close (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) : ∃ η > 0, ∀ j ≤ N,
    ∀ z ∈ T.Sigma P.sf, ∀ z' ∈ T.Sigma P.sf,
      (∀ i < j, ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist ((T.Fb P.sf)^[i] z) w) → ‖z' - z‖ ≤ η →
      ‖(T.Fb P.sf)^[j] z' - (T.Fb P.sf)^[j] z‖ ≤ σ := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  obtain ⟨η, hη, L, hL, h⟩ := regular_lip hT hσ
  have hL0 : 0 < L := by linarith
  have key : ∀ j, ∀ z ∈ T.Sigma P.sf, ∀ z' ∈ T.Sigma P.sf,
      (∀ i < j, ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist ((T.Fb P.sf)^[i] z) w) → L ^ j * ‖z' - z‖ ≤ η →
      ‖(T.Fb P.sf)^[j] z' - (T.Fb P.sf)^[j] z‖ ≤ L ^ j * ‖z' - z‖ := by
    intro j
    induction j with
    | zero => intro z _ z' _ _ _; simp
    | succ j ih =>
      intro z hz z' hz' hreg hzz
      have e : L ^ (j + 1) * ‖z' - z‖ = L * (L ^ j * ‖z' - z‖) := by ring
      have h0 : 0 ≤ L ^ j * ‖z' - z‖ := by positivity
      rw [e] at hzz ⊢
      have h1 : L ^ j * ‖z' - z‖ ≤ η := (le_mul_of_one_le_left h0 hL).trans hzz
      have h2 := ih z hz z' hz' (fun i hi => hreg i (by omega)) h1
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (h _ (Fb_iterate_mem hF hg P.sf_pos P.sf_lt_τmin hz j) _
        (Fb_iterate_mem hF hg P.sf_pos P.sf_lt_τmin hz' j) (hreg j (by omega)) (h2.trans h1)).trans ?_
      exact mul_le_mul_of_nonneg_left h2 hL0.le
  refine ⟨min η σ / L ^ N, by positivity, fun j hj z hz z' hz' hreg hzz => ?_⟩
  have h1 : L ^ j * ‖z' - z‖ ≤ min η σ := by
    rw [le_div_iff₀ (by positivity), mul_comm] at hzz
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj) (norm_nonneg _)).trans hzz
  exact (key j z hz z' hz' hreg (h1.trans (min_le_left _ _))).trans (h1.trans (min_le_right _ _))

lemma _root_.Billiard3D.Coll.sum_finset (𝒢 : Coll) (s : Finset ℕ) (f : ℕ → StdPair → ℝ≥0∞) :
    𝒢.sum (fun ℓ => ∑ j ∈ s, f j ℓ) = ∑ j ∈ s, 𝒢.sum (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [Coll.sum]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Coll.sum_add, ih]

/-- **Paper `eq:good-mass`** For the continuous partition into pieces used here: the points that are not at
distance `ρ` inside the set `centreSet` of the centres of the ready pieces of radius `r` have total mass at
most `ϰ`. -/
theorem good_mass (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ →
    T.Adm P → ∀ (w : WParams) (k₀ : ℕ) (C₀ B : ℝ), 0 ≤ C₀ → 0 ≤ B → ∀ ϰ > 0, ∃ σ > 0, ∃ r₀ > 0,
    ∀ r, 0 < r → r ≤ r₀ → ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ 𝒜 : ℕ → Coll,
      T.Evolution P w k₀ C₀ 𝒜 → P.IsStdFamily w B (𝒜 0) →
      (𝒜 0).sum (fun ℓ => ℓ.chartMeas {ξ | ¬ Metric.ball ξ ρ ⊆ T.centreSet P σ r ℓ}) ≤
        ENNReal.ofReal ϰ := by
  obtain ⟨CT, hCT, hm⟩ := tangency_mass T P₀.toTableConst P₀.a_pos P₀.b_pos
  obtain ⟨δ₀, hδ₀, hm⟩ := hm P₀ rfl rfl rfl
  refine ⟨δ₀, hδ₀, fun P hP hδ hT w k₀ C₀ B hC₀ hB ϰ hϰ => ?_⟩
  have hm := hm P hP hδ hT
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have hδ0 := P.δ_pos
  obtain ⟨W, hW⟩ : ∃ W, W = P.δ⁻¹ * B + C₀ * P.δ⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨KL, hKL⟩ : ∃ KL, KL = 8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) := ⟨_, rfl⟩
  have hKL0 : 0 < KL := by rw [hKL]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ϰ / (4 * CT * (W + 1) * (P.M + 2)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨η, hη, hclose⟩ := iterate_close hT hσ0 (P.M + 1)
  obtain ⟨C, hC, hch⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hC0 : 0 < C := by linarith
  refine ⟨σ, hσ0, ϰ / (4 * KL * (W + 1)), by positivity, fun r hr hr0 => ⟨min r (η / C),
    by positivity, fun ρ hρ hρ0 𝒜 hE h𝒢 => ?_⟩⟩
  have hρr := hρ0.trans (min_le_left _ _)
  have hρη : C * ρ ≤ η := by
    have := hρ0.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC0, mul_comm] at this
  have hbd := fun k => hE.bdry_le (W := W) (by
    rw [hW, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    exact h𝒢.W_le) k
  obtain ⟨S, hS⟩ : ∃ S, S = {x : E3 × E3 | ∃ w ∈ T.Sing P.sf (-1), dist x w < 2 * σ} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have e : S = ⋃ w ∈ T.Sing P.sf (-1), Metric.ball w (2 * σ) := by
      rw [hS]; ext x; simp
    rw [e]
    exact (isOpen_biUnion fun y _ => Metric.isOpen_ball).measurableSet
  -- one pair
  have hone : ∀ i, ((𝒜 0).pair i).chartMeas
      {ξ | ¬ Metric.ball ξ ρ ⊆ T.centreSet P σ r ((𝒜 0).pair i)} ≤
      ENNReal.ofReal (((𝒜 0).pair i).layerMass (ρ + r)) + ∑ j ∈ Finset.range (P.M + 2),
        T.flatMeas P.sf ((𝒜 0).pair i) ((T.Fbs P.sf)^[j] ⁻¹' S) := by
    intro i
    have hℓ := hE.pairs 0 i
    obtain ⟨ℓ, hℓe⟩ : ∃ ℓ, ℓ = (𝒜 0).pair i := ⟨_, rfl⟩
    rw [← hℓe] at hℓ ⊢
    have hG := hℓ.std.isGen.toIsGenStdPair
    have e1 : ∀ j, T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[j] ⁻¹' S) =
        ℓ.chartMeas (T.xf P.sf ℓ.toStdGraph ⁻¹' ((T.Fbs P.sf)^[j] ⁻¹' S)) := fun j =>
      hℓ.flatMeas_apply hT ((measurable_Fbs.iterate j) hSm)
    simp only [e1]
    rw [← hG.chartMeas_layer]
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    filter_upwards [hG.ae_chartMeas] with ξ hξ hbad
    by_cases hlay : ξ ∈ ℓ.layer (ρ + r)
    · exact Or.inl hlay
    refine Or.inr ?_
    have hball := StdPair.ball_subset_of_not_layer hξ hlay
    obtain ⟨c, hc, hcn⟩ := not_subset.1 (show ¬ Metric.ball ξ ρ ⊆ T.centreSet P σ r ℓ from hbad)
    have hcD : c ∈ ℓ.D := hball (Metric.ball_subset_ball (by linarith) hc)
    have hcb : Metric.ball c r ⊆ ℓ.D := fun y hy => hball (by
      rw [Metric.mem_ball] at hc hy ⊢
      linarith [dist_triangle y c ξ])
    have hex : ∃ j, j ≤ P.M + 1 ∧ ∃ w ∈ T.Sing P.sf (-1),
        dist ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)) w < σ := by
      by_contra hno
      push Not at hno
      exact hcn ⟨hcD, hcb, fun j hj w hw => hno j hj w hw⟩
    classical
    obtain ⟨hj, w, hw, hd⟩ := Nat.find_spec hex
    obtain ⟨j, hje⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
    rw [← hje] at hj hd
    have hxc := hℓ.isPre.xf_mem hT hcD
    have hxξ := hℓ.isPre.xf_mem hT hξ
    have hk := hclose j hj _ hxc _ hxξ (fun i' hi' w' hw' => by
      by_contra hlt
      exact Nat.find_min hex (hje ▸ hi') ⟨by omega, w', hw', not_le.1 hlt⟩) (by
      refine (hch P ℓ rfl rfl rfl hT hℓ ξ hξ c hcD).2.2.trans ?_
      refine le_trans ?_ hρη
      rw [mem_ball_iff_norm'] at hc
      exact mul_le_mul_of_nonneg_left hc.le hC0.le)
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega : j < P.M + 2))) ?_
    show (T.Fbs P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ) ∈ S
    rw [iterate_Fbs_eq hF hg P.sf_pos P.sf_lt_τmin hxξ, hS]
    refine ⟨w, hw, ?_⟩
    rw [← dist_eq_norm] at hk
    linarith [dist_triangle ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ))
      ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)) w]
  -- the sum
  have hlev : ∀ j, (𝒜 0).sum (fun ℓ => T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[j] ⁻¹' S)) ≤
      ENNReal.ofReal (CT * (2 * σ) * W) := by
    intro j
    have hS' := (measurable_Fbs (T := T) (s := P.sf)).iterate j hSm
    rw [← flatMeasColl_apply _ _ hS', ← Measure.map_apply (measurable_Fbs.iterate j) hSm,
      ← hE.meas_add' hT 0 j, zero_add, flatMeasColl_apply _ _ hSm, ENNReal.ofReal_mul (by positivity)]
    refine (Coll.sum_le_bdry (𝒜 j) (K := CT * (2 * σ)) (by positivity) fun i => ?_).trans
      (by gcongr; exact hbd j)
    rw [hS]
    exact hm _ (hE.pairs j i) _ (by positivity)
  have hlayer : (𝒜 0).layer (ρ + r) ≤ ENNReal.ofReal (ϰ / 2) := by
    have k := (iso_layer (P := P) (by linarith : 0 < ρ + r)).2 w B (𝒜 0) h𝒢
    rw [← hKL] at k
    refine k.1.trans ?_
    have kW : (𝒜 0).W w ≤ ENNReal.ofReal W := by
      refine h𝒢.W_le.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hW]
      have : 0 ≤ C₀ * P.δ⁻¹ := by positivity
      linarith
    refine (mul_le_mul_right kW _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)] at hr0
    have h1 : KL * (ρ + r) * W ≤ KL * (2 * r) * (W + 1) := by gcongr <;> linarith
    linarith
  calc _ ≤ (𝒜 0).sum fun ℓ => ENNReal.ofReal (ℓ.layerMass (ρ + r)) +
        ∑ j ∈ Finset.range (P.M + 2), T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[j] ⁻¹' S) := Coll.sum_mono hone
    _ = (𝒜 0).layer (ρ + r) + ∑ j ∈ Finset.range (P.M + 2),
        (𝒜 0).sum fun ℓ => T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[j] ⁻¹' S) := by
      rw [Coll.sum_add, Coll.sum_finset]; rfl
    _ ≤ ENNReal.ofReal (ϰ / 2) + ∑ _j ∈ Finset.range (P.M + 2), ENNReal.ofReal (CT * (2 * σ) * W) :=
      add_le_add hlayer (Finset.sum_le_sum fun j _ => hlev j)
    _ ≤ ENNReal.ofReal (ϰ / 2) + ENNReal.ofReal (ϰ / 2) := by
      gcongr
      rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : ϰ = σ * (4 * CT * (W + 1) * (P.M + 2)) := by rw [hσ]; field_simp
      have h1 : 0 ≤ CT * σ * (P.M + 2) := by positivity
      push_cast
      rw [e]
      linarith
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Table

end Billiard3D
