module

public import Billiard3D.Decay.Reweight

/-!
# Couples of pieces (for Paper `prop:persistence`)

`Table.Gen` is one step of an evolution: `𝒢₁` is the family of the descendants of `𝒢` after one
collision, with the map `Y` from each descendant to its ancestor. `Table.Couples` is the data of the
proof of `prop:persistence` by couples: a function `q i j` on each pair `i` of `𝒢`, for each pair
`j` of `𝒢'`, with the partners in the pair `j`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ ℓ' : StdPair}

/-- The points of a descendant, different from the pair itself, followed back: the distances of the
positions contract by `ν_*`. -/
lemma Descends.back_pos (hT : T.Adm P) (h₀ : T.HasPast P ℓ₀) {s : ℝ} (hd : T.Descends P ℓ₀ s ℓ)
    (hℓ : P.IsGenStdPairOf T ℓ) : T.HasPast P ℓ ∧ ((s = 0 ∧ ℓ = ℓ₀) ∨ ∃ X : E2 → E2, ∀ ζ ∈ ℓ.D,
      X ζ ∈ ℓ₀.D ∧ ℓ.phase ζ = T.flow s (ℓ₀.phase (X ζ)) ∧ ∀ ζ' ∈ ℓ.D,
        ‖ℓ₀.pos (X ζ) - ℓ₀.pos (X ζ')‖ ≤ P.νs P.a * ‖ℓ.pos ζ - ℓ.pos ζ'‖) := by
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  induction hd with
  | refl => exact ⟨h₀, .inl ⟨rfl, rfl⟩⟩
  | @child s t ℓ ℓ' hd hc ih =>
    obtain ⟨hp, ih⟩ := ih hc.gen
    obtain ⟨hp', ht, X, hX, hsep⟩ := hc.exists_back hT hp hℓ
    refine ⟨hp', .inr ?_⟩
    rcases ih with ⟨rfl, rfl⟩ | ⟨Y, hY⟩
    · exact ⟨X, fun ζ hζ => ⟨(hX ζ hζ).1, by rw [zero_add]; exact (hX ζ hζ).2, hsep ζ hζ⟩⟩
    · refine ⟨fun ζ => Y (X ζ), fun ζ hζ => ?_⟩
      obtain ⟨y1, y2, y3⟩ := hY _ (hX ζ hζ).1
      refine ⟨y1, ?_, fun ζ' hζ' => (y3 _ (hX ζ' hζ').1).trans ?_⟩
      · rw [(hX ζ hζ).2, y2, flow_add_const hT.const (x := ℓ₀.phase _) (ℓ₀.norm_vel _)
          hd.time_nonneg ht]
      · refine mul_le_mul_of_nonneg_left ((hsep ζ hζ ζ' hζ').trans ?_) hν.le
        exact mul_le_of_le_one_left (norm_nonneg _) hν1.le

/-- The points of a pair, followed back by one collision. -/
theorem IsAncestor.back_one (hT : T.Adm P) (h₀ : T.IsPair P ℓ₀) (hℓ : T.IsPair P ℓ)
    (h : T.IsAncestor P 1 ℓ₀ ℓ) : ∃ Y : E2 → E2, T.BackTo P 1 Y ℓ₀ ℓ ∧
      ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, ‖ℓ₀.pos (Y ζ) - ℓ₀.pos (Y ζ')‖ ≤ P.νs P.a * ‖ℓ.pos ζ - ℓ.pos ζ'‖ := by
  obtain ⟨Y, hY⟩ := h.chain hT h₀ hℓ
  refine ⟨Y, hY, ?_⟩
  obtain ⟨s, hd, hor⟩ := h
  rcases (hd.back_pos hT (h₀.hasPast hT) hℓ.std.isGen).2 with ⟨rfl, rfl⟩ | ⟨X, hX⟩
  · refine (hℓ.not_periodic hT le_rfl fun ζ hζ => ?_).elim
    obtain ⟨ξ, hξ, e1, e2⟩ := hor ζ hζ
    rw [flow_zero] at e1
    obtain rfl := ℓ.phase_injective e1
    exact e2.symm
  have hΩ : ∀ ξ ∈ ℓ₀.D, ℓ₀.phase ξ ∈ T.Omega := fun ξ hξ =>
    h₀.std.isGen.mem_Omega (h₀.ready hT).not_colNow hξ
  have e : ∀ ζ ∈ ℓ.D, Y ζ = X ζ := fun ζ hζ => by
    obtain ⟨ξ, hξ, e1, e2⟩ := hor ζ hζ
    have k1 : ξ = X ζ := ℓ₀.phase_injective (hT.flow_inj (hΩ ξ hξ) (hΩ _ (hX ζ hζ).1)
      hd.time_nonneg (e1.symm.trans (hX ζ hζ).2.1))
    have k2 := h₀.eq_of_iterate hT (hY ζ hζ).1 hξ ((hY ζ hζ).2.1.symm.trans e2)
    rw [← k1]
    exact h₀.eq_of_xf_eq hT (hY ζ hζ).1 hξ k2
  intro ζ hζ ζ' hζ'
  rw [e ζ hζ, e ζ' hζ']
  exact (hX ζ hζ).2.2 ζ' hζ'

/-- One step of an evolution: the pair `j` of `𝒢₁` descends from the pair `π j` of `𝒢`, one
collision before, and `Y j` maps its points to their preimages under `𝓕_♭`. -/
structure Gen (T : Table) (P : Params) (𝒢 𝒢₁ : Coll) (π : 𝒢₁.ι → 𝒢.ι) (Y : 𝒢₁.ι → E2 → E2) :
    Prop where
  pairs : ∀ i, T.IsPair P (𝒢.pair i)
  pairs₁ : ∀ j, T.IsPair P (𝒢₁.pair j)
  back : ∀ j, T.BackTo P 1 (Y j) (𝒢.pair (π j)) (𝒢₁.pair j)
  contr : ∀ j, ∀ ζ ∈ (𝒢₁.pair j).D, ∀ ζ' ∈ (𝒢₁.pair j).D,
    ‖(𝒢.pair (π j)).pos (Y j ζ) - (𝒢.pair (π j)).pos (Y j ζ')‖ ≤
      P.νs P.a * ‖(𝒢₁.pair j).pos ζ - (𝒢₁.pair j).pos ζ'‖
  mass : ∀ i, (Measure.sum fun j : {j // π j = i} =>
        ENNReal.ofReal (𝒢₁.p j) • T.flatMeas P.sf (𝒢₁.pair j)) =
      ENNReal.ofReal (𝒢.p i) • Measure.map (T.Fb P.sf) (T.flatMeas P.sf (𝒢.pair i))
  disj : ∀ j j', π j = π j' → j ≠ j' → ∀ ξ ∈ (𝒢₁.pair j).D, ∀ ζ ∈ (𝒢₁.pair j').D,
      T.xf P.sf (𝒢₁.pair j).toStdGraph ξ ≠ T.xf P.sf (𝒢₁.pair j').toStdGraph ζ

/-- The steps of an evolution. -/
theorem Evolution.gen (hT : T.Adm P) {w : WParams} {k₀ : ℕ} {C₀ : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₀ 𝒜) (n : ℕ) : ∃ π Y, T.Gen P (𝒜 n) (𝒜 (n + 1)) π Y := by
  obtain ⟨π, h1, h2, h3⟩ := hE.split n 1
  choose Y hY hY' using fun j => (h1 j).back_one hT (hE.pairs n (π j)) (hE.pairs (n + 1) j)
  exact ⟨π, Y, hE.pairs n, hE.pairs (n + 1), hY, hY', h2, h3⟩

namespace Gen

variable {𝒢 𝒢₁ : Coll} {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2} (hG : T.Gen P 𝒢 𝒢₁ π Y)
include hG

lemma mem {j : 𝒢₁.ι} {ζ : E2} (hζ : ζ ∈ (𝒢₁.pair j).D) : Y j ζ ∈ (𝒢.pair (π j)).D :=
  (hG.back j ζ hζ).1

lemma xf_eq {j : 𝒢₁.ι} {ζ : E2} (hζ : ζ ∈ (𝒢₁.pair j).D) : T.xf P.sf (𝒢₁.pair j).toStdGraph ζ =
    T.Fb P.sf (T.xf P.sf (𝒢.pair (π j)).toStdGraph (Y j ζ)) := (hG.back j ζ hζ).2.1

/-- The points of the descendants of a pair are determined by their preimages. -/
lemma inj (hT : T.Adm P) {j j' : 𝒢₁.ι} (hj : π j = π j') {ζ ζ' : E2} (hζ : ζ ∈ (𝒢₁.pair j).D)
    (hζ' : ζ' ∈ (𝒢₁.pair j').D) (h : Y j ζ = Y j' ζ') : j = j' ∧ ζ = ζ' := by
  have e : T.xf P.sf (𝒢₁.pair j).toStdGraph ζ = T.xf P.sf (𝒢₁.pair j').toStdGraph ζ' := by
    rw [hG.xf_eq hζ, hG.xf_eq hζ', h, hj]
  obtain rfl : j = j' := by
    by_contra hne
    exact hG.disj j j' hj hne ζ hζ ζ' hζ' e
  exact ⟨rfl, (hG.pairs₁ j).eq_of_xf_eq hT hζ hζ' e⟩

lemma continuousOn (j : 𝒢₁.ι) : ContinuousOn (Y j) (𝒢₁.pair j).D := by
  have hν := P.νs_pos P.a_pos
  have hl := ((hG.pairs₁ j).std.isGen.graph.smallLeaf P.a_pos.le)
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (P.νs P.a * 2))
    fun ζ hζ ζ' hζ' => ?_).continuousOn
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  refine ((𝒢.pair (π j)).norm_sub_le_norm_pos_sub _ _).trans ((hG.contr j ζ hζ ζ' hζ').trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl.norm_pos_sub_le hζ' hζ) hν.le

/-- The decomposition of the measure of a pair on its descendants, in the charts. -/
theorem lintegral (hT : T.Adm P) (i : 𝒢.ι) {g : E2 → ℝ≥0∞} (hg : Measurable g) :
    ∑' j : {j // π j = i}, ENNReal.ofReal (𝒢₁.p j) *
        ∫⁻ ζ, g (Y j ζ) ∂(𝒢₁.pair j).chartMeas =
      ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, g ξ ∂(𝒢.pair i).chartMeas := by
  have h := hG.pairs i
  -- `g` as a function on `𝓕_♭(ℓ_i^♭)`
  obtain ⟨D, hD, hDg⟩ : ∃ D : E3 × E3 → ℝ≥0∞, Measurable D ∧
      ∀ ξ ∈ (𝒢.pair i).D, D (T.Fb P.sf (T.xf P.sf (𝒢.pair i).toStdGraph ξ)) = g ξ := by
    have := h.std.isGen.graph.measurableSet.standardBorel
    have e : ∀ ξ ∈ (𝒢.pair i).D, T.Fbs P.sf (T.xf P.sf (𝒢.pair i).toStdGraph ξ) =
        T.Fb P.sf (T.xf P.sf (𝒢.pair i).toStdGraph ξ) := fun ξ hξ =>
      iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin
        (h.flat_point hT hξ).2.2.1 1
    have hm : Measurable fun ξ : (𝒢.pair i).D => T.Fbs P.sf (T.xf P.sf (𝒢.pair i).toStdGraph ξ) :=
      measurable_Fbs.comp (continuousOn_iff_continuous_domRestrict.1
        (h.continuousOn_xf hT)).measurable
    have hi : Function.Injective fun ξ : (𝒢.pair i).D =>
        T.Fbs P.sf (T.xf P.sf (𝒢.pair i).toStdGraph ξ) := by
      intro ξ ζ he
      simp only [e ξ ξ.2, e ζ ζ.2] at he
      exact Subtype.ext (h.injOn_xf hT ξ.2 ζ.2 (h.eq_of_iterate hT (k := 1) ξ.2 ζ.2 he))
    obtain ⟨D, hD, hD'⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
      (hg.comp measurable_subtype_coe) fun _ => ⟨0⟩
    refine ⟨D, hD, fun ξ hξ => ?_⟩
    rw [← e ξ hξ]
    exact congrFun hD' ⟨ξ, hξ⟩
  have k := congrArg (fun μ => ∫⁻ x, D x ∂μ) (hG.mass i)
  simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul] at k
  have h1 := h.flatMeas_map hT
  have h2 := (hT.iterate_Fb_ae (h.ae_sigma hT) 1).1
  rw [Function.iterate_one] at h2
  rw [lintegral_map' hD.aemeasurable h2, h1.2, lintegral_map' ?_ h1.1] at k
  · rw [lintegral_congr_ae (g := g) ?_] at k
    · rw [← k]
      refine tsum_congr fun j => ?_
      obtain ⟨j, rfl⟩ := j
      have h3 := (hG.pairs₁ j).flatMeas_map hT
      rw [h3.2, lintegral_map' hD.aemeasurable h3.1]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [(hG.pairs₁ j).std.isGen.ae_chartMeas] with ζ hζ
      rw [hG.xf_eq hζ, hDg _ (hG.mem hζ)]
    · filter_upwards [h.std.isGen.ae_chartMeas] with ξ hξ
      exact hDg ξ hξ
  · rw [← h1.2]
    exact hD.comp_aemeasurable h2

/-- The measure of a set of points of a descendant, read in the ancestor. -/
theorem chartMeas_image (hT : T.Adm P) (j : 𝒢₁.ι) {A : Set E2} (hA : MeasurableSet A)
    (hAD : A ⊆ (𝒢₁.pair j).D) : MeasurableSet (Y j '' A) ∧
      ENNReal.ofReal (𝒢.p (π j)) * (𝒢.pair (π j)).chartMeas (Y j '' A) =
        ENNReal.ofReal (𝒢₁.p j) * (𝒢₁.pair j).chartMeas A := by
  have hm : MeasurableSet (Y j '' A) := hA.image_of_continuousOn_injOn
    ((hG.continuousOn j).mono hAD) fun ζ hζ ζ' hζ' e => (hG.inj hT rfl (hAD hζ) (hAD hζ') e).2
  refine ⟨hm, ?_⟩
  have k := hG.lintegral hT (π j) (g := (Y j '' A).indicator 1) (measurable_one.indicator hm)
  rw [lintegral_indicator_one hm] at k
  rw [← k, tsum_eq_single (⟨j, rfl⟩ : {j' // π j' = π j})]
  · rw [← lintegral_indicator_one hA]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [(hG.pairs₁ j).std.isGen.ae_chartMeas] with ζ hζ
    by_cases hz : ζ ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem _ hz)]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem]
      rintro ⟨ζ', hζ', e⟩
      exact hz ((hG.inj hT rfl (hAD hζ') hζ e).2 ▸ hζ')
  · rintro ⟨j', hj'⟩ hne
    have : ∫⁻ ζ, (Y j '' A).indicator 1 (Y j' ζ) ∂(𝒢₁.pair j').chartMeas = 0 := by
      rw [← lintegral_zero (μ := (𝒢₁.pair j').chartMeas)]
      refine lintegral_congr_ae ?_
      filter_upwards [(hG.pairs₁ j').std.isGen.ae_chartMeas] with ζ hζ
      refine indicator_of_notMem ?_ _
      rintro ⟨ζ', hζ', e⟩
      exact hne (Subtype.ext (hG.inj hT hj'.symm (hAD hζ') hζ e).1.symm)
    rw [this, mul_zero]

end Gen

/-- The couples of pieces at one level (proof of Paper `prop:persistence`). `q i j` is a function on
the pair `i` of `𝒢`, whose points with `q i j > 0` have the partner `V i j` in the pair `j` of `𝒢'`,
with gaps at most `e`, `h`. `H` is the Hölder constant for the distance of `Σ_♭` and `Hp` that for
the distance of the positions, which contracts going back. -/
structure Couples (T : Table) (P : Params) (𝒢 𝒢' : Coll) (e h H Hp M M' : ℝ) where
  q : 𝒢.ι → 𝒢'.ι → E2 → ℝ
  V : 𝒢.ι → 𝒢'.ι → E2 → E2
  u : 𝒢.ι → 𝒢'.ι → E2 → ℝ
  part : ∀ i j, T.Part P (𝒢.pair i) (𝒢'.pair j) (q i j) (V i j) (u i j) e h H
  le : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, q i j ξ ≤ M
  hol : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, ∀ ζ ∈ (𝒢.pair i).D,
    |q i j ξ - q i j ζ| ≤ Hp * ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ^ P.γ
  near : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < q i j ξ → |u i j ξ| ≤ e ^ (2 * P.bet)
  disj : ∀ i j j', ∀ ξ ∈ (𝒢.pair i).D, 0 < q i j ξ → 0 < q i j' ξ → j = j'
  inj : ∀ i i' j, ∀ ξ ∈ (𝒢.pair i).D, ∀ ζ ∈ (𝒢.pair i').D, 0 < q i j ξ → 0 < q i' j ζ →
    V i j ξ = V i' j ζ → i = i'
  push : ∀ j, ∀ A : Set E2, MeasurableSet A →
    ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | V i j ξ ∈ A}, ENNReal.ofReal (q i j ξ) ∂(𝒢.pair i).chartMeas ≤
      ENNReal.ofReal (M' * 𝒢'.p j) * (𝒢'.pair j).chartMeas A

end Table

end Billiard3D
