module

public import Billiard3D.FirstEncounter.FirstCells
public import Billiard3D.Coupling.CountsCore
public import Billiard3D.FirstEncounter.TangencyMassCore
public import Billiard3D.Coupling.Coupling

/-!
# Regular points (proof of Paper `prop:first`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

section Pair

variable {P : Params} {ℓ : StdPair}

lemma StdPair.chartMeas_ac : ℓ.chartMeas ≪ volume.restrict ℓ.D :=
  withDensity_absolutelyContinuous _ _

instance StdPair.sFinite_chartMeas : SFinite ℓ.chartMeas := by
  unfold StdPair.chartMeas; infer_instance

lemma Params.IsGenStdPair.ae_chartMeas (h : P.IsGenStdPair ℓ) : ∀ᵐ ξ ∂ℓ.chartMeas, ξ ∈ ℓ.D :=
  StdPair.chartMeas_ac.ae_le (ae_restrict_mem h.graph.measurableSet)

/-- `∫_A ρ`, for `A ⊂ D`. -/
lemma Params.IsGenStdPair.chartMeas_eq (h : P.IsGenStdPair ℓ) {A : Set E2} (hA : MeasurableSet A)
    (hAD : A ⊆ ℓ.D) : ℓ.chartMeas A = ENNReal.ofReal (∫ ξ in A, ℓ.ρ ξ) := by
  rw [StdPair.chartMeas, withDensity_apply _ hA, Measure.restrict_restrict hA,
    inter_eq_self_of_subset_left hAD,
    ofReal_integral_eq_lintegral_ofReal (h.integrableOn_ρ.mono_set hAD)]
  filter_upwards [ae_restrict_mem hA] with ξ hξ using (h.ρ_pos ξ (hAD hξ)).le

lemma Params.IsGenStdPair.chartMeas_univ (h : P.IsGenStdPair ℓ) : ℓ.chartMeas univ = 1 := by
  have e : ℓ.chartMeas univ = ℓ.chartMeas ℓ.D := by
    refine measure_congr ?_
    filter_upwards [h.ae_chartMeas] with ξ hξ
    exact ⟨fun _ => hξ, fun _ => trivial⟩
  rw [e, h.chartMeas_eq h.graph.measurableSet Subset.rfl, h.integral_one, ENNReal.ofReal_one]

lemma Params.IsGenStdPair.chartMeas_layer (h : P.IsGenStdPair ℓ) (ε : ℝ) :
    ℓ.chartMeas (ℓ.layer ε) = ENNReal.ofReal (ℓ.layerMass ε) :=
  h.chartMeas_eq (h.measurableSet_layer ε) fun _ hξ => hξ.1

/-- Off the layer, the disc is in the domain. -/
lemma StdPair.ball_subset_of_not_layer {ξ : E2} {r : ℝ} (hξ : ξ ∈ ℓ.D) (h : ξ ∉ ℓ.layer r) :
    ball ξ r ⊆ ℓ.D := by
  intro ζ hζ
  by_contra hn
  refine h ⟨hξ, (infDist_le_dist_of_mem (y := ζ) hn).trans ?_⟩
  rw [dist_comm]
  exact (mem_ball.1 hζ).le

end Pair

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair}

lemma IsPair.flatMeas_map (hT : T.Adm P) (h : T.IsPair P ℓ) :
    AEMeasurable (T.xf P.sf ℓ.toStdGraph) ℓ.chartMeas ∧
      T.flatMeas P.sf ℓ = Measure.map (T.xf P.sf ℓ.toStdGraph) ℓ.chartMeas :=
  (h.flatMeas_eq hT).2

lemma IsPair.flatMeas_apply (hT : T.Adm P) (h : T.IsPair P ℓ) {A : Set (E3 × E3)}
    (hA : MeasurableSet A) :
    T.flatMeas P.sf ℓ A = ℓ.chartMeas (T.xf P.sf ℓ.toStdGraph ⁻¹' A) := by
  rw [(h.flatMeas_map hT).2, Measure.map_apply_of_aemeasurable (h.flatMeas_map hT).1 hA]

lemma IsPair.flatMeas_le_one (hT : T.Adm P) (h : T.IsPair P ℓ) {A : Set (E3 × E3)}
    (hA : MeasurableSet A) : T.flatMeas P.sf ℓ A ≤ 1 := by
  rw [h.flatMeas_apply hT hA, ← h.std.isGen.chartMeas_univ]
  exact measure_mono (subset_univ _)

lemma IsPair.injOn_xf (hT : T.Adm P) (h : T.IsPair P ℓ) :
    InjOn (T.xf P.sf ℓ.toStdGraph) ℓ.D := by
  obtain ⟨C, hC, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  intro ξ hξ ζ hζ e
  have := (hchart P ℓ rfl rfl rfl hT h ξ hξ ζ hζ).2.1
  rw [e, sub_self, norm_zero] at this
  have hC' : 0 < C⁻¹ := inv_pos.2 (by linarith)
  have h0 : ‖ξ - ζ‖ ≤ 0 := nonpos_of_mul_nonpos_right this hC'
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

lemma IsPair.continuousOn_xf (hT : T.Adm P) (h : T.IsPair P ℓ) :
    ContinuousOn (T.xf P.sf ℓ.toStdGraph) ℓ.D := by
  obtain ⟨C, hC, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal C)
    fun ξ hξ ξ' hξ' => ?_).continuousOn
  rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
  exact (hchart P ℓ rfl rfl rfl hT h ξ hξ ξ' hξ').2.2

lemma Adm.measurableSet_regB (hT : T.Adm P) (N : ℕ) : MeasurableSet (T.RegB P.sf N) := by
  have hg := hT.const.sep
  obtain ⟨O, hO, e⟩ := reg_open hT.const.finiteHorizon hg P.sf_pos P.sf_lt_τmin (N : ℤ)
  have e' : T.RegB P.sf N = T.Sigma P.sf ∩ O := by rw [← e]; rfl
  rw [e']
  exact hT.measurableSet_sigma.inter hO.measurableSet

/-- The points of `ℜ_N` that were, `N` collisions before, in `ℓ^♭` within `d` of the boundary (in
the chart). -/
def edgeSet (T : Table) (P : Params) (N : ℕ) (d : ℝ) (ℓ : StdPair) : Set (E3 × E3) :=
  T.RegB P.sf N ∩ T.Fbsinv P.sf N ⁻¹' (T.xf P.sf ℓ.toStdGraph '' ℓ.layer d)

lemma IsPair.measurableSet_edgeSet (hT : T.Adm P) (h : T.IsPair P ℓ) (N : ℕ) (d : ℝ) :
    MeasurableSet (T.edgeSet P N d ℓ) := by
  refine (hT.measurableSet_regB N).inter (measurable_Fbsinv N ?_)
  exact (h.std.isGen.measurableSet_layer d).image_of_continuousOn_injOn
    ((h.continuousOn_xf hT).mono fun _ hξ => hξ.1) ((h.injOn_xf hT).mono fun _ hξ => hξ.1)

/-- The preimage of a point of `ℜ_N`. -/
lemma Adm.Fbsinv_iterate (hT : T.Adm P) {y : E3 × E3} (hy : y ∈ T.Sigma P.sf) {N : ℕ}
    (h : (T.Fb P.sf)^[N] y ∈ T.RegB P.sf N) {j : ℕ} (hj : j ≤ N) :
    T.Fbinv P.sf j ((T.Fb P.sf)^[N] y) = (T.Fb P.sf)^[N - j] y := by
  have hg := hT.const.sep
  have hF := hT.const.finiteHorizon
  have k := (regB_preimage hF hg P.sf_pos P.sf_lt_τmin h hj).2.2
  refine (k _ (Fb_iterate_mem hF hg P.sf_pos P.sf_lt_τmin hy _) ?_).symm
  rw [← Function.iterate_add_apply]
  congr 2
  omega

/-- The mass of the images of the points of `ℓ^♭` near the boundary: here the invertibility of
`𝓕_♭^N` on `ℜ_N` is used. -/
lemma IsPair.map_edgeSet_le (hT : T.Adm P) (h : T.IsPair P ℓ) (N : ℕ) (d : ℝ) :
    Measure.map (T.Fb P.sf)^[N] (T.flatMeas P.sf ℓ) (T.edgeSet P N d ℓ) ≤
      ENNReal.ofReal (ℓ.layerMass d) := by
  have hg := hT.const.sep
  have hF := hT.const.finiteHorizon
  have hm := (measurable_Fbs (T := T) (s := P.sf)).iterate N
  have hE := h.measurableSet_edgeSet hT N d
  have e : Measure.map (T.Fb P.sf)^[N] (T.flatMeas P.sf ℓ) =
      Measure.map (T.Fbs P.sf)^[N] (T.flatMeas P.sf ℓ) := by
    refine Measure.map_congr ?_
    filter_upwards [h.ae_sigma hT] with x hx
    exact (iterate_Fbs_eq hF hg P.sf_pos P.sf_lt_τmin hx N).symm
  rw [e, Measure.map_apply hm hE, h.flatMeas_apply hT (hm hE), ← h.std.isGen.chartMeas_layer]
  refine measure_mono_ae ?_
  filter_upwards [h.std.isGen.ae_chartMeas] with ξ hξ hx
  have hS := (h.flat_point hT hξ).2.2.1
  obtain ⟨h1, ζ, hζ, h2⟩ := hx
  have h1' : (T.Fbs P.sf)^[N] (T.xf P.sf ℓ.toStdGraph ξ) ∈ T.RegB P.sf N := h1
  have h2' : T.xf P.sf ℓ.toStdGraph ζ =
    T.Fbsinv P.sf N ((T.Fbs P.sf)^[N] (T.xf P.sf ℓ.toStdGraph ξ)) := h2
  rw [iterate_Fbs_eq hF hg P.sf_pos P.sf_lt_τmin hS] at h1' h2'
  rw [Fbsinv_eq hF hg P.sf_pos P.sf_lt_τmin (Fb_iterate_mem hF hg P.sf_pos P.sf_lt_τmin hS N),
    hT.Fbsinv_iterate hS h1' le_rfl, Nat.sub_self] at h2'
  rw [← h.injOn_xf hT hζ.1 hξ h2']
  exact hζ

/-- `ξ` is a regular point of `ℓ` (proof of Paper `prop:first`): `ℓ` has a boundary of length at most
`H`, and the discs of radius `r₁` about `ξ`, and `r₂` about the point `ζ` of the ancestor `ℓ̂` of
which `ξ` is the image, are contained in the domains. -/
structure RegPt (T : Table) (P : Params) (N : ℕ) (r₁ r₂ H : ℝ) (ℓh ℓ : StdPair) (ζ ξ : E2) :
    Prop where
  pair : T.IsPair P ℓh
  anc : T.IsAncestor P N ℓh ℓ
  mem : ζ ∈ ℓh.D ∧ ξ ∈ ℓ.D
  im : ∃ s, T.Descends P ℓh s ℓ ∧ ℓ.phase ξ = T.flow s (ℓh.phase ζ) ∧
    T.xf P.sf ℓ.toStdGraph ξ = (T.Fb P.sf)^[N] (T.xf P.sf ℓh.toStdGraph ζ)
  ball : Metric.ball ξ r₁ ⊆ ℓ.D
  ball' : Metric.ball ζ r₂ ⊆ ℓh.D
  bdry_le : ℓ.bdry ≤ H

/-- The pairs with a regular point in `Q`. -/
def regIdx (T : Table) (P : Params) (N : ℕ) (r₁ r₂ H : ℝ) (𝒢 : Coll) (Q : Set (E3 × E3)) :
    Set 𝒢.ι :=
  {j | ∃ ℓh ζ ξ, T.RegPt P N r₁ r₂ H ℓh (𝒢.pair j) ζ ξ ∧
    T.xf P.sf (𝒢.pair j).toStdGraph ξ ∈ Q}

/-- A sum over the fibers of a map. -/
lemma tsum_fiber {α β : Type*} (π : α → β) (f : α → ℝ≥0∞) :
    ∑' j, f j = ∑' i, ∑' j : {j // π j = i}, f j := by
  rw [← (Equiv.sigmaFiberEquiv π).tsum_eq]
  exact tsum_sigma fun i (j : {j // π j = i}) => f j

/-- **Regular points** (proof of Paper `prop:first`). The points that are not regular have small mass:
there is a measure `ν` of small mass such that, for `Q ⊂ ℜ_N`, `μ^♭(Q)` is at most `ν(Q)` plus the
weights of the pairs with a regular point in `Q`. Here `𝒢` is the family of the descendants of `𝒢h`,
after `N` collisions. -/
theorem exists_irregular (hT : T.Adm P) {w : WParams} {B : ℝ} {𝒢h 𝒢 : Coll} {N : ℕ}
    (hph : ∀ i, T.IsPair P (𝒢h.pair i)) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {π : 𝒢.ι → 𝒢h.ι}
    (hπ : ∀ j, T.IsAncestor P N (𝒢h.pair (π j)) (𝒢.pair j))
    (hsplit : ∀ i, (Measure.sum fun j : {j // π j = i} =>
        ENNReal.ofReal (𝒢.p j) • T.flatMeas P.sf (𝒢.pair j)) =
      ENNReal.ofReal (𝒢h.p i) • Measure.map (T.Fb P.sf)^[N] (T.flatMeas P.sf (𝒢h.pair i)))
    (h1 : P.IsStdFamily w B 𝒢h) (h2 : P.IsStdFamily w B 𝒢)
    {r₁ r₂ H K : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hH : 0 < H)
    (hK : K = 8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * P.δ⁻¹ * B) :
    ∃ ν : Measure (E3 × E3), ν univ ≤ ENNReal.ofReal (K * r₁) + ENNReal.ofReal (K * r₂) +
        ENNReal.ofReal (P.δ⁻¹ * B / H) ∧
      ∀ Q, MeasurableSet Q → Q ⊆ T.RegB P.sf N → T.flatMeasColl P.sf 𝒢 Q ≤
        ν Q + ∑' j : T.regIdx P N r₁ r₂ H 𝒢 Q, ENNReal.ofReal (𝒢.p j) := by
  classical
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have hcount := 𝒢.countable
  have hcounth := 𝒢h.countable
  have hg' := fun j => (hp j).std.isGen
  -- the three parts of `ν`
  obtain ⟨ν₁, hν₁⟩ : ∃ ν₁ : Measure (E3 × E3), ν₁ = Measure.sum fun j => ENNReal.ofReal (𝒢.p j) •
      Measure.map (T.xf P.sf (𝒢.pair j).toStdGraph)
        ((𝒢.pair j).chartMeas.restrict ((𝒢.pair j).layer r₁)) := ⟨_, rfl⟩
  obtain ⟨ν₂, hν₂⟩ : ∃ ν₂ : Measure (E3 × E3), ν₂ = Measure.sum fun j => ENNReal.ofReal (𝒢.p j) •
      (T.flatMeas P.sf (𝒢.pair j)).restrict (T.edgeSet P N r₂ (𝒢h.pair (π j))) := ⟨_, rfl⟩
  obtain ⟨ν₃, hν₃⟩ : ∃ ν₃ : Measure (E3 × E3), ν₃ = Measure.sum fun j =>
      (if H < (𝒢.pair j).bdry then ENNReal.ofReal (𝒢.p j) else 0) •
        T.flatMeas P.sf (𝒢.pair j) := ⟨_, rfl⟩
  have hxm : ∀ j, AEMeasurable (T.xf P.sf (𝒢.pair j).toStdGraph)
      ((𝒢.pair j).chartMeas.restrict ((𝒢.pair j).layer r₁)) :=
    fun j => ((hp j).flatMeas_map hT).1.mono_measure Measure.restrict_le_self
  have hEm := fun i => (hph i).measurableSet_edgeSet hT N r₂
  have hLm := fun j => (hg' j).measurableSet_layer r₁
  have hiso := fun (r : ℝ) (hr : 0 < r) => (iso_layer (P := P) hr).2 w B
  refine ⟨ν₁ + ν₂ + ν₃, ?_, fun Q hQ hQR => ?_⟩
  · rw [add_apply, add_apply]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have e : ν₁ univ = 𝒢.layer r₁ := by
        rw [hν₁, Measure.sum_apply _ MeasurableSet.univ]
        refine tsum_congr fun j => ?_
        rw [smul_apply, Measure.map_apply_of_aemeasurable (hxm j) MeasurableSet.univ,
          preimage_univ, Measure.restrict_apply_univ, (hg' j).chartMeas_layer, smul_eq_mul]
      rw [e, hK]
      exact (hiso r₁ hr₁ 𝒢 h2).1.trans (hiso r₁ hr₁ 𝒢 h2).2
    · have e : ν₂ univ ≤ 𝒢h.layer r₂ := by
        rw [hν₂, Measure.sum_apply _ MeasurableSet.univ, tsum_fiber π]
        refine tsum_le_tsum fun i => ?_
        have k := congrArg (fun μ : Measure (E3 × E3) => μ (T.edgeSet P N r₂ (𝒢h.pair i)))
          (hsplit i)
        simp only [Measure.sum_apply _ (hEm i), smul_apply, smul_eq_mul] at k
        calc _ = ∑' j : {j // π j = i}, ENNReal.ofReal (𝒢.p j) *
              T.flatMeas P.sf (𝒢.pair j) (T.edgeSet P N r₂ (𝒢h.pair i)) := by
              refine tsum_congr fun j => ?_
              rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, j.2]
          _ = _ := k
          _ ≤ _ := by gcongr; exact (hph i).map_edgeSet_le hT N r₂
      refine e.trans ?_
      rw [hK]
      exact (hiso r₂ hr₂ 𝒢h h1).1.trans (hiso r₂ hr₂ 𝒢h h1).2
    · have e : ν₃ univ ≤ ∑' j, ENNReal.ofReal H⁻¹ *
          (ENNReal.ofReal (𝒢.p j) * ENNReal.ofReal (𝒢.pair j).bdry) := by
        rw [hν₃, Measure.sum_apply _ MeasurableSet.univ]
        refine tsum_le_tsum fun j => ?_
        rw [smul_apply, smul_eq_mul]
        split_ifs with hj
        · have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal H⁻¹ * ENNReal.ofReal (𝒢.pair j).bdry := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_eq_div, one_le_div hH]
            exact hj.le
          calc ENNReal.ofReal (𝒢.p j) * T.flatMeas P.sf (𝒢.pair j) univ ≤
                ENNReal.ofReal (𝒢.p j) * 1 := by
                gcongr; exact (hp j).flatMeas_le_one hT MeasurableSet.univ
            _ ≤ ENNReal.ofReal (𝒢.p j) *
                (ENNReal.ofReal H⁻¹ * ENNReal.ofReal (𝒢.pair j).bdry) := by gcongr
            _ = _ := mul_left_comm _ _ _
        · rw [zero_mul]; exact zero_le
      refine e.trans ?_
      rw [ENNReal.tsum_mul_left]
      have hb : 𝒢.bdry ≤ ENNReal.ofReal (P.δ⁻¹ * B) :=
        (h2.toIsGenFamily.bdry_le_W w).1.trans h2.W_le
      calc ENNReal.ofReal H⁻¹ * 𝒢.bdry ≤ ENNReal.ofReal H⁻¹ * ENNReal.ofReal (P.δ⁻¹ * B) := by
            gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
  · obtain ⟨L, hL⟩ : ∃ L, L = T.regIdx P N r₁ r₂ H 𝒢 Q := ⟨_, rfl⟩
    rw [← hL, tsum_subtype L fun j => ENNReal.ofReal (𝒢.p j), add_apply, add_apply,
      hν₁, hν₂, hν₃, Table.flatMeasColl, Measure.sum_apply _ hQ, Measure.sum_apply _ hQ,
      Measure.sum_apply _ hQ, Measure.sum_apply _ hQ, ← tsum_add, ← tsum_add,
      ← tsum_add]
    refine tsum_le_tsum fun j => ?_
    simp only [smul_apply, smul_eq_mul]
    by_cases hj : j ∈ L
    · rw [indicator_of_mem hj]
      refine le_add_left ?_
      calc _ ≤ ENNReal.ofReal (𝒢.p j) * 1 := by
            gcongr; exact (hp j).flatMeas_le_one hT hQ
        _ = _ := mul_one _
    · rw [indicator_of_notMem hj, add_zero]
      by_cases hb : H < (𝒢.pair j).bdry
      · rw [ite_eq_left hb]
        exact le_add_left le_rfl
      · rw [ite_eq_right hb, zero_mul, add_zero, ← mul_add]
        gcongr
        rw [Measure.map_apply_of_aemeasurable (hxm j) hQ, Measure.restrict_apply' (hLm j),
          Measure.restrict_apply hQ, (hp j).flatMeas_apply hT hQ,
          (hp j).flatMeas_apply hT (hQ.inter (hEm _))]
        refine (measure_mono_ae ?_).trans (measure_union_le _ _)
        filter_upwards [(hg' j).ae_chartMeas] with ξ hξ hx
        have hxQ : T.xf P.sf (𝒢.pair j).toStdGraph ξ ∈ Q := hx
        by_cases hl : ξ ∈ (𝒢.pair j).layer r₁
        · exact Or.inl ⟨hx, hl⟩
        refine Or.inr ⟨hxQ, hQR hxQ, ?_⟩
        obtain ⟨s, hs, hanc⟩ := hπ j
        obtain ⟨ζ, hζ, k1, k2⟩ := hanc ξ hξ
        have hζl : ζ ∈ (𝒢h.pair (π j)).layer r₂ := by
          by_contra hn
          refine hj (hL ▸ ⟨_, ζ, ξ, ⟨hph _, hπ j, ⟨hζ, hξ⟩, ⟨s, hs, k1, k2⟩,
            StdPair.ball_subset_of_not_layer hξ hl, StdPair.ball_subset_of_not_layer hζ hn,
            not_lt.1 hb⟩, hxQ⟩)
        have hS := ((hph (π j)).flat_point hT hζ).2.2.1
        have hR := hQR hxQ
        refine ⟨ζ, hζl, ?_⟩
        rw [k2] at hR ⊢
        rw [Fbsinv_eq hF hg P.sf_pos P.sf_lt_τmin
          (Fb_iterate_mem hF hg P.sf_pos P.sf_lt_τmin hS N), hT.Fbsinv_iterate hS hR le_rfl,
          Nat.sub_self]
        rfl

end Table

end Billiard3D
