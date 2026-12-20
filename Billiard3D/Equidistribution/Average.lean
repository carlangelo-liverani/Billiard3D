module

public import Billiard3D.Equidistribution.Smoothing
public import Billiard3D.Equidistribution.PeriodicTools
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Billiard3D.Setting.NearTangency

/-!
# Mixing for the averages (Paper `lem:average`)

`Table.average_mix`: the law of `Ψ(g x)`, `g` a small random motion and `Ψ` the map to `Σ_♭` after the
next collision, is nearly `μ^♭` after `n ≥ n_m` collisions, on finitely many given sets, uniformly in
the state `x`, if `𝓕_♭` is mixing.

In the paper the uniformity comes from a Hölder bound of the density of the average, and a fixed
fine partition; here it comes from the continuity of the law of `g x` in total variation
(`smLaw_near`) and the compactness of the set of the states.
-/

@[expose] public section

open Set Filter Topology MeasureTheory RealInnerProductSpace
open scoped ENNReal NNReal Quaternion

noncomputable section

namespace Billiard3D

/-- Mixing on sets gives mixing for the finite measures that are absolutely continuous. -/
lemma eventually_le_of_ac {Ω : Type*} {m0 : MeasurableSpace Ω} {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (hac : ν ≪ μ) {B : ℕ → Set Ω}
    (hB : ∀ n, MeasurableSet (B n)) {β : ℝ≥0∞} (hβ : β ≤ 1)
    (h : ∀ A, MeasurableSet A → Tendsto (fun n => μ (A ∩ B n)) atTop (𝓝 (μ A * β)))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n in atTop, ν univ * β ≤ ν (B n) + ε := by
  obtain ⟨f, hf⟩ : ∃ f, f = ν.rnDeriv μ := ⟨_, rfl⟩
  have hfm : Measurable f := hf ▸ Measure.measurable_rnDeriv _ _
  have hν : ν = μ.withDensity f := by rw [hf, Measure.withDensity_rnDeriv_eq _ _ hac]
  have hfin : ∫⁻ x, f x ∂μ ≠ ∞ := by
    have : ν univ = ∫⁻ x, f x ∂μ := by rw [hν, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← this]; exact measure_ne_top _ _
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : SimpleFunc Ω ℝ≥0, (∀ x, (φ x : ℝ≥0∞) ≤ f x) ∧
      ∫⁻ x, f x ∂μ ≤ (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)).lintegral μ + ε / 2 := by
    by_cases hz : ∫⁻ x, f x ∂μ = 0
    · exact ⟨0, fun x => by simp, by rw [hz]; exact zero_le⟩
    have hlt := ENNReal.sub_lt_self hfin hz hε2
    nth_rewrite 2 [lintegral_eq_nnreal] at hlt
    obtain ⟨φ, hφ⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hφ1, hφ2⟩ := lt_iSup_iff.1 hφ
    exact ⟨φ, hφ1, tsub_le_iff_right.1 hφ2.le⟩
  obtain ⟨g, hg⟩ : ∃ g : SimpleFunc Ω ℝ≥0∞, g = φ.map (↑) := ⟨_, rfl⟩
  have hgf : ∀ x, g x ≤ f x := fun x => by rw [hg]; exact hφ x
  have hgint : ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ + ε / 2 := by
    rw [SimpleFunc.lintegral_eq_lintegral, hg]; exact hφ'
  have hlim : Tendsto (fun n => ∫⁻ x in B n, g x ∂μ) atTop (𝓝 ((∫⁻ x, g x ∂μ) * β)) := by
    have e1 : ∀ n, ∫⁻ x in B n, g x ∂μ = ∑ c ∈ g.range, c * μ (g ⁻¹' {c} ∩ B n) := fun n => by
      rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Measure.restrict_apply (g.measurableSet_preimage _)]
    have e2 : (∫⁻ x, g x ∂μ) * β = ∑ c ∈ g.range, c * (μ (g ⁻¹' {c}) * β) := by
      rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
    simp_rw [e1]
    rw [e2]
    refine tendsto_finsetSum _ fun c hc => ?_
    refine ENNReal.Tendsto.const_mul (h _ (g.measurableSet_preimage _)) (.inr ?_)
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hc
    rw [hg]; exact ENNReal.coe_ne_top
  have hG : (∫⁻ x, g x ∂μ) * β ≠ ∞ := ENNReal.mul_ne_top
    (ne_top_of_le_ne_top hfin (lintegral_mono hgf)) (ne_top_of_le_ne_top ENNReal.one_ne_top hβ)
  have hev : ∀ᶠ n in atTop, (∫⁻ x, g x ∂μ) * β ≤ ∫⁻ x in B n, g x ∂μ + ε / 2 := by
    by_cases h0 : (∫⁻ x, g x ∂μ) * β ≤ ε / 2
    · exact Eventually.of_forall fun n => h0.trans le_add_self
    · push Not at h0
      have hlt : (∫⁻ x, g x ∂μ) * β - ε / 2 < (∫⁻ x, g x ∂μ) * β :=
        ENNReal.sub_lt_self hG ((zero_le.trans_lt h0).ne') hε2
      filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with n hn
      exact tsub_le_iff_right.1 hn.le
  filter_upwards [hev] with n hn
  have hνu : ν univ = ∫⁻ x, f x ∂μ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ν univ * β ≤ (∫⁻ x, g x ∂μ + ε / 2) * β := by rw [hνu]; gcongr
    _ ≤ (∫⁻ x, g x ∂μ) * β + ε / 2 := by
        rw [add_mul]; gcongr; exact mul_le_of_le_one_right zero_le hβ
    _ ≤ ∫⁻ x in B n, g x ∂μ + ε / 2 + ε / 2 := by gcongr
    _ ≤ ν (B n) + ε := by
        rw [add_assoc, ENNReal.add_halves, hν, withDensity_apply _ (hB n)]
        gcongr with x
        exact hgf x

/-- The measurable periodic sets. -/
@[instance_reducible] def perSpace : MeasurableSpace (E3 × E3) where
  MeasurableSet' S := MeasurableSet S ∧ IsPeriodic S
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  measurableSet_compl S h := ⟨h.1.compl, fun v x => not_congr (h.2 v x)⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun v x => by
    simp only [mem_iUnion]; exact exists_congr fun i => (h i).2 v x⟩

lemma perSpace_le : perSpace ≤ (inferInstance : MeasurableSpace (E3 × E3)) := fun _ h => h.1

/-- The flight preserves `dq dω(p)`. -/
lemma stMeas_flow0 (t : ℝ) {S : Set (E3 × E3)} (hS : MeasurableSet S) :
    stMeas (flow0 t ⁻¹' S) = stMeas S := by
  rw [stMeas, Measure.prod_apply_symm ((continuous_flow0 t).measurable hS),
    Measure.prod_apply_symm hS]
  refine lintegral_congr fun p => ?_
  have e : (fun q : E3 => (q, p)) ⁻¹' (flow0 t ⁻¹' S) =
      (fun q => q + t • p) ⁻¹' ((fun q : E3 => (q, p)) ⁻¹' S) := rfl
  rw [e, measure_preimage_add_right]

namespace Table

variable {T : Table}

/-- The state on `Σ_♭` after the collision with the obstacle `a`, along the line of `y`. -/
def hitO (T : Table) (s : ℝ) (a : Fin T.k × (Fin 3 → ℤ)) (y : E3 × E3) : E3 × E3 :=
  flow0 s (T.bounceO a y)

lemma measurable_hitO (s : ℝ) (a : Fin T.k × (Fin 3 → ℤ)) : Measurable (T.hitO s a) :=
  (continuous_flow0 s).measurable.comp measurable_bounceAt

/-- `μ^♭`-null periodic sets have null preimages. -/
theorem null_bounce {τmin s : ℝ} (_hF : T.FiniteHorizon) (hg : T.SepBound τmin) (hs : s < τmin)
    (a : Fin T.k × (Fin 3 → ℤ)) {N : Set (E3 × E3)} (hN : MeasurableSet N) (hNp : IsPeriodic N)
    (h : T.muFlat s N = 0) : stMeas (T.meetsO a ∩ T.hitO s a ⁻¹' N) = 0 := by
  obtain ⟨i, z⟩ := a
  have hm := (continuous_flow0 s).measurable
  have hN' := hm hN
  -- on one obstacle
  have h1 : T.outO (i, z) (flow0 s ⁻¹' N) = 0 := by
    have h2 : T.outO (i, 0) (flow0 s ⁻¹' N) = 0 := by
      rw [muFlat_apply hg hs hN, mu, smul_apply, smul_eq_mul, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (ENNReal.inv_ne_zero.2 cell_lt_top.ne)
      · rw [cellMeasure, Measure.sum_apply _ hN', tsum_eq_zero_iff] at h
        exact h i
    have e := lintegral_tshift_out (T := T) (f := (flow0 s ⁻¹' N).indicator 1)
      (measurable_one.indicator hN') i 0 z
    rw [zero_add, lintegral_indicator_one hN'] at e
    rw [← e, ← h2, ← lintegral_indicator_one hN']
    refine lintegral_congr fun x => ?_
    have : tshift z x ∈ flow0 s ⁻¹' N ↔ x ∈ flow0 s ⁻¹' N := by
      rw [mem_preimage, flow0_tshift, hNp z]; rfl
    by_cases hx : x ∈ flow0 s ⁻¹' N
    · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt this.1 hx)]
  obtain ⟨G, hG⟩ : ∃ G, G = T.meetsO (i, z) ∩ T.hitO s (i, z) ⁻¹' N := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by rw [hG]; exact measurableSet_meets.inter (measurable_hitO _ _ hN)
  -- on the lines
  have h3 : lineMeasure G = 0 := by
    have e := lintegral_bounceAt (c := T.ctr i z) (T.radius_pos i) (f := (flow0 s ⁻¹' N).indicator 1)
      (measurable_one.indicator hN')
    rw [lintegral_indicator_one hN', show outMeasure (T.ctr i z) (T.radius i) (flow0 s ⁻¹' N) = 0
      from h1] at e
    rw [← lintegral_indicator_one hGm, e]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ T.meetsO (i, z)
    · rw [indicator_of_mem (show y ∈ meets (T.ctr i z) (T.radius i) from hy)]
      by_cases hy' : T.hitO s (i, z) y ∈ N
      · rw [indicator_of_mem (show y ∈ G by rw [hG]; exact ⟨hy, hy'⟩),
          indicator_of_mem (show bounceAt (T.ctr i z) (T.radius i) y ∈ flow0 s ⁻¹' N from hy')]
        rfl
      · rw [indicator_of_notMem (show y ∉ G by rw [hG]; exact fun k => hy' k.2),
          indicator_of_notMem (show bounceAt (T.ctr i z) (T.radius i) y ∉ flow0 s ⁻¹' N from hy')]
    · rw [indicator_of_notMem (show y ∉ meets (T.ctr i z) (T.radius i) from hy),
        indicator_of_notMem (show y ∉ G by rw [hG]; exact fun k => hy k.1)]
  rw [← hG]
  have h4 : stMeas (G ∩ lineSlab) = 0 := by
    rwa [lineMeasure, Measure.restrict_apply hGm] at h3
  -- `G` is invariant under the flight
  have hinv : ∀ t : ℝ, ∀ y : E3 × E3, ‖y.2‖ = 1 → (flow0 t y ∈ G ↔ y ∈ G) := by
    intro t y hy
    have e1 : tanH (T.ctr i z) (T.radius i) (flow0 t y) = tanH (T.ctr i z) (T.radius i) y :=
      tanH_flow0 hy t
    have e2 : tanS (T.ctr i z) (flow0 t y) = tanS (T.ctr i z) y + t := tanS_flow0 hy t
    have e3 : T.bounceO (i, z) (flow0 t y) = T.bounceO (i, z) y := by
      have e4 : (flow0 t y).1 + (-tanS (T.ctr i z) (flow0 t y) -
          √(-tanH (T.ctr i z) (T.radius i) (flow0 t y))) • (flow0 t y).2 =
          y.1 + (-tanS (T.ctr i z) y - √(-tanH (T.ctr i z) (T.radius i) y)) • y.2 := by
        rw [e1, e2]; simp only [flow0]; module
      simp only [bounceO, bounceAt]
      rw [e4]
      rfl
    rw [hG]
    simp only [mem_inter_iff, mem_preimage, hitO, e3, meetsO, meets, mem_ofPred_eq, e1]
  have hunit : ∀ᵐ y ∂stMeas, ‖y.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae ae_area
  have hcov : ∀ᵐ y ∂stMeas, y ∈ G → ∃ j : ℤ, y ∈ flow0 ((j : ℝ) / 2) ⁻¹' (G ∩ lineSlab) := by
    filter_upwards [hunit] with y hy hyG
    obtain ⟨x, hx⟩ : ∃ x, x = ⟪y.2, y.1⟫ := ⟨_, rfl⟩
    refine ⟨-round (2 * x), (hinv _ y hy).2 hyG, ?_⟩
    have e : ⟪(flow0 (((-round (2 * x) : ℤ) : ℝ) / 2) y).2, (flow0 (((-round (2 * x) : ℤ) : ℝ) / 2) y).1⟫
        = x + ((-round (2 * x) : ℤ) : ℝ) / 2 := by
      simp only [flow0, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy, hx]
      ring
    change |⟪(flow0 (((-round (2 * x) : ℤ) : ℝ) / 2) y).2,
      (flow0 (((-round (2 * x) : ℤ) : ℝ) / 2) y).1⟫| < 1 / 2
    rw [e]
    have h1 := abs_le.1 (abs_sub_round (2 * x))
    push_cast
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
  have h5 : stMeas (⋃ j : ℤ, flow0 ((j : ℝ) / 2) ⁻¹' (G ∩ lineSlab)) = 0 :=
    measure_iUnion_null fun j => by
      rw [stMeas_flow0 _ (hGm.inter measurableSet_lineSlab)]; exact h4
  refine measure_mono_null_ae ?_ h5
  filter_upwards [hcov] with y hy hyG
  exact mem_iUnion.2 (hy hyG)

/-- One state: the law of `𝓕_♭^n(Ψ(g x))` on `B`. -/
theorem average_one {τmin s : ℝ} (hF : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin)
    (hmix : ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B → IsPeriodic A →
      IsPeriodic B → Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)))
    {W : E3 × ℍ → ℝ} (_hW : Continuous W)
    (hW1 : ∫⁻ t, ENNReal.ofReal (W t) = 1) {B : Set (E3 × E3)}
    (hBm : MeasurableSet B) (hBp : IsPeriodic B) (a : Fin T.k × (Fin 3 → ℤ))
    (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n in atTop,
      smLaw W c x (T.meetsO a) * T.muFlat s B ≤
        smLaw W c x (T.meetsO a ∩ T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) + ε := by
  have hprob := isProbabilityMeasure_muFlat hg hs hF
  have hBn : ∀ n, MeasurableSet ((T.Fbs s)^[n] ⁻¹' B) := fun n => (measurable_Fbs.iterate n) hBm
  -- the measure on `Σ_♭`
  obtain ⟨Wm, hWm⟩ : ∃ Wm : Measure (E3 × ℍ), Wm = volume.withDensity fun t => ENNReal.ofReal (W t) :=
    ⟨_, rfl⟩
  have hmm : Measurable fun t : E3 × ℍ => move c t x := measurable_move_left c x
  have hmΨ : Measurable fun t : E3 × ℍ => T.hitO s a (move c t x) := by
    have := (measurable_hitO s a).comp hmm
    rw [Function.comp_def] at this
    exact this
  have hWS : ∀ S, MeasurableSet S → Wm {t | move c t x ∈ S} = smLaw W c x S := fun S hS => by
    have hS' : MeasurableSet {t | move c t x ∈ S} := hmm hS
    rw [hWm, withDensity_apply _ hS', smLaw]
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (E3 × E3), ν = Measure.map (fun t => T.hitO s a (move c t x))
      (Wm.restrict {t | move c t x ∈ T.meetsO a}) := ⟨_, rfl⟩
  have hνS : ∀ S, MeasurableSet S → ν S = smLaw W c x (T.meetsO a ∩ T.hitO s a ⁻¹' S) := by
    intro S hS
    rw [hν, Measure.map_apply hmΨ hS, Measure.restrict_apply (hmΨ hS),
      ← hWS _ (measurableSet_meets.inter (measurable_hitO s a hS)), inter_comm]
    rfl
  have hfinW : IsFiniteMeasure Wm :=
    ⟨by rw [hWm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hW1]
        exact ENNReal.one_lt_top⟩
  have hfinν : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hac : ν.trim perSpace_le ≪ (T.muFlat s).trim perSpace_le := by
    refine @Measure.AbsolutelyContinuous.mk _ perSpace _ _ fun S hS h => ?_
    rw [trim_measurableSet_eq perSpace_le hS] at h ⊢
    rw [hνS S hS.1]
    exact smLaw_null (measurableSet_meets.inter (measurable_hitO s a hS.1))
      (null_bounce hF hg hs a hS.1 hS.2 h) c hx
  have hβ : T.muFlat s B ≤ 1 := prob_le_one
  have hBnp : ∀ n, MeasurableSet[perSpace] ((T.Fbs s)^[n] ⁻¹' B) := fun n =>
    ⟨hBn n, isPeriodic_preimage_iterate_Fbs hBp n⟩
  have hpt : @IsProbabilityMeasure _ perSpace ((T.muFlat s).trim perSpace_le) :=
    @IsProbabilityMeasure.mk _ perSpace _
      (by rw [trim_measurableSet_eq perSpace_le (@MeasurableSet.univ _ perSpace)]
          exact measure_univ)
  have key := @eventually_le_of_ac _ perSpace ((T.muFlat s).trim perSpace_le)
    (ν.trim perSpace_le) hpt (isFiniteMeasure_trim perSpace_le)
    hac (fun n => (T.Fbs s)^[n] ⁻¹' B) hBnp (T.muFlat s B) hβ (fun A hA => by
      rw [trim_measurableSet_eq perSpace_le hA]
      refine (mixing_flat hF hg h0 hs hmix hA.1 hBm hA.2 hBp).congr fun n => ?_
      rw [trim_measurableSet_eq perSpace_le (@MeasurableSet.inter _ perSpace _ _ hA (hBnp n))])
    ε hε
  filter_upwards [key] with n hn
  rw [trim_measurableSet_eq perSpace_le (@MeasurableSet.univ _ perSpace),
    trim_measurableSet_eq perSpace_le (hBnp n), hνS _ MeasurableSet.univ, hνS _ (hBn n),
    preimage_univ, inter_univ] at hn
  exact hn

/-- The states near a given one. -/
theorem average_near {τmin s : ℝ} (hF : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin)
    (hmix : ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B → IsPeriodic A →
      IsPeriodic B → Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)))
    {W : E3 × ℍ → ℝ} (hW : Continuous W) (hWc : HasCompactSupport W)
    (hW1 : ∫⁻ t, ENNReal.ofReal (W t) = 1) {B : Set (E3 × E3)}
    (hBm : MeasurableSet B) (hBp : IsPeriodic B) (a : Fin T.k × (Fin 3 → ℤ))
    (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (c, x), ∀ᶠ n in atTop, ∀ y ∈ U, ‖y.2.2‖ = 1 →
      (∀ t, 0 < W t → move y.1 t y.2 ∈ T.meetsO a) →
      T.muFlat s B ≤ smLaw W y.1 y.2 (T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) + ε := by
  have hprob := isProbabilityMeasure_muFlat hg hs hF
  have hβ : T.muFlat s B ≤ 1 := prob_le_one
  have hBn : ∀ n, MeasurableSet ((T.Fbs s)^[n] ⁻¹' B) := fun n => (measurable_Fbs.iterate n) hBm
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have e3 : ε / 3 + ε / 3 + ε / 3 = ε := ENNReal.add_thirds ε
  have key := average_one hF hg h0 hs hmix hW hW1 hBm hBp a c hx hε3
  refine ⟨_, smLaw_near hW hWc c hx hε3, ?_⟩
  filter_upwards [key] with n hn y hy hyK hmeet
  have hy := hy hyK
  have e1 : smLaw W y.1 y.2 (T.meetsO a) = 1 := by
    have hm : MeasurableSet {t | move y.1 t y.2 ∈ T.meetsO a} :=
      measurableSet_move y.1 y.2 measurableSet_meets
    rw [smLaw, ← hW1, ← lintegral_indicator hm]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < W t
    · rw [indicator_of_mem (show t ∈ {t | move y.1 t y.2 ∈ T.meetsO a} from hmeet t ht)]
    · have h0 : ENNReal.ofReal (W t) = 0 := ENNReal.ofReal_of_nonpos (not_lt.1 ht)
      by_cases hm' : t ∈ {t | move y.1 t y.2 ∈ T.meetsO a}
      · rw [indicator_of_mem hm']
      · rw [indicator_of_notMem hm', h0]
  have h1 := (hy (T.meetsO a) measurableSet_meets).2
  have h2 := (hy (T.meetsO a ∩ T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) (measurableSet_meets.inter (measurable_hitO s a (hBn n)))).1
  have h3 : smLaw W y.1 y.2 (T.meetsO a ∩ T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) ≤
      smLaw W y.1 y.2 (T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) :=
    lintegral_mono_set fun t ht => ht.2
  have h1' : (1 : ℝ≥0∞) ≤ smLaw W c x (T.meetsO a) + ε / 3 := by rw [← e1]; exact h1
  have h2' := h2.trans (add_le_add_left h3 _)
  generalize smLaw W y.1 y.2 (T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) = X at h2' ⊢
  generalize smLaw W c x (T.meetsO a ∩ T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) = X' at h2' hn
  generalize smLaw W c x (T.meetsO a) = X'' at h1' hn
  calc T.muFlat s B = 1 * T.muFlat s B := (one_mul _).symm
    _ ≤ (X'' + ε / 3) * T.muFlat s B := by gcongr
    _ ≤ X'' * T.muFlat s B + ε / 3 := by
        rw [add_mul]; gcongr; exact mul_le_of_le_one_right zero_le hβ
    _ ≤ X' + ε / 3 + ε / 3 := by gcongr
    _ ≤ X + ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = X + ε := by rw [add_assoc, add_assoc, ← add_assoc (ε / 3), e3]

/-- (The main step of Paper `lem:average`, see `Table.average_ready`.) Let `W` be the density of a
probability on the small motions, `ℬ` finitely many Borel periodic sets, `I` finitely many obstacles and
`K` a compact set of centres and states. For `n` large, uniformly in `(c,x) ∈ K`: if all the motions
of `x` with `W > 0` lead to lines that meet the obstacle `a ∈ I`, then the law of `𝓕_♭^n(Ψ(g x))` gives
to each `B ∈ ℬ` at least the mass `μ^♭(B) - ε`. -/
theorem average_mix {τmin s : ℝ} (hF : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin)
    (hmix : ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B → IsPeriodic A →
      IsPeriodic B → Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)))
    {W : E3 × ℍ → ℝ} (hW : Continuous W) (hWc : HasCompactSupport W)
    (hW1 : ∫⁻ t, ENNReal.ofReal (W t) = 1) (ℬ : Finset (Set (E3 × E3)))
    (hℬ : ∀ B ∈ ℬ, MeasurableSet B ∧ IsPeriodic B) (I : Finset (Fin T.k × (Fin 3 → ℤ)))
    {K : Set (E3 × (E3 × E3))} (hK : IsCompact K) (hKu : ∀ y ∈ K, ‖y.2.2‖ = 1) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ B ∈ ℬ, ∀ a ∈ I, ∀ y ∈ K,
      (∀ t, 0 < W t → move y.1 t y.2 ∈ T.meetsO a) →
      T.muFlat s B ≤ smLaw W y.1 y.2 (T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) + ε := by
  rw [Filter.eventually_all_finset]
  intro B hB
  rw [Filter.eventually_all_finset]
  intro a _
  obtain ⟨hBm, hBp⟩ := hℬ B hB
  refine hK.induction_on (p := fun S => ∀ᶠ n in atTop, ∀ y ∈ S, (∀ t, 0 < W t →
    move y.1 t y.2 ∈ T.meetsO a) →
      T.muFlat s B ≤ smLaw W y.1 y.2 (T.hitO s a ⁻¹' ((T.Fbs s)^[n] ⁻¹' B)) + ε) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n y hy => absurd hy (notMem_empty _)
  · exact fun S S' hSS h => h.mono fun n hn y hy => hn y (hSS hy)
  · exact fun S S' h h' => (h.and h').mono fun n hn y hy => hy.elim (hn.1 y) (hn.2 y)
  · rintro ⟨c, x⟩ hcx
    obtain ⟨U, hU, h⟩ := average_near hF hg h0 hs hmix hW hWc hW1 hBm hBp a c (hKu _ hcx) hε
    exact ⟨U ∩ K, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
      h.mono fun n hn y hy => hn y hy.1 (hKu y hy.2)⟩

end Table

end Billiard3D
