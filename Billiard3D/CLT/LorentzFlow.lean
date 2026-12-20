module

public import Billiard3D.Setting.BilliardMeasure
public import Mathlib

/-!
# From the flow to the billiard map (proof of Paper `thm:lorentz`)

* `Table.map_F_ac`: one step of `𝓕` sends the measures `≪ dq dω` to measures `≪ ⟪p,n⟫ dA dω`;
* `Table.aemeasurable_flow`: `Φ_t` is measurable;
* `Table.iterate_fst`, `Table.exists_position`: the position of the particle in terms of the orbit
  of `𝓕`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table}

/-! ## Periodic functions and sets -/

/-- The integral of a periodic function is invariant under a map that preserves the measure of the
periodic sets. -/
theorem integral_comp_of_periodic {μ : Measure (E3 × E3)} {Ψ : E3 × E3 → E3 × E3}
    (hΨ : Measurable Ψ) (h : ∀ A, MeasurableSet A → IsPeriodic A → μ (Ψ ⁻¹' A) = μ A)
    {φ : E3 × E3 → ℝ} (hφ : Measurable φ) (hper : ∀ v x, φ (tshift v x) = φ x) :
    ∫ x, φ (Ψ x) ∂μ = ∫ x, φ x ∂μ := by
  have hc : Measurable fun x => φ (Ψ x) := hφ.comp hΨ
  have e : Measure.map (fun x => φ (Ψ x)) μ = Measure.map φ μ := by
    ext A hA
    rw [Measure.map_apply hc hA, Measure.map_apply hφ hA]
    exact h (φ ⁻¹' A) (hφ hA) fun v x => by rw [mem_preimage, hper, mem_preimage]
  have e4 : ∀ {g : E3 × E3 → ℝ}, Measurable g → ∫ x, g x ∂μ = ∫ y, y ∂(Measure.map g μ) :=
    fun hg => (integral_map (f := fun y : ℝ => y) hg.aemeasurable aestronglyMeasurable_id).symm
  rw [e4 hc, e4 hφ, e]

/-- `μ(𝓕^{-m} A) = μ(A)` for periodic `A`. -/
theorem mu_preimage_iterate_F (hT : T.FiniteHorizon) (m : ℕ) {A : Set (E3 × E3)}
    (hA : MeasurableSet A) (hp : IsPeriodic A) : T.mu (T.F^[m] ⁻¹' A) = T.mu A := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    have e : T.F^[m + 1] ⁻¹' A = T.F^[m] ⁻¹' (T.F ⁻¹' A) := by
      rw [Function.iterate_succ', preimage_comp]
    rw [e, ih (measurable_F hA) fun v x => by rw [mem_preimage, F_tshift, hp v, mem_preimage],
      mu_preimage_F hT hA hp]

/-! ## The Liouville measure and one step of `𝓕` -/

private lemma tanS_line {c q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    tanS c (q + t • p, p) = tanS c (q, p) + t := by
  have : q + t • p - c = (q - c) + t • p := by abel
  simp only [tanS, this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
  ring

private lemma tanH_line' {c : E3} {r : ℝ} {q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    tanH c r (q + t • p, p) = tanH c r (q, p) := by
  have : tanPerp c (q + t • p, p) = tanPerp c (q, p) := by
    simp only [tanPerp, tanS_line hp]; module
  rw [tanH, tanH, this]

/-- `bounceAt` depends only on the line. -/
private lemma bounceAt_line {c : E3} {r : ℝ} {q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    bounceAt c r (q + t • p, p) = bounceAt c r (q, p) := by
  have h3 : q + t • p + (-(tanS c (q, p) + t) - √(-tanH c r (q, p))) • p =
      q + (-tanS c (q, p) - √(-tanH c r (q, p))) • p := by module
  simp only [bounceAt, tanS_line hp, tanH_line' hp, h3]

/-- A set of states that is a union of lines and is null for the measure on the lines is null for
`dq dω`. -/
private lemma prod_null_of_line {G : Set (E3 × E3)} (hG : MeasurableSet G)
    (hl : ∀ q p : E3, ‖p‖ = 1 → ∀ t : ℝ, (q, p) ∈ G → (q + t • p, p) ∈ G)
    (h0 : lineMeasure G = 0) : ((volume : Measure E3).prod area) G = 0 := by
  have hGs := hG.inter measurableSet_lineSlab
  rw [lineMeasure, Measure.restrict_apply hG, Measure.prod_apply_symm hGs,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hGs)] at h0
  rw [Measure.prod_apply_symm hG, lintegral_eq_zero_iff (measurable_measure_prodMk_right hG)]
  filter_upwards [h0, ae_area] with p h1 hp
  have h1' : (volume : Measure E3) ((fun q => (q, p)) ⁻¹' (G ∩ lineSlab)) = 0 := h1
  have hsub : (fun q : E3 => (q, p)) ⁻¹' G ⊆ ⋃ k : ℤ, (fun q => q + ((k : ℝ) / 2) • p) ⁻¹'
      ((fun q => (q, p)) ⁻¹' (G ∩ lineSlab)) := by
    intro q hq
    refine mem_iUnion.2 ⟨-round (2 * ⟪p, q⟫), hl q p hp _ hq, ?_⟩
    show |⟪p, q + _ • p⟫| < 1 / 2
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    have := abs_le.1 (abs_sub_round (2 * ⟪p, q⟫))
    push_cast
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add_right]
  exact h1'

private lemma measurableSet_config : MeasurableSet T.config :=
  isOpen_interior.measurableSet.compl

/-- Almost every state, for the Liouville measure, is in the phase space. -/
theorem ae_liouville_Omega :
    ∀ᵐ x ∂((volume.restrict T.config).prod area), x ∈ T.Omega := by
  have h1 : ∀ᵐ q ∂(volume.restrict T.config), q ∈ T.config ∧
      ∀ a : Fin T.k × (Fin 3 → ℤ), ‖q - T.ctr a.1 a.2‖ ≠ T.radius a.1 := by
    refine (ae_restrict_mem measurableSet_config).and (ae_restrict_of_ae (ae_all_iff.2 fun a => ?_))
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_)
      (Measure.addHaar_sphere volume (T.ctr a.1 a.2) (T.radius a.1))
    rw [mem_sphere_iff_norm]
    exact not_not.1 hq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae ae_area] with x hx hp
  exact ⟨hx.1, hp, fun i z h => absurd h (hx.2 (i, z))⟩

/-- `𝓕` on the phase space is the collision with one of the obstacles met by the line. -/
private lemma F_eq_bounceO (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.Omega) :
    ∃ b, x ∈ T.meetsO b ∧ T.F x = T.bounceO b x := by
  have hc := hasCol_of_finiteHorizon hT hx
  obtain ⟨i, z, hcol⟩ := isCol_tau1 hc
  obtain ⟨k1, k2⟩ := eq_bounceAt hx.2.1 hcol.2.1 hcol.2.2
  refine ⟨(i, z), k1, ?_⟩
  rw [F_eq hc, nrm_eq hcol.2.1]
  show _ = bounceAt (T.ctr i z) (T.radius i) x
  rw [bounceAt, ← k2]

/-- The image under `𝓕` of a measure `≪ dq dω` on the states outside the obstacles is absolutely
continuous with respect to the invariant measure of `𝓕`. -/
theorem map_F_ac (hT : T.FiniteHorizon) {ν : Measure (E3 × E3)}
    (hν : ν ≪ (volume.restrict T.config).prod area) : ν.map T.F ≪ T.liftMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply measurable_F hA]
  refine hν ?_
  rw [liftMeasure, Measure.sum_apply _ hA, tsum_eq_zero_iff] at h0
  have hG : ∀ b, MeasurableSet (T.meetsO b ∩ T.bounceO b ⁻¹' A) := fun b =>
    measurableSet_meets.inter (measurable_bounceAt hA)
  have h1 : ∀ b, ((volume : Measure E3).prod area) (T.meetsO b ∩ T.bounceO b ⁻¹' A) = 0 := by
    intro b
    refine prod_null_of_line (hG b) (fun q p hp t hq => ⟨?_, ?_⟩) ?_
    · show tanH (T.ctr b.1 b.2) (T.radius b.1) (q + t • p, p) < 0
      rw [tanH_line' hp]
      exact hq.1
    · show bounceAt (T.ctr b.1 b.2) (T.radius b.1) (q + t • p, p) ∈ A
      rw [bounceAt_line hp]
      exact hq.2
    · have h := lintegral_bounceAt (c := T.ctr b.1 b.2) (T.radius_pos b.1)
        (measurable_one.indicator hA : Measurable (A.indicator (1 : E3 × E3 → ℝ≥0∞)))
      rw [lintegral_indicator_one hA, h0 b] at h
      rw [← lintegral_indicator_one (hG b), h]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ T.meetsO b
      · by_cases hy' : T.bounceO b y ∈ A
        · rw [indicator_of_mem (show y ∈ T.meetsO b ∩ T.bounceO b ⁻¹' A from ⟨hy, hy'⟩),
            indicator_of_mem hy, indicator_of_mem hy']
          rfl
        · rw [indicator_of_notMem (fun h : y ∈ T.meetsO b ∩ T.bounceO b ⁻¹' A => hy' h.2),
            indicator_of_mem hy, indicator_of_notMem hy']
      · rw [indicator_of_notMem (fun h : y ∈ T.meetsO b ∩ T.bounceO b ⁻¹' A => hy h.1),
          indicator_of_notMem hy]
  have h2 : ((volume.restrict T.config).prod area) (⋃ b, (T.meetsO b ∩ T.bounceO b ⁻¹' A)) = 0 :=
    (Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl) (measure_iUnion_null h1)
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (ae_iff.1 (ae_liouville_Omega
    (T := T))) h2)
  by_cases hO : x ∈ T.Omega
  · obtain ⟨b, hb, e⟩ := F_eq_bounceO hT hO
    exact Or.inr (mem_iUnion.2 ⟨b, hb, by rw [mem_preimage, ← e]; exact hx⟩)
  · exact Or.inl hO

/-! ## Measurability of the flow -/

private lemma measurable_flowN (n : ℕ) :
    Measurable fun y : ℝ × (E3 × E3) => T.flowN n y.1 y.2 := by
  classical
  have h0 : Measurable fun y : ℝ × (E3 × E3) => flow0 y.1 y.2 := by unfold flow0; fun_prop
  have hτ := measurable_tau1 (T := T)
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hS : MeasurableSet {y : ℝ × (E3 × E3) | T.ColBy y.2 y.1} :=
      (measurable_snd measurableSet_hasCol).inter
        (measurableSet_le (hτ.comp measurable_snd) measurable_fst)
    have hF : Measurable fun y : ℝ × (E3 × E3) => (y.1 - T.tau1 y.2, T.F y.2) :=
      (measurable_fst.sub (hτ.comp measurable_snd)).prodMk (measurable_F.comp measurable_snd)
    have e : (fun y : ℝ × (E3 × E3) => T.flowN (n + 1) y.1 y.2) = fun y =>
        if T.ColBy y.2 y.1 then T.flowN n (y.1 - T.tau1 y.2) (T.F y.2) else flow0 y.1 y.2 := by
      funext y
      by_cases h : T.ColBy y.2 y.1
      · rw [ite_eq_left h, flowN, ite_eq_left h]; rfl
      · rw [ite_eq_right h, flowN, ite_eq_right h]
    rw [e]
    exact Measurable.ite hS (ih.comp hF) h0

/-- `Φ_t` is measurable on the states of unit speed. -/
theorem aemeasurable_flow (hT : T.FiniteHorizon) (t : ℝ) {ν : Measure (E3 × E3)}
    (hν : ∀ᵐ x ∂ν, x ∈ T.Omega) : AEMeasurable (T.flow t) ν := by
  obtain ⟨τmin, hg⟩ := T.exists_gapBound hT
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τmin)
  refine ⟨fun x => T.flowN n t x,
    (measurable_flowN n).comp (measurable_const.prodMk measurable_id), ?_⟩
  filter_upwards [hν] with x hx
  exact flow_eq_flowN (hg.settled hx.2.1 ((div_lt_iff₀ hg.1).1 hn))

/-! ## The position along the orbit -/

theorem iterate_F_mem_M {x : E3 × E3} (hx : x ∈ T.M) (n : ℕ) : T.F^[n] x ∈ T.M := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact F_mem_M ih

/-- The position after `n` collisions is the sum of the displacements. -/
theorem iterate_fst (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.M) (n : ℕ) :
    (T.F^[n] x).1 = x.1 + ∑ k ∈ Finset.range n, T.tau1 (T.F^[k] x) • (T.F^[k] x).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := hasCol_of_finiteHorizon hT (M_subset_Omega (iterate_F_mem_M hx n))
    rw [Function.iterate_succ_apply', F, post_fst hc, ih, Finset.sum_range_succ, add_assoc]

theorem cTime_eq_sum (x : E3 × E3) (n : ℕ) :
    T.cTime x n = ∑ k ∈ Finset.range n, T.tau1 (T.F^[k] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cTime, ih, Finset.sum_range_succ]

/-- Each orbit has a number of collisions in `(0,t]`. -/
private lemma exists_NCol (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.M) {t : ℝ}
    (ht : 0 ≤ t) : ∃ n, T.NCol x t n := by
  classical
  obtain ⟨τmin, hg⟩ := T.exists_gapBound hT
  have hc : ∀ k, T.HasCol (T.F^[k] x) := fun k =>
    hasCol_of_finiteHorizon hT (M_subset_Omega (iterate_F_mem_M hx k))
  have hex : ∃ m, t < T.cTime x m := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τmin)
    exact ⟨n + 1, ((div_lt_iff₀ hg.1).1 hn).trans_le (hg.le_cTime hx.1 n fun k _ => hc k)⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ m < Nat.find hex, ¬ t < T.cTime x m := fun m hm => Nat.find_min hex hm
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  rw [← hm] at h1 h2
  cases m with
  | zero => exact absurd h1 (not_lt.2 ht)
  | succ m =>
    refine ⟨m, fun k _ => hc k, not_lt.1 (h2 m (Nat.lt_succ_self m)), fun h => ?_⟩
    rw [cTime] at h1
    linarith [h.2]

/-- The position at time `t` is, up to a bounded error, the position after `n` collisions, with
`T_n = t + O(1)`; the orbit of `𝓕` starts from the first collision. -/
theorem exists_position (hT : T.FiniteHorizon) : ∃ c ≥ 0, ∀ x ∈ T.Omega, ∀ t ≥ c, ∃ n,
    |T.cTime (T.F x) n - t| ≤ 2 * c ∧ ‖(T.flow t x).1 - (T.F^[n] (T.F x)).1‖ ≤ c := by
  obtain ⟨c₀, hc₀⟩ := T.exists_tau1_le hT
  refine ⟨max c₀ 0, le_max_right _ _, fun x hx t ht => ?_⟩
  have hc : ∀ y ∈ T.Omega, T.HasCol y ∧ T.tau1 y ≤ max c₀ 0 := fun y hy =>
    ⟨(hc₀ y hy).1, (hc₀ y hy).2.trans (le_max_left _ _)⟩
  generalize max c₀ 0 = c at ht hc ⊢
  obtain ⟨h1, h2⟩ := hc x hx
  have hy : T.F x ∈ T.M := MPos_subset_M (post_mem_MPos h1 hx.2.1)
  have h0 := tau1_pos h1
  obtain ⟨n, hn⟩ := exists_NCol hT hy (sub_nonneg.2 (h2.trans ht))
  have hyn := iterate_F_mem_M hy n
  obtain ⟨h3, h4⟩ := hc _ (M_subset_Omega hyn)
  have h5 : t - T.tau1 x - T.cTime (T.F x) n < T.tau1 (T.F^[n] (T.F x)) := by
    by_contra h
    exact hn.2.2 ⟨h3, not_lt.1 h⟩
  have h6 := hn.2.1
  obtain ⟨m, hm⟩ := exists_settled hT hy.1 (t - T.tau1 x)
  have e : T.flow t x = flow0 (t - T.tau1 x - T.cTime (T.F x) n) (T.F^[n] (T.F x)) := by
    rw [flow_of_colBy ⟨h1, h2.trans ht⟩ hm]
    exact hn.flow_eq.2
  refine ⟨n, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [e]
  simp only [flow0, add_sub_cancel_left]
  rw [norm_smul, hyn.1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

end Table

end Billiard3D

end
