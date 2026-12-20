module

public import Billiard3D.Persistence.Persistence
public import Billiard3D.Decay.PairedTracks

/-!
# Persistence, in terms of the measures (Paper `app:E`, "Back to the piece")

`Table.exists_follow`: if the couples at the level `0` have a lower bound `c ≥ ē` of the cosines, then for all
`n`, up to the total loss, the measure `𝔮_0 μ` gives to the points with `𝓕_♭^n x ∈ Q^-` at most the mass
that `𝔮'_0 μ'` gives to the points with `𝓕_♭^n x ∈ Q`, if the `ϑ^n`-neighbourhood of `Q^-` is in `Q`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢₁ : Coll}

lemma wMeas_mono (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {d d' : 𝒢.ι → E2 → ℝ}
    (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) (hd' : ∀ i, ContinuousOn (d' i) (𝒢.pair i).D)
    (h : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, d i ξ ≤ d' i ξ) : T.wMeas P 𝒢 d ≤ T.wMeas P 𝒢 d' := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_wMeas hT hp hd (measurable_one.indicator hS),
    lintegral_wMeas hT hp hd' (measurable_one.indicator hS)]
  refine tsum_le_tsum fun i => mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h i ξ hξ)) _

/-- The measure of a preimage under `𝓕_♭`. -/
lemma Gen.preimage (hT : T.Adm P) {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2} (hG : T.Gen P 𝒢 𝒢₁ π Y)
    {d : 𝒢.ι → E2 → ℝ} (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) {S : Set (E3 × E3)}
    (hS : MeasurableSet S) : T.wMeas P 𝒢 d (T.Fbs P.sf ⁻¹' S) =
      T.wMeas P 𝒢₁ (fun j ζ => d (π j) (Y j ζ)) S := by
  have hae := ae_sigma_wMeas hT hG.pairs d
  have h1 := (hT.iterate_Fb_ae hae 1).1
  rw [Function.iterate_one] at h1
  rw [← hG.push hT hd, Measure.map_apply_of_aemeasurable h1 hS]
  refine measure_congr ?_
  filter_upwards [hae] with x hx
  have e : T.Fbs P.sf x = T.Fb P.sf x := by
    simpa using iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx 1
  rw [mem_preimage, mem_preimage, e]

/-- Two measures `ν₁ ≤ ν` with nearly the same mass. -/
lemma measure_le_add_of_le {X : Type*} [MeasurableSpace X] {ν ν₁ : Measure X} {L : ℝ≥0∞}
    (h1 : ν₁ ≤ ν) (hfin : ν univ ≠ ∞) (hL : ν univ ≤ ν₁ univ + L) {S : Set X}
    (hS : MeasurableSet S) : ν S ≤ ν₁ S + L := by
  have hfin' : ν Sᶜ ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  rw [← measure_add_measure_compl hS, ← measure_add_measure_compl (μ := ν₁) hS] at hL
  refine (ENNReal.add_le_add_iff_right hfin').1 (hL.trans ?_)
  calc ν₁ S + ν₁ Sᶜ + L ≤ ν₁ S + ν Sᶜ + L := add_le_add (add_le_add le_rfl (h1 _)) le_rfl
    _ = _ := add_right_comm _ _ _

/-- One step for the source. -/
lemma Gen.step_le (hT : T.Adm P) {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2} (hG : T.Gen P 𝒢 𝒢₁ π Y)
    {d : 𝒢.ι → E2 → ℝ} (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) {d₁ : 𝒢₁.ι → E2 → ℝ}
    (hd₁ : ∀ i, ContinuousOn (d₁ i) (𝒢₁.pair i).D)
    (hle : ∀ j, ∀ ζ ∈ (𝒢₁.pair j).D, d₁ j ζ ≤ d (π j) (Y j ζ)) (hfin : T.wMeas P 𝒢 d univ ≠ ∞)
    {L : ℝ≥0∞} (hL : T.wMeas P 𝒢 d univ ≤ T.wMeas P 𝒢₁ d₁ univ + L) {S : Set (E3 × E3)}
    (hS : MeasurableSet S) : T.wMeas P 𝒢 d (T.Fbs P.sf ⁻¹' S) ≤ T.wMeas P 𝒢₁ d₁ S + L := by
  have hc : ∀ j, ContinuousOn (fun ζ => d (π j) (Y j ζ)) (𝒢₁.pair j).D := fun j =>
    (hd (π j)).comp (hG.continuousOn j) fun ζ hζ => hG.mem hζ
  have h1 := wMeas_mono hT hG.pairs₁ hd₁ hc hle
  have h2 := hG.preimage hT hd (S := univ) MeasurableSet.univ
  rw [preimage_univ] at h2
  rw [hG.preimage hT hd hS]
  rw [h2] at hfin hL
  exact measure_le_add_of_le h1 hfin hL hS

set_option maxHeartbeats 800000 in
/-- **Paper `eq:rot-follow`** Persistence of the couplings, in terms of the measures. -/
theorem exists_follow (T : Table) (P₀ : Params) : ∃ C ≥ 1, ∃ D ≥ 1, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∃ CP ≥ 1, ∃ η₀ > 0, ∃ e₀ > 0, ∀ η e, 0 ≤ η → η ≤ η₀ →
    0 < e → e ≤ e₀ → ∀ (w : WParams) (k₀ : ℕ) (C₁ : ℝ) (𝒜 𝒜' : ℕ → Coll),
    T.Evolution P w k₀ C₁ 𝒜 → T.Evolution P w k₀ C₁ 𝒜' → ∀ (G W : ℝ), 0 ≤ G → 0 ≤ W →
    (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    (𝒜' 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    ∀ 𝒢 𝒢' : Coll, 𝒜 0 = 𝒢 → 𝒜' 0 = 𝒢' →
    ∀ K : T.Couples P 𝒢 𝒢' (P.ek e 0) (P.hk C e η 0) (D * P.Hk D 1 e 0) (P.Hk D 1 e 0) 1 G,
    K.Dens G → K.Edge (P.ek e 0 ^ (2 * P.bet)) → K.Cos (P.ek e 0) →
    K.Smooth ∧ (∀ j, ∀ y ∈ (𝒢'.pair j).D, ∀ y₂ ∈ (𝒢'.pair j).D, |K.q' j y - K.q' j y₂| ≤
      CP * G * (e ^ P.bet)⁻¹ * ‖(𝒢'.pair j).pos y - (𝒢'.pair j).pos y₂‖ ^ P.γ) ∧
    ∀ (n : ℕ) (Q Qm : Set (E3 × E3)), MeasurableSet Q → MeasurableSet Qm →
      (∀ x ∈ Qm, ∀ y ∈ T.Sigma P.sf, ‖x - y‖ ≤ P.th ^ n → y ∈ Q) →
      T.wMeas P 𝒢 K.tot ((T.Fbs P.sf)^[n] ⁻¹' Qm) ≤ T.wMeas P 𝒢' K.q' ((T.Fbs P.sf)^[n] ⁻¹' Q) +
        ENNReal.ofReal (CP * (η + e ^ P.bet) * (1 + (1 + G) * W) / (1 - P.th)) := by
  obtain ⟨C, hC, D, hD, δ₀, hδ₀, hper⟩ := persistence T P₀ le_rfl
  refine ⟨C, hC, D, hD, δ₀, hδ₀, fun P hP hδ hT => ?_⟩
  obtain ⟨CP, hCP, η₀, hη₀, e₀, he₀, hper⟩ := hper P hP hδ hT
  refine ⟨CP, hCP, η₀, hη₀, e₀, he₀, ?_⟩
  intro η e hη hη' he he' w k₀ C₁ 𝒜 𝒜' hE hE' G W hG hW h1 h2 𝒢 𝒢' h0 h0' K₁ hd hb hcos
  subst h0 h0'
  obtain ⟨π, Y, π', Y', K, hK, g1, g2, ha, hb', hc⟩ := hper η e hη hη' he he' w k₀ C₁ 𝒜 𝒜' hE hE'
    1 G G W zero_le_one hG hG hW h1 h2 K₁ hd
  subst hK
  have hD0 : 0 ≤ D := by linarith
  have hCP0 : 0 < CP := by linarith
  have hth := P.th_pos
  have hth1 := P.th_lt_one
  have h1th : 0 < 1 - P.th := sub_pos.2 hth1
  have heβ := Real.rpow_pos_of_pos he P.bet
  have hc' := fun k => hc k (Or.inr ⟨hcos, hb⟩)
  have hp := hE.pairs
  have hp' := hE'.pairs
  have hHk : ∀ k, 0 ≤ P.Hk D 1 e k := fun k => P.Hk_nonneg hD0 zero_le_one he
  have hcq : ∀ k j, ContinuousOn ((K k).q' j) ((𝒜' k).pair j).D := fun k j =>
    (hp' k j).continuousOn_of_holder (H := CP * G * 1 * (P.th ^ k * e ^ P.bet)⁻¹) (by positivity)
      ((hc' k).2 j).2.2.1
  have hct : ∀ k i, ContinuousOn ((K k).tot i) ((𝒜 k).pair i).D := fun k =>
    Couples.continuousOn_tot (hp k) zero_le_one (hHk k)
  have hun : ∀ k, T.wMeas P (𝒜 k) (K k).tot univ = massOf (𝒜 k) (𝒜' k) (K k).q := fun k => by
    have := Couples.tot_univ (K := K k) hT (hp k) zero_le_one (hHk k) zero_le_one
    simpa using this
  have hfin : ∀ k, massOf (𝒜 k) (𝒜' k) (K k).q ≠ ∞ := fun k =>
    (((K k).massOf_le hT (hE.family k) (hp k)).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨c, hcd⟩ : ∃ c, c = CP * (η + e ^ P.bet) * (1 + (1 + G) * W) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcd]; positivity
  refine ⟨(hc' 0).1, fun j y hy y₂ hy₂ => ?_, fun n Q Qm hQ hQm hcl => ?_⟩
  · have := ((hc' 0).2 j).2.2.1 y hy y₂ hy₂
    rwa [pow_zero, one_mul, mul_one] at this
  -- the source
  have src : ∀ n (S : Set (E3 × E3)), MeasurableSet S →
      T.wMeas P (𝒜 0) (K 0).tot ((T.Fbs P.sf)^[n] ⁻¹' S) ≤ T.wMeas P (𝒜 n) (K n).tot S +
        ENNReal.ofReal (c / (1 - P.th) * (1 - P.th ^ n)) := fun n => by
    induction n with
    | zero => intro S _; simp
    | succ n ih =>
      intro S hS
      have hF := (hb' n).1.mass_le hT (g1 n) zero_le_one (hHk n) (hHk (n + 1))
      have k1 := ih (T.Fbs P.sf ⁻¹' S) (measurable_Fbs hS)
      rw [← preimage_comp, ← Function.iterate_succ'] at k1
      have k2 := (g1 n).step_le hT (hct n) (hct (n + 1)) hF.1 (by rw [hun]; exact hfin n)
        (L := ENNReal.ofReal (c * P.th ^ n)) (by
          rw [hun, hun]
          refine (hb' n).2.trans (le_of_eq ?_)
          rw [hcd]; congr 2; ring) hS
      refine k1.trans ((add_le_add k2 le_rfl).trans (le_of_eq ?_))
      have p1 : 0 ≤ 1 - P.th ^ n := sub_nonneg.2 (pow_le_one₀ hth.le hth1.le)
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      rw [pow_succ]; field_simp; ring
  -- the target
  have tgt : ∀ n (S : Set (E3 × E3)), MeasurableSet S → T.wMeas P (𝒜' n) (K n).q' S ≤
      T.wMeas P (𝒜' 0) (K 0).q' ((T.Fbs P.sf)^[n] ⁻¹' S) := fun n => by
    induction n with
    | zero => intro S _; simp
    | succ n ih =>
      intro S hS
      have k1 := ih (T.Fbs P.sf ⁻¹' S) (measurable_Fbs hS)
      rw [← preimage_comp, ← Function.iterate_succ'] at k1
      refine le_trans ?_ k1
      rw [(g2 n).preimage hT (hcq n) hS]
      refine wMeas_mono hT (hp' (n + 1)) (hcq (n + 1)) (fun j => (hcq n _).comp
        ((g2 n).continuousOn j) fun ζ hζ => (g2 n).mem hζ) (fun j ζ hζ => ?_) S
      exact ((hc' n).2 (π' n j)).2.2.2 j rfl ζ hζ
  -- the level `n`
  have mid : T.wMeas P (𝒜 n) (K n).tot Qm ≤ T.wMeas P (𝒜' n) (K n).q' Q := by
    have r1 := Couples.lintegral_tot (K := K n) hT (hp n) zero_le_one (hHk n) zero_le_one
      (measurable_one.indicator hQm : Measurable (Qm.indicator (1 : E3 × E3 → ℝ≥0∞)))
    have r2 := (hc' n).1.lintegral_q' hT (hp n) (hp' n) (hcq n) zero_le_one
      (measurable_one.indicator hQ : Measurable (Q.indicator (1 : E3 × E3 → ℝ≥0∞)))
    simp only [one_mul, ENNReal.ofReal_one] at r1 r2
    rw [lintegral_indicator_one hQm] at r1
    rw [lintegral_indicator_one hQ] at r2
    rw [show (K n).tot = fun i ξ => (K n).tot i ξ from rfl, r1,
      show (K n).q' = fun i ξ => (K n).q' i ξ from rfl, r2]
    have s1 := (K n).sum_le_of_close hT (hp n) (c := 0)
      (F := fun i _ ξ => Qm.indicator 1 (T.xf P.sf ((𝒜 n).pair i).toStdGraph ξ))
      (F' := fun i j ξ => Q.indicator 1 (T.xf P.sf ((𝒜' n).pair j).toStdGraph ((K n).V i j ξ)))
      fun i j ξ hξ h0 => by
        rw [add_zero]
        by_cases hx : T.xf P.sf ((𝒜 n).pair i).toStdGraph ξ ∈ Qm
        · have := hcl _ hx _ ((hp' n j).flat_point hT
            (((K n).part i j).partner ξ hξ h0).mem).2.2.1 ((ha n i j ξ hξ).1 h0)
          rw [indicator_of_mem hx, indicator_of_mem this]
          rfl
        · rw [indicator_of_notMem hx]; exact zero_le
    rwa [zero_mul, add_zero] at s1
  refine (src n Qm hQm).trans (add_le_add (mid.trans (tgt n Q hQ)) (ENNReal.ofReal_le_ofReal ?_))
  rw [← hcd]
  refine mul_le_of_le_one_right (by positivity) ?_
  linarith [pow_pos hth n]

end Table

end Billiard3D
