module

public import Billiard3D.Equidistribution.GoodMass
public import Billiard3D.Equidistribution.PieceEqui
public import Billiard3D.Equidistribution.LinkTools

/-!
# Paper `thm:E` (`sec:proof-E`): the assembly

`equi_of_mixing_aux`: if the billiard map is mixing, `(c_E, ε)`-equidistribution holds for every
`c_E ∈ (0,1)` and every `ε > 0`.
-/

@[expose] public section

open Metric Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair}

/-- One centre: the piece `φ(· - c) μ_ℓ`. -/
lemma centre_lower (hT : T.Adm P) (hℓ : T.IsPair P ℓ) {r K κ ρ : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (_hκ : 0 < κ) (hρ : 0 < ρ) (hKr : K * ρ < r) (hKκ : K * ρ ≤ κ * r) {c : E2} {ℓ₁ : StdPair}
    {Y : E2 → E2} {m : ℝ} {J : ℕ} (h₁ : P.IsGenStdPair ℓ₁) (hD : ℓ₁.D = ball 0 r) (hL : ℓ.Link ℓ₁ Y m)
    (hY0 : Y 0 = c) (hx : ∀ ζ ∈ ℓ₁.D, T.xf P.sf ℓ₁.toStdGraph ζ =
      (T.Fb P.sf)^[J] (T.xf P.sf ℓ.toStdGraph (Y ζ)))
    (hYl : ∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ ‖ζ - ζ'‖ ∧ ‖ζ - ζ'‖ ≤ K * ‖Y ζ - Y ζ'‖)
    {N : ℕ} {Q : Set (E3 × E3)} {μQ : ℝ≥0∞} {ω : ℝ}
    (hN : ∀ g : E2 → ℝ, (∀ ξ ∈ ℓ₁.D, 0 ≤ g ξ ∧ g ξ ≤ 1) →
      (∀ ξ ∈ ℓ₁.D, ∀ ζ ∈ ℓ₁.D, |g ξ - g ζ| ≤ ρ⁻¹ * ‖ξ - ζ‖) → (∀ ξ ∈ ℓ₁.D, κ * r ≤ ‖ξ‖ → g ξ = 0) →
      (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ℓ₁.chartMeas) * μQ ≤
        (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[N + 1] (T.xf P.sf ℓ₁.toStdGraph ξ)) *
          ENNReal.ofReal (g ξ) ∂ℓ₁.chartMeas) + ENNReal.ofReal ω) :
    (∫⁻ ξ, ENNReal.ofReal (tentE ρ (ξ - c)) ∂ℓ.chartMeas) * μQ ≤
      (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[N + 1 + J] (T.xf P.sf ℓ.toStdGraph ξ)) *
          ENNReal.ofReal (tentE ρ (ξ - c)) ∂ℓ.chartMeas) + ENNReal.ofReal ω := by
  have hgℓ := hℓ.std.isGen.toIsGenStdPair
  have h0 : (0 : E2) ∈ ℓ₁.D := hD ▸ mem_ball_self hr
  have hexp : ∀ ζ ∈ ℓ₁.D, ‖ζ‖ ≤ K * ‖Y ζ - c‖ := fun ζ hζ => by
    have := (hYl ζ hζ 0 h0).2
    rwa [sub_zero, hY0] at this
  have hcov : ball c ρ ⊆ Y '' ℓ₁.D := by
    rw [hD]
    exact ball_subset_image_of_expand hr hρ (hD ▸ hL.cont) (hD ▸ hL.opn) hY0 (hD ▸ hexp)
      (by linarith) hKr
  have hz : ∀ ξ, ξ ∉ Y '' ℓ₁.D → ENNReal.ofReal (tentE ρ (ξ - c)) = 0 := fun ξ hξ => by
    rw [tentE_eq_zero hρ, ENNReal.ofReal_zero]
    by_contra hlt
    exact hξ (hcov (mem_ball_iff_norm.2 (not_le.1 hlt)))
  have e1 := hL.lintegral hgℓ h₁ (Φ := fun ξ => ENNReal.ofReal (tentE ρ (ξ - c)))
    fun ξ _ hξ => hz ξ hξ
  have e2 := hL.lintegral hgℓ h₁ (Φ := fun ξ => Q.indicator 1 ((T.Fbs P.sf)^[N + 1 + J]
    (T.xf P.sf ℓ.toStdGraph ξ)) * ENNReal.ofReal (tentE ρ (ξ - c)))
    fun ξ _ hξ => by rw [hz ξ hξ, mul_zero]
  have hm1 : ENNReal.ofReal m ≤ 1 := ENNReal.ofReal_le_one.2 (hL.le_one hgℓ h₁)
  have key := hN (fun ζ => tentE ρ (Y ζ - c)) (fun ζ _ => ⟨tentE_nonneg _ _, tentE_le_one hρ _⟩)
    (fun ξ hξ ζ hζ => by
      refine (abs_tentE_sub hρ _ _).trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hρ).le)
      rw [sub_sub_sub_cancel_right]
      exact (hYl ξ hξ ζ hζ).1)
    (fun ζ hζ h => by
      refine tentE_eq_zero hρ ?_
      have := hexp ζ hζ
      nlinarith)
  have e3 : ∫⁻ ζ, Q.indicator 1 ((T.Fbs P.sf)^[N + 1 + J] (T.xf P.sf ℓ.toStdGraph (Y ζ))) *
      ENNReal.ofReal (tentE ρ (Y ζ - c)) ∂ℓ₁.chartMeas =
      ∫⁻ ζ, Q.indicator 1 ((T.Fbs P.sf)^[N + 1] (T.xf P.sf ℓ₁.toStdGraph ζ)) *
      ENNReal.ofReal (tentE ρ (Y ζ - c)) ∂ℓ₁.chartMeas := by
    refine lintegral_congr_ae ?_
    filter_upwards [h₁.ae_chartMeas] with ζ hζ
    have hS := hℓ.isPre.xf_mem hT (hL.maps hζ)
    have := iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hS J
    rw [Function.iterate_add_apply, this, hx ζ hζ]
  rw [e3] at e2
  rw [← e1, ← e2]
  calc _ = ENNReal.ofReal m * ((∫⁻ ζ, ENNReal.ofReal (tentE ρ (Y ζ - c)) ∂ℓ₁.chartMeas) * μQ) := by
        rw [mul_assoc]
    _ ≤ ENNReal.ofReal m * (_ + ENNReal.ofReal ω) := by gcongr
    _ ≤ _ := by rw [mul_add]; gcongr; exact mul_le_of_le_one_left zero_le hm1

/-- One pair: the average over the centres in a set `A`. -/
lemma pair_lower (hT : T.Adm P) (hℓ : T.IsPair P ℓ) {ρ : ℝ} (hρ : 0 < ρ) {A : Set E2}
    (hA : MeasurableSet A) (hAD : A ⊆ ℓ.D) {n : ℕ} {Q : Set (E3 × E3)} (hQ : MeasurableSet Q)
    {μQ : ℝ≥0∞} {ω : ℝ}
    (h : ∀ c ∈ A, (∫⁻ ξ, ENNReal.ofReal (tentE ρ (ξ - c)) ∂ℓ.chartMeas) * μQ ≤
      (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ)) *
          ENNReal.ofReal (tentE ρ (ξ - c)) ∂ℓ.chartMeas) + ENNReal.ofReal ω) :
    tentZ ρ * (ℓ.chartMeas {ξ | ball ξ ρ ⊆ A} * μQ) ≤
      tentZ ρ * T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[n] ⁻¹' Q) +
        ENNReal.ofReal ω * volume (ball (0 : E2) P.δ) := by
  have hgℓ := hℓ.std.isGen.toIsGenStdPair
  have hρt : ∀ ξ c : E2, c ∉ ball ξ ρ → ENNReal.ofReal (tentE ρ (ξ - c)) = 0 := fun ξ c h => by
    rw [tentE_eq_zero hρ, ENNReal.ofReal_zero]
    rw [mem_ball_iff_norm, norm_sub_rev] at h
    exact not_lt.1 h
  have hS : MeasurableSet ((T.Fbs P.sf)^[n] ⁻¹' Q) := (measurable_Fbs.iterate n) hQ
  obtain ⟨I, hI⟩ : ∃ I : E2 → ℝ≥0∞, I = fun ξ => ∫⁻ c in A, ENNReal.ofReal (tentE ρ (ξ - c)) :=
    ⟨_, rfl⟩
  have hφ : Measurable fun p : E2 × E2 => ENNReal.ofReal (tentE ρ (p.2 - p.1)) :=
    ((continuous_tentE ρ).comp (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal
  have hφ' : Measurable fun p : E2 × E2 => ENNReal.ofReal (tentE ρ (p.1 - p.2)) :=
    ((continuous_tentE ρ).comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  have hIm : Measurable I := by rw [hI]; exact hφ'.lintegral_prod_right'
  have hIZ : ∀ ξ, I ξ ≤ tentZ ρ := fun ξ => by
    rw [hI, ← lintegral_tentE_sub ρ ξ]; exact setLIntegral_le_lintegral _ _
  -- the indicator of the preimage, in the chart
  obtain ⟨χ, hχ⟩ : ∃ χ : E2 → ℝ≥0∞, χ = fun ξ =>
      Q.indicator 1 ((T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ)) := ⟨_, rfl⟩
  have hxf := (hℓ.flatMeas_map hT).1
  have hχm : AEMeasurable χ ℓ.chartMeas := by
    rw [hχ]
    exact ((measurable_one.indicator hQ).comp (measurable_Fbs.iterate n)).comp_aemeasurable hxf
  have hχI : ∫⁻ ξ, χ ξ ∂ℓ.chartMeas = T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[n] ⁻¹' Q) := by
    rw [(hℓ.flatMeas_map hT).2, Measure.map_apply_of_aemeasurable hxf hS, ← lintegral_indicator_one₀
      (hxf.nullMeasurableSet_preimage hS), hχ]
    rfl
  -- the integral over the centres
  have h1 := setLIntegral_mono' (μ := volume) hA h
  have hvol : volume A ≤ volume (ball (0 : E2) P.δ) := by
    refine measure_mono fun c hc => ?_
    have hG := hgℓ.graph
    have hl := hG.smallLeaf P.a_pos.le
    have k := ℓ.norm_sub_le_norm_pos_sub 0 c
    rw [sub_zero, hl.pos_zero] at k
    obtain ⟨δ', hδ', hd⟩ := hG.dist_lt'
    exact mem_ball_zero_iff.2 (k.trans_lt ((hd c (hAD hc)).trans_lt hδ'))
  have e1 : ∫⁻ c in A, (∫⁻ ξ, ENNReal.ofReal (tentE ρ (ξ - c)) ∂ℓ.chartMeas) * μQ =
      (∫⁻ ξ, I ξ ∂ℓ.chartMeas) * μQ := by
    rw [lintegral_mul_const _ hφ.lintegral_prod_right', lintegral_lintegral_swap hφ.aemeasurable, hI]
  have e2 : ∫⁻ c in A, ((∫⁻ ξ, χ ξ * ENNReal.ofReal (tentE ρ (ξ - c)) ∂ℓ.chartMeas) +
      ENNReal.ofReal ω) = (∫⁻ ξ, χ ξ * I ξ ∂ℓ.chartMeas) + ENNReal.ofReal ω * volume A := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_lintegral_swap]
    · congr 1
      refine lintegral_congr fun ξ => ?_
      have hm : Measurable fun x : E2 => ENNReal.ofReal (tentE ρ (ξ - x)) :=
        ((continuous_tentE ρ).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hm, hI]
    · exact (hχm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul hφ.aemeasurable
  simp only [hχ] at e2
  rw [e1, e2] at h1
  have h2 : tentZ ρ * ℓ.chartMeas {ξ | ball ξ ρ ⊆ A} ≤ ∫⁻ ξ, I ξ ∂ℓ.chartMeas := by
    have k : ∀ ξ ∈ {ξ | ball ξ ρ ⊆ A}, tentZ ρ ≤ I ξ := fun ξ hξ => by
      simp only [hI]
      rw [← lintegral_tentE_sub ρ ξ, ← lintegral_indicator hA]
      refine lintegral_mono fun c => ?_
      by_cases hc : c ∈ A
      · rw [indicator_of_mem hc]
      · rw [indicator_of_notMem hc, hρt ξ c fun hlt => hc (hξ hlt)]
    exact mul_meas_ge_le_lintegral hIm (tentZ ρ) |>.trans'
      (mul_le_mul_right (measure_mono fun ξ h => k ξ h) _)
  calc tentZ ρ * (ℓ.chartMeas {ξ | ball ξ ρ ⊆ A} * μQ)
      = (tentZ ρ * ℓ.chartMeas {ξ | ball ξ ρ ⊆ A}) * μQ := (mul_assoc _ _ _).symm
    _ ≤ _ := (mul_le_mul_left h2 μQ).trans h1
    _ ≤ _ := by
        refine add_le_add ?_ (by gcongr)
        rw [← hχI, ← lintegral_const_mul'' _ hχm, hχ]
        refine lintegral_mono fun ξ => ?_
        simp only
        rw [mul_comm]
        gcongr
        exact hIZ ξ

/-- **Paper `thm:E`**, **Paper `sec:proof-E`** -/
theorem equi_of_mixing_aux (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
    T.Mixing → ∀ (w : WParams) (k₀ : ℕ) (C₀ B : ℝ), 1 ≤ k₀ → 0 < C₀ → 0 ≤ B → T.Evolves P w k₀ C₀ →
    ∀ cE : ℝ, 0 < cE → cE < 1 → ∀ ε : ℝ, 0 < ε → T.Equi P w B cE ε := by
  obtain ⟨δ₁, hδ₁, hGM⟩ := good_mass T P₀
  obtain ⟨δ₂, hδ₂, hPE⟩ := piece_equi T P₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT hc hmix w k₀ C₀ B hk₀ hC₀ hB hev cE hcE hcE1
    ε hε => ?_⟩
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hprob := isProbabilityMeasure_muFlat hg hs hF
  obtain ⟨ϰ, hϰ⟩ : ∃ ϰ, ϰ = (1 - cE) / 3 := ⟨_, rfl⟩
  have hϰ0 : 0 < ϰ := by rw [hϰ]; linarith
  have hϰ1 : ϰ < 1 := by rw [hϰ]; linarith
  -- the regular points and the size of the pieces
  obtain ⟨σ, hσ, r₀, hr₀, hGM⟩ := hGM P hP (hδ.trans (min_le_left _ _)) hT w k₀ C₀ B hC₀.le hB ϰ hϰ0
  obtain ⟨r₂, hr₂, K, hK, hRP⟩ := ready_piece hT hc hσ
  obtain ⟨κ, hκ, r₁, hr₁, hPE⟩ := hPE P hP (hδ.trans (min_le_right _ _)) hT hc hmix w k₀ C₀ hk₀ hC₀
    hev σ hσ
  obtain ⟨r, hr⟩ : ∃ r, r = min r₀ (min r₁ r₂) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min hr₀ (lt_min hr₁ hr₂)
  have hrr0 : r ≤ r₀ := hr ▸ min_le_left _ _
  have hrr1 : r ≤ r₁ := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hrr2 : r ≤ r₂ := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ₀, hρ₀, hGM⟩ := hGM r hr0 hrr0
  have hK0 : 0 < K := by linarith
  obtain ⟨ρ, hρ0, hρρ, hρ1, hρ2⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ K * ρ < r ∧ K * ρ ≤ κ * r := by
    refine ⟨min ρ₀ (min (r / (2 * K)) (κ * r / K)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ((min_le_right ρ₀ _).trans (min_le_left (r / (2 * K))
        (κ * r / K))) hK0.le
      have e : K * (r / (2 * K)) = r / 2 := by field_simp
      linarith
    · have := mul_le_mul_of_nonneg_left ((min_le_right ρ₀ _).trans (min_le_right (r / (2 * K))
        (κ * r / K))) hK0.le
      have e : K * (κ * r / K) = κ * r := by field_simp
      linarith
  -- the partition and `Q^-`
  obtain ⟨𝒬, hcup, hdisj, h𝒬⟩ := exists_partition hF hg h0 hs hε
  obtain ⟨d, hd, hdQ⟩ := exists_innerSet hF hg hs 𝒬 (fun Q hQ => (h𝒬 Q hQ).2.2.1)
    (θ := ENNReal.ofReal (1 - ϰ)) (by rw [ENNReal.ofReal_lt_one]; linarith)
  -- the error
  obtain ⟨ω, hω, hωQ⟩ : ∃ ω > 0, ∀ Q ∈ 𝒬, 0 < T.muFlat P.sf Q → ENNReal.ofReal ω *
      volume (ball (0 : E2) P.δ) ≤ tentZ ρ * (ENNReal.ofReal ϰ * T.muFlat P.sf Q) := by
    have hV : volume (ball (0 : E2) P.δ) ≠ ∞ := measure_ball_lt_top.ne
    have key : ∀ᶠ ω : ℝ in 𝓝[>] 0, ∀ Q ∈ 𝒬, 0 < T.muFlat P.sf Q → ENNReal.ofReal ω *
        volume (ball (0 : E2) P.δ) ≤ tentZ ρ * (ENNReal.ofReal ϰ * T.muFlat P.sf Q) := by
      rw [Filter.eventually_all_finset]
      intro Q _
      by_cases hQ0 : 0 < T.muFlat P.sf Q
      · have hp : 0 < tentZ ρ * (ENNReal.ofReal ϰ * T.muFlat P.sf Q) :=
          ENNReal.mul_pos (tentZ_pos hρ0).ne' (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hϰ0).ne'
            hQ0.ne').ne'
        have hlim : Tendsto (fun ω : ℝ => ENNReal.ofReal ω * volume (ball (0 : E2) P.δ)) (𝓝[>] 0)
            (𝓝 0) := by
          have := ENNReal.Tendsto.mul_const (b := volume (ball (0 : E2) P.δ))
            (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0))) (.inr hV)
          rw [ENNReal.ofReal_zero, zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact (hlim.eventually (ge_mem_nhds hp)).mono fun ω h _ => h
      · exact Eventually.of_forall fun ω h => absurd h hQ0
    obtain ⟨ω, h1, h2⟩ := (key.and self_mem_nhdsWithin).exists
    exact ⟨ω, h2, h1⟩
  obtain ⟨N, hN⟩ := hPE r hr0 hrr1 ρ⁻¹ (inv_pos.2 hρ0) ω hω 𝒬
    (fun Q hQ => ⟨(h𝒬 Q hQ).1, (h𝒬 Q hQ).2.1⟩) d hd
  refine ⟨𝒬, N + 1 + (P.M + 1), by omega, hcup, hdisj,
    fun Q hQ => ⟨(h𝒬 Q hQ).1, (h𝒬 Q hQ).2.1, (h𝒬 Q hQ).2.2.2⟩, fun 𝒢 h𝒢 hpairs Q hQ => ?_⟩
  obtain ⟨hQm, hQp, -, -⟩ := h𝒬 Q hQ
  rcases eq_zero_or_pos (a := T.muFlat P.sf Q) with hQ0 | hQ0
  · rw [hQ0, mul_zero]; exact zero_le
  obtain ⟨𝒜, h𝒜0, hE⟩ := hev 𝒢 h𝒢.toIsGenFamily hpairs
  have hGM := hGM ρ hρ0 hρρ 𝒜 hE (h𝒜0 ▸ h𝒢)
  obtain ⟨Qm, hQmd⟩ : ∃ Qm, Qm = innerSet (T.Sigma P.sf) Q d := ⟨_, rfl⟩
  have hGm : MeasurableSet ((T.Fbs P.sf)^[N + 1 + (P.M + 1)] ⁻¹' Q) := (measurable_Fbs.iterate _) hQm
  have htarget : Measure.map (T.Fb P.sf)^[N + 1 + (P.M + 1)] (T.flatMeasColl P.sf 𝒢) Q =
      (𝒜 0).sum fun ℓ => T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[N + 1 + (P.M + 1)] ⁻¹' Q) := by
    rw [← h𝒜0, ← hE.meas, ← zero_add (N + 1 + (P.M + 1)), hE.meas_add' hT 0, zero_add,
      Measure.map_apply (measurable_Fbs.iterate _) hQm, flatMeasColl_apply _ _ hGm]
  -- one pair
  have hpair : ∀ i, tentZ ρ * (((𝒜 0).pair i).chartMeas
      {ξ | ball ξ ρ ⊆ T.centreSet P σ r ((𝒜 0).pair i)} * T.muFlat P.sf Qm) ≤
      tentZ ρ * T.flatMeas P.sf ((𝒜 0).pair i) ((T.Fbs P.sf)^[N + 1 + (P.M + 1)] ⁻¹' Q) +
        ENNReal.ofReal ω * volume (ball (0 : E2) P.δ) := by
    intro i
    have hℓ := hE.pairs 0 i
    refine pair_lower hT hℓ hρ0 (measurableSet_centreSet hT hℓ σ r) (fun c hc => hc.1) hQm
      fun c hcA => ?_
    obtain ⟨hcD, hball, hreg⟩ := hcA
    obtain ⟨ℓ₁, Y, m, h1, h2, h3, h4, h5⟩ := hRP hℓ hr0 hrr2 hball hreg
    exact centre_lower hT hℓ hr0 hK hκ hρ0 hρ1 hρ2 h1.init.isStdPairOf.isGen.toIsGenStdPair h1.dom h2 h3
      (fun ζ hζ => (h4 ζ hζ).2) h5 fun g g1 g2 g3 => by
        rw [hQmd]; exact hN ℓ₁ h1 g g1 g2 g3 N le_rfl Q hQ
  -- the sum
  have hmass := Coll.sum_p_eq (hE.family 0)
  have hGood : ENNReal.ofReal (1 - ϰ) ≤ (𝒜 0).sum fun ℓ =>
      ℓ.chartMeas {ξ | ball ξ ρ ⊆ T.centreSet P σ r ℓ} := by
    have k : 1 ≤ ((𝒜 0).sum fun ℓ => ℓ.chartMeas {ξ | ball ξ ρ ⊆ T.centreSet P σ r ℓ}) +
        ENNReal.ofReal ϰ := by
      refine le_trans ?_ (add_le_add_right hGM _)
      rw [← Coll.sum_add, ← hmass]
      refine tsum_le_tsum fun i => le_mul_of_one_le_right zero_le ?_
      rw [← ((hE.pairs 0 i).std.isGen.toIsGenStdPair).chartMeas_univ]
      refine (measure_mono fun ξ _ => ?_).trans (measure_union_le _ _)
      exact em _
    rw [ENNReal.ofReal_sub _ hϰ0.le, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 k
  have hsum : tentZ ρ * (ENNReal.ofReal (1 - ϰ) * T.muFlat P.sf Qm) ≤
      tentZ ρ * (𝒜 0).sum (fun ℓ => T.flatMeas P.sf ℓ ((T.Fbs P.sf)^[N + 1 + (P.M + 1)] ⁻¹' Q)) +
        ENNReal.ofReal ω * volume (ball (0 : E2) P.δ) := by
    have k := tsum_le_tsum fun i => mul_le_mul_right (hpair i) (ENNReal.ofReal ((𝒜 0).p i))
    simp_rw [mul_add, tsum_add] at k
    rw [ENNReal.tsum_mul_right, hmass, one_mul] at k
    refine le_trans ?_ (k.trans (le_of_eq ?_))
    · rw [show (∑' i, ENNReal.ofReal ((𝒜 0).p i) * (tentZ ρ * (((𝒜 0).pair i).chartMeas
          {ξ | ball ξ ρ ⊆ T.centreSet P σ r ((𝒜 0).pair i)} * T.muFlat P.sf Qm))) =
          tentZ ρ * (((𝒜 0).sum fun ℓ => ℓ.chartMeas {ξ | ball ξ ρ ⊆ T.centreSet P σ r ℓ}) *
            T.muFlat P.sf Qm) by
        rw [Coll.sum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by ring]
      gcongr
    · congr 1
      rw [Coll.sum, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => by ring
  have hZ0 := tentZ_pos hρ0
  have hZt := tentZ_lt_top hρ0
  have hfin : ENNReal.ofReal (1 - ϰ) * T.muFlat P.sf Qm ≤
      Measure.map (T.Fb P.sf)^[N + 1 + (P.M + 1)] (T.flatMeasColl P.sf 𝒢) Q +
        ENNReal.ofReal ϰ * T.muFlat P.sf Q := by
    rw [htarget]
    refine (ENNReal.mul_le_mul_iff_right hZ0.ne' hZt.ne).1 ?_
    rw [mul_add]
    exact hsum.trans (add_le_add_right (hωQ Q hQ hQ0) _)
  have hQm1 := hdQ d hd le_rfl Q hQ
  rw [← hQmd] at hQm1
  have hne : ENNReal.ofReal ϰ * T.muFlat P.sf Q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine (ENNReal.add_le_add_iff_right hne).1 (le_trans ?_ hfin)
  calc ENNReal.ofReal cE * T.muFlat P.sf Q + ENNReal.ofReal ϰ * T.muFlat P.sf Q
      = ENNReal.ofReal (cE + ϰ) * T.muFlat P.sf Q := by
        rw [← add_mul, ENNReal.ofReal_add hcE.le hϰ0.le]
    _ ≤ ENNReal.ofReal ((1 - ϰ) * (1 - ϰ)) * T.muFlat P.sf Q := by
        gcongr; nlinarith
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by linarith), mul_assoc]; gcongr

end Table

end Billiard3D
