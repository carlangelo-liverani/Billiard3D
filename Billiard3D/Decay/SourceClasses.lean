module

public import Billiard3D.Decay.SourceFamily

/-!
# The source fronts are in `𝒰_r` (proof of Paper `lem:sources`)

* `exists_mass_lower`: the domains of the pieces of a source have total area bounded below;
* `Table.source_cls`: for each source `z`, the measure `σ_z` of the paper is `m_z ν_z` with `ν_z ∈ 𝒰_r`,
  and `r` does not depend on `z`, nor on the function `g`, but only on `L`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

lemma exists_pos_le_fin {k : ℕ} {f : Fin k → ℝ} (hf : ∀ i, 0 < f i) : ∃ c > 0, ∀ i, c ≤ f i := by
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c ≤ f i :=
    eventually_all.2 fun i => mem_of_superset (Ioo_mem_nhdsGT (hf i)) fun c hc => hc.2.le
  obtain ⟨c, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨c, h3, h2⟩

lemma exists_ge_fin {k : ℕ} (f : Fin k → ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, f i ≤ K := by
  have h1 : ∀ᶠ K in atTop, ∀ i, f i ≤ K := eventually_all.2 fun i => eventually_ge_atTop _
  obtain ⟨K, h2, h3⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨K, h3, h2⟩

/-- The total area of the domains of the pieces of a cap. -/
lemma exists_mass_lower {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hc1 : c < 1) {n : E3} (hn : ‖n‖ = 1)
    {J : Type} [Fintype J] {Q : J → Set E3} {R : J → E3 ≃ₗᵢ[ℝ] E3} (hQ : ∀ j, IsOpen (Q j))
    (hQ1 : ∀ j, ∀ p ∈ Q j, ‖p‖ = 1 → 1 / 2 ≤ ⟪R j e3, p⟫)
    (hf : ∀ f : E3 → ℝ≥0∞, Measurable f → ∫⁻ p in {p | c < ⟪n, p⟫}, f p ∂area =
      ∑ j, ∫⁻ p in Q j, f p ∂area) :
    volume (ball (0 : E2) (s * √(1 - c ^ 2))) ≤ 2 * ∑ j, volume (capDom s (R j) (Q j)) := by
  obtain ⟨R₀, hR₀⟩ := exists_rot hn
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hQ₀ : IsOpen {p : E3 | c < ⟪n, p⟫} := isOpen_lt continuous_const (by fun_prop)
  have hsub : ball (0 : E2) (s * √(1 - c ^ 2)) ⊆ capDom s R₀ {p | c < ⟪n, p⟫} := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ
    have h2 : √(1 - c ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have h3 := Real.sq_sqrt h1c.le
    have h4 : ‖ξ‖ < s := hξ.trans_le (mul_le_of_le_one_right hs.le h2)
    refine ⟨h4, ?_⟩
    change c < ⟪n, capVel s R₀ ξ⟫
    rw [inner_capVel, ← hR₀, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
      inner_e3_inclE, inner_e3_self, zero_add, mul_one, ← div_eq_inv_mul, lt_div_iff₀ hs]
    refine Real.lt_sqrt_of_sq_lt ?_
    have h5 : ‖ξ‖ ^ 2 < (s * √(1 - c ^ 2)) ^ 2 := by gcongr
    rw [mul_pow, h3] at h5
    nlinarith
  have e1 : ∀ (R : E3 ≃ₗᵢ[ℝ] E3) (Q : Set E3), IsOpen Q → (∀ p ∈ Q, ‖p‖ = 1 → 0 < ⟪R e3, p⟫) →
      volume (capDom s R Q) =
        ENNReal.ofReal (s ^ 2) * ∫⁻ p in Q, ENNReal.ofReal ⟪R e3, p⟫ ∂area := fun R Q h1 h2 => by
    have := lintegral_capDom (R := R) hs h1 h2 (f := fun _ => 1) measurable_const
    simpa using this
  refine (measure_mono hsub).trans ?_
  rw [e1 R₀ _ hQ₀ fun p hp _ => by rw [hR₀]; exact hc.trans hp]
  have h2 : ∫⁻ p in {p | c < ⟪n, p⟫}, ENNReal.ofReal ⟪R₀ e3, p⟫ ∂area ≤
      ∑ j, 2 * ∫⁻ p in Q j, ENNReal.ofReal ⟪R j e3, p⟫ ∂area := by
    calc _ ≤ ∫⁻ p in {p | c < ⟪n, p⟫}, 1 ∂area := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [ae_area] with p hp
          rw [← ENNReal.ofReal_one, hR₀]
          refine ENNReal.ofReal_le_ofReal ?_
          have := real_inner_le_norm n p
          rwa [hn, hp, one_mul] at this
      _ = ∑ j, ∫⁻ p in Q j, 1 ∂area := hf (fun _ => 1) measurable_const
      _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae ae_area, ae_restrict_mem (hQ j).measurableSet]
            with p hp hpQ
          have h := hQ1 j p hpQ hp
          have h3 : ENNReal.ofReal (2 * ⟪R j e3, p⟫) = 2 * ENNReal.ofReal ⟪R j e3, p⟫ := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          rw [← ENNReal.ofReal_one, ← h3]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  calc _ ≤ ENNReal.ofReal (s ^ 2) *
        ∑ j, 2 * ∫⁻ p in Q j, ENNReal.ofReal ⟪R j e3, p⟫ ∂area := by gcongr
    _ = 2 * ∑ j, volume (capDom s (R j) (Q j)) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (ENNReal.ofReal (s ^ 2)), mul_assoc,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e1 (R j) (Q j) (hQ j) fun p hp h => by linarith [hQ1 j p hp h]]

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ C₁ B CR d : ℝ}

/-- The integrals with respect to `e μ^♭_ℓ`, for a piece of a source front. -/
lemma lintegral_piece {z : E3} {R : E3 ≃ₗᵢ[ℝ] E3} {Q : Set E3} (hQ : IsOpen Q)
    (hQ1 : ∀ p ∈ Q, ‖p‖ = 1 → 0 < ⟪R e3, p⟫) {D : Set E2} (hD : capDom P.sf R Q = D)
    {ℓ : StdPair} (hℓ : capPair P.sf z R D = ℓ)
    (hpre : T.IsPre P ℓ) {F : E3 → E3 × E3} (hF : Measurable F)
    (hxf : ∀ ξ ∈ D, T.xf P.sf ℓ.toStdGraph ξ = F (capVel P.sf R ξ))
    {e : E3 × E3 → ℝ} (he : Measurable e) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (volume.real D) *
      ∫⁻ x, f x ∂(T.flatW P ℓ fun ξ => e (T.xf P.sf ℓ.toStdGraph ξ)) =
    ENNReal.ofReal (P.sf ^ 2) * ∫⁻ p in Q, f (F p) * ENNReal.ofReal (e (F p)) *
      ENNReal.ofReal ⟪R e3, p⟫ ∂area := by
  have hDm : MeasurableSet D := hD ▸ (isOpen_capDom hQ).measurableSet
  have hg : Measurable fun p => f (F p) * ENNReal.ofReal (e (F p)) :=
    (hf.comp hF).mul (he.comp hF).ennreal_ofReal
  have hℓD : ℓ.D = D := by rw [← hℓ]; rfl
  have hμ : ℓ.chartMeas = (volume.restrict D).withDensity fun _ =>
      ENNReal.ofReal (volume.real D)⁻¹ := by
    rw [← hℓ]; rfl
  have hvol : 0 < volume.real D := by
    have h1 := hpre.std.isGen.toIsGenStdPair.ρ_pos 0 hpre.std.isGen.graph.zero_mem
    rw [← hℓ] at h1
    exact inv_pos.1 h1
  rw [← lintegral_capDom P.sf_pos hQ hQ1 hg, hpre.flatW_eq he,
    lintegral_withDensity_eq_lintegral_mul₀ he.ennreal_ofReal.aemeasurable hf.aemeasurable,
    hpre.flatMeas_map.2, lintegral_map' ((he.ennreal_ofReal.mul hf).aemeasurable)
      hpre.flatMeas_map.1, hD, hμ]
  rw [withDensity_const, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hvol.le, mul_inv_cancel₀ hvol.ne', ENNReal.ofReal_one, one_mul]
  refine setLIntegral_congr_fun hDm fun ξ hξ => ?_
  simp only [Pi.mul_apply, hxf ξ hξ]
  exact mul_comm _ _

/-- The density of a source, on one piece. -/
lemma lintegral_srcE {g : E3 × E3 → ℝ} (hg : Measurable g) {F : E3 → E3 × E3} (hF : Measurable F)
    (hF2 : ∀ p, (F p).2 = p) {n v : E3} {L : ℝ} (hL : 0 < L) {Q : Set E3} (hQ : MeasurableSet Q)
    (hQ1 : ∀ p ∈ Q, ‖p‖ = 1 → 0 < ⟪v, p⟫) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) (s : ℝ) :
    ENNReal.ofReal (s ^ 2) * ∫⁻ p in Q, f (F p) * ENNReal.ofReal (srcE g n v L (F p)) *
      ENNReal.ofReal ⟪v, p⟫ ∂area =
    ENNReal.ofReal (s ^ 2 * (2 * L)⁻¹) *
      ∫⁻ p in Q, f (F p) * ENNReal.ofReal (g (F p) * ⟪n, p⟫) ∂area := by
  have h1 : Measurable fun p => f (F p) := hf.comp hF
  have h2 : Measurable fun p => g (F p) := hg.comp hF
  have h3 : Measurable fun p => f (F p) * ENNReal.ofReal (g (F p) * ⟪n, p⟫) := by fun_prop
  have h4 : ∫⁻ p in Q, f (F p) * ENNReal.ofReal (srcE g n v L (F p)) * ENNReal.ofReal ⟪v, p⟫ ∂area =
      ∫⁻ p in Q, ENNReal.ofReal (2 * L)⁻¹ *
        (f (F p) * ENNReal.ofReal (g (F p) * ⟪n, p⟫)) ∂area := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_area, ae_restrict_mem hQ] with p hp hpQ
    have h5 := hQ1 p hpQ hp
    have h6 : srcE g n v L (F p) * ⟪v, p⟫ = (2 * L)⁻¹ * (g (F p) * ⟪n, p⟫) := by
      rw [srcE, hF2]; field_simp
    rw [mul_assoc, ← ENNReal.ofReal_mul' h5.le, h6, ENNReal.ofReal_mul (by positivity)]
    exact mul_left_comm _ _ _
  rw [h4, lintegral_const_mul _ h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

lemma measurable_srcPt_snd (T : Table) (s d : ℝ) (i : Fin T.k) (n : E3) :
    Measurable (T.srcPt s d i n) := by
  have h := (T.measurable_srcPt (s := s) (d := d) i).comp (measurable_prodMk_left (x := n))
  exact h

set_option maxHeartbeats 1000000 in
/-- The measure of a source, normalized, is in `𝒰_r`, uniformly in the source. -/
theorem source_cls (hT : T.Adm P) (hev : T.Evolves P w k₀ C₀) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀)
    (hB : 2 * C₀ ≤ B) (hN : k₀ ≤ Nc) (hCR : 0 < CR) (hreg : T.RegularB P w B CR)
    (hC₁ : 0 ≤ C₁) (hfc : T.FirstCollision P w C₁) (hZ : 2 * P.sf⁻¹ ≤ P.Z)
    (hδ : (2 * P.δ) ^ (1 - P.γ) ≤ P.sf / 2) (hd : 0 < d)
    (hds : ∀ i, 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2) {L : ℝ} (hL : 1 ≤ L) :
    ∃ r : ℕ, ∀ g : E3 × E3 → ℝ, Measurable g →
      (∀ x ∈ T.Sigma P.sf, L⁻¹ ≤ g x ∧ g x ≤ L) →
      (∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |g x - g y| ≤ L * ‖x - y‖) →
      ∀ (i : Fin T.k) (n : E3), ‖n‖ = 1 → ∃ m > 0, ∃ ν ∈ T.cls P w B Nc r,
        ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
          ∫⁻ p in T.srcDir d i n, f (T.srcPt P.sf d i n p) *
            ENNReal.ofReal (g (T.srcPt P.sf d i n p) * ⟪n, p⟫) ∂area =
          ENNReal.ofReal m * ∫⁻ x, f x ∂ν := by
  have hs := P.sf_pos
  have hδ0 := P.δ_pos
  have hL0 : 0 < L := by linarith
  have hγ := P.γ_pos
  have hγ2 := P.γ_lt
  have hwγ := w.one_add_Λ_pos
  -- the constants
  obtain ⟨η, hη⟩ : ∃ η, η = min (P.δ / (4 * P.sf)) (1 / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 2 := hη ▸ min_le_right _ _
  have hη2 : 4 * P.sf * η ≤ P.δ := by
    have : η ≤ P.δ / (4 * P.sf) := hη ▸ min_le_left _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨N, hpc⟩ := exists_capPieces hη0
  obtain ⟨cm, hcm, hcm'⟩ := exists_pos_le_fin fun i => (T.srcCos_mem hd i).1
  have hvpos : ∀ i, 0 < volume.real (ball (0 : E2) (P.sf * √(1 - T.srcCos d i ^ 2))) := fun i => by
    obtain ⟨h1, h2⟩ := T.srcCos_mem hd i
    have h3 : 0 < P.sf * √(1 - T.srcCos d i ^ 2) := mul_pos hs (Real.sqrt_pos.2 (by nlinarith))
    exact ENNReal.toReal_pos (measure_ball_pos _ _ h3).ne' measure_ball_lt_top.ne
  obtain ⟨Vm, hVm, hVm'⟩ := exists_pos_le_fin hvpos
  obtain ⟨K, hK0, hK⟩ := exists_ge_fin fun i : Fin T.k => 2 * (3 * (T.radius i + d) + P.sf) + 2
  obtain ⟨Ch, hCh, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = StdGraph.Cab P.a P.b * Ch := ⟨_, rfl⟩
  have hCab := StdGraph.two_le_Cab P.a P.b
  have hK₂0 : 0 < K₂ := by rw [hK₂]; positivity
  obtain ⟨H, hH⟩ : ∃ H, H = max 1 ((K + 6) * (P.sf⁻¹ * K₂) ^ P.γ) := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := hH ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A, A =
      max 1 (((1 + w.Λ) * (2 * Real.pi * (P.sf * η)) * N * (2 / Vm) + C₁) * P.δ) :=
    ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ le_max_left _ _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (cm / (2 * L ^ 2)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  obtain ⟨r, hr⟩ := exists_nat_ge (CR * (1 + Real.log (A * H / (ε * ε))))
  have hr' : CR * (1 + Real.log (A * H / (ε * ε))) ≤ ((r * Nc : ℕ) : ℝ) :=
    hr.trans (by exact_mod_cast Nat.le_mul_of_pos_right r (by omega))
  refine ⟨r + 2, fun g hgm hgb hgl i n hn => ?_⟩
  -- the pieces
  obtain ⟨hc0, hc1⟩ := T.srcCos_mem hd i
  obtain ⟨J, hJf, Q, R, Hs, hJN, hQ, hsplit⟩ := hpc (T.srcCos d i) n hc0.le
  obtain ⟨z, hz⟩ : ∃ z, z = T.ctr i 0 + (T.radius i + d) • n := ⟨_, rfl⟩
  have hQo : ∀ j, IsOpen (Q j) := fun j => by rw [(hQ j).1]; exact isOpen_hemis (hQ j).2.1
  have hpiece := fun j => cap_piece hT hZ hδ hd (hds i) hn hη0 hη1 hη2 (R := R j) (hQ j).2.1
    (hQ j).2.2.1 ((hQ j).1 ▸ (hQ j).2.2.2.1) ((hQ j).1 ▸ (hQ j).2.2.2.2)
  simp only [← (hQ _).1, ← hz] at hpiece
  have hRe : ∀ j, ‖R j e3‖ = 1 := fun j => by rw [LinearIsometryEquiv.norm_map, norm_e3]
  have hQ1 : ∀ j, ∀ p ∈ Q j, ‖p‖ = 1 → 1 / 2 ≤ ⟪R j e3, p⟫ := fun j p hp hp1 => by
    have h1 := ((hQ j).2.2.2.2 p hp).2 hp1
    have h4 : ‖p - R j e3‖ ^ 2 = 2 - 2 * ⟪R j e3, p⟫ := by
      rw [@norm_sub_sq_real, hp1, hRe, real_inner_comm]; ring
    nlinarith [norm_nonneg (p - R j e3)]
  obtain ⟨D, hD⟩ : ∃ D : J → Set E2, D = fun j => capDom P.sf (R j) (Q j) := ⟨_, rfl⟩
  have hDj : ∀ j, capDom P.sf (R j) (Q j) = D j := fun j => by rw [hD]
  simp only [hDj] at hpiece
  have hvol : ∀ j, 0 < volume.real (D j) := fun j => (hpiece j).2.2.2.1
  have hfin : ∀ j, volume (D j) ≠ ∞ := fun j h => by
    have := hvol j
    rw [measureReal_def, h] at this
    simp at this
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, volume.real (D j) := ⟨_, rfl⟩
  have hSV : Vm ≤ 2 * S := by
    have h1 := exists_mass_lower hs hc0 hc1 hn hQo hQ1 hsplit
    simp only [hDj] at h1
    have h2 : (2 * ∑ j, volume (D j)) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun j _ => hfin j)
    have h3 := ENNReal.toReal_mono h2 h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => hfin j] at h3
    refine (hVm' i).trans (h3.trans_eq ?_)
    rw [hS]; rfl
  have hS0 : 0 < S := by linarith
  -- the family
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : J → StdPair, ℓ = fun j => capPair P.sf z (R j) (D j) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : J → ℝ, q = fun j => volume.real (D j) / S := ⟨_, rfl⟩
  have hℓj : ∀ j, capPair P.sf z (R j) (D j) = ℓ j := fun j => by rw [hℓ]
  have hℓD : ∀ j, (ℓ j).D = D j := fun j => by rw [hℓ]; rfl
  have hq0 : ∀ j, 0 < q j := fun j => by rw [hq]; exact div_pos (hvol j) hS0
  have hq1 : ∑ j, q j = 1 := by
    rw [hq, ← Finset.sum_div, ← hS, div_self hS0.ne']
  have hpre : ∀ j, T.IsPre P (ℓ j) := fun j => hℓj j ▸ (hpiece j).1
  have hxf : ∀ j, ∀ ξ ∈ (ℓ j).D, T.xf P.sf (ℓ j).toStdGraph ξ =
        T.srcPt P.sf d i n (capVel P.sf (R j) ξ) ∧ ‖capVel P.sf (R j) ξ‖ = 1 ∧
      capVel P.sf (R j) ξ ∈ T.srcDir d i n ∧ 1 / 2 ≤ ⟪R j e3, capVel P.sf (R j) ξ⟫ ∧
      ‖capVel P.sf (R j) ξ - R j e3‖ ≤ η := fun j ξ hξ => by
    rw [hℓD] at hξ
    have := (hpiece j).2.2.1 ξ hξ
    rw [← hℓj]; exact this
  choose 𝒜 a1 a2 a3 a4 a5 using fun j => hfc (ℓ j) (hpre j)
  choose X hX using a5
  obtain ⟨e, he⟩ : ∃ e : J → E3 × E3 → ℝ, e = fun j => srcE g n (R j e3) L := ⟨_, rfl⟩
  have hem : ∀ j, Measurable (e j) := fun j => by rw [he]; exact measurable_srcE hgm _ _ _
  have hinn : ∀ j, ∀ ξ ∈ (ℓ j).D, T.srcCos d i ≤ ⟪n, capVel P.sf (R j) ξ⟫ := fun j ξ hξ =>
    ((T.mem_srcDir_iff hd hn (hxf j ξ hξ).2.1).1 (hxf j ξ hξ).2.2.1).le
  have hbd : ∀ j, ∀ ξ ∈ (ℓ j).D, ε ≤ e j (T.xf P.sf (ℓ j).toStdGraph ξ) ∧
      e j (T.xf P.sf (ℓ j).toStdGraph ξ) ≤ 1 := fun j ξ hξ => by
    obtain ⟨b1, b2, b3, b4, -⟩ := hxf j ξ hξ
    have h1 := hgb _ ((hpre j).xf_mem hT hξ)
    rw [b1] at h1 ⊢
    have h2 := srcE_mem (x := T.srcPt P.sf d i n (capVel P.sf (R j) ξ)) hL hn (hRe j) b2 h1 hcm
      ((hcm' i).trans (hinn j ξ hξ)) b4
    rw [he]
    exact ⟨(hε ▸ min_le_right _ _ : ε ≤ cm / (2 * L ^ 2)).trans h2.1, h2.2⟩
  -- the boundary
  have hWs : ∑ j, ENNReal.ofReal (q j) * (𝒜 j).W w ≤ ENNReal.ofReal (A * P.δ⁻¹) := by
    obtain ⟨b, hb⟩ : ∃ b, b = (1 + w.Λ) * (2 * Real.pi * (P.sf * η)) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have h1 : ∀ j, ENNReal.ofReal (q j) * (𝒜 j).W w ≤
        ENNReal.ofReal (b / S + q j * C₁) := fun j => by
      have hgen := (hpre j).std.toIsGenStdPair
      have k1 := w.pairW_le hgen
      have k2 : (ℓ j).bdry ≤ (volume.real (D j))⁻¹ * (2 * Real.pi * (P.sf * η)) := by
        have := (hpiece j).2.2.2.2
        rwa [hℓj] at this
      have k3 := hgen.bdry_nonneg
      have k4 := hvol j
      have k5 := (hq0 j).le
      refine (mul_le_mul_right (a4 j) _).trans ?_
      rw [← ENNReal.ofReal_add (w.pairW_nonneg hgen) hC₁, ← ENNReal.ofReal_mul k5]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_add]
      refine add_le_add ?_ le_rfl
      calc q j * w.pairW (ℓ j) ≤
            q j * ((1 + w.Λ) * ((volume.real (D j))⁻¹ * (2 * Real.pi * (P.sf * η)))) :=
            mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left k2 hwγ.le)) k5
        _ = b / S := by rw [hq, hb]; field_simp
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by have := hq0 j; positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h2 : b / S ≤ b * (2 / Vm) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hb0
      rw [← one_div, div_le_div_iff₀ hS0 hVm]; linarith
    have h3 : (Fintype.card J : ℝ) ≤ N := by exact_mod_cast hJN
    have h4 : (Fintype.card J : ℝ) * (b / S) ≤ N * (b * (2 / Vm)) := by gcongr
    have h5 : (b * N * (2 / Vm) + C₁) * P.δ ≤ A := by rw [hA, hb]; exact le_max_right _ _
    calc _ ≤ b * N * (2 / Vm) + C₁ := by linarith
      _ = (b * N * (2 / Vm) + C₁) * P.δ * P.δ⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  -- the Hölder constants
  have hHol : ∀ j o, ∀ ξ ∈ ((𝒜 j).pair o).D, ∀ ζ ∈ ((𝒜 j).pair o).D,
      |e j (T.xf P.sf (ℓ j).toStdGraph (X j o ξ)) - e j (T.xf P.sf (ℓ j).toStdGraph (X j o ζ))| ≤
        H * ‖T.xf P.sf ((𝒜 j).pair o).toStdGraph ξ -
          T.xf P.sf ((𝒜 j).pair o).toStdGraph ζ‖ ^ P.γ := fun j o ξ hξ ζ hζ => by
    obtain ⟨x1, -, x3⟩ := hX j o ξ hξ
    obtain ⟨y1, -, -⟩ := hX j o ζ hζ
    have x4 := x3 ζ hζ
    obtain ⟨b1, b2, b3, b4, b5⟩ := hxf j _ x1
    obtain ⟨c1, c2, c3, c4, c5⟩ := hxf j _ y1
    have g1 := (hpre j).xf_mem hT x1
    have g2 := (hpre j).xf_mem hT y1
    have hsh := (srcPt_holder hs.le hd hn b2 c2 b3 c3).trans
      (mul_le_mul_of_nonneg_right (hK i) (Real.sqrt_nonneg _))
    have k1 := srcE_holder (g := g) (x := T.srcPt P.sf d i n (capVel P.sf (R j) (X j o ξ)))
      (y := T.srcPt P.sf d i n (capVel P.sf (R j) (X j o ζ))) hL hn (hRe j) b2 c2
      (hgb _ (b1 ▸ g1)) (hgb _ (c1 ▸ g2)) (hgl _ (b1 ▸ g1) _ (c1 ▸ g2)) hsh
      (hc0.le.trans (hinn j _ x1)) (hc0.le.trans (hinn j _ y1)) b4 c4
    obtain ⟨t, ht⟩ : ∃ t, t = ‖T.xf P.sf ((𝒜 j).pair o).toStdGraph ξ -
      T.xf P.sf ((𝒜 j).pair o).toStdGraph ζ‖ := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
    obtain ⟨u, hu⟩ : ∃ u, u =
      ‖capVel P.sf (R j) (X j o ξ) - capVel P.sf (R j) (X j o ζ)‖ := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu ▸ norm_nonneg _
    have hu1 : u ≤ 1 := by
      have := norm_sub_le_norm_sub_add_norm_sub (capVel P.sf (R j) (X j o ξ)) (R j e3)
        (capVel P.sf (R j) (X j o ζ))
      rw [← hu, norm_sub_rev (R j e3)] at this
      linarith
    have hut : u ≤ P.sf⁻¹ * K₂ * t := by
      have hlt : ∀ ξ ∈ (ℓ j).D, ‖ξ‖ < P.sf := fun ξ hξ => by
        rw [hℓD, ← hDj] at hξ; exact hξ.1
      have m1 : (ℓ j).pos (X j o ξ) - (ℓ j).pos (X j o ζ) =
          P.sf • (capVel P.sf (R j) (X j o ξ) - capVel P.sf (R j) (X j o ζ)) := by
        rw [capVel_eq (z := z) (D := D j) (hlt _ x1), capVel_eq (z := z) (D := D j) (hlt _ y1),
          ← hℓj]
        exact Cap.pos_sub (hlt _ y1) (hlt _ x1)
      rw [m1, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← hu] at x4
      have m2 := (hchart P _ rfl rfl rfl hT (a2 j o) ξ hξ ζ hζ).2.1
      rw [← ht, inv_mul_le_iff₀ (by linarith)] at m2
      have m3 := ((a2 j o).std.isGen.graph.C2bound P.a_pos hξ hζ).2.2
      have m4 : P.sf * u ≤ K₂ * t := by
        refine x4.trans (m3.trans ?_)
        rw [hK₂, mul_assoc]
        exact mul_le_mul_of_nonneg_left m2 (by linarith)
      rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hs]
      linarith
    have k2 : √u ≤ (P.sf⁻¹ * K₂) ^ P.γ * t ^ P.γ := by
      rw [← Real.mul_rpow (by positivity) ht0, Real.sqrt_eq_rpow]
      rcases hu0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num)]; positivity
      · exact (Real.rpow_le_rpow_of_exponent_ge h0 hu1 hγ2.le).trans
          (Real.rpow_le_rpow hu0 hut hγ.le)
    rw [he, b1, c1, ← ht]
    refine k1.trans ?_
    change (K + 6) * √‖capVel P.sf (R j) (X j o ξ) - capVel P.sf (R j) (X j o ζ)‖ ≤ _
    rw [← hu]
    calc (K + 6) * √u ≤ (K + 6) * ((P.sf⁻¹ * K₂) ^ P.γ * t ^ P.γ) := by gcongr
      _ = (K + 6) * (P.sf⁻¹ * K₂) ^ P.γ * t ^ P.γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hH ▸ le_max_right _ _) (Real.rpow_nonneg ht0 _)
  obtain ⟨m, hm0, hν⟩ := mem_cls_of_first hT hev hk₀ hC₀ hB hN hCR hreg hq0 hq1 hpre
    (fun j => by
      have := (hpiece j).2.1
      rw [← hℓj]; exact this) a1 a2 a3
    (X := X) (fun j o ζ hζ => ⟨(hX j o ζ hζ).1, (hX j o ζ hζ).2.1⟩) hem
    hA1 hH1 hε0 hε1 hWs hbd hHol hr'
  refine ⟨2 * L * (P.sf ^ 2)⁻¹ * S * m, by positivity, _, hν, fun f hf => ?_⟩
  -- the integrals
  have hFm : Measurable (T.srcPt P.sf d i n) := T.measurable_srcPt_snd P.sf d i n
  have hI : ∀ j, ENNReal.ofReal (volume.real (D j)) * ∫⁻ x, f x ∂(T.flatW P (ℓ j) fun ξ =>
      e j (T.xf P.sf (ℓ j).toStdGraph ξ)) = ENNReal.ofReal (P.sf ^ 2 * (2 * L)⁻¹) *
        ∫⁻ p in Q j, f (T.srcPt P.sf d i n p) *
          ENNReal.ofReal (g (T.srcPt P.sf d i n p) * ⟪n, p⟫) ∂area := fun j => by
    have h1 := lintegral_piece (hQo j)
      (fun p hp hp1 => by linarith [hQ1 j p hp hp1]) (hDj j) (hℓj j) (hpre j) hFm
      (fun ξ hξ => (hxf j ξ (by rw [hℓD]; exact hξ)).1) (hem j) hf
    have h2 := lintegral_srcE hgm hFm (fun _ => rfl) (n := n) (v := R j e3) hL0
      (hQo j).measurableSet (fun p hp hp1 => by linarith [hQ1 j p hp hp1]) hf P.sf
    rw [h1, ← h2, he]
  have hset : ∫⁻ p in T.srcDir d i n, f (T.srcPt P.sf d i n p) *
      ENNReal.ofReal (g (T.srcPt P.sf d i n p) * ⟪n, p⟫) ∂area =
      ∫⁻ p in {p | T.srcCos d i < ⟪n, p⟫}, f (T.srcPt P.sf d i n p) *
        ENNReal.ofReal (g (T.srcPt P.sf d i n p) * ⟪n, p⟫) ∂area := by
    refine setLIntegral_congr ?_
    filter_upwards [ae_area] with p hp
    exact T.mem_srcDir_iff hd hn hp
  have hfm : Measurable fun p => f (T.srcPt P.sf d i n p) *
      ENNReal.ofReal (g (T.srcPt P.sf d i n p) * ⟪n, p⟫) :=
    (hf.comp hFm).mul (((hgm.comp hFm).mul (by fun_prop)).ennreal_ofReal)
  rw [hset, hsplit _ hfm, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure, tsum_fintype,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc1 : 2 * L * (P.sf ^ 2)⁻¹ * S * m * m⁻¹ = 2 * L * (P.sf ^ 2)⁻¹ * S := by field_simp
  have hc2 : 2 * L * (P.sf ^ 2)⁻¹ * S * q j = 2 * L * (P.sf ^ 2)⁻¹ * volume.real (D j) := by
    rw [hq]; field_simp
  have hc3 : 2 * L * (P.sf ^ 2)⁻¹ * (P.sf ^ 2 * (2 * L)⁻¹) = 1 := by field_simp
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hc1,
    hc2, ENNReal.ofReal_mul (by positivity), mul_assoc, hI j, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), hc3, ENNReal.ofReal_one, one_mul]

end Table

end Billiard3D
