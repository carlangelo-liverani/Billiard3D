module

public import Billiard3D.Equidistribution.LinkTools
public import Billiard3D.FirstEncounter.FirstTent

/-!
# The density of the image under the partner map (Paper `app:E`, "Back to the piece")

The image `q'` of the measure `g ∘ Y_t` is compared with `g ∘ Y_0` by the averages on the small discs: both are
equicontinuous, and the partner map is uniformly close to `Y_0⁻¹ ∘ Y_t` (`push_le`).
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

variable {P : Params} {ℓ ℓt ℓo : StdPair}

/-- The measure of a slightly larger disc. -/
lemma Params.IsStdPair.chartMeas_ball_add_le (h : P.IsStdPair ℓ)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {r : ℝ} (hr : 0 < r) (hrD : ball 0 r ⊆ ℓ.D) {y : E2}
    {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hεs : ε ≤ s) (hy : ball y (s + ε) ⊆ ℓ.D) :
    0 < ℓ.chartMeas.real (ball y s) ∧ ℓ.chartMeas.real (ball y (s + ε)) ≤
      (1 + 12 * P.δ ^ 2 / r ^ 2 * (ε / s)) * ℓ.chartMeas.real (ball y s) := by
  have hg := h.toIsGenStdPair
  have hπ := Real.pi_pos
  have hδ0 := P.δ_pos
  obtain ⟨d1, d2⟩ := h.density_bounds hδ
  have hsub : ball y s ⊆ ball y (s + ε) := ball_subset_ball (by linarith)
  have hi : IntegrableOn ℓ.ρ (ball y (s + ε)) := hg.integrableOn_ρ.mono_set hy
  have e1 : ∀ t, ball y t ⊆ ℓ.D → ℓ.chartMeas.real (ball y t) = ∫ ξ in ball y t, ℓ.ρ ξ := by
    intro t ht
    rw [measureReal_def, hg.chartMeas_eq measurableSet_ball ht, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_ball fun ξ hξ => (hg.ρ_pos ξ (ht hξ)).le
  rw [e1 _ hy, e1 _ (hsub.trans hy)]
  have k1 : (2 * Real.pi * P.δ ^ 2)⁻¹ * (Real.pi * s ^ 2) ≤ ∫ ξ in ball y s, ℓ.ρ ξ := by
    have := setIntegral_mono_on (μ := volume) (s := ball y s)
      (f := fun _ => (2 * Real.pi * P.δ ^ 2)⁻¹) (integrableOn_const measure_ball_lt_top.ne)
      (hi.mono_set hsub) measurableSet_ball fun ξ hξ => d1 ξ (hy (hsub hξ))
    rwa [setIntegral_const, smul_eq_mul, volume_real_ball y hs, mul_comm] at this
  have hA : volume.real (ball y (s + ε) \ ball y s) ≤ Real.pi * (3 * (s * ε)) := by
    rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
      volume_real_ball y (by linarith), volume_real_ball y hs, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    nlinarith
  have hfin : volume (ball y (s + ε) \ ball y s) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have k2 : ∫ ξ in ball y (s + ε) \ ball y s, ℓ.ρ ξ ≤
      2 / (Real.pi * r ^ 2) * (Real.pi * (3 * (s * ε))) := by
    have := setIntegral_mono_on (μ := volume) (s := ball y (s + ε) \ ball y s)
      (g := fun _ => 2 / (Real.pi * r ^ 2)) (hi.mono_set sdiff_subset) (integrableOn_const hfin)
      (measurableSet_ball.diff measurableSet_ball) fun ξ hξ => d2 0 r hr hrD ξ (hy hξ.1)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  have k3 : ∫ ξ in ball y (s + ε), ℓ.ρ ξ =
      (∫ ξ in ball y s, ℓ.ρ ξ) + ∫ ξ in ball y (s + ε) \ ball y s, ℓ.ρ ξ := by
    rw [← setIntegral_union disjoint_sdiff_right (measurableSet_ball.diff measurableSet_ball)
      (hi.mono_set hsub) (hi.mono_set sdiff_subset), union_sdiff_cancel hsub]
  refine ⟨lt_of_lt_of_le (by positivity) k1, ?_⟩
  rw [k3, add_mul, one_mul]
  refine add_le_add le_rfl (k2.trans ?_)
  calc 2 / (Real.pi * r ^ 2) * (Real.pi * (3 * (s * ε))) = 12 * P.δ ^ 2 / r ^ 2 * (ε / s) *
        ((2 * Real.pi * P.δ ^ 2)⁻¹ * (Real.pi * s ^ 2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by positivity)

/-- **Paper `eq:rot-push`** The image of the measure `g ∘ Y_t` under the partner map has a density at most `g ∘ Y_0`, up to a
small error. -/
theorem push_le (h : P.IsGenStdPair ℓ) (ht : P.IsGenStdPair ℓt) (ho : P.IsStdPair ℓo)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {Y Yo V : E2 → E2} {m mo r : ℝ} (hr : 0 < r)
    (hLt : ℓ.Link ℓt Y m) (hLo : ℓ.Link ℓo Yo mo) (hD : ball 0 r ⊆ ℓo.D)
    (hYo : ∀ ζ ∈ ℓo.D, ∀ ζ' ∈ ℓo.D, ‖Yo ζ - Yo ζ'‖ ≤ ‖ζ - ζ'‖) {g q' : E2 → ℝ} {H N : ℝ} (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hg : ∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1)
    (hgH : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖) (hgt : ∀ ξ ∈ ℓ.D, ξ ∉ Y '' ℓt.D → g ξ = 0)
    (hgo : ∀ ξ ∈ ℓ.D, ξ ∉ Yo '' ℓo.D → g ξ = 0)
    (hq' : ∀ y ∈ ℓo.D, ∀ y₂ ∈ ℓo.D, |q' y - q' y₂| ≤ N * ‖y - y₂‖ ^ P.γ)
    (hpush : ∀ A : Set E2, MeasurableSet A → ∫⁻ ζ in {ζ ∈ ℓt.D | V ζ ∈ A},
      ENNReal.ofReal (g (Y ζ)) ∂ℓt.chartMeas = ∫⁻ y in A, ENNReal.ofReal (q' y) ∂ℓo.chartMeas)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hεs : ε ≤ s)
    (hV : ∀ ζ ∈ ℓt.D, 0 < g (Y ζ) → ∃ ζ₀ ∈ ℓo.D, Yo ζ₀ = Y ζ ∧ ‖V ζ - ζ₀‖ ≤ ε)
    {y : E2} (hy : ball y (2 * s) ⊆ ℓo.D) :
    m * q' y ≤ mo * g (Yo y) + (N * s ^ P.γ + 2 * H * s +
      (1 + 2 * H * s) * (12 * P.δ ^ 2 / r ^ 2 * (ε / s))) := by
  have hog := ho.toIsGenStdPair
  have hm0 := hLt.pos
  have hmo0 := hLo.pos
  have hm1 := hLt.le_one h ht
  have hmo1 := hLo.le_one h hog
  have hyD : y ∈ ℓo.D := hy (mem_ball_self (by linarith))
  have hsε : ball y (s + ε) ⊆ ℓo.D := (ball_subset_ball (by linarith)).trans hy
  have hsD : ball y s ⊆ ℓo.D := (ball_subset_ball (by linarith)).trans hsε
  obtain ⟨M1, M2⟩ := ho.chartMeas_ball_add_le hδ hr hD hs hε hεs hsε
  obtain ⟨a, ha⟩ : ∃ a, a = q' y - N * s ^ P.γ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = g (Yo y) + 2 * H * s := ⟨_, rfl⟩
  have hgy := hg _ (hLo.maps hyD)
  have hb0 : 0 ≤ b := by rw [hb]; have := hgy.1; positivity
  have hfin : ∀ A, ℓo.chartMeas A ≠ ∞ := fun A => ne_top_of_le_ne_top
    (by rw [hog.chartMeas_univ]; exact ENNReal.one_ne_top) (measure_mono (subset_univ A))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E2 → ℝ≥0∞, Φ = fun ξ =>
    (Yo '' ball y (s + ε)).indicator (fun ξ => ENNReal.ofReal (g ξ)) ξ := ⟨_, rfl⟩
  have hΦ0 : ∀ ξ, g ξ = 0 → Φ ξ = 0 := fun ξ h0 => by
    rw [hΦ]
    show (Yo '' ball y (s + ε)).indicator (fun ξ => ENNReal.ofReal (g ξ)) ξ = 0
    rw [indicator_apply_eq_zero]
    intro _; rw [h0, ENNReal.ofReal_zero]
  -- the lower bound of the image
  have k1 : ENNReal.ofReal a * ℓo.chartMeas (ball y s) ≤
      ∫⁻ y in ball y s, ENNReal.ofReal (q' y) ∂ℓo.chartMeas := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal ?_
    have k := (abs_le.1 (hq' y hyD z (hsD hz))).2
    have k' : ‖y - z‖ ^ P.γ ≤ s ^ P.γ := by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ P.γ_pos.le
      rw [norm_sub_rev]; exact (mem_ball_iff_norm.1 hz).le
    have := mul_le_mul_of_nonneg_left k' hN
    rw [ha]; linarith
  -- the points whose partners are in the disc
  have k2 : ∫⁻ ζ in {ζ ∈ ℓt.D | V ζ ∈ ball y s}, ENNReal.ofReal (g (Y ζ)) ∂ℓt.chartMeas ≤
      ∫⁻ ζ, Φ (Y ζ) ∂ℓt.chartMeas := by
    have hDt := ht.graph.isOpen
    have hgc : ContinuousOn g ℓ.D := (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal H)
      fun ξ hξ ζ hζ => by
        rw [Real.coe_toNNReal _ hH, Real.dist_eq, dist_eq_norm]; exact hgH ξ hξ ζ hζ).continuousOn
    have hO : IsOpen (ℓt.D ∩ Y ⁻¹' (Yo '' ball y (s + ε))) :=
      hLt.cont.isOpen_inter_preimage hDt (hLo.opn _ hsε isOpen_ball)
    have hm : AEMeasurable (fun ζ => Φ (Y ζ)) ℓt.chartMeas := by
      have h1 : AEMeasurable (fun ζ => ENNReal.ofReal (g (Y ζ))) ℓt.chartMeas :=
        (((hgc.comp hLt.cont hLt.maps).aemeasurable hDt.measurableSet).mono_ac
          StdPair.chartMeas_ac).ennreal_ofReal
      refine (h1.indicator hO.measurableSet).congr ?_
      filter_upwards [ht.ae_chartMeas] with ζ hζ
      rw [hΦ]
      by_cases h2 : Y ζ ∈ Yo '' ball y (s + ε)
      · rw [indicator_of_mem (show ζ ∈ ℓt.D ∩ Y ⁻¹' (Yo '' ball y (s + ε)) from ⟨hζ, h2⟩)]
        exact (indicator_of_mem h2 fun ξ => ENNReal.ofReal (g ξ)).symm
      · rw [indicator_of_notMem (show ζ ∉ ℓt.D ∩ Y ⁻¹' (Yo '' ball y (s + ε)) from fun h3 => h2 h3.2)]
        exact (indicator_of_notMem h2 fun ξ => ENNReal.ofReal (g ξ)).symm
    refine (setLIntegral_mono_ae hm.restrict (ae_of_all _ ?_)).trans (setLIntegral_le_lintegral _ _)
    rintro ζ ⟨hζ, hVζ⟩
    by_cases h0 : 0 < g (Y ζ)
    · obtain ⟨ζ₀, -, e, hd⟩ := hV ζ hζ h0
      have hmem : Y ζ ∈ Yo '' ball y (s + ε) := by
        refine ⟨ζ₀, ?_, e⟩
        rw [mem_ball_iff_norm] at hVζ ⊢
        have := norm_sub_le_norm_sub_add_norm_sub ζ₀ (V ζ) y
        rw [norm_sub_rev (V ζ) ζ₀] at hd
        linarith
      rw [hΦ]
      exact (indicator_of_mem hmem fun ξ => ENNReal.ofReal (g ξ)).symm.le
    · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)]; exact zero_le
  have k3 : ENNReal.ofReal m * ∫⁻ ζ, Φ (Y ζ) ∂ℓt.chartMeas =
      ENNReal.ofReal mo * ∫⁻ ζ, Φ (Yo ζ) ∂ℓo.chartMeas := by
    rw [hLt.lintegral h ht fun ξ hξ hn => hΦ0 ξ (hgt ξ hξ hn),
      hLo.lintegral h hog fun ξ hξ hn => hΦ0 ξ (hgo ξ hξ hn)]
  have k4 : ∫⁻ ζ, Φ (Yo ζ) ∂ℓo.chartMeas ≤ ENNReal.ofReal b * ℓo.chartMeas (ball y (s + ε)) := by
    rw [← setLIntegral_const, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono_ae ?_
    filter_upwards [hog.ae_chartMeas] with z hz
    by_cases hzb : z ∈ ball y (s + ε)
    · rw [indicator_of_mem hzb, hΦ]
      refine (indicator_le_self' (fun _ _ => zero_le) _).trans (ENNReal.ofReal_le_ofReal ?_)
      have k := (abs_le.1 (hgH _ (hLo.maps hz) _ (hLo.maps hyD))).2
      have k' := (hYo z hz y hyD).trans (mem_ball_iff_norm.1 hzb).le
      have := mul_le_mul_of_nonneg_left k' hH
      have := mul_le_mul_of_nonneg_left hεs hH
      rw [hb]; linarith
    · rw [indicator_of_notMem hzb, hΦ]
      refine le_of_eq (indicator_of_notMem ?_ _)
      rintro ⟨z', hz', e⟩
      exact hzb (hLo.inj (hsε hz') hz e ▸ hz')
  have k5 : ENNReal.ofReal m * (ENNReal.ofReal a * ℓo.chartMeas (ball y s)) ≤
      ENNReal.ofReal mo * (ENNReal.ofReal b * ℓo.chartMeas (ball y (s + ε))) := by
    refine (mul_le_mul_right (k1.trans ((hpush _ measurableSet_ball).symm.le.trans k2)) _).trans ?_
    rw [k3]
    exact mul_le_mul_right k4 _
  have k6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))) k5
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hm0.le, ENNReal.toReal_ofReal hmo0.le, ENNReal.toReal_ofReal hb0,
    ← measureReal_def, ← measureReal_def] at k6
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ℓo.chartMeas.real (ball y s) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 12 * P.δ ^ 2 / r ^ 2 * (ε / s) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  rw [← hμ] at M1 M2 k6
  rw [← hE] at M2 ⊢
  have k7 : m * a * μ ≤ mo * b * (1 + E) * μ := by
    calc m * a * μ ≤ m * ((ENNReal.ofReal a).toReal * μ) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ M1.le) hm0.le
          rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      _ ≤ _ := k6
      _ ≤ mo * (b * ((1 + E) * μ)) := by gcongr
      _ = _ := by ring
  have k8 := le_of_mul_le_mul_right k7 M1
  have hs0 := Real.rpow_nonneg hs.le P.γ
  have j1 : m * (N * s ^ P.γ) ≤ N * s ^ P.γ := mul_le_of_le_one_left (by positivity) hm1
  have j2 : mo * (2 * H * s) ≤ 2 * H * s := mul_le_of_le_one_left (by positivity) hmo1
  have j3 : mo * b * E ≤ (1 + 2 * H * s) * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    refine (mul_le_of_le_one_left hb0 hmo1).trans ?_
    rw [hb]; linarith [hgy.2]
  have j4 : m * a = m * q' y - m * (N * s ^ P.γ) := by rw [ha]; ring
  have j5 : mo * b * (1 + E) = mo * g (Yo y) + mo * (2 * H * s) + mo * b * E := by rw [hb]; ring
  rw [j4, j5] at k8
  linarith

end Billiard3D
