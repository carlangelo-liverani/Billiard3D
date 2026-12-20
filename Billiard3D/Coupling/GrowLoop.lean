module

public import Billiard3D.Coupling.GrowStep
public import Billiard3D.Coupling.GrowNum
public import Billiard3D.Coupling.Partners

/-!
# The induction in the proof of Paper `lem:grow`
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

lemma GrowInv.mono {ℓh : StdPair} {xh : E3 × E3} {B₀ : E3 →ₗ[ℝ] E3} {k : ℕ}
    {R e g V U R' e' g' V' : ℝ} (h : T.GrowInv P ℓh xh B₀ k R e g V U) (hR : R' ≤ R) (he : e ≤ e')
    (hg : g ≤ g') (hV : V ≤ V') : T.GrowInv P ℓh xh B₀ k R' e' g' V' U := by
  obtain ⟨ℓ', m, ξ', η, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨ℓ', m, ξ', η, u, h1, h2, h3, (Metric.ball_subset_ball hR).trans h4, h5, h6, h7, h8, h9,
    h10.trans he, h11.trans hg, fun ζ hζ hζe i hi => (h12 ζ hζ hζe i hi).trans hV⟩

lemma opN_add_le (A B : E3 →ₗ[ℝ] E3) : opN (A - B) ≤ opN A + opN B := by
  unfold opN
  rw [map_sub]; exact norm_sub_le _ _

/-- The curvature carried by a free flight of duration `|u| ≤ s_♭/2` is at most `2s_♭⁻¹`. -/
lemma IsPair.opN_Uop_le (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPair P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D)
    {u : ℝ} (hu : |u| ≤ P.sf / 2) : opN (Uop u (T.Bf P.sf ℓ.toStdGraph ξ)) ≤ 2 * P.sf⁻¹ := by
  have hs := P.sf_pos
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have h2 : P.sf / 2 ≤ P.sf + u := by linarith [(abs_le.1 hu).1]
  have h3 : 0 < P.sf + u := by linarith
  have e := (Uop_Uop_sub (hw.isUnit hs.le) (hw.isUnit h3.le)).2
  rw [add_sub_cancel_left] at e
  rw [(hw.flat hs).2, e]
  have h4 : (P.sf + u)⁻¹ ≤ 2 * P.sf⁻¹ := by
    rw [show 2 * P.sf⁻¹ = (P.sf / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by linarith) h2
  exact (ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 h3).le
    (norm_Uop_flat_le hw.nonneg h3)).trans h4

/-- The choice of `ε` in `exists_grow_loop`. -/
lemma exists_eps {C d₀ a b R₀ d d₁ s : ℝ} (hd₀ : 0 < d₀) (ha : 0 < a) (hb : 0 < b) (hR₀ : 0 < R₀)
    (hd : 0 < d) (hd₁ : 0 < d₁) (hs : 0 < s) : ∃ ε > 0, ε ≤ 1 ∧ 2 * ε ≤ d₀ ∧ C * (8 * ε) ≤ a ∧
      C * (2 * ε) ≤ b ∧ ε ≤ R₀ ∧ ε ≤ d ∧ ε ≤ d₁ ∧ C * ε ≤ 1 ∧ ε ≤ s := by
  have hev : ∀ (a : ℝ) {b : ℝ}, 0 < b → ∀ᶠ ε : ℝ in 𝓝[>] 0, a * ε ≤ b := fun a b hb => by
    have : Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝 (a * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact this.eventually_le_const hb
  have e0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩⟩ :=
    (((((((((e0.and (hev 1 one_pos)).and (hev 2 hd₀)).and (hev (C * 8) ha)).and
      (hev (C * 2) hb)).and (hev 1 hR₀)).and (hev 1 hd)).and (hev 1 hd₁)).and
      (hev C one_pos)).and (hev 1 hs)).exists
  rw [one_mul] at e1 e5 e6 e7 e9
  exact ⟨ε, e0, e1, e2, by linarith, by linarith, e5, e6, e7, e8, e9⟩

set_option maxHeartbeats 1000000 in
/-- **The induction in the proof of Paper `lem:grow`**, with `L = r/c = r^{1-β}`. The constants `M, A₀,
V` do not depend on `A ≥ A₀` (`C_G` in the paper). -/
theorem exists_grow_loop (hT : T.Adm P) : ∃ M A₀ V, 1 ≤ M ∧ 1 ≤ A₀ ∧ 1 ≤ V ∧ ∀ κ > 0, ∃ ε > 0,
    ∀ (A r c L : ℝ), A₀ ≤ A → 0 < r → 0 < c → L = r / c → r ≤ ε → c ≤ ε → A * L ≤ ε →
    M * r / c ^ 3 ≤ ε → (M * L) ^ P.γ / c ≤ ε → (M * L) ^ P.γ ≤ ε →
    ∀ (N : ℕ) (ℓh₁ ℓh₂ : StdPair) (ζ ζ₂ : E2), T.IsPair P ℓh₁ → T.IsPair P ℓh₂ → ζ ∈ ℓh₁.D →
      ‖T.xf P.sf ℓh₁.toStdGraph ζ - T.xf P.sf ℓh₂.toStdGraph ζ₂‖ ≤ 2 * r →
      Metric.ball ζ₂ (A * L) ⊆ ℓh₂.D →
      (∀ k < N, T.NiceNear P c (A * L) ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ))) →
      ∃ R, T.GrowInv P ℓh₂ (T.xf P.sf ℓh₁.toStdGraph ζ) (T.Bf P.sf ℓh₁.toStdGraph ζ) N R (M * r)
        (3 * P.sf⁻¹ * (1 + 1 / 2 * P.τmin * P.a)⁻¹ ^ N + κ) (V * L) (V * L) := by
  obtain ⟨C, R₀, W, d₁, Cf, hC, hR₀, hW, hd₁, hCf, -, hstep⟩ := exists_grow_step hT
  obtain ⟨Ce, d₀, hCe, hd₀, hpe⟩ := partner_exists T P.toTableConst P.a_pos P.b_pos P.Z_pos P.γ_pos
  have hs := P.sf_pos
  have hδ := P.δ_pos
  have hγ := P.γ_pos
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + 1 / 2 * P.τmin * P.a)⁻¹ := ⟨_, rfl⟩
  rw [← hl] at hstep ⊢
  have hta : 0 < 1 / 2 * P.τmin * P.a := by have := P.τmin_pos; have := P.a_pos; positivity
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l < 1 := by rw [hl]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have h1l : 0 < 1 - l := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (1 + l) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  have hm1 : m < 1 := by linarith
  have h1m : 0 < 1 - m := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 3 * P.sf⁻¹ := ⟨_, rfl⟩
  rw [← hG]
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = C * G / ((1 - l) * ((1 + l) / 2)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD, ← hm]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Ce * Real.exp D := ⟨_, rfl⟩
  have hM2 : 2 * Ce ≤ M := by
    rw [hM]; exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp hD0)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * M / (1 - m) := ⟨_, rfl⟩
  have hQe : Q * (1 - m) = C * M := by rw [hQ]; field_simp
  have hCM : M ≤ C * M := le_mul_of_one_le_left (by linarith) hC
  have hQM : C * M ≤ Q := by
    rw [hQ, le_div_iff₀ h1m]; exact mul_le_of_le_one_right (by linarith) (by linarith)
  have hQ1 : 2 ≤ Q := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = W * M / (1 - m) := ⟨_, rfl⟩
  have hVe : V * (1 - m) = W * M := by rw [hV]; field_simp
  have hV0 : 0 ≤ V := by rw [hV]; have : 0 < M := by linarith
                         positivity
  have hCfQ : Q ≤ Cf * Q := le_mul_of_one_le_left (by linarith) hCf
  refine ⟨M, 4 * (Cf * Q), Q + V, by linarith, by linarith, by linarith, fun κ₀ hκ₀ => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min κ₀ ((1 - l) / (4 * C)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ lt_min hκ₀ (by positivity)
  have hκ1 : κ ≤ κ₀ := hκ ▸ min_le_left _ _
  have hκ2 : C * κ ≤ (1 - l) / 4 := by
    have : κ ≤ (1 - l) / (4 * C) := hκ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨ε, hε0, ε1, ε2, ε3, ε4, ε5, ε6, ε7, ε8, ε9⟩ := exists_eps (C := C) hd₀ h1l
    (mul_pos h1l hκ0) hR₀ (by linarith : 0 < P.δ / 4) hd₁ (half_pos hs)
  refine ⟨ε, hε0, ?_⟩
  intro A r c L hA hr hc hL hrε hcε hALε hs1 hs2 hs3 N ℓh₁ ℓh₂ ζ ζ₂ h₁ h₂ hζ hclose hball hnice
  have hM0 : 0 < M := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hrL : r ≤ L := by rw [hL, le_div_iff₀ hc]; exact mul_le_of_le_one_right hr.le (by linarith)
  have hQL : 0 < Q * L := by positivity
  have hQA : 4 * (Cf * (Q * L)) ≤ A * L := by
    have := mul_le_mul_of_nonneg_right hA hL0.le
    linarith
  have hQCf : Q * L ≤ Cf * (Q * L) := le_mul_of_one_le_left hQL.le hCf
  have hCML : C * (M * L) ≤ Q * L := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hQM hL0.le
  have hML : M * L ≤ Q * L := mul_le_mul_of_nonneg_right (hCM.trans hQM) hL0.le
  have hMr : M * r ≤ Q * L := (mul_le_mul_of_nonneg_left hrL hM0.le).trans hML
  have hCr : 2 * Ce * r ≤ M * r := mul_le_mul_of_nonneg_right hM2 hr.le
  have hMrc : C * (M * r) ≤ c ^ 3 := by
    rw [div_le_iff₀ (by positivity)] at hs1
    have h1 := mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ C)
    have h2 := mul_le_mul_of_nonneg_right ε8 (by positivity : 0 ≤ c ^ 3)
    linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k = 2 * Ce * r * Real.exp (D * (1 - l ^ k)) * m ^ k :=
    ⟨_, fun _ => rfl⟩
  have heM : ∀ k, e k ≤ M * r * m ^ k := fun k => by
    rw [he, hM]
    have h1 : Real.exp (D * (1 - l ^ k)) ≤ Real.exp D := by
      refine Real.exp_le_exp.2 (mul_le_of_le_one_right hD0 ?_)
      linarith [pow_pos hl0 k]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Ce * r)
    refine mul_le_mul_of_nonneg_right (h2.trans (le_of_eq (by ring))) (by positivity)
  have hmk : ∀ k, m ^ k ≤ 1 := fun k => pow_le_one₀ hm0.le hm1.le
  have heM' : ∀ k, e k ≤ M * r := fun k =>
    (heM k).trans (mul_le_of_le_one_right (by positivity) (hmk k))
  have hec : ∀ k, e k / c ≤ M * L * m ^ k := fun k => by
    rw [hL, div_le_iff₀ hc]
    refine (heM k).trans (le_of_eq ?_)
    field_simp
  have hec' : ∀ k, C * (e k / c) ≤ Q * L := fun k =>
    (mul_le_mul_of_nonneg_left ((hec k).trans (mul_le_of_le_one_right (by positivity) (hmk k)))
      (by linarith)).trans hCML
  -- the induction
  have key : ∀ k ≤ N, T.GrowInv P ℓh₂ (T.xf P.sf ℓh₁.toStdGraph ζ) (T.Bf P.sf ℓh₁.toStdGraph ζ) k
      (2 * (Q * L) + Q * L * m ^ k) (e k) (G * l ^ k + κ) (Q * L + V * L * (1 - m ^ k))
      (Q * L) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨ξ', u, h1, h2, h3, h4⟩ := hpe P ℓh₂ rfl rfl rfl rfl rfl hT h₂ _ ζ₂ (2 * r)
        (by linarith) (by linarith) hclose ((Metric.ball_subset_ball (by linarith)).trans hball)
      have hu : |u| ≤ Q * L := by linarith
      have hv : ‖(T.xf P.sf ℓh₁.toStdGraph ζ).2 - ℓh₂.vel ξ'‖ ≤ e 0 := by
        rw [he]; simp only [pow_zero, sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
      refine ⟨ℓh₂, ℓh₁, ξ', ζ, u, h₂, h₁, isAncestor_refl ℓh₂, ?_, h1, hu, hζ, rfl, .zero, hv, ?_,
          ?_⟩
      · refine (Metric.ball_subset_ball' ?_).trans hball
        rw [dist_eq_norm, pow_zero, mul_one]; linarith
      · refine (opN_add_le _ _).trans ?_
        have a1 := (h₁.B_section hT hζ).2.2.2.1
        have a2 := h₂.opN_Uop_le hT h1.mem h1.abs_le
        rw [pow_zero, mul_one, hG]; linarith
      · intro ζ₀ _ hζe i hi
        obtain rfl : i = 0 := by omega
        have hζe : T.xf P.sf ℓh₂.toStdGraph ζ₀ = T.xf P.sf ℓh₂.toStdGraph ξ' := hζe
        change ‖T.xf P.sf ℓh₂.toStdGraph ζ₀ - T.xf P.sf ℓh₁.toStdGraph ζ‖ ≤ _
        rw [hζe, pow_zero, sub_self, mul_zero, add_zero]
        exact h1.norm_sub_le hv ((heM' 0).trans hMr) hu
    | succ k ih =>
      intro hk
      have hmp := pow_pos hm0 k
      have hmk' := hmk k
      have q1 : Q * L * m ^ k ≤ Q * L := mul_le_of_le_one_right hQL.le hmk'
      have q2 : 0 < Q * L * m ^ k := by positivity
      have q3 : 0 ≤ V * L * (1 - m ^ k) := mul_nonneg (by positivity) (by linarith)
      have hR : Cf * (2 * (Q * L) + Q * L * m ^ k) + Q * L ≤ A * L := by
        have := mul_le_mul_of_nonneg_left q1 (by linarith : 0 ≤ Cf)
        linarith
      have hRε : 2 * (Q * L) + Q * L * m ^ k ≤ ε := by linarith
      have hMA : M * L ≤ ε := by linarith
      have st := hstep ℓh₂ _ _ k c (2 * (Q * L) + Q * L * m ^ k) (e k) (G * l ^ k + κ)
        (Q * L + V * L * (1 - m ^ k)) (Q * L) (e (k + 1)) (G * l ^ (k + 1) + κ) (A * L) h₂
        (ih (by omega)) (hnice k (by omega)) hc hR
        ((mul_le_mul_of_nonneg_left (heM' k) (by linarith)).trans hMrc)
        (by linarith [hec' k]) (by linarith) (by linarith) (by linarith [hec' k]) (hec' k)
        ((heM' k).trans hMr) ((heM' (k + 1)).trans hMr) (by linarith) ?_
      · refine st.mono ?_ le_rfl le_rfl ?_
        · have a1 := mul_le_mul_of_nonneg_left (hec k) (by linarith : 0 ≤ C)
          have a2 : Q * L * m ^ (k + 1) = Q * L * m ^ k - C * (M * L * m ^ k) := by
            have : C * (M * L * m ^ k) = Q * (1 - m) * (L * m ^ k) := by rw [hQe]; ring
            rw [this]; ring
          linarith
        · have a1 := mul_le_mul_of_nonneg_left (hec k) (by linarith : 0 ≤ W)
          have a2 : V * L * (1 - m ^ (k + 1)) = V * L * (1 - m ^ k) + W * (M * L * m ^ k) := by
            have : W * (M * L * m ^ k) = V * (1 - m) * (L * m ^ k) := by rw [hVe]; ring
            rw [this]; ring
          linarith
      · intro e' g' he0 hee hgg
        have hx0 : 0 ≤ e' / c := by positivity
        have hxM : e' / c ≤ M * L := by
          refine (div_le_div_of_nonneg_right hee hc.le).trans ((hec k).trans ?_)
          exact mul_le_of_le_one_right (by positivity) hmk'
        have hxγ : (e' / c) ^ P.γ ≤ (M * L) ^ P.γ := Real.rpow_le_rpow hx0 hxM hγ.le
        have hX : (e' / c) ^ P.γ / c + e' / c ^ 3 ≤ 2 * ε := by
          have a1 := (div_le_div_of_nonneg_right hxγ hc.le).trans hs2
          have a2 := (div_le_div_of_nonneg_right (hee.trans (heM' k))
            (by positivity : 0 ≤ c ^ 3)).trans hs1
          linarith
        have hXe : (e' / c) ^ (1 + P.γ) + e' ^ 2 / c ^ 3 =
            ((e' / c) ^ P.γ / c + e' / c ^ 3) * e' := by
          rw [Real.rpow_add_of_nonneg hx0 zero_le_one hγ.le, Real.rpow_one]
          field_simp
        rw [he, hm]
        rw [he, hm] at hee
        refine gap_step (κ := κ) (Y := e' / c + (e' / c) ^ P.γ)
          (X := (e' / c) ^ P.γ / c + e' / c ^ 3) hl0 hl1 (by linarith) hD he0 hgg hee
          (le_of_eq ?_) ?_ le_rfl ?_
        · rw [← hXe]; ring
        · have := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ C)
          linarith
        · refine (mul_le_mul_of_nonneg_left ?_ (by linarith)).trans ε4
          linarith
  have hmN := pow_pos hm0 N
  obtain ⟨ℓ', m', ξ', η, u, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (key N le_rfl).mono le_rfl (heM' N) (by linarith : G * l ^ N + κ ≤ G * l ^ N + κ₀)
      (by nlinarith [mul_nonneg (mul_nonneg hV0 hL0.le) hmN.le] :
        Q * L + V * L * (1 - m ^ N) ≤ (Q + V) * L)
  exact ⟨_, ℓ', m', ξ', η, u, h1, h2, h3, h4, h5, h6.trans (by nlinarith [mul_nonneg hV0 hL0.le]),
      h7⟩

end Table

end Billiard3D
