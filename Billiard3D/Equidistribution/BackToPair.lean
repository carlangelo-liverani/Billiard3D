module

public import Billiard3D.Equidistribution.RotatedCouples
public import Billiard3D.Equidistribution.PushBound
public import Billiard3D.FirstEncounter.First
public import Billiard3D.Equidistribution.FollowMass

/-!
# Back to the piece (Paper `lem:back`)

The couples of the moved piece and of the piece itself (`rotated_couples`) are followed for `n` collisions
(`exists_follow`, Paper `prop:persistence`); at the time zero the image of the density of the moved piece is
compared with the density of the piece (`push_le`).
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

lemma ek_zero (e : ℝ) : P.ek e 0 = e := by rw [Params.ek, pow_zero, one_mul]

/-- The mass on a moved piece, as a measure `wMeas` of the pair after the collision. -/
lemma Rotated.lintegral_eq (_hT : T.Adm P) {r K c₀ : ℝ} {ℓ ℓt : StdPair} {a : Fin T.k × (Fin 3 → ℤ)}
    {t : E3 × ℍ} {Y : E2 → E2} {m : ℝ} (hℓ : P.IsInitialPair ℓ) (h : T.Rotated P r K c₀ ℓ a t ℓt Y m)
    {g : E2 → ℝ} (hg : ∀ ξ ∈ ℓ.D, ξ ∉ Y '' ℓt.D → g ξ = 0)
    (f : E3 × E3 → ℝ≥0∞) :
    ∫⁻ ξ, f (T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ))) * ENNReal.ofReal (g ξ) ∂ℓ.chartMeas =
      ENNReal.ofReal m * ∫⁻ ζ, ENNReal.ofReal (g (Y ζ)) * f (T.xf P.sf ℓt.toStdGraph ζ) ∂ℓt.chartMeas := by
  have hG : P.IsGenStdPair (ℓ.moved t) := (hℓ.moved t).isStdPair.toIsGenStdPair
  have k := h.link.lintegral hG h.pair.std.isGen.toIsGenStdPair
    (Φ := fun ξ => f (T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ))) * ENNReal.ofReal (g ξ))
    fun ξ hξ hY => by rw [hg ξ hξ hY, ENNReal.ofReal_zero, mul_zero]
  refine Eq.trans k.symm ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h.pair.std.isGen.ae_chartMeas] with ζ hζ
  show f _ * ENNReal.ofReal (g (Y ζ)) = _
  rw [h.xf_eq ζ hζ, mul_comm]

/-- The numbers of the proof. -/
lemma eventually_rpow_le {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, e ^ p ≤ x := by
  have h1 : Tendsto (fun t : ℝ => t ^ p) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h1.eventually_le_const hx

lemma back_num₁ {β η₀ e₀ c₀ e₁ L ω : ℝ} (hη₀ : 0 < η₀) (he₀ : 0 < e₀) (hc₀ : 0 < c₀) (he₁ : 0 < e₁)
    (hβ : 0 < β) (hL0 : 0 < L) (hω : 0 < ω) : ∃ η > 0, η ≤ η₀ ∧ ∃ e > 0, e ≤ e₀ ∧ e ≤ c₀ ∧
      e ^ (2 * β) ≤ e₁ ∧ (η + e ^ β) * L ≤ ω / 2 := by
  obtain ⟨e, ⟨⟨⟨he3, he4⟩, he5⟩, he6⟩, he⟩ := (((((eventually_le_nhds he₀).filter_mono
    nhdsWithin_le_nhds).and ((eventually_le_nhds hc₀).filter_mono nhdsWithin_le_nhds)).and
    (eventually_rpow_le (by linarith : 0 < 2 * β) he₁)).and
    (eventually_rpow_le hβ (by positivity : 0 < ω / (4 * L)))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) |>.exists
  refine ⟨min η₀ (ω / (4 * L)), by positivity, min_le_left _ _, e, he, he3, he4, he5, ?_⟩
  calc (min η₀ (ω / (4 * L)) + e ^ β) * L ≤ (ω / (4 * L) + ω / (4 * L)) * L :=
        mul_le_mul_of_nonneg_right (add_le_add (min_le_right _ _) he6) hL0.le
    _ = ω / 2 := by field_simp; norm_num

lemma back_num₂ {γ N H ω r B : ℝ} (hγ : 0 < γ) (hN0 : 0 ≤ N) (hH : 0 ≤ H) (hω : 0 < ω) (hr : 0 < r)
    (hB0 : 0 < B) : ∃ s > 0, 2 * s ≤ r / 2 ∧ ∃ x > 0, x ≤ 1 ∧
      N * s ^ γ + 2 * H * s + (1 + 2 * H * s) * (B * (s * x / s)) ≤ ω / 2 := by
  have hsm : ∀ {A x : ℝ}, 0 ≤ A → 0 < x → ∀ᶠ s : ℝ in 𝓝[>] 0, A * s ≤ x := fun {A x} hA hx => by
    filter_upwards [(eventually_le_nhds (by positivity : 0 < x / (A + 1))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)), self_mem_nhdsWithin] with s h1 h2
    rw [le_div_iff₀ (by positivity)] at h1
    have : (0 : ℝ) < s := h2
    nlinarith
  obtain ⟨s, ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs⟩ := ((((eventually_rpow_le hγ
    (by positivity : 0 < ω / (8 * (N + 1)))).and (hsm (by positivity : 0 ≤ 2 * H)
      (by positivity : 0 < ω / 8))).and (hsm (by positivity : 0 ≤ 2 * H) one_pos)).and
      (hsm (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 < r / 2))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) |>.exists
  have hs : 0 < s := hs
  refine ⟨s, hs, hs4, min 1 (ω / (8 * B)), by positivity, min_le_left _ _, ?_⟩
  have hx2 : B * min 1 (ω / (8 * B)) ≤ ω / 8 := by
    calc B * min 1 (ω / (8 * B)) ≤ B * (ω / (8 * B)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le
      _ = ω / 8 := by field_simp
  rw [mul_div_cancel_left₀ _ hs.ne']
  have k1 : N * s ^ γ ≤ ω / 8 := by
    have := mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ N + 1)
    have e1 : (N + 1) * (ω / (8 * (N + 1))) = ω / 8 := by field_simp
    rw [e1] at this
    have := Real.rpow_nonneg hs.le γ
    nlinarith
  have k2 : (1 + 2 * H * s) * (B * min 1 (ω / (8 * B))) ≤ 2 * (ω / 8) :=
    mul_le_mul (by linarith) hx2 (by positivity) (by norm_num)
  linarith

/-- The last comparison, with the numbers already chosen. -/
lemma back_core (_hT : T.Adm P) (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {r K c₀ κ H N s ε : ℝ}
    (hr : 0 < r) (hK : 1 ≤ K) (hκ1 : κ * (8 * K) ≤ 1) {ℓ ℓt ℓo : StdPair}
    {a : Fin T.k × (Fin 3 → ℤ)} {t : E3 × ℍ} {Y Yo : E2 → E2} {m mo : ℝ} (hℓ : P.IsInitialPair ℓ)
    (ht : T.Rotated P r K c₀ ℓ a t ℓt Y m) (ho : T.Rotated P r K c₀ ℓ a (0, 1) ℓo Yo mo) {g : E2 → ℝ}
    (hg : ∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1) (hgH : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖)
    (hg0 : ∀ ξ ∈ ℓ.D, κ * r ≤ ‖ξ‖ → g ξ = 0) (hH : 0 ≤ H) (hN : 0 ≤ N)
    {e hh Hq Hp M M' : ℝ} (Kc : T.Couples P (.single ℓt) (.single ℓo) e hh Hq Hp M M')
    (hq : Kc.q = fun _ _ ζ => g (Y ζ)) (hS : Kc.Smooth)
    (hq' : ∀ y ∈ ℓo.D, ∀ y₂ ∈ ℓo.D, |Kc.q' () y - Kc.q' () y₂| ≤ N * ‖y - y₂‖ ^ P.γ)
    (hV : ∀ i j, ∀ ζ ∈ ℓt.D, 0 < g (Y ζ) → ∃ ζ₀ ∈ ℓo.D, Yo ζ₀ = Y ζ ∧ ‖Kc.V i j ζ - ζ₀‖ ≤ ε)
    (hs : 0 < s) (hε : 0 ≤ ε) (hεs : ε ≤ s) (hsr : 2 * s ≤ r / 2) {E : ℝ}
    (hE : N * s ^ P.γ + 2 * H * s + (1 + 2 * H * s) * (12 * P.δ ^ 2 / r ^ 2 * (ε / s)) ≤ E)
    {y : E2} (hy : y ∈ ℓo.D) : m * Kc.q' () y ≤ mo * g (Yo y) + E := by
  have hK0 : 0 < K := by linarith
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have hgt : ∀ {t' : E3 × ℍ} {ℓ' : StdPair} {Y' : E2 → E2} {m' : ℝ}, T.Rotated P r K c₀ ℓ a t' ℓ' Y' m' →
      ∀ ξ ∈ ℓ.D, ξ ∉ Y' '' ℓ'.D → g ξ = 0 := fun {t' ℓ' Y' m'} h' ξ hξ hY => by
    refine hg0 ξ hξ (not_lt.1 fun h => hY (h'.ball_subset hr hK (mem_ball_zero_iff.2 (h.trans_le ?_))))
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  by_cases h0 : Kc.q' () y = 0
  · rw [h0, mul_zero]
    have := (hg _ (ho.link.maps hy)).1
    have := ho.link.pos
    positivity
  have hyr : ‖y‖ ≤ r / 2 := by
    by_contra hcon
    refine h0 (Couples.Smooth.q'_zero ?_)
    rintro ⟨⟨i, ζ⟩, hζ, hx⟩
    have hζ1 : ζ ∈ ℓt.D := hζ.1
    have hζ2 : 0 < g (Y ζ) := by
      have := hζ.2
      rw [hq] at this
      exact this
    obtain ⟨ζ₀, q1, q2, q3⟩ := hV i () ζ hζ1 hζ2
    have hx' : Kc.V i () ζ = y := hx
    rw [hx'] at q3
    have q4 : ‖Y ζ‖ < κ * r := by
      by_contra h
      exact hζ2.ne' (hg0 _ (ht.link.maps hζ1) (not_lt.1 h))
    have q5 := (ho.norm_le hr q1).2
    rw [q2] at q5
    have q6 : K * ‖Y ζ‖ ≤ K * (κ * r) := mul_le_mul_of_nonneg_left q4.le hK0.le
    have q7 : K * (κ * r) ≤ r / 8 := by
      calc K * (κ * r) = κ * (8 * K) * (r / 8) := by ring
        _ ≤ 1 * (r / 8) := mul_le_mul_of_nonneg_right hκ1 (by positivity)
        _ = r / 8 := one_mul _
    have q8 := norm_le_norm_add_norm_sub' y ζ₀
    exact hcon (by linarith)
  have hball : ball y (2 * s) ⊆ ℓo.D := by
    rw [ho.dom]
    intro x hx
    rw [mem_ball_iff_norm] at hx
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' x y
    linarith
  have hpush : ∀ A : Set E2, MeasurableSet A → ∫⁻ ζ in {ζ ∈ ℓt.D | Kc.V () () ζ ∈ A},
      ENNReal.ofReal (g (Y ζ)) ∂ℓt.chartMeas = ∫⁻ y in A, ENNReal.ofReal (Kc.q' () y) ∂ℓo.chartMeas :=
    fun A hA => by
    have k := hS.push_eq () hA
    rw [Coll.tsum_single, hq] at k
    change ENNReal.ofReal 1 * _ = ENNReal.ofReal 1 * _ at k
    rw [ENNReal.ofReal_one, one_mul, one_mul] at k
    exact k
  have hG : ∀ t', P.IsGenStdPair (ℓ.moved t') := fun t' => (hℓ.moved t').isStdPair.toIsGenStdPair
  have hLo : (ℓ.moved t).Link ℓo Yo mo :=
    ⟨ho.link.pos, ho.link.maps, ho.link.inj, ho.link.cont, ho.link.opn, ho.link.int⟩
  exact (push_le (hG t) ht.pair.std.isGen.toIsGenStdPair ho.pair.std.toIsStdPair hδ hr ht.link
    hLo ho.dom.ge ho.contr hH hN hg hgH (hgt ht) (hgt ho) hq' hpush hs hε hεs (hV () ()) hball).trans
      (by linarith)

/-- **Paper `eq:rot-back`** The mass that a moved piece gives to `Q^-` after
`n` collisions is, up to a small error, at most the mass that the piece gives to `Q`. -/
theorem back_to_pair (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ →
    T.Adm P → ∀ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 0 < C₀ → T.Evolves P w k₀ C₀ →
    ∀ K ≥ 1, ∃ κ > 0, κ * (8 * K) ≤ 1 ∧ ∃ R₀ > 0, ∀ c₀ > 0, ∀ r, 0 < r → r ≤ R₀ → ∀ H > 0, ∀ ω > 0,
    ∃ θ > 0, ∀ (ℓ : StdPair)
      (a : Fin T.k × (Fin 3 → ℤ)) (t : E3 × ℍ) (ℓt ℓo : StdPair) (Y Yo : E2 → E2) (m mo : ℝ),
      P.IsInitialPair ℓ → T.Rotated P r K c₀ ℓ a t ℓt Y m →
      T.Rotated P r K c₀ ℓ a (0, 1) ℓo Yo mo → ‖t - (0, 1)‖ ≤ θ →
      (∀ ξ ∈ ℓ.D, ‖T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)) - T.hitO P.sf a (ℓ.phase ξ)‖ ≤
            K * ‖t - (0, 1)‖) →
      ∀ g : E2 → ℝ, (∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1) →
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖) →
      (∀ ξ ∈ ℓ.D, κ * r ≤ ‖ξ‖ → g ξ = 0) →
      ∀ (n : ℕ) (Q Qm : Set (E3 × E3)), MeasurableSet Q → MeasurableSet Qm →
      (∀ x ∈ Qm, ∀ y ∈ T.Sigma P.sf, ‖x - y‖ ≤ P.th ^ n → y ∈ Q) →
      ∫⁻ ξ, Qm.indicator 1 ((T.Fbs P.sf)^[n] (T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)))) *
          ENNReal.ofReal (g ξ) ∂ℓ.chartMeas ≤
        (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[n] (T.hitO P.sf a (ℓ.phase ξ))) *
          ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) + ENNReal.ofReal ω := by
  obtain ⟨C, hC, D, hD, δ₁, hδ₁, hfol⟩ := exists_follow T P₀
  obtain ⟨δ₂, hδ₂, huni⟩ := partner_unique T P₀
  obtain ⟨δ₃, hδ₃, hlog⟩ := exists_delta_log P₀
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, ?_⟩
  intro P hP hδ hT w k₀ C₀ hC₀ hev K hK
  have hlogP : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2 := by
    have := hlog P.δ P.δ_pos (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
    simpa [h1, h2, h3, h4, h5, h6] using this
  have hU : T.UniquePartners P :=
    huni P hP (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) hT
  obtain ⟨CP, hCP, η₀, hη₀, e₀, he₀, hfol⟩ := hfol P hP (hδ.trans (min_le_left _ _)) hT
  obtain ⟨κ, hκ, hκ1, R₀, hR₀, hcou⟩ := rotated_couples hT hU hlogP hK
  refine ⟨κ, hκ, hκ1, R₀, hR₀, fun c₀ hc₀ r hr hrR H hH ω hω => ?_⟩
  obtain ⟨G, hG, hcou⟩ := hcou r hr hrR
  obtain ⟨e₁, he₁, hcou⟩ := hcou H hH
  obtain ⟨Cb, hCb, hbd⟩ := exists_bdry_le P hr
  have hδ0 := P.δ_pos
  have hγ := P.γ_pos
  have hβ := P.bet_pos
  have hΛ := w.one_add_Λ_pos
  have h1th : 0 < 1 - P.th := sub_pos.2 P.th_lt_one
  have hCP0 : 0 < CP := by linarith
  -- the choice of `W`, `η`, `e`
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + w.Λ) * Cb + C₀ * P.δ⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = CP * (1 + (1 + G) * W) / (1 - P.th) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨η, hη0, hη1, e, he, he3, he4, he5, he6⟩ := back_num₁ hη₀ he₀ hc₀ he₁ hβ hL0 hω
  have hloss : CP * (η + e ^ P.bet) * (1 + (1 + G) * W) / (1 - P.th) ≤ ω / 2 := by
    have e1 : CP * (η + e ^ P.bet) * (1 + (1 + G) * W) / (1 - P.th) = (η + e ^ P.bet) * L := by
      rw [hL]; ring
    rw [e1]; exact he6
  -- the choice of `s` and of `ε`
  obtain ⟨N, hN⟩ : ∃ N, N = CP * G * (e ^ P.bet)⁻¹ * 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨s, hs, hs4, x, hx0, hx1, hEω⟩ := back_num₂ hγ hN0 hH.le hω hr
    (by positivity : 0 < 12 * P.δ ^ 2 / r ^ 2)
  obtain ⟨θ, hθ, hcou⟩ := hcou η hη0 (P.ek e 0) (by rwa [ek_zero]) (by rwa [ek_zero]) (s * x)
    (by positivity)
  refine ⟨θ, hθ, ?_⟩
  intro ℓ a t ℓt ℓo Y Yo m mo hℓ ht ho htθ hcl g hg hgH hg0 n Q Qm hQ hQm hQQ
  have hD0 : 0 ≤ D := by linarith
  have hHp : ((P.ek e 0 ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ P.Hk D 1 e 0 := by
    rw [Params.Hk, mul_one]
    have : 0 < P.ek e 0 := by rwa [ek_zero]
    exact le_mul_of_one_le_left (by positivity) (hD.trans (P.le_cA hD0))
  have hHk0 : 0 ≤ P.Hk D 1 e 0 := P.Hk_nonneg hD0 zero_le_one he
  obtain ⟨Kc, hq, hdens, hedge, hcos, hV⟩ := hcou c₀ ℓ a t ℓt ℓo Y Yo m mo (by rwa [ek_zero]) ht ho htθ
    hcl g hg hgH hg0 (P.hk C e η 0) (D * P.Hk D 1 e 0) (P.Hk D 1 e 0)
    (by
      rw [Params.hk, pow_zero, one_mul]
      have := P.cH_nonneg (by linarith : 0 ≤ C)
      have : 0 ≤ P.cH C * e ^ P.al := by positivity
      linarith)
    (hHp.trans (le_mul_of_one_le_left hHk0 hD)) hHp
  -- the evolutions
  have hfam : ∀ {ℓ' : StdPair}, T.IsPair P ℓ' → P.IsGenFamily (.single ℓ') := fun {ℓ'} h' =>
    ⟨fun _ => h'.std.isGen.toIsGenStdPair, hasSum_unique (fun _ : Unit => (1 : ℝ))⟩
  have hWs : ∀ {ℓ' : StdPair}, T.IsPair P ℓ' → ℓ'.D = ball 0 r →
      (Coll.single ℓ').W w + ENNReal.ofReal (C₀ * P.δ⁻¹) ≤ ENNReal.ofReal W := fun {ℓ'} h' hD' => by
    rw [Coll.W_single, hW, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact (w.pairW_le h'.std.isGen.toIsGenStdPair).trans
      (mul_le_mul_of_nonneg_left (hbd ℓ' h'.std.toIsStdPair hD') hΛ.le)
  obtain ⟨𝒜, h0, hE⟩ := hev (.single ℓt) (hfam ht.pair) fun _ => ht.pair
  obtain ⟨𝒜', h0', hE'⟩ := hev (.single ℓo) (hfam ho.pair) fun _ => ho.pair
  obtain ⟨hS, hq', hmass⟩ := hfol η e hη0.le hη1 he he3 w k₀ C₀ 𝒜 𝒜' hE hE' G W hG hW0
    (by rw [h0]; exact hWs ht.pair ht.dom) (by rw [h0']; exact hWs ho.pair ho.dom) _ _ h0 h0' Kc hdens
    hedge hcos
  have hmass := hmass n Q Qm hQ hQm hQQ
  have hq'' : ∀ y ∈ ℓo.D, ∀ y₂ ∈ ℓo.D, |Kc.q' () y - Kc.q' () y₂| ≤ N * ‖y - y₂‖ ^ P.γ :=
    fun y hy y₂ hy₂ => by
    refine (hq' () y hy y₂ hy₂).trans ?_
    have k1 : ‖ℓo.pos y - ℓo.pos y₂‖ ≤ 2 * ‖y - y₂‖ :=
      (ho.pair.std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hy₂ hy
    have k2 : ‖ℓo.pos y - ℓo.pos y₂‖ ^ P.γ ≤ 2 * ‖y - y₂‖ ^ P.γ := by
      refine (Real.rpow_le_rpow (norm_nonneg _) k1 hγ.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith [P.γ_lt] :
        P.γ ≤ 1)
      rwa [Real.rpow_one] at this
    rw [hN, mul_assoc (CP * G * (e ^ P.bet)⁻¹)]
    exact mul_le_mul_of_nonneg_left k2 (by positivity)
  have hcore := fun y (hy : y ∈ ℓo.D) => back_core hT hlogP hr hK hκ1 hℓ ht ho hg hgH hg0 hH.le hN0 Kc
    hq hS hq'' hV hs (by positivity) (mul_le_of_le_one_right hs.le hx1) hs4 hEω hy
  -- the sets
  have hA : MeasurableSet ((T.Fbs P.sf)^[n] ⁻¹' Qm) := (measurable_Fbs.iterate n) hQm
  have hA' : MeasurableSet ((T.Fbs P.sf)^[n] ⁻¹' Q) := (measurable_Fbs.iterate n) hQ
  have hgt : ∀ {t' : E3 × ℍ} {ℓ' : StdPair} {Y' : E2 → E2} {m' : ℝ}, T.Rotated P r K c₀ ℓ a t' ℓ' Y' m' →
      ∀ ξ ∈ ℓ.D, ξ ∉ Y' '' ℓ'.D → g ξ = 0 := fun {t' ℓ' Y' m'} h' ξ hξ hY => by
    refine hg0 ξ hξ (not_lt.1 fun h => hY (h'.ball_subset hr hK (mem_ball_zero_iff.2 (h.trans_le ?_))))
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcq : ContinuousOn (fun ζ => g (Y ζ)) ℓt.D := by
    have := ht.pair.continuousOn_of_holder hHk0 (Kc.hol () ())
    rw [hq] at this
    exact this
  have hcq' : ContinuousOn (Kc.q' ()) ℓo.D :=
    ho.pair.continuousOn_of_holder (by positivity) (hq' ())
  have L1 := ht.lintegral_eq hT hℓ (hgt ht) (((T.Fbs P.sf)^[n] ⁻¹' Qm).indicator 1)
  have L2 := ho.lintegral_eq hT hℓ (hgt ho) (((T.Fbs P.sf)^[n] ⁻¹' Q).indicator 1)
  rw [← wMeas_single hT ht.pair hcq (measurable_one.indicator hA), lintegral_indicator_one hA] at L1
  have M1 : T.wMeas P (.single ℓt) (fun _ ζ => g (Y ζ)) ((T.Fbs P.sf)^[n] ⁻¹' Qm) ≤
      T.wMeas P (.single ℓt) Kc.tot ((T.Fbs P.sf)^[n] ⁻¹' Qm) := by
    refine wMeas_mono hT (fun _ => ht.pair) (fun _ => hcq)
      (Couples.continuousOn_tot (fun _ => ht.pair) zero_le_one hHk0) (fun i ζ hζ => ?_) _
    have := Couples.q_le_tot (K := Kc) zero_le_one () hζ
    rw [hq] at this
    exact this
  have M2 : T.wMeas P (.single ℓo) Kc.q' ((T.Fbs P.sf)^[n] ⁻¹' Q) =
      ∫⁻ y, ENNReal.ofReal (Kc.q' () y) * ((T.Fbs P.sf)^[n] ⁻¹' Q).indicator 1
        (T.xf P.sf ℓo.toStdGraph y) ∂ℓo.chartMeas := by
    rw [← wMeas_single hT ho.pair hcq' (measurable_one.indicator hA'), lintegral_indicator_one hA']
    rfl
  have hm1 : ENNReal.ofReal m ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ht.link.le_one (hℓ.moved t).isStdPair.toIsGenStdPair
      ht.pair.std.isGen.toIsGenStdPair)
  have M3 : ENNReal.ofReal m * T.wMeas P (.single ℓo) Kc.q' ((T.Fbs P.sf)^[n] ⁻¹' Q) ≤
      ENNReal.ofReal mo * (∫⁻ y, ENNReal.ofReal (g (Yo y)) * ((T.Fbs P.sf)^[n] ⁻¹' Q).indicator 1
        (T.xf P.sf ℓo.toStdGraph y) ∂ℓo.chartMeas) + ENNReal.ofReal (ω / 2) := by
    rw [M2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have e1 : ENNReal.ofReal (ω / 2) = ∫⁻ _, ENNReal.ofReal (ω / 2) ∂ℓo.chartMeas := by
      rw [lintegral_const, ho.pair.std.isGen.chartMeas_univ, mul_one]
    rw [e1, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ho.pair.std.isGen.ae_chartMeas] with y hy
    have k := hcore y hy
    have hm0 := ht.link.pos
    have hmo0 := ho.link.pos
    have hgy := (hg _ (ho.link.maps hy)).1
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hm0.le, ← ENNReal.ofReal_mul hmo0.le]
    by_cases hyA : T.xf P.sf ℓo.toStdGraph y ∈ (T.Fbs P.sf)^[n] ⁻¹' Q
    · rw [indicator_of_mem hyA, Pi.one_apply, mul_one, mul_one,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal k
    · rw [indicator_of_notMem hyA, mul_zero]; exact zero_le
  have R1 : ∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[n] (T.hitO P.sf a (ℓ.phase ξ))) *
      ENNReal.ofReal (g ξ) ∂ℓ.chartMeas = ENNReal.ofReal mo *
        ∫⁻ y, ENNReal.ofReal (g (Yo y)) * ((T.Fbs P.sf)^[n] ⁻¹' Q).indicator 1
          (T.xf P.sf ℓo.toStdGraph y) ∂ℓo.chartMeas := by
    rw [← L2]
    refine lintegral_congr fun ξ => ?_
    rw [move_zero_one]
    rfl
  rw [R1]
  calc _ = ENNReal.ofReal m * T.wMeas P (.single ℓt) (fun _ ζ => g (Y ζ))
        ((T.Fbs P.sf)^[n] ⁻¹' Qm) := L1
    _ ≤ ENNReal.ofReal m * (T.wMeas P (.single ℓo) Kc.q' ((T.Fbs P.sf)^[n] ⁻¹' Q) +
        ENNReal.ofReal (ω / 2)) := by
        refine mul_le_mul_right ((M1.trans hmass).trans (add_le_add le_rfl ?_)) _
        exact ENNReal.ofReal_le_ofReal hloss
    _ ≤ (ENNReal.ofReal mo * (∫⁻ y, ENNReal.ofReal (g (Yo y)) *
          ((T.Fbs P.sf)^[n] ⁻¹' Q).indicator 1 (T.xf P.sf ℓo.toStdGraph y) ∂ℓo.chartMeas) +
          ENNReal.ofReal (ω / 2)) + ENNReal.ofReal (ω / 2) := by
        rw [mul_add]
        exact add_le_add M3 (mul_le_of_le_one_left' hm1)
    _ = _ := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Table

end Billiard3D
