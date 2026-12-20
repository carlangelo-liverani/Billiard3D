module

public import Billiard3D.Equidistribution.SingleCouples
public import Billiard3D.Equidistribution.GapClose
public import Billiard3D.FirstEncounter.FirstTent
public import Billiard3D.Persistence.CouplesIter

/-!
# The couples of a moved piece and of the piece itself (Paper `app:E`, "Back to the piece")
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- A bounded Lipschitz function is Hölder. -/
lemma holder_of_lip {q q₂ H x y γ ρ Hp : ℝ} (hq : |q - q₂| ≤ 1) (hL : |q - q₂| ≤ H * x) (hH : 0 < H)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hρ : 0 < ρ) (hρH : ρ * H ≤ 1)
    (hHp : (ρ ^ γ)⁻¹ ≤ Hp) : |q - q₂| ≤ Hp * y ^ γ := by
  have hy : 0 ≤ y := hx.trans hxy
  have h1 : |q - q₂| ≤ (H * y) ^ γ := by
    by_cases h : H * y ≤ 1
    · refine (hL.trans (mul_le_mul_of_nonneg_left hxy hH.le)).trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge' (by positivity) h hγ.le hγ1
      rwa [Real.rpow_one] at this
    · exact hq.trans (Real.one_le_rpow (not_le.1 h).le hγ.le)
  refine h1.trans ?_
  rw [Real.mul_rpow hH.le hy]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hHp) (Real.rpow_nonneg hy _)
  rw [← Real.inv_rpow hρ.le]
  refine Real.rpow_le_rpow hH.le ?_ hγ.le
  rw [le_inv_comm₀ hH hρ, inv_eq_one_div, le_div_iff₀ hH]
  exact hρH

/-- (In the proof of Paper `lem:back`, "The coupling persists".) The partners
give the first couples of Paper `prop:persistence`, from the moved piece to the piece. -/
theorem rotated_couples (hT : T.Adm P) (hU : T.UniquePartners P)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {K : ℝ} (hK : 1 ≤ K) :
    ∃ κ > 0, κ * (8 * K) ≤ 1 ∧ ∃ R₀ > 0, ∀ r, 0 < r → r ≤ R₀ → ∃ G ≥ 0, ∀ H > 0, ∃ e₁ > 0,
    ∀ η > 0, ∀ e, 0 < e → e ^ (2 * P.bet) ≤ e₁ → ∀ ε > 0, ∃ θ > 0, ∀ (c₀ : ℝ) (ℓ : StdPair)
      (a : Fin T.k × (Fin 3 → ℤ)) (t : E3 × ℍ) (ℓt ℓo : StdPair) (Y Yo : E2 → E2) (m mo : ℝ),
      e ≤ c₀ → T.Rotated P r K c₀ ℓ a t ℓt Y m → T.Rotated P r K c₀ ℓ a (0, 1) ℓo Yo mo →
      ‖t - (0, 1)‖ ≤ θ →
      (∀ ξ ∈ ℓ.D, ‖T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)) - T.hitO P.sf a (ℓ.phase ξ)‖ ≤
            K * ‖t - (0, 1)‖) →
      ∀ g : E2 → ℝ, (∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1) →
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖) →
      (∀ ξ ∈ ℓ.D, κ * r ≤ ‖ξ‖ → g ξ = 0) → ∀ hh Hq Hp, η ≤ hh →
      ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ Hq → ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ Hp →
      ∃ Kc : T.Couples P (.single ℓt) (.single ℓo) e hh Hq Hp 1 G,
        (Kc.q = fun _ _ ζ => g (Y ζ)) ∧ Kc.Dens G ∧ Kc.Edge (e ^ (2 * P.bet)) ∧ Kc.Cos e ∧
        ∀ i j, ∀ ζ ∈ ℓt.D, 0 < g (Y ζ) → ∃ ζ₀ ∈ ℓo.D, Yo ζ₀ = Y ζ ∧ ‖Kc.V i j ζ - ζ₀‖ ≤ ε := by
  obtain ⟨Cg, hCg, Rg, hRg, hgap⟩ := gapB_small hT hU
  obtain ⟨ηv, Cv, hηv, hCv, hpm⟩ := partner_map T P.toTableConst P.a_pos P.b_pos
  obtain ⟨Cf, hCf, hfc⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  obtain ⟨Cp, hCp, d₁, hd₁, hrp⟩ := rotated_partner hT
  have hK0 : 0 < K := by linarith
  have hCg0 : 0 < Cg := by linarith
  have hCf0 : 0 < Cf := by linarith
  have hCp0 : 0 < Cp := by linarith
  have hγ := P.γ_pos
  have hγ1 : P.γ ≤ 1 := by linarith [P.γ_lt]
  have hδ0 := P.δ_pos
  have hπ := Real.pi_pos
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (8 * (K * K * Cg))⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκe : κ * (8 * (K * K * Cg)) = 1 := by rw [hκ]; exact inv_mul_cancel₀ (by positivity)
  have hKK : 1 ≤ K * Cg := one_le_mul_of_one_le_of_one_le hK hCg
  have hκ1 : κ * (8 * K) ≤ 1 := by
    rw [← hκe]
    refine mul_le_mul_of_nonneg_left ?_ hκ0.le
    nlinarith
  have hκ2 : κ ≤ 1 := by nlinarith
  refine ⟨κ, hκ0, hκ1, min Rg (ηv / (2 * Cf)), by positivity, fun r hr hrR => ?_⟩
  have hr1 := hrR.trans (min_le_left _ _)
  have hr2 : Cf * (2 * r) ≤ ηv := by
    have := hrR.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨Cv * (2 / (Real.pi * r ^ 2) / (2 * Real.pi * P.δ ^ 2)⁻¹), by positivity, fun H hH => ?_⟩
  refine ⟨min (r / 2) (H * Cf)⁻¹, by positivity, fun η hη e he hee ε hε => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = e ^ (2 * P.bet) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  rw [← hρ] at hee ⊢
  have hρr : ρ ≤ r / 2 := hee.trans (min_le_left _ _)
  have hρH : ρ * (H * Cf) ≤ 1 := by
    have := hee.trans (min_le_right _ _)
    rwa [inv_eq_one_div, le_div_iff₀ (by positivity)] at this
  have hρH' : ρ * H ≤ 1 := by
    refine le_trans ?_ hρH
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hH.le hCf) hρ0.le
  have hrK : r / (2 * K) ≤ r := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨d₀, hd₀, hgap⟩ := hgap r hr hr1 (r / (2 * K)) (by positivity) hrK η hη
  obtain ⟨b, hb⟩ : ∃ b, b = min (min (r / 2) d₀) (min (min ρ e) (min ηv ε)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have b1 : b ≤ r / 2 := by rw [hb]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : b ≤ d₀ := by rw [hb]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : b ≤ ρ := by
    rw [hb]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have b4 : b ≤ e := by
    rw [hb]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have b5 : b ≤ ηv := by
    rw [hb]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b6 : b ≤ ε := by
    rw [hb]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨d, hd⟩ : ∃ d, d = min d₁ (b / Cp) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdd : d ≤ d₁ := by rw [hd]; exact min_le_left _ _
  have hCd : Cp * d ≤ b := by
    have : d ≤ b / Cp := by rw [hd]; exact min_le_right _ _
    rw [le_div_iff₀ hCp0] at this
    linarith
  have hdb : d ≤ b := le_trans (le_mul_of_one_le_left hd0.le hCp) hCd
  refine ⟨d / K, by positivity, ?_⟩
  intro c₀ ℓ a t ℓt ℓo Y Yo m mo hec ht ho htθ hcl g hg hgH hg0 hh Hq Hp hhh hHq hHp
  have hcl' : ∀ ξ ∈ ℓ.D,
      ‖T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)) - T.hitO P.sf a (ℓ.phase ξ)‖ ≤ d := fun ξ hξ => by
    refine (hcl ξ hξ).trans ((mul_le_mul_of_nonneg_left htθ hK0.le).trans_eq ?_)
    field_simp
  obtain ⟨hz, hpt⟩ := hrp hr hK ht ho hd0 hdd (hCd.trans b1) hcl'
  have hYm : ∀ ζ ∈ ℓt.D, Y ζ ∈ ℓ.D := fun ζ hζ => ht.link.maps hζ
  have hzt : (0 : E2) ∈ ℓt.D := ht.dom ▸ mem_ball_self hr
  -- the points with `g > 0`
  have hpos : ∀ ζ ∈ ℓt.D, 0 < g (Y ζ) → ‖Y ζ‖ < κ * r := fun ζ hζ h0 => by
    by_contra h
    exact h0.ne' (hg0 _ (hYm ζ hζ) (not_lt.1 h))
  have hκr : κ * r ≤ r / (8 * K) := by
    rw [le_div_iff₀ (by positivity)]
    calc κ * r * (8 * K) = κ * (8 * K) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hκ1 hr.le
      _ = r := one_mul r
  have hκr2 : κ * r < r / (2 * K) := by
    refine hκr.trans_lt ?_
    exact div_lt_div_of_pos_left hr (by positivity) (by nlinarith)
  have hζn : ∀ ζ ∈ ℓt.D, 0 < g (Y ζ) → ‖ζ‖ ≤ K * (κ * r) := fun ζ hζ h0 =>
    (ht.norm_le hr hζ).2.trans (mul_le_mul_of_nonneg_left (hpos ζ hζ h0).le hK0.le)
  have hKκr : K * (κ * r) ≤ r / 8 := by
    calc K * (κ * r) = κ * (8 * K) * (r / 8) := by ring
      _ ≤ 1 * (r / 8) := mul_le_mul_of_nonneg_right hκ1 (by positivity)
      _ = r / 8 := one_mul _
  have hKκg : K * (κ * r) ≤ r / (2 * K) / Cg := by
    rw [le_div_iff₀ hCg0, le_div_iff₀ (by positivity)]
    have : K * (κ * r) * Cg * (2 * K) = κ * (8 * (K * K * Cg)) * (r / 4) := by ring
    rw [this, hκe]
    linarith
  -- the partners
  have hch : ∀ ζ, ∃ x : E2 × ℝ, ζ ∈ ℓt.D → ‖Y ζ‖ < r / (2 * K) → ∃ ζ₀ ∈ ℓo.D, Yo ζ₀ = Y ζ ∧
      T.IsPartner P.sf ℓo.toStdGraph (T.xf P.sf ℓt.toStdGraph ζ) x.1 x.2 ∧ ‖x.1 - ζ₀‖ ≤ Cp * d ∧
        |x.2| ≤ Cp * d ∧ ‖ℓt.vel ζ - ℓo.vel x.1‖ ≤ Cp * d := fun ζ => by
    by_cases h : ζ ∈ ℓt.D ∧ ‖Y ζ‖ < r / (2 * K)
    · obtain ⟨ζ₀, h1, h2, ζ', u, h3⟩ := hpt ζ h.1 h.2
      exact ⟨(ζ', u), fun _ _ => ⟨ζ₀, h1, h2, h3⟩⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose X hX using hch
  have hgapS : ∀ ζ ∈ ℓt.D, 0 < g (Y ζ) →
      T.gapB P ℓt.toStdGraph ℓo.toStdGraph ζ (X ζ).1 (X ζ).2 ≤ η := fun ζ hζ h0 => by
    obtain ⟨ζ₀, -, -, hp, -⟩ := hX ζ hζ ((hpos ζ hζ h0).trans hκr2)
    refine hgap ℓt ℓo ht.pair ho.pair ht.dom.ge ho.dom.ge (hz.trans (hdb.trans b2)) ?_ ζ
      ((hζn ζ hζ h0).trans hKκg) _ _ hp
    intro x hx
    have hxD : x ∈ ℓt.D := ht.dom ▸ ball_subset_ball hrK hx
    obtain ⟨_, -, -, q1, -, q2, q3⟩ := hX x hxD ((ht.norm_le hr hxD).1.trans_lt (mem_ball_zero_iff.1 hx))
    exact ⟨_, _, q1, q2.trans (hCd.trans b2), q3.trans (hCd.trans b2)⟩
  have hlip : ∀ ξ ∈ ℓt.D, ∀ ζ ∈ ℓt.D, |g (Y ξ) - g (Y ζ)| ≤ H * ‖ξ - ζ‖ := fun ξ hξ ζ hζ =>
    (hgH _ (hYm ξ hξ) _ (hYm ζ hζ)).trans
      (mul_le_mul_of_nonneg_left (ht.contr ξ hξ ζ hζ) hH.le)
  have hone : ∀ ξ ∈ ℓt.D, ∀ ζ ∈ ℓt.D, |g (Y ξ) - g (Y ζ)| ≤ 1 := fun ξ hξ ζ hζ => by
    have h1 := hg _ (hYm ξ hξ)
    have h2 := hg _ (hYm ζ hζ)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcont : ContinuousOn (fun ζ => g (Y ζ)) ℓt.D := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨H, hH.le⟩) fun ξ hξ ζ hζ => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm]
    exact hlip ξ hξ ζ hζ
  have hHq0 : 0 ≤ Hq := le_trans (by positivity) hHq
  obtain ⟨Kc, k1, k2, k3⟩ := exists_single_couples (ℓ' := ℓo) (V := fun ζ => (X ζ).1)
    (u := fun ζ => (X ζ).2) (e := e) (hh := hh) (Hq := Hq) (Hp := Hp)
    (G := Cv * (2 / (Real.pi * r ^ 2) / (2 * Real.pi * P.δ ^ 2)⁻¹)) hT ht.pair
    (q := fun ζ => g (Y ζ))
    (fun ζ hζ => hg _ (hYm ζ hζ)) (by positivity) hHq0 hcont
    (fun ξ hξ ζ hζ => holder_of_lip (hone ξ hξ ζ hζ) (hlip ξ hξ ζ hζ) hH (norm_nonneg _)
      (ℓt.norm_sub_le_norm_pos_sub ζ ξ) hγ hγ1 hρ0 hρH' hHp)
    (fun ξ hξ ζ hζ => by
      refine holder_of_lip (H := H * Cf) (x := Cf⁻¹ * ‖ξ - ζ‖) (hone ξ hξ ζ hζ)
        ((hlip ξ hξ ζ hζ).trans_eq ?_) (by positivity) (by positivity)
        (hfc P ℓt rfl rfl rfl hT ht.pair ξ hξ ζ hζ).2.1 hγ hγ1 hρ0 hρH hHq
      field_simp)
    (fun ζ hζ h0 => by
      obtain ⟨_, -, -, q1, -, q2, q3⟩ := hX ζ hζ ((hpos ζ hζ h0).trans hκr2)
      rw [← hρ]
      exact ⟨q1, q2.trans (hCd.trans b3), q3.trans (hCd.trans b4), (hgapS ζ hζ h0).trans hhh⟩)
    (fun A hA => by
      have q := hpm P ℓt ℓo rfl rfl rfl hT ht.pair ho.pair {ζ ∈ ℓt.D | 0 < g (Y ζ)}
        (fun ζ => (X ζ).1) (fun ζ => (X ζ).2) (2 / (Real.pi * r ^ 2)) (2 * Real.pi * P.δ ^ 2)⁻¹
        (fun _ h => h.1)
        (fun ζ h => by
          obtain ⟨_, -, -, q1, -⟩ := hX ζ h.1 ((hpos ζ h.1 h.2).trans hκr2)
          exact q1)
        (fun ζ h => by
          obtain ⟨_, -, -, -, -, -, q3⟩ := hX ζ h.1 ((hpos ζ h.1 h.2).trans hκr2)
          exact q3.trans (hCd.trans b5))
        (fun ξ hξ ζ hζ => by
          refine (hfc P ℓt rfl rfl rfl hT ht.pair ξ hξ.1 ζ hζ.1).2.2.trans (le_trans ?_ hr2)
          refine mul_le_mul_of_nonneg_left ?_ hCf0.le
          have h1 := mem_ball_zero_iff.1 (ht.dom ▸ hξ.1)
          have h2 := mem_ball_zero_iff.1 (ht.dom ▸ hζ.1)
          linarith [norm_sub_le ξ ζ])
        (fun ξ hξ => (ht.pair.std.toIsStdPair.density_bounds hδ).2 0 r hr ht.dom.ge ξ hξ.1)
        (by positivity) (fun ξ hξ => (ho.pair.std.toIsStdPair.density_bounds hδ).1 ξ hξ) A
      refine le_trans (measure_mono ?_) q
      rintro ζ ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩)
  refine ⟨Kc, k1, k3, fun i j ζ hζ => ?_, fun i j ζ hζ h0 => ?_, fun i j ζ hζ h0 => ?_⟩
  · have hζ : ζ ∈ ℓt.D := hζ
    show Kc.q i j ζ ≤ 1 * (ρ⁻¹ * infDist ζ ℓt.Dᶜ)
    rw [k1, one_mul]
    show g (Y ζ) ≤ ρ⁻¹ * infDist ζ ℓt.Dᶜ
    by_cases h0 : 0 < g (Y ζ)
    · refine (hg _ (hYm ζ hζ)).2.trans ?_
      rw [inv_mul_eq_div, le_div_iff₀ hρ0, one_mul]
      refine hρr.trans ?_
      have hne : (ℓt.Dᶜ).Nonempty := by
        rw [ht.dom]
        obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ E2 r
        exact ⟨x, fun h => by rw [mem_ball_zero_iff] at h; linarith⟩
      rw [le_infDist hne]
      intro y hy
      rw [ht.dom, mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
      have h1 := hζn ζ hζ h0
      have h2 := norm_sub_norm_le y ζ
      rw [dist_comm, dist_eq_norm]
      linarith
    · exact (not_lt.1 h0).trans (mul_nonneg (by positivity) infDist_nonneg)
  · exact (ht.cos ζ hζ).mono hec
  · obtain ⟨ζ₀, q1, q2, -, q3, -⟩ := hX ζ hζ ((hpos ζ hζ h0).trans hκr2)
    refine ⟨ζ₀, q1, q2, ?_⟩
    rw [k2]
    exact q3.trans (hCd.trans b6)

end Table

end Billiard3D
