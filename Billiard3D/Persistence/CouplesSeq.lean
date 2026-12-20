module

public import Billiard3D.Persistence.CouplesNumbers
public import Billiard3D.Persistence.CouplesIter

/-!
# The couples of all the levels (for Paper `prop:persistence`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' : ℝ}

/-- The constants of the couples can be increased. -/
def Couples.mono (K : T.Couples P 𝒢 𝒢' e h H Hp M M') {e₁ h₁ H₁ Hp₁ M₁ M₁' : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ e₁) (hh : h ≤ h₁) (hH : H ≤ H₁) (hHp : Hp ≤ Hp₁) (hM : M ≤ M₁) (hM' : M' ≤ M₁') :
    T.Couples P 𝒢 𝒢' e₁ h₁ H₁ Hp₁ M₁ M₁' where
  q := K.q
  V := K.V
  u := K.u
  part i j := { K.part i j with
    holder_nonneg := (K.part i j).holder_nonneg.trans hH
    holder := fun ξ hξ ζ hζ => ((K.part i j).holder ξ hξ ζ hζ).trans
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (norm_nonneg _) _))
    gap_le := fun ξ hξ h0 => ((K.part i j).gap_le ξ hξ h0).trans he
    gapB_le := fun ξ hξ h0 => ((K.part i j).gapB_le ξ hξ h0).trans hh }
  le i j ξ hξ := (K.le i j ξ hξ).trans hM
  hol i j ξ hξ ζ hζ := (K.hol i j ξ hξ ζ hζ).trans
    (mul_le_mul_of_nonneg_right hHp (Real.rpow_nonneg (norm_nonneg _) _))
  near i j ξ hξ h0 := (K.near i j ξ hξ h0).trans
    (Real.rpow_le_rpow he0 he (by linarith [P.bet_pos]))
  disj := K.disj
  inj := K.inj
  push j A hA := (K.push j A hA).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hM' (𝒢'.p_pos j).le)) _)

lemma Couples.Dens.mono {K : T.Couples P 𝒢 𝒢' e h H Hp M M'} {G G₁ : ℝ} (hK : K.Dens G)
    (hG : G ≤ G₁) : K.Dens G₁ := fun j A hA => (hK j A hA).trans
  (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hG (𝒢'.p_pos j).le)) _)

/-- The mass is at most `M`, since the sets with `q i j > 0` are disjoint in `j`. -/
lemma Couples.massOf_le (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (hT : T.Adm P)
    (h𝒢 : P.IsGenFamily 𝒢) (hp : ∀ i, T.IsPair P (𝒢.pair i)) :
    massOf 𝒢 𝒢' K.q ≤ ENNReal.ofReal M := by
  have := 𝒢'.countable
  have h1 : ∀ i, ∑' j, ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas ≤
      ENNReal.ofReal M := fun i => by
    rw [← lintegral_tsum fun j => Step.aemeasurable_chart (hp i)
      ((K.part i j).continuousOn ((hp i).continuousOn_xf hT))]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M) ?_).trans ?_
    · filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
      refine tsum_le_of_unique (fun j => ENNReal.ofReal_le_ofReal (K.le i j ξ hξ))
        fun j j' h1 h2 => K.disj i j j' ξ hξ ?_ ?_
      · exact not_le.1 fun k => h1 (ENNReal.ofReal_of_nonpos k)
      · exact not_le.1 fun k => h2 (ENNReal.ofReal_of_nonpos k)
    · rw [lintegral_const, (hp i).std.isGen.chartMeas_univ, mul_one]
  refine (tsum_le_tsum fun i => mul_le_mul_right (h1 i) _).trans ?_
  rw [ENNReal.tsum_mul_right, Coll.sum_p_eq h𝒢, one_mul]

lemma Evolution.bdry_le {w : WParams} {k₀ : ℕ} {C₁ W : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₁ 𝒜)
    (hW : (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W) (k : ℕ) :
    (𝒜 k).bdry ≤ ENNReal.ofReal W := by
  have h1 := hE.W_le 0 k
  rw [zero_add] at h1
  refine le_trans ?_ (h1.trans (le_trans (add_le_add ?_ le_rfl) hW))
  · refine tsum_le_tsum fun i => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    exact w.bdry_le_pairW (hE.pairs k i).std.toIsStdPair.toIsGenStdPair
  · refine mul_le_of_le_one_left' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))

/-- **The couples of all the levels** (Paper `prop:persistence`, without the Hölder constant of `𝔮'_k`).
The constants `C`, `D`, `C_P` and `ϑ` do not depend on `η` and `e` (Paper: `ē`). -/
theorem couples_seq (T : Table) (P₀ : Params) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) : ∃ C ≥ 1, ∃ D ≥ D₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∃ CP ≥ 1, ∃ η₀ > 0, ∃ e₀ > 0, ∀ η e, 0 ≤ η → η ≤ η₀ →
    0 < e → e ≤ e₀ → ∀ (w : WParams) (k₀ : ℕ) (C₁ : ℝ) (𝒜 𝒜' : ℕ → Coll),
    T.Evolution P w k₀ C₁ 𝒜 → T.Evolution P w k₀ C₁ 𝒜' →
    ∀ (M M' G W : ℝ), 0 ≤ M → 0 ≤ M' → 0 ≤ G → 0 ≤ W →
    (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    (𝒜' 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    ∀ K₀ : T.Couples P (𝒜 0) (𝒜' 0) (P.ek e 0) (P.hk C e η 0) (D * P.Hk D M e 0) (P.Hk D M e 0) M M',
    K₀.Dens G →
    ∃ (π : ∀ k, (𝒜 (k + 1)).ι → (𝒜 k).ι) (Y : ∀ k, (𝒜 (k + 1)).ι → E2 → E2)
      (π' : ∀ k, (𝒜' (k + 1)).ι → (𝒜' k).ι) (Y' : ∀ k, (𝒜' (k + 1)).ι → E2 → E2)
      (K : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k) (D * P.Hk D M e k)
        (P.Hk D M e k) M M'), K 0 = K₀ ∧
      (∀ k, T.Gen P (𝒜 k) (𝒜 (k + 1)) (π k) (Y k)) ∧
      (∀ k, T.Gen P (𝒜' k) (𝒜' (k + 1)) (π' k) (Y' k)) ∧
      (∀ k, (K (k + 1)).Cos (P.ek e (k + 1)) ∧
        (K (k + 1)).Edge (P.ek e (k + 1) ^ (2 * P.bet))) ∧
      ∀ k, (K k).Dens (2 * G) ∧
        (K k).Follows (K (k + 1)) (π k) (Y k) (π' k) (Y' k) ∧
        massOf (𝒜 k) (𝒜' k) (K k).q ≤ massOf (𝒜 (k + 1)) (𝒜' (k + 1)) (K (k + 1)).q +
          ENNReal.ofReal (CP * (P.th ^ k * (η + e ^ P.bet)) * (M + (M + M') * W)) := by
  obtain ⟨C, hC, D, hD, r₃, hr₃, δ₀, hδ₀, hstep⟩ := couples_step T P₀ hD₀
  refine ⟨C, hC, D, hD, δ₀, hδ₀, fun P hP hδ hT => ?_⟩
  have hC0 : 0 ≤ C := by linarith
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨η₁, hη₁, e₁, he₁, hsmall⟩ := P.exists_small C hC P.sf_pos hr₃
  have hcH := P.cH_nonneg hC0
  have hcA := hD0.trans (P.le_cA hD0)
  have hCγ := Real.rpow_nonneg hC0 P.γ
  have hth := P.th_pos
  have hth1 : 0 < 1 - P.th := sub_pos.2 P.th_lt_one
  have hβ := P.bet_pos
  have hln := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * C * (P.cH C + 1) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.log 2 * (1 - P.th) / (2 * κ) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  refine ⟨κ + D * P.cA D * C ^ P.γ + D + 1, by
    have : 0 ≤ D * P.cA D * C ^ P.γ := by positivity
    linarith, min η₁ σ, lt_min hη₁ hσ0, min e₁ (σ ^ P.bet⁻¹),
    lt_min he₁ (Real.rpow_pos_of_pos hσ0 _), ?_⟩
  intro η e hη hη' he he' w k₀ C₁ 𝒜 𝒜' hE hE' M M' G W hM hM' hG hW hW1 hW2 K₀ d0
  have hS := hsmall η e hη (hη'.trans (min_le_left _ _)) he (he'.trans (min_le_left _ _))
  -- the sum of the `𝔡̄_k`
  obtain ⟨s, hs⟩ : ∃ s, s = κ * (η + e ^ P.bet) / (1 - P.th) := ⟨_, rfl⟩
  have heβ : e ^ P.bet ≤ σ := by
    refine (Real.rpow_le_rpow he.le (he'.trans (min_le_right _ _)) hβ.le).trans_eq ?_
    rw [← Real.rpow_mul hσ0.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hs2 : s ≤ Real.log 2 := by
    rw [hs, div_le_iff₀ hth1]
    have k1 : η + e ^ P.bet ≤ 2 * σ := by linarith [hη'.trans (min_le_right _ _)]
    refine (mul_le_mul_of_nonneg_left k1 hκ0.le).trans (le_of_eq ?_)
    rw [hσ]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; have := Real.rpow_nonneg he.le P.bet; positivity
  have hs1 : s * (1 - P.th) = κ * (η + e ^ P.bet) := by rw [hs]; field_simp
  have hdb : ∀ k, dbar P C (P.ek e k) (P.hk C e η k) ≤ κ * (P.th ^ k * (η + e ^ P.bet)) :=
    fun k => by rw [hκ]; exact hS.dbar_le hC0
  choose π Y hG1 using fun k => hE.gen hT k
  choose π' Y' hG2 using fun k => hE'.gen hT k
  obtain ⟨Good, hGood⟩ : ∃ Good : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k)
      (D * P.Hk D M e k) (P.Hk D M e k) M M' → Prop, ∀ k K, Good k K ↔
        K.Dens (Real.exp (s * (1 - P.th ^ k)) * G) :=
    ⟨fun k K => _, fun k K => Iff.rfl⟩
  have key : ∀ k (K : {K : T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k)
      (D * P.Hk D M e k) (P.Hk D M e k) M M' // Good k K}),
      ∃ K₁ : {K : T.Couples P (𝒜 (k + 1)) (𝒜' (k + 1)) (P.ek e (k + 1)) (P.hk C e η (k + 1))
        (D * P.Hk D M e (k + 1)) (P.Hk D M e (k + 1)) M M' // Good (k + 1) K},
        (K₁.1.Cos (P.ek e (k + 1)) ∧ K₁.1.Edge (P.ek e (k + 1) ^ (2 * P.bet))) ∧
        K.1.Follows K₁.1 (π k) (Y k) (π' k) (Y' k) ∧
        massOf (𝒜 k) (𝒜' k) K.1.q ≤ massOf (𝒜 (k + 1)) (𝒜' (k + 1)) K₁.1.q +
          ENNReal.ofReal ((κ + D * P.cA D * C ^ P.γ + D + 1) * (P.th ^ k * (η + e ^ P.bet)) *
            (M + (M + M') * W)) := by
    rintro k ⟨K, hK⟩
    have hK1 := (hGood k K).1 hK
    have hek := P.ek_pos (k := k) he
    have hSk := hS.ek_small (k := k + 1) hC0
    have hSk0 := hS.ek_small (k := k) hC0
    have hle : P.ek e (k + 1) ≤ P.ek e k := by
      rw [P.ek_succ]; exact mul_le_of_le_one_left hek.le P.lm'_lt_one.le
    obtain ⟨K₁, a1, a2, a5, a3, a4⟩ := hstep P hP hδ hT _ _ _ _ _ _ _ _ (hG1 k) (hG2 k) (hE.family k)
      (P.ek e k) (P.hk C e η k) (P.Hk D M e k) M M' (Real.exp (s * (1 - P.th ^ k)) * G) W
      (P.ek e (k + 1)) (P.hk C e η (k + 1)) (P.Hk D M e (k + 1)) K hek hSk0.e_le
      (P.hk_nonneg hC0 he hη) (P.Hk_nonneg hD0 hM he) hM hM' (by positivity) hW hK1
      (hS.c0 hC0) (P.ek_pos he) hle hSk.s2 (hS.c2 hC0) (hS.c3 hC0) (hS.c4' hC0) (hS.c5 hC0)
      (hS.c6 hD0 hM) (hE.bdry_le hW1 k) (hE'.bdry_le hW2 k) (hE.bdry_le hW1 _)
      (hE'.bdry_le hW2 _)
    have hd := hdb k
    have hx0 : 0 ≤ P.th ^ k * (η + e ^ P.bet) := by
      have := Real.rpow_nonneg he.le P.bet
      positivity
    have hdens : K₁.Dens (Real.exp (s * (1 - P.th ^ (k + 1))) * G) := by
      refine a1.mono ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hG
      have e1 : s * (1 - P.th ^ (k + 1)) = s * (1 - P.th ^ k) + P.th ^ k * (s * (1 - P.th)) := by
        rw [pow_succ]; ring
      rw [e1, hs1]
      linarith
    refine ⟨⟨K₁, (hGood _ _).2 hdens⟩, ⟨a5, a2⟩, a3, a4.trans (add_le_add le_rfl ?_)⟩
    -- the loss
    have hMW : 0 ≤ (M + M') * W := by positivity
    have hε := hS.epsStar_le (k := k) hC0 hD0 hM
    have hd0 := dbar_nonneg (P := P) hC0 hek (P.hk_nonneg (k := k) hC0 he hη)
    have hp := P.ek_rpow_le (k := k) he P.al_bounds.2.1
    have hp2 : P.ek e k ^ (2 * P.bet) ≤ P.th ^ k * (η + e ^ P.bet) := by
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hth.le k))
      have := Real.rpow_le_rpow_of_exponent_ge he hS.e_le (by linarith : P.bet ≤ 2 * P.bet)
      linarith
    have hε0 : 0 ≤ epsStar P C (P.ek e k) (D * P.Hk D M e k) :=
      epsStar_nonneg hC0 hek (mul_nonneg hD0 (P.Hk_nonneg hD0 hM he))
    have hek2 : 0 ≤ P.ek e k ^ (2 * P.bet) := Real.rpow_nonneg hek.le _
    refine (add_le_add (mul_le_mul_right (K.massOf_le hT (hE.family k) (hE.pairs k)) _)
      le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul hd0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨x, hx⟩ : ∃ x, x = P.th ^ k * (η + e ^ P.bet) := ⟨_, rfl⟩
    rw [← hx] at hd hε hp2 hx0 ⊢
    have hcc : 0 ≤ D * P.cA D * C ^ P.γ := by positivity
    calc _ ≤ κ * x * M + (D * P.cA D * C ^ P.γ * M * x + D * x * ((M + M') * W)) := by gcongr
      _ = (κ + D * P.cA D * C ^ P.γ) * x * M + D * x * ((M + M') * W) := by ring
      _ ≤ (κ + D * P.cA D * C ^ P.γ + D + 1) * x * M +
          (κ + D * P.cA D * C ^ P.γ + D + 1) * x * ((M + M') * W) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hM)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hMW)
      _ = _ := by ring
  choose F hF using key
  have hbase : Good 0 K₀ := (hGood 0 K₀).2 (by
    rw [pow_zero, sub_self, mul_zero, Real.exp_zero, one_mul]; exact d0)
  let R : ∀ k, {K : T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k)
      (D * P.Hk D M e k) (P.Hk D M e k) M M' // Good k K} :=
    fun k => Nat.rec ⟨K₀, hbase⟩ (fun k K => F k K) k
  refine ⟨π, Y, π', Y', fun k => (R k).1, rfl, hG1, hG2, fun k => (hF k (R k)).1, fun k => ?_⟩
  have r1 := (hGood k (R k).1).1 (R k).2
  refine ⟨r1.mono (mul_le_mul_of_nonneg_right ?_ hG), (hF k (R k)).2.1, (hF k (R k)).2.2⟩
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.2 (le_trans ?_ hs2)
  exact mul_le_of_le_one_right hs0 (by linarith [pow_nonneg hth.le k])

end Table

end Billiard3D
