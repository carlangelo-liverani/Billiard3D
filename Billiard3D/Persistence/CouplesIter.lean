module

public import Billiard3D.Persistence.CouplesCos
public import Billiard3D.Persistence.CouplesLoss
public import Billiard3D.Persistence.CouplesNext
public import Billiard3D.Persistence.Loss

/-!
# From one level to the next one, with uniform constants (for Paper `prop:persistence`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

/-- Near the boundary of the pairs of `𝒢` the functions are small. -/
def Couples.Edge (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (r : ℝ) : Prop :=
  ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, K.q i j ξ ≤ M * (r⁻¹ * Metric.infDist ξ (𝒢.pair i).Dᶜ)

/-- The couples `K₁` of a level are obtained from the couples `K` of the level before: `eq:pers-monotone` of Paper
`prop:persistence`, for `𝔮` and, in terms of the measures, for `𝔮'`. -/
structure Couples.Follows (K : T.Couples P 𝒢 𝒢' e h H Hp M M') {e₁ h₁ H₁ Hp₁ : ℝ}
    (K₁ : T.Couples P 𝒢₁ 𝒢₁' e₁ h₁ H₁ Hp₁ M M') (π : 𝒢₁.ι → 𝒢.ι) (Y : 𝒢₁.ι → E2 → E2)
    (π' : 𝒢₁'.ι → 𝒢'.ι) (Y' : 𝒢₁'.ι → E2 → E2) : Prop where
  le : ∀ U U', ∀ w ∈ (𝒢₁.pair U).D, K₁.q U U' w ≤ K.q (π U) (π' U') (Y U w)
  push : ∀ U', ∀ A : Set E2, MeasurableSet A → ∑' U, ENNReal.ofReal (𝒢₁.p U) *
        ∫⁻ w in {w ∈ (𝒢₁.pair U).D | K₁.V U U' w ∈ A},
          ENNReal.ofReal (K₁.q U U' w) ∂(𝒢₁.pair U).chartMeas ≤
      ∑' i, ENNReal.ofReal (𝒢.p i) *
        ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i (π' U') ξ ∈ Y' U' '' (A ∩ (𝒢₁'.pair U').D)},
          ENNReal.ofReal (K.q i (π' U') ξ) ∂(𝒢.pair i).chartMeas

lemma massIn_le {N : StdPair → Set E2} {κ W : ℝ} (hκ : 0 ≤ κ)
    (hN : ∀ i, (𝒢.pair i).chartMeas (N (𝒢.pair i)) ≤ ENNReal.ofReal (κ * (𝒢.pair i).bdry))
    (hW : 𝒢.bdry ≤ ENNReal.ofReal W) : massIn 𝒢 N ≤ ENNReal.ofReal (κ * W) := by
  rw [ENNReal.ofReal_mul hκ]
  refine le_trans ?_ (mul_le_mul_right hW _)
  rw [Coll.bdry, Coll.sum, massIn, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hκ]
  exact mul_le_mul_right (hN i) _

/-- **One step of Paper `prop:persistence`**: the couples of one level give those of the next one. The
constant `D` can be taken larger than any given `D₀`. -/
theorem couples_step (T : Table) (P₀ : Params) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) : ∃ C ≥ 1, ∃ D ≥ D₀, ∃ r₃ > 0, ∃ δ₀ > 0,
    ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll)
    (π : 𝒢₁.ι → 𝒢.ι) (Y : 𝒢₁.ι → E2 → E2) (π' : 𝒢₁'.ι → 𝒢'.ι) (Y' : 𝒢₁'.ι → E2 → E2),
    T.Gen P 𝒢 𝒢₁ π Y → T.Gen P 𝒢' 𝒢₁' π' Y' → P.IsGenFamily 𝒢 →
    ∀ (e h Hp M M' G W e₁ h₁ Hp₁ : ℝ) (K : T.Couples P 𝒢 𝒢' e h (D * Hp) Hp M M'),
    0 < e → e ≤ 1 → 0 ≤ h → 0 ≤ Hp → 0 ≤ M → 0 ≤ M' → 0 ≤ G → 0 ≤ W → K.Dens G →
    C * e ^ (1 - 3 * P.bet) ≤ 1 → 0 < e₁ → e₁ ≤ e → e₁ ^ (2 * P.bet) ≤ r₃ →
    (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e + C * (h * e + (e / e ^ P.bet) ^ (1 + P.γ) +
      e ^ 2 / (e ^ P.bet) ^ 3) ≤ e₁ →
    (1 + 1 / 2 * P.τmin * P.a)⁻¹ * h + C * (e / e ^ P.bet + (e / e ^ P.bet) ^ P.γ) ≤ h₁ →
    C * e ^ (1 - P.bet) ≤ e₁ ^ (2 * P.bet) → C * e ^ (1 - P.bet) ≤ P.sf / 4 →
    P.νs P.a ^ P.γ * Hp + D * M * ((e₁ ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ Hp₁ →
    𝒢.bdry ≤ ENNReal.ofReal W → 𝒢'.bdry ≤ ENNReal.ofReal W →
    𝒢₁.bdry ≤ ENNReal.ofReal W → 𝒢₁'.bdry ≤ ENNReal.ofReal W →
    ∃ K₁ : T.Couples P 𝒢₁ 𝒢₁' e₁ h₁ (D * Hp₁) Hp₁ M M',
      K₁.Dens (Real.exp (dbar P C e h) * G) ∧ K₁.Edge (e₁ ^ (2 * P.bet)) ∧
      K₁.Cos e₁ ∧ K.Follows K₁ π Y π' Y' ∧
      massOf 𝒢 𝒢' K.q ≤ massOf 𝒢₁ 𝒢₁' K₁.q + (ENNReal.ofReal (dbar P C e h) * massOf 𝒢 𝒢' K.q +
        ENNReal.ofReal (epsStar P C e (D * Hp) + D * e ^ (2 * P.bet) * ((M + M') * W))) := by
  obtain ⟨C, hC, hhat⟩ := Couples.exists_hat T P₀
  obtain ⟨δ₁, hδ₁, hhat⟩ := hhat C le_rfl
  obtain ⟨CL, hCL, δ₂, hδ₂, hloss⟩ := loss_sets T P₀ hC
  obtain ⟨δ₃, hδ₃, hsmall⟩ := T.exists_massSmall P₀
  obtain ⟨C₃, r₃, hC₃, hr₃, hnear⟩ := partner_near T P₀.toTableConst P₀.a_pos P₀.b_pos P₀.Z_pos
    P₀.γ_pos
  obtain ⟨Kp, hKp, hpos⟩ := exists_pos_le_xf T P₀.toTableConst P₀.a_pos P₀.b_pos
  have hKf := P₀.one_le_Kf
  have hπ := Real.pi_pos
  obtain ⟨D, hD⟩ : ∃ D, D = Kp + 4 * C₃ * P₀.Kf + (CL + 16 * Real.pi) + D₀ := ⟨_, rfl⟩
  have hD1 : Kp ≤ D := by
    rw [hD]; nlinarith [mul_pos (by linarith : 0 < C₃) (by linarith : 0 < P₀.Kf)]
  have hD2 : 4 * C₃ * P₀.Kf ≤ D := by rw [hD]; nlinarith
  have hD3 : CL + 16 * Real.pi ≤ D := by
    rw [hD]; nlinarith [mul_pos (by linarith : 0 < C₃) (by linarith : 0 < P₀.Kf)]
  have hD4 : D₀ ≤ D := by
    rw [hD]; nlinarith [mul_pos (by linarith : 0 < C₃) (by linarith : 0 < P₀.Kf)]
  refine ⟨C, hC, D, hD4, r₃, hr₃, min δ₁ (min δ₂ δ₃), by positivity, ?_⟩
  intro P hP hδ hT 𝒢 𝒢' 𝒢₁ 𝒢₁' π Y π' Y' hG hG' h𝒢 e h Hp M M' G W e₁ h₁ Hp₁ K he he1 hh hHp hM hM'
    hG0 hW hdens s0 he₁ hee s1 s2 s3 s4 s5 s6 w1 w2 w3 w4
  have hd1 := hδ.trans (min_le_left _ _)
  have hd2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := id hP
  have hβ := P.bet_pos
  obtain ⟨V₁, u₁, hh₁⟩ := hhat P hP hd1 hT 𝒢 𝒢' hG.pairs hG'.pairs e h (D * Hp) Hp M M' K he he1 s0
  let S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h (D * Hp) Hp M M' C C :=
    ⟨hT, he, he1, hh, hC, K, V₁, u₁, hh₁, π, Y, hG, π', Y', hG'⟩
  have hr : 0 < e₁ ^ (2 * P.bet) := Real.rpow_pos_of_pos he₁ _
  have hre : e₁ ^ (2 * P.bet) ≤ e ^ (2 * P.bet) := Real.rpow_le_rpow he₁.le hee (by linarith)
  have hrγ : 0 ≤ ((e₁ ^ (2 * P.bet)) ^ P.γ)⁻¹ := by positivity
  have hKfe : P.Kf = P₀.Kf := by unfold Params.Kf; rw [c1, c3]
  obtain ⟨K₁, q1, q2, q3⟩ := S.exists_next (e₁ := e₁) (h₁ := h₁) (Hp₁ := Hp₁) (C₃ := C₃) (r₃ := r₃)
    (Kp := D) hHp hM' (by linarith) hC₃ (hKp.trans hD1)
    (fun ℓ' hℓ' => hnear P ℓ' c1 c2 c3 c4 c5 hT hℓ')
    (fun ℓ hℓ ξ hξ ζ hζ => (hpos P ℓ c1 c2 c3 hT hℓ ξ hξ ζ hζ).trans
      (mul_le_mul_of_nonneg_right hD1 (norm_nonneg _)))
    he₁ hee s1 s2 s3 s4 s5 (by
      refine le_trans ?_ s6
      rw [hKfe]
      gcongr)
  have hqe : ∀ U U', K₁.q U U' = S.q (e₁ ^ (2 * P.bet)) U U' := fun U U' => by rw [q1]
  have hVe : ∀ U U', K₁.V U U' = S.V U U' := fun U U' => by rw [q2]
  refine ⟨K₁, fun U' A hA => ?_, fun U U' w hw => ?_, fun U U' w hw h0 => ?_,
    ⟨fun U U' w hw => ?_, fun U' A hA => ?_⟩, ?_⟩
  · simp only [hqe, hVe]
    exact S.dens_next hG0 hdens U' A hA
  · rw [hqe]
    have k0 := S.f_nonneg (U' := U') hw
    have k1 : S.f U U' w ≤ M := (S.f_le hw).trans (S.K.le _ _ _ (S.gen.mem hw))
    have e1 := StdPair.edge_nonneg (ℓ := 𝒢₁.pair U) (ξ := w) hr
    unfold Step.q
    split_ifs with hg
    · have e3 := StdPair.edge_nonneg (ℓ := 𝒢₁'.pair U') (ξ := S.V U U' w) hr
      have e4 := StdPair.edge_le_one (ℓ := 𝒢₁'.pair U') (r := e₁ ^ (2 * P.bet)) (ξ := S.V U U' w)
      calc _ ≤ (𝒢₁.pair U).edge (e₁ ^ (2 * P.bet)) w * M :=
            mul_le_mul (mul_le_of_le_one_right e1 e4) k1 k0 e1
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left StdPair.edge_le hM
    · exact mul_nonneg hM (mul_nonneg (inv_pos.2 hr).le Metric.infDist_nonneg)
  · rw [hqe] at h0
    refine (Step.Good.lastCos hw (S.good_of_pos h0)).mono (hee.trans ?_)
    have hβ1 : P.bet ≤ 1 := by
      unfold Params.bet
      have := P.γ_pos
      have := P.γ_lt
      rw [div_le_one (by positivity)]
      linarith
    conv_lhs => rw [← Real.rpow_one e]
    exact Real.rpow_le_rpow_of_exponent_ge he he1 hβ1
  · rw [hqe]
    exact (S.q_le hr hw).trans (S.f_le hw)
  · simp only [hqe, hVe]
    exact S.push_rel hr U' A hA
  · -- the mass
    obtain ⟨N₁, N₂, n1, n2⟩ := hloss P hP hd2 hT e he s0
    have hdist := (hsmall P hP hd3).distE_le
    have hβ1 : 2 * P.bet ≤ 1 := by
      unfold Params.bet
      have := P.γ_pos
      have := P.γ_lt
      rw [← mul_div_assoc, div_le_one (by positivity)]
      linarith
    have he2 : e ≤ e ^ (2 * P.bet) := by
      conv_lhs => rw [← Real.rpow_one e]
      exact Real.rpow_le_rpow_of_exponent_ge he he1 hβ1
    have hclose : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.q i j ξ →
        ‖T.xf P.sf (𝒢.pair i).toStdGraph ξ - T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)‖ ≤
          e ^ (2 * P.bet) := fun i j ξ hξ h0 => by
      refine max_le ?_ (((K.part i j).gap_le ξ hξ h0).trans he2)
      have k := ((K.part i j).partner ξ hξ h0).pos
      change ‖(T.xf P.sf (𝒢.pair i).toStdGraph ξ).1 -
        (T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)).1‖ ≤ _
      rw [← k]
      refine le_trans (le_of_eq ?_) (K.near i j ξ hξ h0)
      change ‖(T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)).1 + K.u i j ξ •
        (𝒢'.pair j).vel (K.V i j ξ) - (T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)).1‖ = _
      rw [add_sub_cancel_left, norm_smul, StdGraph.norm_vel, mul_one, Real.norm_eq_abs]
    have m1 := S.mass_le_hat h𝒢 hM' (N₁ := N₁) (N₂ := N₂) (fun j => (n1 _ (hG'.pairs j)).2.2.1)
      fun i j => n2 _ _ (hG.pairs i) (hG'.pairs j) _ _ _ h (D * Hp) hh (K.part i j) (hclose i j)
    have m2 := S.hat_le_mass hr hM'
    have hm3 : massOf 𝒢₁ 𝒢₁' (S.q (e₁ ^ (2 * P.bet))) = massOf 𝒢₁ 𝒢₁' K₁.q := by rw [q1]
    rw [hm3] at m2
    have hD0 : 0 ≤ D := by linarith
    have hx : 0 ≤ e ^ (2 * P.bet) := Real.rpow_nonneg he.le _
    have b1 := massIn_le (𝒢 := 𝒢) (N := N₁) (by positivity) (fun i => (n1 _ (hG.pairs i)).1) w1
    have b2 := massIn_le (𝒢 := 𝒢') (N := N₂) (by positivity)
      (fun i => (n1 _ (hG'.pairs i)).2.2.2) w2
    have b3 := massIn_le (𝒢 := 𝒢₁) (N := fun ℓ => ℓ.layer (e₁ ^ (2 * P.bet)))
      (κ := 16 * Real.pi * e₁ ^ (2 * P.bet)) (by positivity)
      (fun i => chartMeas_layer_le (hG.pairs₁ i).std.toIsStdPair hdist hr) w3
    have b4 := massIn_le (𝒢 := 𝒢₁') (N := fun ℓ => ℓ.layer (e₁ ^ (2 * P.bet)))
      (κ := 16 * Real.pi * e₁ ^ (2 * P.bet)) (by positivity)
      (fun i => chartMeas_layer_le (hG'.pairs₁ i).std.toIsStdPair hdist hr) w4
    have hε : 0 ≤ epsStar P C e (D * Hp) :=
      epsStar_nonneg (by linarith) he (mul_nonneg (by linarith) hHp)
    refine m1.trans ?_
    refine (add_le_add (add_le_add (add_le_add m2 le_rfl) le_rfl) (add_le_add
      (mul_le_mul_right b1 _) (mul_le_mul_right b2 _))).trans ?_
    have e1 : ENNReal.ofReal M * massIn 𝒢₁ (fun ℓ => ℓ.layer (e₁ ^ (2 * P.bet))) +
        ENNReal.ofReal M' * massIn 𝒢₁' (fun ℓ => ℓ.layer (e₁ ^ (2 * P.bet))) +
        (ENNReal.ofReal M * ENNReal.ofReal (CL * e ^ (2 * P.bet) * W) +
          ENNReal.ofReal M' * ENNReal.ofReal (CL * e ^ (2 * P.bet) * W)) ≤
        ENNReal.ofReal (D * e ^ (2 * P.bet) * ((M + M') * W)) := by
      refine (add_le_add (add_le_add (mul_le_mul_right b3 _) (mul_le_mul_right b4 _)) le_rfl).trans
        ?_
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hM', ← ENNReal.ofReal_mul hM,
        ← ENNReal.ofReal_mul hM', ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hMW : 0 ≤ (M + M') * W := by positivity
      calc _ = (16 * Real.pi * e₁ ^ (2 * P.bet) + CL * e ^ (2 * P.bet)) * ((M + M') * W) := by ring
        _ ≤ (16 * Real.pi * e ^ (2 * P.bet) + CL * e ^ (2 * P.bet)) * ((M + M') * W) := by gcongr
        _ = (CL + 16 * Real.pi) * e ^ (2 * P.bet) * ((M + M') * W) := by ring
        _ ≤ _ := by gcongr
    rw [ENNReal.ofReal_add hε (by positivity)]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl e1)))
    change massOf 𝒢₁ 𝒢₁' K₁.q + _ + ENNReal.ofReal (dbar P C e h) * massOf 𝒢 𝒢' K.q + _ + _ = _
    ring

end Table

end Billiard3D
