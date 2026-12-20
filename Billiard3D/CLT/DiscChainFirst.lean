module

public import Billiard3D.Equidistribution.DiscStep
public import Billiard3D.Decay.SourceClasses
public import Billiard3D.Equidistribution.CosLast

/-!
# The first disc: a small disc of a source front (for Paper `lem:CLT-tube`)

`Table.first_disc`: around each direction `p₀` of a source whose last contact is far from tangent
there is a disc of the source front, of fixed radius, with the density of the measure `μ^♭` on the
source; it is an initial-standard pair.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {d : ℝ}

/-- A condition used for the source fronts, which follows from the choice of `δ`. -/
lemma Adm.δ_rpow_le (hT : T.Adm P) : (2 * P.δ) ^ (1 - P.γ) ≤ P.sf / 2 := by
  have hδ := P.δ_pos
  have hγ := P.γ_lt
  have hb := P.b_pos
  have h1 : P.δ ≤ (2 * (1 + T.Cref P.toTableConst P.b))⁻¹ ^ 2 :=
    hT.δ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h2 : 2 * P.b⁻¹ ≤ T.Cref P.toTableConst P.b := by
    have k1 := T.Cp_nonneg (c := P.toTableConst) hb
    have k2 : 0 ≤ 4 * T.rmin⁻¹ * √(P.Cg P.b) := by have := T.rmin_pos; positivity
    rw [Table.Cref]; linarith
  have hbi := inv_pos.2 hb
  have h5 : (2 * (1 + T.Cref P.toTableConst P.b))⁻¹ ≤ P.b / 4 := by
    refine (inv_anti₀ (by positivity) (show 4 * P.b⁻¹ ≤ _ by linarith)).trans_eq ?_
    rw [mul_inv, inv_inv]; ring
  have h6 : P.δ ≤ (P.b / 4) ^ 2 := h1.trans (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h5 2)
  have h7 : P.b ≤ 3 / 4 * P.sf := by
    have := P.b_le
    rw [TableConst.sf]; linarith
  have h9 : 2 * P.δ ≤ 1 := by
    have k : (2 * (1 + T.Cref P.toTableConst P.b))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ two_pos (by linarith)
    have := h1.trans (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) k 2)
    norm_num at this ⊢
    linarith
  calc (2 * P.δ) ^ (1 - P.γ) ≤ (2 * P.δ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h9 (by linarith)
    _ = √(2 * P.δ) := (Real.sqrt_eq_rpow _).symm
    _ ≤ P.b / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    _ ≤ P.sf / 2 := by linarith [P.sf_pos]

/-- The directions close to a direction whose last contact is far from tangent are directions of the
source. -/
lemma srcDir_margin (hd : 0 < d) (s : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) : ∃ m > 0, ∀ (i : Fin T.k)
    (n p₀ p : E3), ‖n‖ = 1 → ‖p₀‖ = 1 → ‖p‖ = 1 → p₀ ∈ T.srcDir d i n →
      c₁ ≤ T.cm s (T.srcPt s d i n p₀) → ‖p - p₀‖ ≤ m → p ∈ T.srcDir d i n := by
  obtain ⟨m, hm, hmi⟩ := exists_pos_le_fin fun i : Fin T.k =>
    (by have := T.radius_pos i; positivity :
      0 < (T.radius i * c₁ / (T.radius i + d)) ^ 2 / 4)
  refine ⟨m, hm, fun i n p₀ p hn hp₀ hp h hc hpp => ?_⟩
  have hr := T.radius_pos i
  have hmi := hmi i
  obtain ⟨y, hy⟩ : ∃ y : E3 × E3, y = (T.ctr i 0 + (T.radius i + d) • n, p₀) := ⟨_, rfl⟩
  have hyp : ‖y.2‖ = 1 := by rw [hy]; exact hp₀
  have hym : y ∈ meets (T.ctr i 0) (T.radius i) := hy ▸ h.2
  have h1 := (neg_tanH_src (T := T) (i := i) (d := d) hn hp₀).1
  have e1 : T.cm s (T.srcPt s d i n p₀) =
      (T.radius i)⁻¹ * √(-tanH (T.ctr i 0) (T.radius i) y) := by
    have hsp := (exitAt_spec hr hyp hym).1
    rw [cm, srcPt, flow0_neg_flow0, ← hy, nrm_eq hsp, real_inner_smul_right]
    congr 1
    have k := tanS_add (c := T.ctr i 0) hyp (-tanS (T.ctr i 0) y + √(-tanH (T.ctr i 0)
      (T.radius i) y))
    rw [add_neg_cancel_left] at k
    rw [← k, tanS, real_inner_comm]; rfl
  rw [e1, hy, h1, ← div_eq_inv_mul, le_div_iff₀ hr] at hc
  have hc2 : 0 < 2 * T.radius i * d + d ^ 2 := by positivity
  have h2 : (c₁ * T.radius i) ^ 2 ≤
      ((T.radius i + d) * ⟪n, p₀⟫) ^ 2 - (2 * T.radius i * d + d ^ 2) := by
    refine (Real.le_sqrt' (by positivity)).1 hc
  have h3 : ((T.radius i + d) * T.srcCos d i) ^ 2 = 2 * T.radius i * d + d ^ 2 := by
    rw [srcCos, mul_div_cancel₀ _ (by positivity), Real.sq_sqrt hc2.le]
  obtain ⟨k0, k1⟩ := srcCos_mem (T := T) hd i
  have k2 := (mem_srcDir_iff hd hn hp₀).1 h
  have k3 : ⟪n, p₀⟫ ≤ 1 := by
    have := real_inner_le_norm n p₀
    rwa [hn, hp₀, one_mul] at this
  have h4 : (T.radius i * c₁ / (T.radius i + d)) ^ 2 ≤ ⟪n, p₀⟫ ^ 2 - T.srcCos d i ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    rw [← h3] at h2
    nlinarith
  have h5 : (T.radius i * c₁ / (T.radius i + d)) ^ 2 ≤ 2 * (⟪n, p₀⟫ - T.srcCos d i) := by
    nlinarith
  have h6 : ⟪n, p⟫ = ⟪n, p₀⟫ + ⟪n, p - p₀⟫ := by rw [inner_sub_right]; ring
  have h7 := (abs_le.1 (abs_real_inner_le_norm n (p - p₀))).1
  rw [hn, one_mul] at h7
  refine (mem_srcDir_iff hd hn hp).2 ?_
  have h8 : 0 < (T.radius i * c₁ / (T.radius i + d)) ^ 2 := by positivity
  linarith

set_option maxHeartbeats 1600000 in
/-- **The first disc.** For `R₀` small, the disc of radius `R₀` centred at `p₀` in the front of the
source `(i,n)` is an initial-standard pair, with the density of the source; `V` is its chart, in the
directions. -/
theorem first_disc (hT : T.Adm P) (hZ : 2 * P.sf⁻¹ ≤ P.Z) (hd : 0 < d)
    (hds : ∀ i, 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2) {c₁ η r₀ : ℝ} (hc₁ : 0 < c₁) (hη : 0 < η)
    (hr₀ : 0 < r₀) : ∃ R₀ > 0, R₀ ≤ r₀ ∧ ∃ K₁ ≥ 0, ∀ (i : Fin T.k) (n p₀ : E3), ‖n‖ = 1 → ‖p₀‖ = 1 →
      p₀ ∈ T.srcDir d i n → c₁ ≤ T.cm P.sf (T.srcPt P.sf d i n p₀) →
    ∃ (ℓ : StdPair) (V : E2 → E3) (M : ℝ) (Q : Set E3), T.IsPre P ℓ ∧ ℓ.D = ball 0 R₀ ∧ 0 < M ∧
      V 0 = p₀ ∧ (∀ ξ ∈ ℓ.D, ‖V ξ‖ = 1 ∧ V ξ ∈ T.srcDir d i n ∧
        T.xf P.sf ℓ.toStdGraph ξ = T.srcPt P.sf d i n (V ξ) ∧
        ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph 0‖ ≤ η ∧
        ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph 0‖ ≤ K₁ * √‖ξ‖) ∧
      ContinuousOn (fun ξ => T.xf P.sf ℓ.toStdGraph ξ) ℓ.D ∧
      (∀ p, ‖p‖ = 1 → ‖p - p₀‖ * P.sf < R₀ → ∃ ξ ∈ ℓ.D, V ξ = p) ∧
      (∀ ξ ∈ ℓ.D, ‖ξ‖ ≤ ‖V ξ - p₀‖ * P.sf) ∧
      MeasurableSet Q ∧ (∀ p, ‖p‖ = 1 → (p ∈ Q ↔ ∃ ξ ∈ ℓ.D, V ξ = p)) ∧
      ∀ Φ : E3 → ℝ≥0∞, Measurable Φ → ∫⁻ p in Q, Φ p * ENNReal.ofReal ⟪n, p⟫ ∂area =
        ENNReal.ofReal M * ∫⁻ ξ in ℓ.D, Φ (V ξ) * ENNReal.ofReal (ℓ.ρ ξ) := by
  have hs := P.sf_pos
  have hγ := P.γ_lt
  obtain ⟨s, hsf⟩ : ∃ s, s = P.sf := ⟨_, rfl⟩
  rw [← hsf] at hs
  obtain ⟨m, hm, hmar⟩ := srcDir_margin (T := T) hd s hc₁
  obtain ⟨κ, hκ, hκi⟩ := exists_pos_le_fin fun i : Fin T.k => (srcCos_mem (T := T) hd i).1
  obtain ⟨ρm, -, hρm⟩ := exists_ge_fin T.radius
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (3 * (|ρm| + d) + s) + 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨D₀, hD₀, hD₀1, hDs⟩ := exists_small_rpow (K := (κ⁻¹ + 2) / s) P.c_pos
    (β := 1 - P.γ) (by linarith)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = min (min r₀ (s * m / 2)) (min (min (D₀ / 4) (P.δ / 4))
    (min (s / 4) (s * (η / K) ^ 2 / 2))) := ⟨_, rfl⟩
  have a1 : R₀ ≤ r₀ := hR₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have a2 : R₀ ≤ s * m / 2 := hR₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have a3 : R₀ ≤ D₀ / 4 :=
    hR₀ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have a4 : R₀ ≤ P.δ / 4 :=
    hR₀ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have a5 : R₀ ≤ s / 4 :=
    hR₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a6 : R₀ ≤ s * (η / K) ^ 2 / 2 :=
    hR₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ0 := P.δ_pos
  have hR0 : 0 < R₀ := by rw [hR₀]; positivity
  refine ⟨R₀, hR0, a1, K * √(2 / s), by positivity, fun i n p₀ hn hp₀ hp hcm => ?_⟩
  rw [← hsf] at hcm ⊢
  obtain ⟨R, hR⟩ := exists_rot hp₀
  obtain ⟨z, hz⟩ : ∃ z, z = T.ctr i 0 + (T.radius i + d) • n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set E2, D = ball 0 R₀ := ⟨_, rfl⟩
  have hDn : ∀ ξ ∈ D, ‖ξ‖ < R₀ := fun ξ hξ => by rwa [hD, mem_ball_zero_iff] at hξ
  have hDlt : ∀ ξ ∈ D, ‖ξ‖ < s := fun ξ hξ => by linarith [hDn ξ hξ]
  have h0 : (0 : E2) ∈ D := hD ▸ mem_ball_self hR0
  have hDm : MeasurableSet D := hD ▸ measurableSet_ball
  have hvel : ∀ ξ ∈ D, (capGraph s z R D).vel ξ = capVel s R ξ := fun ξ hξ =>
    (capVel_eq (hDlt ξ hξ)).symm
  have hV0 : capVel s R 0 = p₀ := by rw [capVel_zero hs, hR]
  -- the directions
  have hpos : ∀ ξ ∈ D, ∀ ζ ∈ D, ‖(capGraph s z R D).pos ξ - (capGraph s z R D).pos ζ‖ =
      s * ‖capVel s R ξ - capVel s R ζ‖ := fun ξ hξ ζ hζ => by
    rw [Cap.pos_sub (hDlt ζ hζ) (hDlt ξ hξ), norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      hvel ξ hξ, hvel ζ hζ]
  have hcen : ∀ ξ ∈ D, ‖(capGraph s z R D).pos ξ - (capGraph s z R D).center‖ ≤ 2 * R₀ :=
    fun ξ hξ => (Cap.norm_pos_sub_center_le (hDlt ξ hξ)).trans (by linarith [hDn ξ hξ])
  have hcen0 : (capGraph s z R D).pos 0 = (capGraph s z R D).center := by
    have := Cap.norm_pos_sub_center_le (z := z) (R := R) (D := D) (hDlt 0 h0)
    rw [norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hVξ : ∀ ξ ∈ D, ‖capVel s R ξ - p₀‖ ≤ 2 / s * ‖ξ‖ := fun ξ hξ => by
    have h1 := hpos ξ hξ 0 h0
    rw [hcen0, hV0] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm, ← h1]
    exact Cap.norm_pos_sub_center_le (hDlt ξ hξ)
  have hV : ∀ ξ ∈ D, ‖capVel s R ξ - p₀‖ ≤ 2 * R₀ / s := fun ξ hξ => by
    refine (hVξ ξ hξ).trans ?_
    rw [div_mul_eq_mul_div]
    have := (hDn ξ hξ).le
    gcongr
  have hVm : ∀ ξ ∈ D, ‖capVel s R ξ - p₀‖ ≤ m := fun ξ hξ =>
    (hV ξ hξ).trans (by rw [div_le_iff₀ hs]; linarith)
  have hVh : ∀ ξ ∈ D, ‖capVel s R ξ - p₀‖ ≤ 1 / 2 := fun ξ hξ =>
    (hV ξ hξ).trans (by rw [div_le_iff₀ hs]; linarith)
  have hV1 : ∀ ξ ∈ D, ‖capVel s R ξ‖ = 1 := fun ξ hξ => norm_capVel (hDlt ξ hξ)
  have hVS : ∀ ξ ∈ D, capVel s R ξ ∈ T.srcDir d i n := fun ξ hξ =>
    hmar i n p₀ _ hn hp₀ (hV1 ξ hξ) hp hcm (hVm ξ hξ)
  have hVn : ∀ ξ ∈ D, κ ≤ ⟪n, capVel s R ξ⟫ := fun ξ hξ =>
    (hκi i).trans ((mem_srcDir_iff hd hn (hV1 ξ hξ)).1 (hVS ξ hξ)).le
  have hVp : ∀ ξ ∈ D, 1 / 2 ≤ ⟪p₀, capVel s R ξ⟫ := fun ξ hξ => by
    have e : ⟪p₀, capVel s R ξ⟫ = 1 + ⟪p₀, capVel s R ξ - p₀⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hp₀]; ring
    have := (abs_le.1 (abs_real_inner_le_norm p₀ (capVel s R ξ - p₀))).1
    rw [hp₀, one_mul] at this
    linarith [hVh ξ hξ]
  -- the density
  obtain ⟨f, hf⟩ : ∃ f : E2 → ℝ, f = fun ξ => ⟪n, capVel s R ξ⟫ / ⟪p₀, capVel s R ξ⟫ := ⟨_, rfl⟩
  have hcv : Continuous (capVel s R) := continuous_capVel
  have hfc : ContinuousOn f D := by
    rw [hf]
    exact ContinuousOn.div (continuous_const.inner hcv).continuousOn
      (continuous_const.inner hcv).continuousOn fun ξ hξ =>
        (one_half_pos.trans_le (hVp ξ hξ)).ne'
  have hfpos : ∀ ξ ∈ D, 0 < f ξ := fun ξ hξ => by
    rw [hf]; exact div_pos (hκ.trans_le (hVn ξ hξ)) (by linarith [hVp ξ hξ])
  have hfle : ∀ ξ ∈ D, f ξ ≤ 2 := fun ξ hξ => by
    have h1 := real_inner_le_norm n (capVel s R ξ)
    rw [hn, hV1 ξ hξ, one_mul] at h1
    rw [hf]
    exact (div_le_iff₀ (by linarith [hVp ξ hξ])).2 (by linarith [hVp ξ hξ])
  have hfin : volume D < ∞ := hD ▸ measure_ball_lt_top
  have hfi : IntegrableOn f D := by
    refine ⟨hfc.aestronglyMeasurable hDm, HasFiniteIntegral.restrict_of_bounded 2 hfin ?_⟩
    filter_upwards [ae_restrict_mem hDm] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_pos (hfpos ξ hξ)]
    exact hfle ξ hξ
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = ∫ ξ in D, f ξ := ⟨_, rfl⟩
  have hM₀0 : 0 < M₀ := by
    rw [hM₀]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hfi).2 ?_
    · filter_upwards [ae_restrict_mem hDm] with x hx using (hfpos x hx).le
    · rw [inter_eq_right.2 fun x hx => (hfpos x hx).ne', hD]
      exact measure_ball_pos _ _ hR0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StdPair,
      ℓ = { toStdGraph := capGraph s z R D, ρ := fun ξ => M₀⁻¹ * f ξ } :=
    ⟨_, rfl⟩
  have eW : ℓ.toStdGraph = capGraph s z R D := by rw [hℓ]
  have eD : ℓ.D = D := by rw [hℓ]; rfl
  have eρ : ℓ.ρ = fun ξ => M₀⁻¹ * f ξ := by rw [hℓ]
  have hdens : ℓ.ρ ∈ P.densities (capGraph s z R D) := by
    rw [eρ]
    refine ⟨continuousOn_const.mul hfc, fun ξ hξ => mul_pos (inv_pos.2 hM₀0) (hfpos ξ hξ),
      fun ξ hξ ζ hζ => ?_, ?_⟩
    · obtain ⟨t, ht⟩ : ∃ t, t = ‖capVel s R ξ - capVel s R ζ‖ := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
      rw [hpos ξ hξ ζ hζ, ← ht, mul_div_mul_left _ _ (inv_pos.2 hM₀0).ne']
      have hst : s * t ≤ D₀ := by
        rw [ht, ← hpos ξ hξ ζ hζ]
        have := norm_sub_le_norm_sub_add_norm_sub ((capGraph s z R D).pos ξ)
          (capGraph s z R D).center ((capGraph s z R D).pos ζ)
        rw [norm_sub_rev (capGraph s z R D).center] at this
        linarith [hcen ξ hξ, hcen ζ hζ]
      have b1 : ⟪n, capVel s R ξ⟫ / ⟪n, capVel s R ζ⟫ ≤ Real.exp (κ⁻¹ * t) := by
        have k1 := hκ.trans_le (hVn ζ hζ)
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [div_le_iff₀ k1]
        have k2 := (abs_le.1 (abs_real_inner_le_norm n (capVel s R ξ - capVel s R ζ))).2
        rw [hn, one_mul, ← ht, inner_sub_right] at k2
        have k3 : t ≤ κ⁻¹ * t * ⟪n, capVel s R ζ⟫ := by
          rw [mul_right_comm]
          refine le_mul_of_one_le_left ht0 ?_
          rw [← inv_mul_cancel₀ hκ.ne']
          exact mul_le_mul_of_nonneg_left (hVn ζ hζ) (inv_pos.2 hκ).le
        linarith
      have b2 : ⟪p₀, capVel s R ζ⟫ / ⟪p₀, capVel s R ξ⟫ ≤ Real.exp (2 * t) := by
        have k1 := hVp ξ hξ
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [div_le_iff₀ (by linarith)]
        have k2 := (abs_le.1 (abs_real_inner_le_norm p₀ (capVel s R ζ - capVel s R ξ))).2
        rw [hp₀, one_mul, norm_sub_rev, ← ht, inner_sub_right] at k2
        nlinarith
      have e1 : f ξ / f ζ = ⟪n, capVel s R ξ⟫ / ⟪n, capVel s R ζ⟫ *
          (⟪p₀, capVel s R ζ⟫ / ⟪p₀, capVel s R ξ⟫) := by
        have k1 := (hκ.trans_le (hVn ζ hζ)).ne'
        have k2 : ⟪p₀, capVel s R ξ⟫ ≠ 0 := by linarith [hVp ξ hξ]
        have k3 : ⟪p₀, capVel s R ζ⟫ ≠ 0 := by linarith [hVp ζ hζ]
        rw [hf]; field_simp
      rw [e1]
      refine (mul_le_mul b1 b2 (div_nonneg (by linarith [hVp ζ hζ]) (by linarith [hVp ξ hξ]))
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hst0 : 0 ≤ s * t := by positivity
      have e2 : s * t = (s * t) ^ (1 - P.γ) * (s * t) ^ P.γ := by
        rw [← Real.rpow_add_of_nonneg hst0 (by linarith) P.γ_pos.le, sub_add_cancel, Real.rpow_one]
      calc κ⁻¹ * t + 2 * t = (κ⁻¹ + 2) / s * (s * t) := by field_simp
        _ = (κ⁻¹ + 2) / s * (s * t) ^ (1 - P.γ) * (s * t) ^ P.γ := by rw [mul_assoc, ← e2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hDs _ hst0 hst) (Real.rpow_nonneg hst0 _)
    · change ∫ ξ in D, M₀⁻¹ * f ξ = 1
      rw [integral_const_mul, ← hM₀, inv_mul_cancel₀ hM₀0.ne']
  -- the graph
  have hgr : P.IsGraph P.a₀ (capGraph s z R D) := by
    rw [hsf]
    refine Cap.isGraph hZ (hD ▸ admissible_ball hR0) ?_ (hD ▸ noSlits_ball hR0) h0 (ρ := R₀)
      (by linarith) (by rw [← hsf]; linarith) (fun ξ hξ => (hDn ξ hξ).le) hT.δ_rpow_le
    rw [hD]
    have := (convex_ball (0 : E2) R₀).contractibleSpace ⟨0, mem_ball_self hR0⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : E2) R₀))
  obtain ⟨r1, r2, r3⟩ := Table.Cap.isReady (T := T) (P := P) (i := i) (R := R) (D := D) hT.const hd
    (hds i) hn (hsf ▸ hDlt) fun ξ hξ => by
      rw [← hz, ← hsf, hvel ξ hξ]; exact hVS ξ hξ
  rw [← hz, ← hsf] at r1 r2 r3
  have hin : P.IsInitialPairOf T ℓ := by
    rw [hℓ] at hdens ⊢
    exact ⟨⟨hgr.mono P.aplus_le, hdens⟩, r2⟩
  have hstd : P.IsStdPairOf T ℓ := Params.isStdPairOf_iff.2
    ⟨Params.ΓplusOf_subset_ΓOf ⟨hin.graph, hin.inConfig⟩, hin.density⟩
  have hxf : ∀ ξ ∈ D, T.xf s ℓ.toStdGraph ξ = T.srcPt s d i n (capVel s R ξ) := fun ξ hξ => by
    rw [eW, r3 ξ hξ, hvel ξ hξ]
  have hhol : ∀ ξ ∈ D, ∀ ζ ∈ D, ‖T.xf s ℓ.toStdGraph ξ - T.xf s ℓ.toStdGraph ζ‖ ≤
      K * √‖capVel s R ξ - capVel s R ζ‖ := fun ξ hξ ζ hζ => by
    rw [hxf ξ hξ, hxf ζ hζ]
    refine (srcPt_holder hs.le hd hn (hV1 ξ hξ) (hV1 ζ hζ) (hVS ξ hξ) (hVS ζ hζ)).trans ?_
    have := (hρm i).trans (le_abs_self ρm)
    rw [hK]; gcongr
  -- the set of the directions
  obtain ⟨Q, hQ⟩ : ∃ Q : Set E3, Q = {p | 0 < ⟪R e3, p⟫} ∩ {p | ‖capCoord s R p‖ < R₀} := ⟨_, rfl⟩
  have hQo : IsOpen Q := by
    have := continuous_capCoord (s := s) (R := R)
    rw [hQ]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hQD : capDom s R Q = D := by
    ext ξ
    constructor
    · rintro ⟨-, h2⟩
      rw [hQ] at h2
      have := h2.2
      rw [mem_ofPred_eq, capCoord_capVel hs] at this
      rw [hD, mem_ball_zero_iff]; exact this
    · intro hξ
      refine ⟨hDlt ξ hξ, ?_⟩
      rw [hQ]
      refine ⟨?_, ?_⟩
      · change 0 < ⟪R e3, capVel s R ξ⟫
        rw [hR]; linarith [hVp ξ hξ]
      · rw [mem_ofPred_eq, capCoord_capVel hs]; exact hDn ξ hξ
  have hQm : ∀ p, ‖p‖ = 1 → (p ∈ Q ↔ ∃ ξ ∈ D, capVel s R ξ = p) := fun p hp1 => by
    constructor
    · intro h
      rw [hQ] at h
      refine ⟨capCoord s R p, ?_, (capVel_capCoord hs hp1 h.1).2⟩
      rw [hD, mem_ball_zero_iff]; exact h.2
    · rintro ⟨ξ, hξ, rfl⟩
      rw [← hQD] at hξ
      exact hξ.2
  have e2 : ∀ p, ‖capCoord s R p‖ ≤ ‖p - p₀‖ * s := fun p => by
    have e0 : capCoord s R p₀ = 0 := by rw [← hV0, capCoord_capVel hs]
    have e1 : capCoord s R p = projE (R.symm (s • (p - p₀))) := by
      rw [← sub_zero (capCoord s R p), ← e0, capCoord, capCoord, ← map_sub, ← map_sub, smul_sub]
    rw [e1]
    refine (norm_projE_le _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
  refine ⟨ℓ, capVel s R, M₀ / s ^ 2, Q, ⟨hstd, ℓ, 0, hin, by rw [eW]; exact r1, .refl⟩,
    by rw [eD, hD], by positivity, hV0, fun ξ hξ => ?_, ?_, fun p hp1 hlt => ?_,
    fun ξ _ => ?_, hQo.measurableSet,
    fun p hp1 => by rw [eD]; exact hQm p hp1, fun Φ hΦ => ?_⟩
  · rw [eD] at hξ
    refine ⟨hV1 ξ hξ, hVS ξ hξ, hxf ξ hξ, (hhol ξ hξ 0 h0).trans ?_,
      (hhol ξ hξ 0 h0).trans ?_⟩
    · rw [hV0, ← le_div_iff₀' hK0]
      refine Real.sqrt_le_iff.2 ⟨by positivity, (hV ξ hξ).trans ?_⟩
      rw [div_le_iff₀ hs]; linarith
    · rw [hV0, mul_assoc, ← Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hVξ ξ hξ)) hK0.le
  · rw [eD]
    refine ContinuousOn.congr (f := fun ξ => T.srcPt s d i n (capVel s R ξ)) ?_ fun ξ hξ => hxf ξ hξ
    intro ξ hξ
    have h1 : Tendsto (fun ζ => K * √‖capVel s R ζ - capVel s R ξ‖) (𝓝[D] ξ) (𝓝 0) := by
      have : Continuous fun ζ => K * √‖capVel s R ζ - capVel s R ξ‖ := by fun_prop
      have h2 := this.tendsto ξ
      simp only [sub_self, norm_zero, Real.sqrt_zero, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ h1)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [dist_eq_norm, ← hxf ζ hζ, ← hxf ξ hξ]
    exact hhol ζ hζ ξ hξ
  · have h1 : 0 < ⟪R e3, p⟫ := by
      rw [hR]
      have e : ⟪p₀, p⟫ = 1 + ⟪p₀, p - p₀⟫ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hp₀]; ring
      have k := (abs_le.1 (abs_real_inner_le_norm p₀ (p - p₀))).1
      rw [hp₀, one_mul] at k
      have : ‖p - p₀‖ < 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
    obtain ⟨k1, k2⟩ := capVel_capCoord hs hp1 h1
    refine ⟨capCoord s R p, ?_, k2⟩
    rw [eD, hD, mem_ball_zero_iff]
    exact (e2 p).trans_lt hlt
  · have := e2 (capVel s R ξ)
    rwa [capCoord_capVel hs] at this
  · have hm1 : Measurable fun p : E3 => Φ p * ENNReal.ofReal (⟪n, p⟫ / ⟪p₀, p⟫) :=
      hΦ.mul (Measurable.ennreal_ofReal (by fun_prop))
    have h1 := lintegral_capDom (R := R) hs hQo (fun p hp _ => by rw [hQ] at hp; exact hp.1) hm1
    rw [hQD] at h1
    have h2 : ∫⁻ p in Q, Φ p * ENNReal.ofReal (⟪n, p⟫ / ⟪p₀, p⟫) * ENNReal.ofReal ⟪R e3, p⟫ ∂area =
        ∫⁻ p in Q, Φ p * ENNReal.ofReal ⟪n, p⟫ ∂area := by
      refine setLIntegral_congr_fun hQo.measurableSet fun p hp => ?_
      have h3 : 0 < ⟪p₀, p⟫ := by rw [hQ] at hp; rw [← hR]; exact hp.1
      change Φ p * ENNReal.ofReal (⟪n, p⟫ / ⟪p₀, p⟫) * ENNReal.ofReal ⟪R e3, p⟫ = _
      rw [hR, mul_assoc, ← ENNReal.ofReal_mul' h3.le, div_mul_cancel₀ _ h3.ne']
    rw [h2] at h1
    have h4 : ∫⁻ ξ in D, Φ (capVel s R ξ) * ENNReal.ofReal (ℓ.ρ ξ) = ENNReal.ofReal M₀⁻¹ *
        ∫⁻ ξ in D, Φ (capVel s R ξ) * ENNReal.ofReal (⟪n, capVel s R ξ⟫ / ⟪p₀, capVel s R ξ⟫) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hDm fun ξ _ => ?_
      rw [eρ]
      change Φ (capVel s R ξ) * ENNReal.ofReal (M₀⁻¹ * f ξ) = _
      rw [ENNReal.ofReal_mul (inv_pos.2 hM₀0).le, hf]
      ring
    rw [eD, h4, h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show M₀ / s ^ 2 * M₀⁻¹ * s ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul]

end Table

end Billiard3D
