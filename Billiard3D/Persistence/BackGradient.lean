module

public import Billiard3D.Persistence.LastCollision

/-!
# The derivative of the time elapsed since the last collision (for Paper `prop:persistence`)

On the leaf of a pair the derivative of `back` is Hölder, with a constant that does not depend on the
angle at the last collision.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {ξ ζ : E2}

lemma IsPair.continuousAt_lastCol (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    ContinuousAt (T.lastCol ℓ) ξ := by
  have h1 := h.continuousAt_phase hξ
  have h2 := h.continuousAt_back hT hξ
  change ContinuousAt (fun ζ => ((ℓ.phase ζ).1 + (-T.back (ℓ.phase ζ)) • (ℓ.phase ζ).2,
    (ℓ.phase ζ).2)) ξ
  exact (h1.fst.add (h2.neg.smul h1.snd)).prodMk h1.snd

/-- The last collision points are on the obstacle, hence the derivative of `back`. -/
lemma IsPair.back_deriv (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {m : E2 →L[ℝ] ℝ}
    (hm : HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hi : ‖(T.lastCol ℓ ξ).1 - T.ctr i z‖ = T.radius i) (v : E2) :
    m v * ⟪ℓ.vel ξ, (T.lastCol ℓ ξ).1 - T.ctr i z⟫ =
      ⟪ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, 0), (T.lastCol ℓ ξ).1 - T.ctr i z⟫ := by
  have h1 : HasFDerivAt (fun ζ => (ζ, -T.back (ℓ.phase ζ)))
      ((ContinuousLinearMap.id ℝ E2).prod (-m)) ξ := (hasFDerivAt_id ξ).prodMk hm.neg
  have h2 := HasFDerivAt.comp (g := ℓ.tube) ξ (StdGraph.hasFDerivAt_tube (W := ℓ.toStdGraph)
    (x := (ξ, -T.back (ℓ.phase ξ))) (h.contDiffAt_G hξ)) h1
  have h3 := (h2.sub_const (T.ctr i z)).norm_sq
  have hobs : ∀ᶠ ζ in 𝓝 ξ, ‖(T.lastCol ℓ ζ).1 - T.ctr i z‖ = T.radius i := by
    refine (tendsto_nhdsWithin_iff.2 ⟨h.continuousAt_lastCol hT hξ, ?_⟩).eventually
      (hT.const.sep.eventually_obs hi)
    filter_upwards [h.std.isGen.graph.mem_nhds hξ] with ζ hζ using
      MPos_subset_M (h.base hT hζ).1
  have h4 : HasFDerivAt (fun ζ => ‖(ℓ.tube ∘ fun ζ => (ζ, -T.back (ℓ.phase ζ))) ζ - T.ctr i z‖ ^ 2)
      (0 : E2 →L[ℝ] ℝ) ξ := by
    refine (hasFDerivAt_const (T.radius i ^ 2) ξ).congr_of_eventuallyEq ?_
    filter_upwards [hobs] with ζ hζ
    change ‖(T.lastCol ℓ ζ).1 - T.ctr i z‖ ^ 2 = _
    rw [hζ]
  have h5 := congrArg (fun f : E2 →L[ℝ] ℝ => f v) (h3.unique h4)
  have e1 : ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, -m v) =
      ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, 0) - m v • ℓ.vel ξ := by
    simp only [StdGraph.dtube_apply]; module
  have h6 : 2 * ⟪(T.lastCol ℓ ξ).1 - T.ctr i z, ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, -m v)⟫ = 0 := by
    rw [lastCol_fst, inner_sub_left]
    simpa using h5
  rw [e1, inner_sub_right, real_inner_smul_right, real_inner_comm,
    real_inner_comm (ℓ.vel ξ)] at h6
  linarith

/-- The derivative of `back` is bounded. -/
lemma IsPair.back_deriv_le (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |T.back (ℓ.phase ζ) - T.back (ℓ.phase ζ')| ≤ C * ‖ζ - ζ'‖)
    {m : E2 →L[ℝ] ℝ} (hm : HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ) (v : E2) :
    |m v| ≤ C * ‖v‖ := by
  have hL : LipschitzOnWith ⟨C, hC⟩ (fun ζ => T.back (ℓ.phase ζ)) ℓ.D :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm]; exact hlip a ha b hb
  exact m.le_of_opNorm_le (hm.le_of_lipschitzOn (h.std.isGen.graph.mem_nhds hξ) hL) v

/-- The derivative of `back` is `⟪D𝐆 v, 𝐏 + 𝔱⟫`. -/
lemma ColAt.back_deriv (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {m : E2 →L[ℝ] ℝ}
    (hm : HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ) {i : Fin T.k} {z : Fin 3 → ℤ} {n p : E3}
    {X : E3 →ₗ[ℝ] E3} (hc : T.ColAt P ℓ i z n p X ξ) (v : E2) :
    m v = ⟪ℓ.dpos ξ v, ℓ.vel ξ + tangVec (T.radius i)⁻¹ n p (T.back (ℓ.phase ξ)) X⟫ := by
  have hr := T.radius_pos i
  obtain ⟨b, hb⟩ : ∃ b, b = T.back (ℓ.phase ξ) := ⟨_, rfl⟩
  have hb1 : P.τmin / 4 ≤ b := by
    rw [hb]; exact P.toTableConst.four_sf ▸ by linarith [(h.flat_point hT hξ).1]
  have hb2 : b ≤ P.τmax := hb ▸ (h.hasPast hT).back_le hT hξ
  have hb0 : 0 ≤ b := by linarith [P.τmin_pos]
  have hi : ‖(T.lastCol ℓ ξ).1 - T.ctr i z‖ = T.radius i := by
    rw [hc.point, norm_smul, hc.norm_n, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have k1 := h.back_deriv hT hξ hm hi v
  rw [hc.point, real_inner_smul_right, real_inner_smul_right, ← hb] at k1
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = thetaOp (T.radius i)⁻¹ n p X := ⟨_, rfl⟩
  have hΘ0 := hc.theta_nonneg
  have hcurv := hc.curv
  rw [← hΘ] at hΘ0 hcurv
  rw [← hb] at hcurv ⊢
  have hu := isUnit_one_add_smul hb0 hΘ0
  obtain ⟨u, hu1⟩ := exists_resolvent hu (ℓ.dpos ξ v)
  have e1 : ℓ.dvel ξ v = Θ u := by
    rw [← StdGraph.B_dpos, ← hu1, ← ContinuousLinearMap.coe_coe, hcurv, Uop_apply_add hu]
  have e2 : ℓ.dtube (ξ, -b) (v, 0) = u := by
    have : ℓ.dtube (ξ, -b) (v, 0) = ℓ.dpos ξ v - b • ℓ.dvel ξ v := by
      simp only [StdGraph.dtube_apply]; module
    rw [this, e1, ← hu1, add_sub_cancel_right]
  have e3 : ⟪u, ℓ.vel ξ⟫ = ⟪ℓ.dpos ξ v, ℓ.vel ξ⟫ := by
    have k := ℓ.inner_dvel_vel ξ v
    rw [e1] at k
    rw [← hu1, inner_add_left, real_inner_smul_left, k, mul_zero, add_zero]
  have hk := hc.cos_pos
  have k2 := inner_resolvent_eta (u := u) hb0 hk
    ((T.mtan_pos P.b_pos).trans_le (hc.le_tangFac hT hb1 hb2)) hc.symm hc.theta0_nonneg
  rw [← hΘ, hu1, hc.etaOut_eq, hc.cos_eq, inner_sub_right, real_inner_smul_right, e3] at k2
  rw [hc.cos_eq] at hk
  rw [e2] at k1
  have k3 : m v * ⟪ℓ.vel ξ, n⟫ = ⟪u, n⟫ := by
    refine mul_left_cancel₀ hr.ne' ?_
    linarith
  refine mul_right_cancel₀ hk.ne' ?_
  rw [k3, inner_add_right]
  linarith

/-- See the docstring of the file. -/
theorem back_grad (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C r₀, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
    ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
      T.Adm P → T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ (m m' : E2 →L[ℝ] ℝ) (r : ℝ),
      HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ →
      HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m' ζ → 0 < r → r ≤ r₀ →
      ‖ξ - ζ‖ ≤ r → ∀ v, |m v - m' v| ≤ C * r ^ γ * ‖v‖ := by
  have hτ := c.τmax_pos
  have hτm := c.τmin_pos
  have hbi := inv_pos.2 hb
  have hR := inv_pos.2 T.rmin_pos
  have hΛ := T.Lth_nonneg hb
  have hCr := T.Creg_nonneg (c := c) hb
  have hμ := T.mtan_pos (c := c) hb
  have hμi := inv_pos.2 hμ
  obtain ⟨C₁, hC₁, hchart⟩ := T.flat_chart c ha hb
  have hC₁0 : 0 < C₁ := by linarith
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * b⁻¹ + 2 * Z + 0 * (4 * Z * b⁻¹ + 2 * Z) + 2 * b⁻¹ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 2 + c.τmax * (2 * b⁻¹) + C₁ := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = C₁ + 2 * (T.rmin⁻¹ * L + 2 * b⁻¹) + 2 * Z + 2 * T.Creg c b := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (T.mtan c b)⁻¹ * (1 + c.τmax + T.Lth b) +
    (T.mtan c b)⁻¹ * (T.mtan c b)⁻¹ *
      (1 + 2 * T.rmin⁻¹ * (1 + c.τmax * (2 + c.τmax + T.Lth b))) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 2 * A * (1 + (T.mtan c b)⁻¹) + 2 * (2 * b⁻¹ + Q * E) := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  refine ⟨1 + C₂, 1 / 2, by linarith, by norm_num, le_rfl, ?_⟩
  rintro P ℓ rfl rfl rfl rfl rfl hT h ξ hξ ζ hζ m m' r hm hm' hr hrr hd v
  have hg := h.std.isGen.graph
  have hs := hg.smallLeaf P.a_pos.le
  have hr1 : r ≤ 1 := by linarith
  have hγ1 : P.γ ≤ 1 := by linarith [P.γ_lt]
  have hrγ : r ≤ r ^ P.γ := Real.self_le_rpow_of_le_one hr.le hr1 hγ1
  have hrγ0 : 0 ≤ r ^ P.γ := hr.le.trans hrγ
  have h2γ : (2 * r) ^ P.γ ≤ 2 * r ^ P.γ := by
    rw [Real.mul_rpow two_pos.le hr.le]
    refine mul_le_mul_of_nonneg_right ?_ hrγ0
    calc (2 : ℝ) ^ P.γ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ1
      _ = 2 := Real.rpow_one 2
  have hback := ((hchart P ℓ rfl rfl rfl hT h ξ hξ ζ hζ).1).trans
    (mul_le_mul_of_nonneg_left hd hC₁0.le)
  have t1 := (h.hasPast hT).back_le hT hξ
  have t2 := (h.hasPast hT).back_le hT hζ
  have t3 : P.τmin / 4 ≤ T.back (ℓ.phase ξ) :=
    P.toTableConst.four_sf ▸ by linarith [(h.flat_point hT hξ).1]
  have t4 : P.τmin / 4 ≤ T.back (ℓ.phase ζ) :=
    P.toTableConst.four_sf ▸ by linarith [(h.flat_point hT hζ).1]
  have t30 : 0 ≤ T.back (ℓ.phase ξ) := by linarith
  have t40 : 0 ≤ T.back (ℓ.phase ζ) := by linarith
  -- the last collision points
  have hp1 : ‖ℓ.pos ξ - ℓ.pos ζ‖ ≤ 2 * r := (hs.norm_pos_sub_le hζ hξ).trans (by linarith)
  have hv1 : ‖ℓ.vel ξ - ℓ.vel ζ‖ ≤ 2 * P.b⁻¹ * r := (hs.norm_vel_sub_le hζ hξ).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have hq : ‖(T.lastCol ℓ ξ).1 - (T.lastCol ℓ ζ).1‖ ≤ L * r := by
    have e : (T.lastCol ℓ ξ).1 - (T.lastCol ℓ ζ).1 = (ℓ.pos ξ - ℓ.pos ζ) -
        T.back (ℓ.phase ξ) • (ℓ.vel ξ - ℓ.vel ζ) -
        (T.back (ℓ.phase ξ) - T.back (ℓ.phase ζ)) • ℓ.vel ζ := by
      change (ℓ.pos ξ + (-T.back (ℓ.phase ξ)) • ℓ.vel ξ) -
        (ℓ.pos ζ + (-T.back (ℓ.phase ζ)) • ℓ.vel ζ) = _
      module
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg t30, hL]
    have := mul_le_mul t1 hv1 (norm_nonneg _) hτ.le
    linarith
  obtain ⟨i, z, n, p, X, hcol, hreg⟩ := h.pastReg hT
  have c1 := hcol ξ hξ
  have c2 := hcol ζ hζ
  have hΘ := hreg ξ hξ ζ hζ
  have hR0 := T.radius_pos i
  have hRi : (T.radius i)⁻¹ ≤ T.rmin⁻¹ := inv_anti₀ T.rmin_pos (T.rmin_le i)
  have hRi0 := inv_pos.2 hR0
  -- the bound of all the variations
  obtain ⟨e, he⟩ : ∃ e, e = E * r ^ P.γ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hnn : ‖n ξ - n ζ‖ ≤ T.rmin⁻¹ * L * r := by
    have e1 : n ξ - n ζ = (T.radius i)⁻¹ • ((T.lastCol ℓ ξ).1 - (T.lastCol ℓ ζ).1) := by
      rw [← sub_sub_sub_cancel_right (T.lastCol ℓ ξ).1 (T.lastCol ℓ ζ).1 (T.ctr i z), c1.point, c2.point, ← smul_sub,
        inv_smul_smul₀ hR0.ne']
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hRi0, mul_assoc]
    exact mul_le_mul hRi hq (norm_nonneg _) hR.le
  have hkk : |⟪ℓ.vel ξ, n ξ⟫ - ⟪ℓ.vel ζ, n ζ⟫| ≤ ‖n ξ - n ζ‖ + ‖ℓ.vel ξ - ℓ.vel ζ‖ := by
    have e1 : ⟪ℓ.vel ξ, n ξ⟫ - ⟪ℓ.vel ζ, n ζ⟫ = ⟪ℓ.vel ξ, n ξ - n ζ⟫ + ⟪ℓ.vel ξ - ℓ.vel ζ, n ζ⟫ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans_eq ?_)
      ((abs_real_inner_le_norm _ _).trans_eq ?_))
    · rw [ℓ.norm_vel, one_mul]
    · rw [c2.norm_n, mul_one]
  have hηη : ‖etaOut (n ξ) (p ξ) - etaOut (n ζ) (p ζ)‖ ≤
      2 * (‖n ξ - n ζ‖ + ‖ℓ.vel ξ - ℓ.vel ζ‖) := by
    rw [c1.etaOut_eq, c2.etaOut_eq]
    have e1 : n ξ - ⟪ℓ.vel ξ, n ξ⟫ • ℓ.vel ξ - (n ζ - ⟪ℓ.vel ζ, n ζ⟫ • ℓ.vel ζ) = (n ξ - n ζ) -
        (⟪ℓ.vel ξ, n ξ⟫ - ⟪ℓ.vel ζ, n ζ⟫) • ℓ.vel ξ - ⟪ℓ.vel ζ, n ζ⟫ • (ℓ.vel ξ - ℓ.vel ζ) := by
      module
    have k : |⟪ℓ.vel ζ, n ζ⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (ℓ.vel ζ) (n ζ)
      rwa [ℓ.norm_vel, c2.norm_n, mul_one] at this
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right k (norm_nonneg (ℓ.vel ξ - ℓ.vel ζ))]
  have hgr : ‖n ξ - n ζ‖ + ‖ℓ.vel ξ - ℓ.vel ζ‖ ≤ (T.rmin⁻¹ * L + 2 * P.b⁻¹) * r ^ P.γ := by
    have k := mul_le_mul_of_nonneg_left hrγ
      (by positivity : 0 ≤ T.rmin⁻¹ * L + 2 * P.b⁻¹)
    linarith
  have hg0 : 0 ≤ (T.rmin⁻¹ * L + 2 * P.b⁻¹) * r ^ P.γ := by positivity
  have w1 : 0 ≤ C₁ * r ^ P.γ := by positivity
  have w2 : 0 ≤ P.Z * r ^ P.γ := by positivity
  have w3 : 0 ≤ T.Creg P.toTableConst P.b * r ^ P.γ := by positivity
  have hee : e = C₁ * r ^ P.γ + 2 * ((T.rmin⁻¹ * L + 2 * P.b⁻¹) * r ^ P.γ) + 2 * (P.Z * r ^ P.γ) +
      2 * (T.Creg P.toTableConst P.b * r ^ P.γ) := by rw [he, hE]; ring
  have hTT : ∀ w, ‖thetaZero (T.radius i)⁻¹ (n ξ) (p ξ) (X ξ) w -
      thetaZero (T.radius i)⁻¹ (n ζ) (p ζ) (X ζ) w‖ ≤ e * ‖w‖ := fun w => by
    refine (norm_apply_le_opN (thetaZero (T.radius i)⁻¹ (n ξ) (p ξ) (X ξ) -
      thetaZero (T.radius i)⁻¹ (n ζ) (p ζ) (X ζ)) w).trans
        (mul_le_mul_of_nonneg_right (hΘ.trans ?_) (norm_nonneg _))
    have k1 : ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ ≤ 2 * r ^ P.γ :=
      (Real.rpow_le_rpow (norm_nonneg _) hp1 P.γ_pos.le).trans h2γ
    have k2 : P.νs P.a ^ P.γ ≤ 1 := (P.toTableConst.νs_rpow_lt_one P.a_pos P.γ_pos).le
    have k3 : P.Z * P.νs P.a ^ P.γ * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ ≤ P.Z * 1 * (2 * r ^ P.γ) := by
      gcongr
    have k4 : T.Creg P.toTableConst P.b * ‖ℓ.pos ξ - ℓ.pos ζ‖ ≤
        T.Creg P.toTableConst P.b * (2 * r ^ P.γ) := by gcongr; linarith
    linarith
  have htt := norm_tangVec_sub_le hμ (c1.le_tangFac hT t3 t1) (c2.le_tangFac hT t4 t2) hΛ hRi0.le t30
    t40 t2 t1 c1.norm_n c1.norm_p c2.norm_n c2.norm_p c1.cos_pos c2.cos_pos c1.nonneg c2.nonneg
    c2.norm_theta0_le (by rw [c1.cos_eq, c2.cos_eq]; linarith)
    (hback.trans (by linarith [mul_le_mul_of_nonneg_left hrγ hC₁0.le])) (by linarith) hTT
  have ht1 := (norm_tangVec_le hμ (c1.le_tangFac hT t3 t1) t30 c1.norm_n c1.norm_p
    c1.theta0_nonneg).2
  obtain ⟨x, hx⟩ : ∃ x, x = tangVec (T.radius i)⁻¹ (n ξ) (p ξ) (T.back (ℓ.phase ξ)) (X ξ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = tangVec (T.radius i)⁻¹ (n ζ) (p ζ) (T.back (ℓ.phase ζ)) (X ζ) := ⟨_, rfl⟩
  rw [c1.back_deriv hT h hξ hm v, c2.back_deriv hT h hζ hm' v, ← hx, ← hy]
  rw [← hx, ← hy] at htt
  rw [← hx] at ht1
  have hxy : ‖x - y‖ ≤ Q * E * r ^ P.γ := by
    refine htt.trans ?_
    rw [mul_assoc Q, ← he]
    refine mul_le_mul_of_nonneg_right ?_ he0
    rw [hQ]
    gcongr
  -- the variation of `D𝐆`
  have hdp : ∀ η, ℓ.dtube (η, 0) (v, 0) = ℓ.dpos η v := fun η => by
    simp [StdGraph.dtube_apply]
  have hv0 := norm_nonneg v
  have d1 : ‖ℓ.dpos ζ v‖ ≤ 2 * ‖v‖ := by
    have k := h.norm_dtube_le hζ (r := 0) (U := 0) (by simp) v
    rw [hdp] at k
    linarith
  have d2 : ‖ℓ.dpos ξ v - ℓ.dpos ζ v‖ ≤ 2 * A * r ^ P.γ * ‖v‖ := by
    have k := hg.norm_dtube_sub_le P.a_pos.le (x := (ξ, 0)) (x₀ := (ζ, 0)) (r := r) (U := 0)
      hξ hζ hr hrr hd (by simp [hr.le]) (by simp)
    rw [← hA] at k
    rw [← hdp ξ, ← hdp ζ, ← sub_apply]
    refine (ContinuousLinearMap.le_of_opNorm_le _ k _).trans ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left hv0]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    linarith [mul_le_mul_of_nonneg_left h2γ hA0.le]
  have e1 : ⟪ℓ.dpos ξ v, ℓ.vel ξ + x⟫ - ⟪ℓ.dpos ζ v, ℓ.vel ζ + y⟫ =
      ⟪ℓ.dpos ξ v - ℓ.dpos ζ v, ℓ.vel ξ + x⟫ +
        ⟪ℓ.dpos ζ v, (ℓ.vel ξ - ℓ.vel ζ) + (x - y)⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_add_right]; ring
  rw [e1]
  have f1 : ‖ℓ.vel ξ + x‖ ≤ 1 + (T.mtan P.toTableConst P.b)⁻¹ :=
    (norm_add_le _ _).trans (by rw [ℓ.norm_vel]; linarith)
  have f2 : ‖(ℓ.vel ξ - ℓ.vel ζ) + (x - y)‖ ≤ (2 * P.b⁻¹ + Q * E) * r ^ P.γ := by
    refine (norm_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hrγ (by positivity : 0 ≤ 2 * P.b⁻¹)
    linarith
  refine (abs_add_le _ _).trans ((add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul d2 f1 (norm_nonneg _) (by positivity))) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul d1 f2 (norm_nonneg _) (by positivity)))).trans ?_)
  have : 0 ≤ r ^ P.γ * ‖v‖ := by positivity
  rw [hC₂]
  linarith

end Table

end Billiard3D
