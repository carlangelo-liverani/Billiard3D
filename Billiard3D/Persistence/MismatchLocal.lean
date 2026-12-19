import Billiard3D.Coupling.FlatPairs
import Billiard3D.Coupling.GraphFront
import Billiard3D.Coupling.DiscCollisionCore
import Billiard3D.Coupling.JacGap

/-!
# The fronts of a pair on `Σ_♭` and after one collision are differentiable (for Paper `lem:mismatch`)
-/

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {ξ : E2}

/-- The state just after the last collision. -/
lemma IsPair.base (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    flow0 (-T.back (ℓ.phase ξ)) (ℓ.phase ξ) ∈ T.MPos ∧
      T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf (flow0 (-T.back (ℓ.phase ξ)) (ℓ.phase ξ)) := by
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have e : flow0 (-T.back (ℓ.phase ξ)) (ℓ.phase ξ) = w := by
    conv_lhs => rw [hw.eq]
    rw [flow0_flow0, ← hw.eq, add_neg_cancel, flow0_zero']
  rw [e]
  exact ⟨hw.mem, (hw.flat P.sf_pos).1⟩

lemma IsPair.contDiffAt_G (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) : ContDiffAt ℝ 2 ℓ.G ξ :=
  h.std.isGen.graph.contDiffAt_of_mem hξ

lemma IsPair.continuousAt_phase (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) : ContinuousAt ℓ.phase ξ :=
  (StdGraph.contDiffAt_phase (h.contDiffAt_G hξ)).continuousAt

lemma IsPair.continuousAt_back (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    ContinuousAt (fun ζ => T.back (ℓ.phase ζ)) ξ := by
  obtain ⟨C, hC, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hL : LipschitzOnWith ⟨C, by linarith⟩ (fun ζ => T.back (ℓ.phase ζ)) ℓ.D :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm]
      exact (hchart P ℓ rfl rfl rfl hT h a ha b hb).1
  exact hL.continuousOn.continuousAt (h.std.isGen.graph.mem_nhds hξ)

lemma IsPair.continuousAt_xf (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    ContinuousAt (T.xf P.sf ℓ.toStdGraph) ξ := by
  have h1 := h.continuousAt_phase hξ
  have h2 := h.continuousAt_back hT hξ
  change ContinuousAt (fun ζ => ((ℓ.phase ζ).1 + (P.sf - T.back (ℓ.phase ζ)) • (ℓ.phase ζ).2,
    (ℓ.phase ζ).2)) ξ
  exact (h1.fst.add ((continuousAt_const.sub h2).smul h1.snd)).prodMk h1.snd

/-- The time since the last collision is differentiable on the leaf of a pair. -/
lemma IsPair.hasFDerivAt_back (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    ∃ m : E2 →L[ℝ] ℝ, HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ := by
  have hs := P.sf_pos
  have hD := h.std.isGen.graph.mem_nhds hξ
  have hbase := (h.base hT hξ).1
  obtain ⟨h1, i, z, hi, hi2⟩ := hbase
  obtain ⟨b, hb⟩ : ∃ b : E2 → E3 × E3,
      b = fun ζ => flow0 (-T.back (ℓ.phase ζ)) (ℓ.phase ζ) := ⟨_, rfl⟩
  have hbc : ContinuousAt b ξ := by
    have h1 := h.continuousAt_phase hξ
    have h2 := h.continuousAt_back hT hξ
    rw [hb]
    change ContinuousAt (fun ζ => ((ℓ.phase ζ).1 + (-T.back (ℓ.phase ζ)) • (ℓ.phase ζ).2,
      (ℓ.phase ζ).2)) ξ
    exact (h1.fst.add (h2.neg.smul h1.snd)).prodMk h1.snd
  have hbM : ∀ ζ ∈ ℓ.D, b ζ ∈ T.MPos := fun ζ hζ => by rw [hb]; exact (h.base hT hζ).1
  have hobs : ∀ᶠ ζ in 𝓝 ξ, ‖(b ζ).1 - T.ctr i z‖ = T.radius i := by
    have hx : ‖(b ξ).1 - T.ctr i z‖ = T.radius i := by rw [hb]; exact hi
    refine (tendsto_nhdsWithin_iff.2 ⟨hbc, ?_⟩).eventually (hT.const.sep.eventually_obs hx)
    filter_upwards [hD] with ζ hζ using MPos_subset_M (hbM ζ hζ)
  -- the reversed state
  have hrev : ∀ ζ ∈ ℓ.D, ‖(b ζ).1 - T.ctr i z‖ = T.radius i →
      T.IsCol (ℓ.pos ζ, -ℓ.vel ζ) i z (T.back (ℓ.phase ζ)) := fun ζ hζ hz => by
    obtain ⟨-, j, v, h3, h4⟩ := hbM ζ hζ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.obstacle_unique h3 hz)
    have e : ℓ.pos ζ + T.back (ℓ.phase ζ) • -ℓ.vel ζ = (b ζ).1 := by
      rw [hb]
      change _ = ℓ.pos ζ + (-T.back (ℓ.phase ζ)) • ℓ.vel ζ
      module
    have e2 : (b ζ).2 = ℓ.vel ζ := by rw [hb]; rfl
    refine ⟨hs.trans_le (h.flat_point hT hζ).1, ?_, ?_⟩
    · change ‖ℓ.pos ζ + T.back (ℓ.phase ζ) • -ℓ.vel ζ - _‖ = _
      rw [e]; exact h3
    · change ⟪-ℓ.vel ζ, ℓ.pos ζ + T.back (ℓ.phase ζ) • -ℓ.vel ζ - _⟫ < 0
      rw [e, inner_neg_left, ← e2]
      linarith
  have heq : (fun ζ => T.back (ℓ.phase ζ)) =ᶠ[𝓝 ξ]
      fun ζ => colTime (T.ctr i z) (T.radius i) (ℓ.pos ζ, -ℓ.vel ζ) := by
    filter_upwards [hD, hobs] with ζ hζ hz using isCol_eq_colTime (hrev ζ hζ hz)
  have hc := hrev ξ hξ (by rw [hb]; exact hi)
  have hin : ⟪-ℓ.vel ξ, (hit hc).normal⟫ < 0 := by
    change ⟪-ℓ.vel ξ, (T.radius i)⁻¹ • _⟫ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (T.radius_pos i)) hc.2.2
  have hd1 := ((hit hc).fderiv_colTime (T.radius_pos i) hin).1.hasFDerivAt
  have hd2 : HasFDerivAt (fun ζ => (ℓ.pos ζ, -ℓ.vel ζ)) _ ξ :=
    (ℓ.hasFDerivAt_pos (h.contDiffAt_G hξ)).prodMk (ℓ.hasFDerivAt_vel (h.contDiffAt_G hξ)).neg
  exact ⟨_, (HasFDerivAt.comp (g := colTime (T.ctr i z) (T.radius i)) ξ hd1
    hd2).congr_of_eventuallyEq heq⟩

/-- The position on `Σ_♭` in tube coordinates. -/
lemma xf_fst (s : ℝ) (W : StdGraph) (ξ : E2) :
    (T.xf s W ξ).1 = W.tube (ξ, s - T.back (W.phase ξ)) := rfl

/-- The derivative of the position on `Σ_♭`. The multiple of the momentum comes from the flight
time. -/
lemma IsPair.hasFDerivAt_xf (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |T.back (ℓ.phase ζ) - T.back (ℓ.phase ζ')| ≤ C * ‖ζ - ζ'‖) :
    ∃ (f' : E2 →L[ℝ] E3) (m : E2 →ₗ[ℝ] ℝ),
      HasFDerivAt (fun ζ => (T.xf P.sf ℓ.toStdGraph ζ).1) f' ξ ∧ (∀ v, |m v| ≤ C * ‖v‖) ∧
      ∀ v, f' v = ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0) + m v • ℓ.vel ξ := by
  obtain ⟨m, hm⟩ := h.hasFDerivAt_back hT hξ
  have hL : LipschitzOnWith ⟨C, hC⟩ (fun ζ => T.back (ℓ.phase ζ)) ℓ.D :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm]; exact hlip a ha b hb
  have hmC : ‖m‖ ≤ C := hm.le_of_lipschitzOn (h.std.isGen.graph.mem_nhds hξ) hL
  have h1 : HasFDerivAt (fun ζ => (ζ, P.sf - T.back (ℓ.phase ζ)))
      ((ContinuousLinearMap.id ℝ E2).prod (-m)) ξ :=
    (hasFDerivAt_id ξ).prodMk (hm.const_sub P.sf)
  have h2 := HasFDerivAt.comp (g := ℓ.tube) ξ (StdGraph.hasFDerivAt_tube (W := ℓ.toStdGraph)
    (x := (ξ, P.sf - T.back (ℓ.phase ξ))) (h.contDiffAt_G hξ)) h1
  have e : (fun ζ => (T.xf P.sf ℓ.toStdGraph ζ).1) =
      ℓ.tube ∘ fun ζ => (ζ, P.sf - T.back (ℓ.phase ζ)) := rfl
  rw [e]
  refine ⟨_, -(m : E2 →ₗ[ℝ] ℝ), h2, fun v => ?_, fun v => ?_⟩
  · rw [LinearMap.neg_apply, abs_neg]
    exact m.le_of_opNorm_le hmC v
  · rw [ContinuousLinearMap.comp_apply, StdGraph.dtube_apply, StdGraph.dtube_apply]
    simp

/-- The operators `Id + (s_♭-back)B_G` and `Id + uB_ℓ(x)` are invertible for `|u| ≤ s_♭/2`. -/
lemma IsPair.curv_unit (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {u : ℝ}
    (hu : |u| ≤ P.sf / 2) :
    IsUnit (1 + (P.sf - T.back (ℓ.phase ξ)) • (ℓ.B ξ : E3 →ₗ[ℝ] E3)) ∧
      IsUnit (1 + u • T.Bf P.sf ℓ.toStdGraph ξ) := by
  have hs := P.sf_pos
  have hu' := abs_le.1 hu
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have k := (Uop_Uop_sub (hw.isUnit (hs.le.trans hw.le)) (hw.isUnit hs.le)).1
  have k' := (Uop_Uop_sub (hw.isUnit hs.le) (hw.isUnit (by linarith : 0 ≤ P.sf + u))).1
  rw [add_sub_cancel_left, ← (hw.flat hs).2] at k'
  rw [← hw.curv] at k
  exact ⟨k, k'⟩

/-- After the next collision, near a point with no tangential contact before it. -/
lemma IsPair.eventually_Fb (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {i : Fin T.k}
    {z : Fin 3 → ℤ}
    (hc : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    (hn : T.NoTang (T.xf P.sf ℓ.toStdGraph ξ)) :
    ∀ᶠ ζ in 𝓝 ξ, ζ ∈ ℓ.D ∧ T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ζ) =
      flow0 P.sf (colPoint (T.ctr i z) (T.radius i) (ℓ.phase ζ),
        colVel (T.ctr i z) (T.radius i) (ℓ.phase ζ)) := by
  have hs := P.sf_pos
  have hD := h.std.isGen.graph.mem_nhds hξ
  obtain ⟨x, hx⟩ : ∃ x : E2 → E3 × E3, x = T.xf P.sf ℓ.toStdGraph := ⟨_, rfl⟩
  have hxn : ∀ ζ, ‖(x ζ).2‖ = 1 := fun ζ => by rw [hx]; exact ℓ.norm_vel ζ
  have hxc : ContinuousAt x ξ := by rw [hx]; exact h.continuousAt_xf hT hξ
  rw [← hx] at hc hn
  have hout : ∀ j w, T.radius j < ‖(x ξ).1 - T.ctr j w‖ := fun j w => by
    rw [hx]
    exact hT.const.sep.sigma_out hs P.sf_lt_τmin (h.flat_point hT hξ).2.2.1 j w
  obtain ⟨c1, c2⟩ := T.continuousWithinAt_F (hxn ξ) hout ⟨_, i, z, hc⟩ hn
  have hxw : Tendsto x (𝓝 ξ) (𝓝[{y : E3 × E3 | ‖y.2‖ = 1}] x ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨hxc, Eventually.of_forall hxn⟩
  have hpost : ∀ y : E3 × E3, T.HasCol y → (T.F y).1 = y.1 + T.tau1 y • y.2 :=
    fun y hy => post_fst hy
  have hF : Tendsto (fun ζ => T.F (x ζ)) (𝓝 ξ) (𝓝[T.M] T.F (x ξ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨c2.tendsto.comp hxw, ?_⟩
    filter_upwards [hxw.eventually c1] with ζ hζ
    exact MPos_subset_M (post_mem_MPos hζ.1 (hxn ζ))
  have hobs := hF.eventually (hT.const.sep.eventually_obs (i := i) (w := z) (by
    rw [hpost _ ⟨_, i, z, hc⟩]; exact hc.2.1))
  filter_upwards [hD, hxw.eventually c1, hobs] with ζ hζ h1 h2
  refine ⟨hζ, ?_⟩
  obtain ⟨j, v, hj⟩ := isCol_tau1 h1.1
  rw [hpost _ h1.1] at h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.obstacle_unique hj.2.1 h2)
  rw [hx] at hj
  obtain ⟨-, n2, -, n4⟩ := h.flat_next hT hζ
  have hk := (n2 j v).1 hj
  have hp0 : (ℓ.phase ζ).2 ≠ 0 := fun h0 => by
    have : ‖(ℓ.phase ζ).2‖ = 1 := ℓ.norm_vel ζ
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have e1 : T.F (ℓ.phase ζ) = (colPoint (T.ctr j v) (T.radius j) (ℓ.phase ζ),
      colVel (T.ctr j v) (T.radius j) (ℓ.phase ζ)) := by
    rw [F, post_eq hk, (hit hk).state_eq_flowOne (T.radius_pos j) hp0, flowOne,
      ← isCol_eq_colTime hk, sub_self, zero_smul, add_zero]
  have hM : T.F (ℓ.phase ζ) ∈ T.M :=
    MPos_subset_M (post_mem_MPos ⟨_, j, v, hk⟩ (ℓ.norm_vel ζ))
  rw [Fb, n4, hT.const.sep.flow_eq P.sf_lt_τmin hM, e1]

/-- The position after the collision, in the tube coordinates of the front after the collision. -/
def tubeC (c : E3) (r s : ℝ) (W : StdGraph) (x : E2 × ℝ) : E3 :=
  colPoint c r (W.phase x.1) + (s + x.2) • colVel c r (W.phase x.1)

lemma tubeC_eq (c : E3) (r s : ℝ) (W : StdGraph) (ζ : E2) (u : ℝ) : tubeC c r s W (ζ, u) =
    (flow0 u (flow0 s (colPoint c r (W.phase ζ), colVel c r (W.phase ζ)))).1 := by
  rw [flow0_flow0]; rfl

/-- The projection along `p` on the plane `n^⊥`, and the reflection. -/
lemma projOp_eq_reflOp (n p x : E3) (h : ⟪p, n⟫ ≠ 0) :
    projOp n p x = reflOp n x - (⟪x, n⟫ / ⟪p, n⟫) • reflOp n p := by
  rw [projOp_apply, reflOp_apply, reflOp_apply, smul_sub, smul_smul]
  have : ⟪x, n⟫ / ⟪p, n⟫ * (2 * ⟪p, n⟫) = 2 * ⟪x, n⟫ := by field_simp
  rw [this]; module

lemma thetaOp_refl {κ : ℝ} {n p : E3} {X : E3 →ₗ[ℝ] E3} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1)
    (hpn : ⟪p, n⟫ ≠ 0) (hX : X p = 0) : thetaOp κ n p X (reflOp n p) = 0 := by
  rw [thetaOp_eq_Kop hn hp hpn, Kop_apply_pout hn hpn κ hX]

lemma contDiffAt_tubeC {W : StdGraph} (hG : ContDiffAt ℝ 2 W.G ξ) {c : E3} {r s u : ℝ}
    (hD : 0 < colDisc c r (W.phase ξ)) : ContDiffAt ℝ 1 (tubeC c r s W) (ξ, u) := by
  have hp0 : (W.phase ξ).2 ≠ 0 := fun h0 => by
    have hp1 : ‖(W.phase ξ).2‖ = 1 := W.norm_vel ξ
    rw [h0, norm_zero] at hp1; exact zero_ne_one hp1
  have hph : ContDiffAt ℝ 1 (fun x : E2 × ℝ => W.phase x.1) (ξ, u) :=
    ContDiffAt.comp (g := W.phase) (ξ, u) (StdGraph.contDiffAt_phase hG) contDiffAt_fst
  have hfl : ContDiffAt ℝ 1 (fun x : E2 × ℝ => flowOne c r 0 (W.phase x.1)) (ξ, u) :=
    ContDiffAt.comp (g := flowOne c r 0) (ξ, u) (contDiffAt_flowOne hD hp0 0) hph
  have hcT : ContDiffAt ℝ 1 (fun x : E2 × ℝ => colTime c r (W.phase x.1)) (ξ, u) :=
    ContDiffAt.comp (g := colTime c r) (ξ, u) (contDiffAt_colTime hD hp0) hph
  exact (hph.fst.add (hcT.smul hph.snd)).add
    ((contDiffAt_const.add contDiffAt_snd).smul hfl.snd)

/-- The derivative of `tubeC` is the differential of Paper `lem:aa`, up to a multiple of `p₊`. -/
lemma hasStrictFDerivAt_tubeC_aux {W : StdGraph} (hG : ContDiffAt ℝ 2 W.G ξ) {c : E3} {r s u : ℝ}
    (hr : 0 < r) (H : Hit c r (W.phase ξ)) {n : E3} (en : n = H.normal) (hin : ⟪W.vel ξ, n⟫ < 0) :
    ∃ A : E2 × ℝ →L[ℝ] E3, HasStrictFDerivAt (tubeC c r s W) A (ξ, u) ∧
      ∀ v t, A (v, t) = (dPhiOne r⁻¹ n (W.vel ξ) H.τ (H.τ + (s + u))
          (W.dpos ξ v, W.B ξ (W.dpos ξ v))).1 +
        (t - ⟪W.dpos ξ v + H.τ • W.B ξ (W.dpos ξ v), n⟫ / ⟪W.vel ξ, n⟫) • reflOp n (W.vel ξ) := by
  subst en
  have hin' : ⟪(W.phase ξ).2, H.normal⟫ < 0 := hin
  obtain ⟨hD, hp0⟩ := H.colDisc_pos hr hin'
  obtain ⟨c1, d1⟩ := H.fderiv_colPoint hr hin'
  obtain ⟨c2, -⟩ := H.fderiv_colVel hr hin'
  have d2 : ∀ δ, fderiv ℝ (colVel c r) (W.phase ξ) δ =
      dpOne r⁻¹ H.normal (W.vel ξ) H.τ δ := H.fderiv_colVel_eq_dpOne hr hin'
  have dph : HasFDerivAt (fun x : E2 × ℝ => W.phase x.1) _ (ξ, u) :=
    HasFDerivAt.comp (g := W.phase) (ξ, u) (W.hasFDerivAt_phase hG) hasFDerivAt_fst
  have d3 : HasFDerivAt (fun x : E2 × ℝ => s + x.2) (ContinuousLinearMap.snd ℝ E2 ℝ) (ξ, u) :=
    hasFDerivAt_snd.const_add s
  have hd : HasFDerivAt (tubeC c r s W) _ (ξ, u) :=
    (HasFDerivAt.comp (g := colPoint c r) (ξ, u) c1.hasFDerivAt dph).add
      (d3.smul (HasFDerivAt.comp (g := colVel c r) (ξ, u) c2.hasFDerivAt dph))
  refine ⟨_, (contDiffAt_tubeC hG hD).hasStrictFDerivAt hd one_ne_zero, fun v t => ?_⟩
  have e2 : colVel c r (W.phase ξ) = reflOp H.normal (W.vel ξ) := by
    rw [← H.pout_eq hr hp0]; rfl
  have e3 : (((W.dpos ξ).prod (W.dvel ξ)) ∘L ContinuousLinearMap.fst ℝ E2 ℝ) (v, t) =
      (W.dpos ξ v, W.B ξ (W.dpos ξ v)) := by rw [W.B_dpos]; rfl
  have e4 : ∀ (X Y : E3 × E3 →L[ℝ] E3) (Z : E2 × ℝ →L[ℝ] E3 × E3) (a : ℝ) (w : E3) (x : E2 × ℝ),
      (X ∘L Z + (a • (Y ∘L Z) + (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight w)) x =
        X (Z x) + (a • Y (Z x) + x.2 • w) := fun X Y Z a w x => rfl
  rw [e4, e3, d1, d2]
  change projOp H.normal (W.vel ξ) _ + _ = _
  rw [projOp_eq_reflOp _ _ _ hin.ne]
  change _ + ((s + u) • _ + t • colVel c r (W.phase ξ)) = _
  rw [e2]
  simp only [dPhiOne, add_sub_cancel_left]
  change _ - (⟪W.dpos ξ v + H.τ • W.B ξ (W.dpos ξ v), H.normal⟫ / ⟪W.vel ξ, H.normal⟫) •
    reflOp H.normal (W.vel ξ) + _ = _
  module

/-- The derivative of `tubeC`: it is `E ∘ DΨ`, where `DΨ` is the derivative of the tube map on `Σ_♭`
and `E = (Id + σΘ)𝓡(Id + τB)`, `σ = s_♭ + u`, up to multiples of the momentum. -/
lemma IsPair.hasStrictFDerivAt_tubeC (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {i : Fin T.k}
    {z : Fin 3 → ℤ}
    (hc : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    {n p : E3} {τ σ u : ℝ} {B : E3 →ₗ[ℝ] E3} {M : E3 →ₗ[ℝ] E3} (en : n = (hit hc).normal)
    (ep : p = ℓ.vel ξ) (eτ : τ = T.tau1 (T.xf P.sf ℓ.toStdGraph ξ))
    (eB : B = T.Bf P.sf ℓ.toStdGraph ξ) (eσ : σ = P.sf + u)
    (eM : M = (1 + σ • thetaOp (T.radius i)⁻¹ n p (Uop τ B)) ∘ₗ reflOp n ∘ₗ (1 + τ • B)) :
    ∃ (A : E2 × ℝ →L[ℝ] E3) (m : E2 →ₗ[ℝ] ℝ),
      HasStrictFDerivAt (tubeC (T.ctr i z) (T.radius i) P.sf ℓ.toStdGraph) A (ξ, u) ∧
      (∀ v t, A (v, t) = M (ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0)) +
        (m v + t) • reflOp n p) ∧
      (∀ v, |m v| * (-⟪p, n⟫) ≤
        ‖(1 + τ • B) (ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0))‖) ∧
      M p = reflOp n p := by
  have hs := P.sf_pos
  have hr := T.radius_pos i
  obtain ⟨-, hBp, -, -, -⟩ := h.B_section hT hξ
  obtain ⟨n1, n2, -, -⟩ := h.flat_next hT hξ
  have hk := (n2 i z).1 hc
  have hnn : ‖n‖ = 1 := by rw [en]; exact (hit hc).norm_normal hr
  have hp : ‖p‖ = 1 := by rw [ep]; exact ℓ.norm_vel ξ
  have hBp' : B p = 0 := by rw [eB, ep]; exact hBp
  -- the two hits have the same normal
  have en' : n = (hit hk).normal := by
    rw [en]
    change (T.radius i)⁻¹ •
      ((ℓ.pos ξ + (P.sf - T.back (ℓ.phase ξ)) • ℓ.vel ξ + T.tau1 _ • ℓ.vel ξ) - _)
      = (T.radius i)⁻¹ • ((ℓ.pos ξ + T.tau1 (ℓ.phase ξ) • ℓ.vel ξ) - _)
    rw [n1]
    congr 2
    module
  have hin : ⟪ℓ.vel ξ, n⟫ < 0 := by
    rw [en']
    change ⟪(ℓ.phase ξ).2, (T.radius i)⁻¹ • _⟫ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hr) hk.2.2
  obtain ⟨A, hA, hA'⟩ := hasStrictFDerivAt_tubeC_aux (s := P.sf) (u := u) (h.contDiffAt_G hξ) hr
    (hit hk) en' hin
  rw [hit_τ, ← eσ, ← ep] at hA'
  rw [← ep] at hin
  -- the linear algebra
  obtain ⟨b, hb⟩ : ∃ b, b = T.back (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁, τ₁ = T.tau1 (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨Nv, hNv⟩ : ∃ Nv : E2 → E3, Nv = fun v =>
    ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E3 →ₗ[ℝ] E3, G = ℓ.B ξ := ⟨_, rfl⟩
  have hGa : ∀ w, ℓ.B ξ w = G w := fun w => by rw [hG]; rfl
  have hNv' : ∀ v, Nv v = ℓ.dpos ξ v + (P.sf - b) • G (ℓ.dpos ξ v) := fun v => by
    rw [hNv, hb, ← hGa, ℓ.B_dpos]
    simp only [StdGraph.dtube_apply, zero_smul, add_zero]
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have hu1 : IsUnit (1 + τ₁ • G) := by
    rw [hG, hτ₁]
    exact isUnit_one_add_smul (tau1_nonneg _) (h.std.isGen.graph.B_nonneg' P.a_pos.le hξ)
  have hBG : B = Uop (P.sf - b) G := by rw [eB, hb, hG]; rfl
  have hu2 : IsUnit (1 + (P.sf - b) • G) := by
    have k := (Uop_Uop_sub (hw.isUnit (hs.le.trans hw.le)) (hw.isUnit hs.le)).1
    rwa [← hw.curv, ← hG, ← hb] at k
  have eτ' : τ₁ = τ + (P.sf - b) := by rw [eτ, n1, hb, hτ₁]; ring
  have hUU := (Uop_Uop_sub hu2 hu1).2
  rw [← hBG] at hUU
  rw [show τ₁ - (P.sf - b) = τ by rw [eτ']; ring] at hUU
  have hfac : ∀ v, ℓ.dpos ξ v + τ₁ • G (ℓ.dpos ξ v) = (1 + τ • B) (Nv v) := fun v => by
    have e1 : B (Nv v) = G (ℓ.dpos ξ v) := by rw [hNv', hBG]; exact Uop_apply_add hu2 _
    change _ = Nv v + τ • B (Nv v)
    rw [e1, hNv', eτ']; module
  obtain ⟨m, hm⟩ : ∃ m : E2 →ₗ[ℝ] ℝ, ∀ v, m v = -(⟪(1 + τ • B) (Nv v), n⟫ / ⟪p, n⟫) := by
    refine ⟨(-(⟪p, n⟫)⁻¹) • ((innerSL ℝ n : E3 →ₗ[ℝ] ℝ) ∘ₗ (1 + τ • B) ∘ₗ
      (ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) : E2 × ℝ →ₗ[ℝ] E3) ∘ₗ LinearMap.inl ℝ E2 ℝ),
      fun v => ?_⟩
    rw [hNv]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, LinearMap.inl_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [real_inner_comm _ n]; ring
  refine ⟨A, m, hA, fun v t => ?_, fun v => ?_, ?_⟩
  · have e1 := dPhiOne_fst hnn hp hin.ne (T.radius i)⁻¹ τ₁ (τ₁ + σ) hu1 (ℓ.dpos ξ v)
    have e2 : (1 + τ₁ • G) (ℓ.dpos ξ v) = (1 + τ • B) (Nv v) := hfac v
    rw [hA', ← hτ₁, hGa, e1, e2, hfac, ← hUU, add_sub_cancel_left, hm, eM]
    rw [show ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0) = Nv v by rw [hNv]]
    simp only [LinearMap.comp_apply]
    module
  · rw [show ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0) = Nv v by rw [hNv]]
    rw [hm, abs_neg, abs_div, abs_of_neg hin, div_mul_cancel₀ _ (by linarith)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnn, mul_one]
  · have e1 : (1 + τ • B) p = p := by
      change p + τ • B p = p
      rw [hBp', smul_zero, add_zero]
    have e2 := thetaOp_refl (κ := (T.radius i)⁻¹) hnn hp hin.ne (Uop_apply_of_eq_zero (t := τ) hBp')
    rw [eM, LinearMap.comp_apply, LinearMap.comp_apply, e1]
    change reflOp n p + σ • _ = _
    rw [e2, smul_zero, add_zero]

end Table

end Billiard3D
