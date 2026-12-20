module

public import Billiard3D.Persistence.MismatchDensity
public import Billiard3D.Coupling.PairGaps
public import Billiard3D.Coupling.Coupling

/-!
# The partner map after one collision (for Paper `lem:mismatch`)

`partner_map_next`: the partner map of `𝓕_♭(ℓ^♭)` with values in `𝓕_♭(ℓ'^♭)`, near a point.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

lemma norm_le_one_add {X : E3 →ₗ[ℝ] E3} (hX : ∀ w, 0 ≤ ⟪w, X w⟫) {t : ℝ} (ht : 0 ≤ t) (w : E3) :
    ‖w‖ ≤ ‖(1 + t • X) w‖ := by
  have h1 : ⟪w, (1 + t • X) w⟫ = ‖w‖ ^ 2 + t * ⟪w, X w⟫ := by
    change ⟪w, w + t • X w⟫ = _
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  have h2 := real_inner_le_norm w ((1 + t • X) w)
  have h3 := mul_nonneg ht (hX w)
  rcases (norm_nonneg w).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rw [h1] at h2; linarith [sq ‖w‖]) h

/-- The collision does not contract the front. -/
lemma norm_le_colOp {κ τ σ : ℝ} {n p : E3} {B : E3 →ₗ[ℝ] E3} (hκ : 0 ≤ κ) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hk : 0 < -⟪p, n⟫) (hB : ∀ w, 0 ≤ ⟪w, B w⟫) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (w : E3) :
    ‖w‖ ≤ ‖((1 + σ • thetaOp κ n p (Uop τ B)) ∘ₗ reflOp n ∘ₗ (1 + τ • B)) w‖ := by
  have hX := Uop_nonneg hτ (isUnit_one_add_smul hτ hB) hB
  have hΘ : ∀ w, 0 ≤ ⟪w, thetaOp κ n p (Uop τ B) w⟫ := fun w => by
    have h1 := thetaZero_nonneg hn hp hκ hk hX w
    change 0 ≤ ⟪w, thetaZero κ n p (Uop τ B) w +
      (2 * κ / (-⟪p, n⟫)) • (⟪etaOut n p, w⟫ • etaOut n p)⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w]
    have : 0 ≤ 2 * κ / (-⟪p, n⟫) * (⟪w, etaOut n p⟫ * ⟪w, etaOut n p⟫) :=
      mul_nonneg (by positivity) (mul_self_nonneg _)
    linarith
  refine (norm_le_one_add hB hτ w).trans ?_
  rw [← norm_reflOp hn]
  exact norm_le_one_add hΘ hσ _

lemma det_ne_zero_of_expand {M : E3 →ₗ[ℝ] E3} (h : ∀ w, ‖w‖ ≤ ‖M w‖) : LinearMap.det M ≠ 0 := by
  refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_)).ne_zero
  refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
  have := h w
  rw [hw, norm_zero] at this
  exact norm_le_zero_iff.1 this

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ w : E2}

/-- **The partner map after one collision** near the point `𝓕_♭x`, `x = π_♭(𝔾(ξ))`, whose partner is
the point `𝓕_♭x'`, `x' = π_♭(𝔾'(w))`. -/
lemma partner_map_next (hT : T.Adm P) (h : T.IsPair P ℓ) (h' : T.IsPair P ℓ') (hξ : ξ ∈ ℓ.D)
    (hw : w ∈ ℓ'.D) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    (hn : T.NoTang (T.xf P.sf ℓ.toStdGraph ξ))
    (hk' : T.IsCol (T.xf P.sf ℓ'.toStdGraph w) i z (T.tau1 (T.xf P.sf ℓ'.toStdGraph w)))
    (hn' : T.NoTang (T.xf P.sf ℓ'.toStdGraph w))
    {u c K e : ℝ} (hu : |u| < P.sf / 2) (hK : 0 < K) (hc : 0 < c)
    (hcx : c ≤ -⟪ℓ.vel ξ, (hit hk).normal⟫) (hcw : 0 < -⟪ℓ'.vel w, (hit hk').normal⟫)
    (hpos : (flow0 u (T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph w))).1 =
      (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)).1)
    (hN : ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) x‖)
    (hup : ∀ v, ‖ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0)‖ ≤ K * ‖v‖)
    (hN' : ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ'.dtube (w, P.sf - T.back (ℓ'.phase w)) x‖)
    (he : ‖reflOp (hit hk).normal (ℓ.vel ξ) - reflOp (hit hk').normal (ℓ'.vel w)‖ ≤ e)
    (hs : (1 + (1 + P.τmax * P.sf⁻¹) * K / c) * K * e ≤ 1 / 2) :
    ∃ (V : E2 → E2) (u₁ : E2 → ℝ) (L : E2 →L[ℝ] E2), V ξ = w ∧ u₁ ξ = u ∧
      (∀ᶠ ζ in 𝓝 ξ, T.IsPartner₁ P.sf ℓ'.toStdGraph
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ζ)) (V ζ) (u₁ ζ)) ∧
      HasFDerivAt V L ξ ∧ L.det ≠ 0 ∧
      |Real.log |L.det| - (Real.log (colJac (T.radius i)⁻¹ (hit hk).normal (ℓ.vel ξ)
          (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) P.sf (T.Bf P.sf ℓ.toStdGraph ξ)) +
          T.logArea P.sf ℓ.toStdGraph ξ -
        Real.log (colJac (T.radius i)⁻¹ (hit hk').normal (ℓ'.vel w)
          (T.tau1 (T.xf P.sf ℓ'.toStdGraph w)) (P.sf + u) (T.Bf P.sf ℓ'.toStdGraph w)) -
        T.logArea P.sf ℓ'.toStdGraph w)| ≤
          2 * ((1 + (1 + P.τmax * P.sf⁻¹) * K / c) * K * e) := by
  have hsf := P.sf_pos
  have hr := T.radius_pos i
  have hu' := abs_lt.1 hu
  have hd1 : ∀ (W : StdGraph) (x : E2 × ℝ), W.dtube x (0, 1) = W.vel x.1 := fun W x => by
    simp [StdGraph.dtube_apply]
  have hdt : ∀ (W : StdGraph) (x : E2 × ℝ) (v : E2) (t : ℝ),
      W.dtube x (v, t) = W.dtube x (v, 0) + t • W.vel x.1 := fun W x v t => by
    simp [StdGraph.dtube_apply]
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨b1', b2', b3', -, -⟩ := h'.B_section hT hw
  have hB0 := nonneg_of_perp (ℓ.norm_vel ξ) P.a_pos.le b1 b2 b3
  have hB0' := nonneg_of_perp (ℓ'.norm_vel w) P.a_pos.le b1' b2' b3'
  obtain ⟨-, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨-, t1', -⟩ := h'.point_data hT hw
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + P.sf • thetaOp (T.radius i)⁻¹ (hit hk).normal (ℓ.vel ξ)
    (Uop (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) (T.Bf P.sf ℓ.toStdGraph ξ))) ∘ₗ
      reflOp (hit hk).normal ∘ₗ
        (1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) • T.Bf P.sf ℓ.toStdGraph ξ) := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = (1 + (P.sf + u) • thetaOp (T.radius i)⁻¹ (hit hk').normal (ℓ'.vel w)
    (Uop (T.tau1 (T.xf P.sf ℓ'.toStdGraph w)) (T.Bf P.sf ℓ'.toStdGraph w))) ∘ₗ
      reflOp (hit hk').normal ∘ₗ
        (1 + T.tau1 (T.xf P.sf ℓ'.toStdGraph w) • T.Bf P.sf ℓ'.toStdGraph w) := ⟨_, rfl⟩
  have hMx : ∀ y, ‖y‖ ≤ ‖M y‖ := hM ▸ norm_le_colOp (inv_pos.2 hr).le ((hit hk).norm_normal hr)
    (ℓ.norm_vel ξ) (hc.trans_le hcx) hB0 (by linarith) hsf.le
  have hMx' : ∀ y, ‖y‖ ≤ ‖M' y‖ := hM' ▸ norm_le_colOp (inv_pos.2 hr).le
    ((hit hk').norm_normal hr) (ℓ'.norm_vel w) hcw hB0' (by linarith) (by linarith)
  obtain ⟨A, m, hA, hA1, hA2, hA3⟩ := h.hasStrictFDerivAt_tubeC hT hξ hk (u := 0) rfl rfl rfl rfl
    (add_zero _).symm hM
  obtain ⟨A', m', hA', hA1', -, hA3'⟩ := h'.hasStrictFDerivAt_tubeC hT hw hk' (u := u) rfl rfl rfl
    rfl rfl hM'
  have hAinj : Function.Injective A' := by
    refine (injective_iff_map_eq_zero A').2 fun x hx => ?_
    obtain ⟨v, t⟩ := x
    have e1 : A' (v, t) = M' (ℓ'.dtube (w, P.sf - T.back (ℓ'.phase w)) (v, m' v + t)) := by
      rw [hA1', hdt _ _ v (m' v + t), map_add, map_smul, hA3']
    rw [hx] at e1
    have h1 := (hN' (v, m' v + t)).trans (hMx' _)
    rw [← e1, norm_zero] at h1
    have h2 : ‖((v, m' v + t) : E2 × ℝ)‖ ≤ 0 := by
      by_contra hh
      exact absurd h1 (not_le.2 (mul_pos (inv_pos.2 hK) (not_le.1 hh)))
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (norm_le_zero_iff.1 h2)
    simp only [Prod.fst_zero, Prod.snd_zero] at h3 h4
    rw [h3, map_zero, zero_add] at h4
    rw [h3, h4]; rfl
  have ev := h.eventually_Fb hT hξ hk hn
  have ev' := h'.eventually_Fb hT hw hk' hn'
  have hf : HasFDerivAt (fun ζ => tubeC (T.ctr i z) (T.radius i) P.sf ℓ.toStdGraph (ζ, 0))
      (A ∘L ContinuousLinearMap.inl ℝ E2 ℝ) ξ :=
    HasFDerivAt.comp (g := tubeC (T.ctr i z) (T.radius i) P.sf ℓ.toStdGraph) ξ hA.hasFDerivAt
      (hasFDerivAt_prodMk_left ξ (0 : ℝ))
  have hx0 : ∀ ζ, T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ζ) = flow0 P.sf
      (colPoint (T.ctr i z) (T.radius i) (ℓ.phase ζ), colVel (T.ctr i z) (T.radius i) (ℓ.phase ζ)) →
      tubeC (T.ctr i z) (T.radius i) P.sf ℓ.toStdGraph (ζ, 0) =
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ζ)).1 := fun ζ hζ => by
    rw [tubeC_eq, hζ]
    exact (congrArg (· + _) rfl).trans (by rw [zero_smul, add_zero])
  have h0 : tubeC (T.ctr i z) (T.radius i) P.sf ℓ'.toStdGraph (w, u) =
      tubeC (T.ctr i z) (T.radius i) P.sf ℓ.toStdGraph (ξ, 0) := by
    rw [hx0 ξ ev.self_of_nhds.2, tubeC_eq, ← ev'.self_of_nhds.2, hpos]
  obtain ⟨φ, Φ, φ0, φ1, φ2, φ3⟩ := exists_implicit hA' hAinj hf h0
  have hbd : ∀ v, |m v| ≤ (1 + P.τmax * P.sf⁻¹) * K / c * ‖v‖ := fun v => by
    obtain ⟨y, hy⟩ : ∃ y, y = ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (v, 0) := ⟨_, rfl⟩
    have h1 := hA2 v
    have h2 := hup v
    rw [← hy] at h1 h2
    have h3 : ‖(1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) • T.Bf P.sf ℓ.toStdGraph ξ) y‖ ≤
        (1 + P.τmax * P.sf⁻¹) * ‖y‖ := by
      refine (norm_add_le y
        (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) • T.Bf P.sf ℓ.toStdGraph ξ y)).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have := mul_le_mul t2 ((norm_apply_le_opN (T.Bf P.sf ℓ.toStdGraph ξ) y).trans
        (mul_le_mul_of_nonneg_right b4 (norm_nonneg _))) (norm_nonneg _) (by linarith)
      linarith
    have h4 : 0 ≤ P.τmax * P.sf⁻¹ := mul_nonneg (by linarith) (inv_pos.2 hsf).le
    have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + P.τmax * P.sf⁻¹)
    have h6 := mul_le_mul_of_nonneg_left hcx (abs_nonneg (m v))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have ha0 : 0 ≤ (1 + P.τmax * P.sf⁻¹) * K / c := by
    have : 0 ≤ P.τmax * P.sf⁻¹ := mul_nonneg (by linarith) (inv_pos.2 hsf).le
    positivity
  obtain ⟨d1, d2⟩ := log_det_partner (A := A') (N := ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)))
    (N' := ℓ'.dtube (w, P.sf - T.back (ℓ'.phase w))) (M := M) (M' := M') (m := m) (m' := m')
    (m'' := (ContinuousLinearMap.snd ℝ E2 ℝ ∘L Φ : E2 →L[ℝ] ℝ))
    (p := reflOp (hit hk).normal (ℓ.vel ξ)) (p' := reflOp (hit hk').normal (ℓ'.vel w))
    (L := (ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ : E2 →L[ℝ] E2)) (κ := K⁻¹)
    (inv_pos.2 hK) ha0 hA1'
    (by rw [ContinuousLinearMap.coe_coe, hd1]; exact hA3')
    (by rw [ContinuousLinearMap.coe_coe, hd1]; exact hA3)
    (fun v => by
      have : ((ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ) v, (ContinuousLinearMap.snd ℝ E2 ℝ ∘L Φ) v) =
        Φ v := rfl
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        this, φ3]
      refine (hA1 v 0).trans ?_
      rw [add_zero]; rfl)
    (fun x => (hN x).trans (hMx _)) hbd (det_ne_zero_of_expand hMx')
    (detT_ne_zero (injective_of_le (inv_pos.2 hK) hN'))
    (by
      rw [inv_inv]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hs)
  refine ⟨fun ζ => (φ ζ).1, fun ζ => (φ ζ).2, ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ,
    congrArg Prod.fst φ0, congrArg Prod.snd φ0, ?_, ?_, d1, ?_⟩
  · have c1 : Tendsto (fun ζ => (φ ζ).1) (𝓝 ξ) (𝓝 w) := by
      have := φ2.continuousAt.fst.tendsto
      rwa [φ0] at this
    have hu2 : ∀ᶠ ζ in 𝓝 ξ, |(φ ζ).2| < P.sf / 2 := by
      refine φ2.continuousAt.snd.abs.eventually_lt continuousAt_const ?_
      simpa only [φ0] using hu
    filter_upwards [c1.eventually ev', hu2, φ1, ev] with ζ h1 h2 h3 h4
    refine ⟨h1.1, h2.le, ?_⟩
    rw [h1.2, ← tubeC_eq, ← hx0 ζ h4.2, ← h3]
  · exact HasFDerivAt.comp ξ hasFDerivAt_fst φ2
  · rw [inv_inv] at d2
    refine LE.le.trans ?_ (d2.trans ?_)
    · rw [logArea, logArea, colJac, colJac, ← hM, ← hM']
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) zero_le_two

end Table

end Billiard3D
