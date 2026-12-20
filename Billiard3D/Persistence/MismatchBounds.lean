module

public import Billiard3D.Persistence.MismatchHat
public import Billiard3D.Persistence.MismatchJac
public import Billiard3D.Persistence.MismatchNext

/-!
# The bounds of the Jacobians in Paper `lem:mismatch`

With the points of `HatData`: `jac_hat` bounds the gap of the factors `J` of the collision at `x`
and at `x̂` (the point of `ℓ'` with the position of `x̂`), `maps_hat` gives the partner maps near
`𝓕_♭x` and `x̂`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

lemma mul_rpow_le {K h γ : ℝ} (hK : 1 ≤ K) (hh : 0 ≤ h) (hγ1 : γ ≤ 1) :
    (K * h) ^ γ ≤ K * h ^ γ := by
  rw [Real.mul_rpow (by linarith) hh]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh _)
  simpa using Real.rpow_le_rpow_of_exponent_le hK hγ1

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ : E2}

lemma IsPair.norm_dtube_le (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {r U : ℝ} (hr : |r| ≤ U) (v : E2) :
    ‖ℓ.dtube (ξ, r) (v, 0)‖ ≤ (2 + 2 * P.Z * U) * ‖v‖ := by
  have hg := h.std.isGen.graph
  have hs := hg.smallLeaf P.a_pos.le
  have h1 : ‖ℓ.dpos ξ v‖ ≤ 2 * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [ℓ.norm_sq_dpos]
    have h3 := abs_real_inner_le_norm (gradient ℓ.G ξ) v
    have h4 : |⟪gradient ℓ.G ξ, v⟫| ≤ ‖v‖ :=
      h3.trans (mul_le_of_le_one_left (norm_nonneg v) (hs.norm_grad_le_one hξ))
    have h5 := sq_le_sq' (by linarith [abs_nonneg ⟪gradient ℓ.G ξ, v⟫, norm_nonneg v]) h4
    rw [sq_abs] at h5
    nlinarith [sq_nonneg ‖v‖]
  have hZ : 0 ≤ P.Z := P.Z_pos.le
  have h2 : ‖ℓ.dvel ξ v‖ ≤ P.Z * (2 * ‖v‖) := by
    rw [← ℓ.B_dpos]
    exact (ℓ.B ξ).le_of_opNorm_le_of_le (hg.norm_B_le hξ) h1
  have e : ℓ.dtube (ξ, r) (v, 0) = ℓ.dpos ξ v + r • ℓ.dvel ξ v := by simp [StdGraph.dtube_apply]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_mul hr h2 (norm_nonneg _) ((abs_nonneg r).trans hr)
  linarith

/-- `ln ρ` is Hölder in the chart. -/
lemma IsPair.log_ρ_sub_le (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {ζ : E2} (hζ : ζ ∈ ℓ.D) {h₀ : ℝ}
    (hd : ‖ξ - ζ‖ ≤ h₀) : |Real.log (ℓ.ρ ξ) - Real.log (ℓ.ρ ζ)| ≤
      P.c * StdGraph.Cab P.a P.b * h₀ ^ P.γ := by
  have hQ := StdGraph.two_le_Cab P.a P.b
  have h0 := (norm_nonneg _).trans hd
  have k1 := (h.std.isGen.graph.C2bound P.a_pos hξ hζ).2.2
  have k2 := k1.trans (mul_le_mul_of_nonneg_left hd (by linarith))
  have k3 := (Real.rpow_le_rpow (norm_nonneg _) k2 P.γ_pos.le).trans
    (mul_rpow_le (by linarith) h0 (by linarith [P.γ_lt]))
  refine (h.std.toIsGenStdPair.abs_log_sub_le hξ hζ).trans ?_
  rw [mul_assoc]
  exact mul_le_mul h.std.toIsStdPair.lc_le k3 (by positivity) P.c_pos.le

/-- The factors `J` of the collision at `x`, and at `x̂` for the front of `ℓ'`. -/
lemma jac_hat (T : Table) (c₀ : TableConst) : ∃ G, 1 ≤ G ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (ξ ξ' w ξh : E2) (i : Fin T.k) (v : Fin 3 → ℤ) (u u₁ uh c h : ℝ)
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    (hw : T.IsCol (T.xf P.sf ℓ'.toStdGraph w) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph w))),
    0 < c → h ≤ P.sf / 4 → ξ ∈ ℓ.D → T.HatData P ℓ ℓ' ξ ξ' w ξh i v u u₁ uh c h hk hw →
    |Real.log (colJac (T.radius i)⁻¹ (hit hk).normal (ℓ.vel ξ)
        (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) P.sf (T.Bf P.sf ℓ.toStdGraph ξ)) -
      (Real.log (colJac (T.radius i)⁻¹ (hit hw).normal (ℓ'.vel w)
        (T.tau1 (T.xf P.sf ℓ'.toStdGraph w)) (P.sf + u₁) (T.Bf P.sf ℓ'.toStdGraph w)) -
        Real.log (|LinearMap.det (1 + uh • T.Bf P.sf ℓ'.toStdGraph w)|))| ≤
      G * (opN (T.Bf P.sf ℓ.toStdGraph ξ - Uop uh (T.Bf P.sf ℓ'.toStdGraph w)) + h / (c / 2)) := by
  have hs := c₀.sf_pos
  have hτ := c₀.τmax_pos
  have hsi := inv_pos.2 hs
  obtain ⟨S, hS, H⟩ := exists_uniform (T := T) fun i =>
    colJac_gap (κ := (T.radius i)⁻¹) (s := c₀.sf / 2) (S := 2 * c₀.sf) (Tm := c₀.τmax + c₀.sf)
      (m := 2 * c₀.sf⁻¹) (inv_pos.2 (T.radius_pos i)) (by linarith) (by linarith) (by linarith)
      (by linarith)
  refine ⟨S, hS, ?_⟩
  rintro P ℓ ℓ' rfl hT h h' ξ ξ' w ξh i v u u₁ uh c h₀ hk hw hc hh₀ hξ D
  obtain ⟨G, hG, hGS, H⟩ := H i
  have hr := T.radius_pos i
  obtain ⟨-, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨-, t1', t2'⟩ := h'.point_data hT D.mem_w
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨b1', b2', b3', b4', -⟩ := h'.B_section hT D.mem_w
  have huh := abs_le.1 D.uh_le
  have hu₁ := abs_le.1 D.u₁_le
  have huh2 : |uh| ≤ P.sf / 2 := D.uh_le.trans (by linarith)
  obtain ⟨c0, c1, c2, c3, c4⟩ := Uop_section (ℓ'.norm_vel w) P.a_pos.le hs b1' b2' b3' b4' huh2
  obtain ⟨q1, q2, q3⟩ := H (hit hk).normal (ℓ.vel ξ) (hit hw).normal (ℓ'.vel w)
    (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) (T.tau1 (T.xf P.sf ℓ'.toStdGraph w) - uh) P.sf (P.sf + u₁)
    P.a h₀ (c / 2) (T.Bf P.sf ℓ.toStdGraph ξ) (Uop uh (T.Bf P.sf ℓ'.toStdGraph w))
    ((hit hk).norm_normal hr) (ℓ.norm_vel ξ) ((hit hw).norm_normal hr) (ℓ'.norm_vel w)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (half_pos hc) ((half_le_self hc.le).trans D.cos) D.cos' P.a_pos b1 b2 b3
    (fun w => (norm_apply_le_opN _ w).trans
      (mul_le_mul_of_nonneg_right (b4.trans (by linarith)) (norm_nonneg _)))
    c2 (Uop_apply_of_eq_zero b2') c3
    (fun w => (norm_apply_le_opN _ w).trans (mul_le_mul_of_nonneg_right c4 (norm_nonneg _)))
    D.vel D.tau (by rw [sub_add_cancel_left, abs_neg]; exact D.u₁_le) D.cos_sub D.normal D.pout
  have hdet : 0 < |LinearMap.det (1 + uh • T.Bf P.sf ℓ'.toStdGraph w)| :=
    abs_pos.2 ((LinearMap.isUnit_iff_isUnit_det _).1 c1).ne_zero
  rw [colJac_flight c1 (isUnit_one_add_smul (tau1_nonneg _) c0), Real.log_mul q2.ne' hdet.ne',
    add_sub_cancel_right]
  refine q3.trans (mul_le_mul_of_nonneg_right hGS (add_nonneg (opN_nonneg _) ?_))
  exact div_nonneg ((norm_nonneg _).trans D.vel) (half_pos hc).le

/-- The partner maps near `x̂` and `𝓕_♭x`, and the logarithms of their Jacobians. -/
lemma maps_hat (T : Table) (c₀ : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ G r₀, 1 ≤ G ∧ 0 < r₀ ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
    T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (ξ ξ' w ξh : E2) (i : Fin T.k) (v : Fin 3 → ℤ) (u u₁ uh c h : ℝ)
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    (hw : T.IsCol (T.xf P.sf ℓ'.toStdGraph w) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph w))),
    0 < c → c ≤ 1 → h ≤ P.sf / 4 → G * (h / c) ≤ 1 / 2 → 0 < h → G * h ≤ r₀ → ξ ∈ ℓ.D →
    T.HatData P ℓ ℓ' ξ ξ' w ξh i v u u₁ uh c h hk hw →
    ∃ (V₁ V : E2 → E2) (f₁ f₂ : E2 → ℝ) (L₁ L₂ : E2 →L[ℝ] E2), V₁ ξ = w ∧ V ξh = w ∧ f₁ ξ = u₁ ∧
      (∀ᶠ ζ in 𝓝 ξ, T.IsPartner₁ P.sf ℓ'.toStdGraph
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ζ)) (V₁ ζ) (f₁ ζ)) ∧
      (∀ᶠ ζ in 𝓝 ξh, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) (V ζ) (f₂ ζ)) ∧
      HasFDerivAt V₁ L₁ ξ ∧ L₁.det ≠ 0 ∧ HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
      |Real.log (|L₁.det|) - Real.log (|L₂.det|) -
        (Real.log (colJac (T.radius i)⁻¹ (hit hk).normal (ℓ.vel ξ)
          (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) P.sf (T.Bf P.sf ℓ.toStdGraph ξ)) -
        (Real.log (colJac (T.radius i)⁻¹ (hit hw).normal (ℓ'.vel w)
          (T.tau1 (T.xf P.sf ℓ'.toStdGraph w)) (P.sf + u₁) (T.Bf P.sf ℓ'.toStdGraph w)) -
          Real.log (|LinearMap.det (1 + uh • T.Bf P.sf ℓ'.toStdGraph w)|)))| ≤
      G * (h / c + h ^ P.γ) := by
  have hs := c₀.sf_pos
  have hτ := c₀.τmax_pos
  have hsi := inv_pos.2 hs
  obtain ⟨B, hB, HB⟩ := T.flat_chart c₀ ha hb
  obtain ⟨K, r₀, hK, hr₀, -, HK⟩ := T.tube_chart c₀ (U := c₀.τmax + c₀.sf) ha hb hZ hγ (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = K + (2 + 2 * Z * (c₀.τmax + c₀.sf)) := ⟨_, rfl⟩
  have hMp : 0 < 2 + 2 * Z * (c₀.τmax + c₀.sf) := by positivity
  have hM0 : 0 < M := by linarith
  have hKM : K ≤ M := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + c₀.τmax * c₀.sf⁻¹) * M := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by linarith
  have hK0 : 0 < K := by linarith
  have p1 : 0 < (1 + B) * M := by positivity
  have p2 : 0 < (1 + A) * M := by positivity
  have p3 : 0 < K * B := by positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * ((1 + B) * M) + 2 * ((1 + A) * M) + K * B + B + 1 := ⟨_, rfl⟩
  refine ⟨G, r₀, by linarith, hr₀, ?_⟩
  rintro P ℓ ℓ' rfl rfl rfl rfl rfl hT h h' ξ ξ' w ξh i v u u₁ uh c h₀ hk hw hc hc1 hh₀ hGh hh hGr
    hξ D
  have hKi : M⁻¹ ≤ K⁻¹ := inv_anti₀ hK0 hKM
  have huh := abs_le.1 D.uh_le
  have hu₁ := abs_le.1 D.u₁_le
  obtain ⟨b1, b2, -⟩ := h.flat_point hT hξ
  obtain ⟨b1', b2', -⟩ := h'.flat_point hT D.mem_w
  obtain ⟨b1h, b2h, -⟩ := h.flat_point hT D.mem_h
  have hcos' : 0 < -⟪ℓ'.vel w, (hit hw).normal⟫ := (half_pos hc).trans_le D.cos'
  have hhc : h₀ ≤ h₀ / c := le_div_self hh.le hc hc1
  have hhc0 : 0 ≤ h₀ / c := hh.le.trans hhc
  obtain ⟨HA, -, HC⟩ := HK P ℓ rfl rfl rfl rfl rfl hT h
  obtain ⟨HA', -, -⟩ := HK P ℓ' rfl rfl rfl rfl rfl hT h'
  have low : ∀ {x y : ℝ}, 0 ≤ x → K⁻¹ * x ≤ y → M⁻¹ * x ≤ y := fun h1 h2 =>
    (mul_le_mul_of_nonneg_right hKi h1).trans h2
  have hab : ∀ {t : ℝ}, P.sf ≤ t → t ≤ P.τmax → |P.sf - t| ≤ P.τmax + P.sf := fun h1 h2 =>
    abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : (1 + B) * M * h₀ ≤ (1 + B) * M * (h₀ / c) := mul_le_mul_of_nonneg_left hhc p1.le
  have e2 : (1 + (1 + P.τmax * P.sf⁻¹) * M / c) * M * h₀ ≤ (1 + A) * M * (h₀ / c) := by
    rw [← hA]
    have k : (1 + A / c) * M * h₀ = M * h₀ + A * M * (h₀ / c) := by ring
    rw [k]
    have := mul_le_mul_of_nonneg_left hhc hM0.le
    linarith
  have hsmall : ∀ {X : ℝ}, X ≤ G → X * (h₀ / c) ≤ 1 / 2 := fun hX =>
    (mul_le_mul_of_nonneg_right hX hhc0).trans hGh
  obtain ⟨V, f₂, L₂, v1, v2, v3, v4, v5⟩ := partner_map_flat (u := uh) (C := B) (K := M) (e := h₀)
    hT h h' D.mem_h D.mem_w (D.uh_le.trans_lt (by linarith)) hB0.le hM0 D.pos
    (fun ζ hζ ζ' hζ' => (HB P ℓ rfl rfl rfl hT h ζ hζ ζ' hζ').1)
    (fun x => low (norm_nonneg _) (HA ξh D.mem_h _ (by linarith) (hab b1h b2h) x))
    (fun x => low (norm_nonneg _) (HA' w D.mem_w _ (by linarith) (hab b1' b2') x))
    (fun x => low (norm_nonneg _) (HA' w D.mem_w _ (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩) x))
    D.vel_hat (e1.trans (hsmall (by linarith)))
  obtain ⟨V₁, f₁, L₁, w1, w2, w3, w4, w5, w6⟩ := partner_map_next (u := u₁) (c := c) (K := M)
    (e := h₀) hT h h' hξ D.mem_w hk D.noTang hw D.noTang' (D.u₁_le.trans_lt (by linarith)) hM0 hc
    D.cos hcos' D.pos₁
    (fun x => low (norm_nonneg _) (HA ξ hξ _ (by linarith) (hab b1 b2) x))
    (fun v => (h.norm_dtube_le hξ (hab b1 b2) v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun x => low (norm_nonneg _) (HA' w D.mem_w _ (by linarith) (hab b1' b2') x))
    D.pout (e2.trans (hsmall (by linarith)))
  refine ⟨V₁, V, f₁, f₂, L₁, L₂, w1, v1, w2, w3, v2, w4, w5, v3, v4, ?_⟩
  -- the area elements at `x`, `x̂`
  have hBh : B * h₀ ≤ r₀ := (mul_le_mul_of_nonneg_right (by linarith) hh.le).trans hGr
  have hhB : h₀ ≤ B * h₀ := le_mul_of_one_le_left hh.le hB
  have k1 := HC ξ hξ ξh D.mem_h (P.sf - T.back (ℓ.phase ξ)) (P.sf - T.back (ℓ.phase ξh)) (B * h₀)
    (by linarith) (hab b1 b2) (by linarith) (hab b1h b2h) (by positivity) hBh
    (by rw [norm_sub_rev]; exact D.ξh_sub.trans hhB) (by
      have k := (HB P ℓ rfl rfl rfl hT h ξh D.mem_h ξ hξ).1
      rw [sub_sub_sub_cancel_left]
      exact k.trans (mul_le_mul_of_nonneg_left D.ξh_sub hB0.le))
  change |T.logArea P.sf ℓ.toStdGraph ξ - T.logArea P.sf ℓ.toStdGraph ξh| ≤ _ at k1
  have k2 := mul_le_mul_of_nonneg_left
    (mul_rpow_le (γ := P.γ) hB hh.le (by linarith [P.γ_lt])) hK0.le
  have hp := Real.rpow_nonneg hh.le P.γ
  have k3 : 2 * ((1 + B) * M * h₀) + 2 * ((1 + (1 + P.τmax * P.sf⁻¹) * M / c) * M * h₀) +
      K * (B * h₀ ^ P.γ) ≤ G * (h₀ / c + h₀ ^ P.γ) := by
    have k4 := mul_le_mul_of_nonneg_right
      (by linarith : 2 * ((1 + B) * M) + 2 * ((1 + A) * M) ≤ G) hhc0
    have k5 := mul_le_mul_of_nonneg_right (by linarith : K * B ≤ G) hp
    linarith
  refine le_trans ?_ k3
  have k1' := k1.trans k2
  rw [abs_le] at w6 v5 k1' ⊢
  obtain ⟨w6, w6'⟩ := w6
  obtain ⟨v5, v5'⟩ := v5
  obtain ⟨k1a, k1b⟩ := k1'
  constructor <;> linarith

end Table

end Billiard3D
