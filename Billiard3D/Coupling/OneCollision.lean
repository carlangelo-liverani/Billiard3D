module

public import Billiard3D.Coupling.OneCollisionCore

/-!
# One collision of two partners (Paper `lem:one-collision`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- **Paper `lem:one-collision` (partial: the curvatures at `x` and at its partner are symmetric
operators `B`, `B'` with the bounds of `eq:B-section`, and the front of `ℓ'` after the collision is
a field `Q` of momenta near the position of `Φ_t z`, see `IsFront`)**
Here `x = (q,p)` and its partner `z = (q,p')` hit the same sphere, `s_♭ = τmin/4`, `t = τ + s_♭`,
`𝔢 = ‖p - p'‖`, `𝔥 = ‖B - B'‖`, `λ = (1 + ½ τmin b)⁻¹`, and `H` is the Hölder constant of the
curvature of the front of `ℓ'`. The partner of `𝓕_♭ x = Φ_t x = (q_t,p_t)` is `(q_t, Q q_t)`. -/
theorem one_collision {r τmin Tm : ℝ} (hr : 0 < r) (hτmin : 0 < τmin) (hT : 0 ≤ Tm) : ∃ C, 1 ≤ C ∧
    ∀ (o q p p' : E3) (h : Hit o r (q, p)) (h' : Hit o r (q, p')) (c b γ m H R : ℝ)
      (B B' : E3 →ₗ[ℝ] E3) (Q : E3 → E3),
      ‖p‖ = 1 → ‖p'‖ = 1 → 3 * (τmin / 4) ≤ h.τ → h.τ ≤ Tm → h'.τ ≤ Tm → 0 < c →
      c ≤ -⟪p, h.normal⟫ → c ≤ -⟪p', h'.normal⟫ → C * ‖p - p'‖ ≤ c ^ 3 →
      0 < b → (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B p = 0 →
      (∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ (τmin / 4)⁻¹ →
      (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' p' = 0 → (∀ w, 0 ≤ ⟪w, B' w⟫) →
      opN B' ≤ 2 * (τmin / 4)⁻¹ → 0 < γ → 0 ≤ H →
      let t := h.τ + τmin / 4
      let e := ‖p - p'‖
      let g := opN (B - B')
      IsFront Q (h'.state t).1 R m H γ → Q (h'.state t).1 = (h'.state t).2 →
      (fderiv ℝ Q (h'.state t).1 : E3 →ₗ[ℝ] E3) =
        Uop (t - h'.τ) (thetaOp r⁻¹ h'.normal p' (Uop h'.τ B')) →
      C * (e / c) < R →
      ‖(h.state t).1 - (h'.state t).1‖ ≤ C * (e / c) ∧
      ‖(h.state t).2 - Q (h.state t).1‖ ≤ (1 + 1 / 2 * τmin * b)⁻¹ * e +
        C * (g * e + H * (e / c) ^ (1 + γ) + e ^ 2 / c ^ 3) ∧
      opN (Uop (τmin / 4) (thetaOp r⁻¹ h.normal p (Uop h.τ B)) -
          (fderiv ℝ Q (h.state t).1 : E3 →ₗ[ℝ] E3)) ≤
        (1 + 1 / 2 * τmin * b)⁻¹ * g + C * (e / c + H * (e / c) ^ γ) := by
  obtain ⟨C₁, hC₁, hcurv⟩ := curv_gap (E := E3) hr hτmin hT
  obtain ⟨K, hK, htay⟩ := taylor_state (E := E3) (s := τmin / 4) hr (by positivity) hT
  obtain ⟨N, hN⟩ : ∃ N, N = Tm + τmin / 4 + r⁻¹ * τmin * Tm := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m, m = (τmin / 4 / 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = K + 1 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hm0 : 0 ≤ m₀ := by rw [hm₀]; positivity
  have hD1 : 1 ≤ D := by linarith
  have hD2 : D ≤ D * D := le_mul_of_one_le_left (by linarith) hD1
  have hCN : 0 ≤ C₁ * N := by positivity
  have hmK : 0 ≤ m₀ * K := by positivity
  refine ⟨C₁ + (K + m₀ * K) + 2 * (C₁ * N) + D * D, by linarith, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + (K + m₀ * K) + 2 * (C₁ * N) + D * D := ⟨_, rfl⟩
  rw [← hC]
  intro o q p p' h h' c b γ m H R B B' Q hp hp' hτ hτT hτT' hc hk hk' hsm hb hBs hBp hB hBm hB's
    hB'p hB'0 hB'm hγ hH t e g hQ hQz hQd hR
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have hc1 : c ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  have hk0 : 0 < -⟪p, h.normal⟫ := hc.trans_le hk
  have he0 : 0 ≤ e := norm_nonneg _
  have hg0 : 0 ≤ g := opN_nonneg _
  have hc3 : c ^ 3 ≤ c := pow_le_of_le_one hc.le hc1 (by norm_num)
  have hsm1 : C₁ * ‖p - p'‖ ≤ c :=
    (mul_le_mul_of_nonneg_right (by linarith) he0).trans (hsm.trans hc3)
  obtain ⟨hσ, c1, c2⟩ := hcurv o (q, p) (q, p') h h' c b B B' hp hp' rfl hτ hτT hτT' hc hk hk' hsm1
    hb hBs hBp hB hBm hB's hB'p hB'0 hB'm
  obtain ⟨t1, v, hvp, hvn, t2, t3⟩ := htay o (q, p) (q, p') h h' c hp hp' rfl hτT hτT' hc hk hk'
  obtain ⟨-, -, n1, n2, u, a, n3, n4⟩ := h.normal_map hr hp (by simpa using hk0) hτmin hτ hτT hb hBs
    hBp hB hvp
  rw [(h.fderiv_flowOne hr (by simpa using hk0) _).2] at n1 n3
  rw [← hN] at n4
  obtain ⟨ε, hε⟩ : ∃ ε, ε = e / c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = e ^ 2 / c ^ 3 := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have ht : h.τ + τmin / 4 = t := rfl
  have hee : ‖p - p'‖ = e := rfl
  have hgg : opN (B - B') = g := rfl
  simp only [hee, hgg, ht, ← hε, ← hw] at c1 c2 t1 hvn t2 t3 n1 n2 n3 n4 hR hσ ⊢
  obtain ⟨Bt, hBt⟩ : ∃ A, A = Uop (τmin / 4) (thetaOp r⁻¹ h.normal p (Uop h.τ B)) := ⟨_, rfl⟩
  obtain ⟨Bt', hBt'⟩ : ∃ A, A = Uop (t - h'.τ) (thetaOp r⁻¹ h'.normal p' (Uop h'.τ B')) :=
    ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + 1 / 2 * τmin * b)⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hl1 : l ≤ 1 := by
    rw [hl]; exact inv_le_one_of_one_le₀ (by linarith [(by positivity : 0 < 1 / 2 * τmin * b)])
  rw [← hBt] at c1 c2 n1 ⊢
  rw [← hBt'] at c1 c2 hQd
  rw [← hl] at c1 n2 ⊢
  have hQd' : ∀ v, fderiv ℝ Q (h'.state t).1 v = Bt' v := fun v => by rw [← hQd]; rfl
  -- the curvature `B'_t` is bounded
  have hB'n : ∀ v, ‖Bt' v‖ ≤ m₀ * ‖v‖ := by
    intro v
    have hσ0 : 0 < t - h'.τ := lt_of_lt_of_le (by positivity) hσ
    have hu' := isUnit_one_add_smul h'.τ_nonneg hB'0
    have hpn' : ⟪p', h'.normal⟫ < 0 := by linarith
    rw [hBt', thetaOp_eq_Kop hn' hp' hpn'.ne]
    refine (norm_Uop_le_inv hσ0 (Kop_nonneg hn' hpn' (inv_pos.2 hr).le
      (Uop_nonneg h'.τ_nonneg hu' hB'0)) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hm₀]
    exact inv_anti₀ (by positivity) hσ
  obtain ⟨f1, f2⟩ := hQ.taylor (q := (h.state t).1) (D := D) (ε := ε) hγ hH hD1 hε0
    (t1.trans (mul_le_mul_of_nonneg_right (by linarith) hε0))
    ((mul_le_mul_of_nonneg_right (by linarith) hε0).trans_lt hR)
  have hHγ : 0 ≤ H * ε ^ γ := by positivity
  have hHγ1 : 0 ≤ H * ε ^ (1 + γ) := by positivity
  refine ⟨t1.trans (mul_le_mul_of_nonneg_right (by linarith) hε0), ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ : ∃ δ, δ = dPhiOne r⁻¹ h.normal p h.τ t (0, v) := ⟨_, rfl⟩
    rw [← hδ] at t2 t3 n1 n3
    have hεe : ε * e ≤ w := by
      rw [hε, hw, div_mul_eq_mul_div, ← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg e) (by positivity) hc3
    have hεe' : ε * e / c ≤ w := by
      rw [hε, hw, div_mul_eq_mul_div, ← sq, div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg e) (by positivity) ?_
      rw [← sq]; exact pow_le_pow_of_le_one hc.le hc1 (by norm_num)
    have hNe : N * ‖v‖ ≤ N * e := mul_le_mul_of_nonneg_left hvn hN0
    have hu : ‖u‖ ≤ N * e := by linarith [abs_nonneg a]
    have ha : |a| ≤ N * e := by linarith [norm_nonneg u]
    -- `(B_t - B'_t) δq_t`
    have s1 : ‖(Bt - Bt') δ.1‖ ≤ 2 * (C₁ * N) * (g * e) + 2 * (C₁ * N) * w := by
      rw [n3, map_add, map_smul]
      refine (norm_add_le _ _).trans ?_
      have i1 : ‖(Bt - Bt') u‖ ≤ (C₁ * g + C₁ * ε) * (N * e) := by
        refine (norm_apply_le_opN _ _).trans (mul_le_mul (c1.trans ?_) hu (norm_nonneg _)
          (by positivity))
        have := mul_le_mul_of_nonneg_right (hl1.trans hC₁) hg0
        linarith
      have i2 : ‖(a / -⟪p, h.normal⟫) • (Bt - Bt') (etaOut h.normal p)‖ ≤
          N * e * (C₁ * (g + ε / c)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk0, div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul ha ?_ (by positivity) (by positivity)
        rw [div_le_iff₀ hk0]
        refine c2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : ε ≤ ε / c * -⟪p, h.normal⟫ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]; exact mul_le_mul_of_nonneg_left hk hε0
        linarith
      have i3 := mul_le_mul_of_nonneg_left hεe hCN
      have i4 := mul_le_mul_of_nonneg_left hεe' hCN
      have i5 : N * e * (C₁ * (g + ε / c)) = C₁ * N * (g * e) + C₁ * N * (ε * e / c) := by ring
      rw [i5] at i2
      linarith
    have s2 : ‖Bt' ((h.state t).1 - (h'.state t).1 - δ.1)‖ ≤ m₀ * K * w := by
      refine (hB'n _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left t2 hm0
    have s3 : ‖δ.2 - Bt δ.1‖ ≤ l * e := by
      rw [n1]; exact n2.trans (mul_le_mul_of_nonneg_left hvn hl0)
    have e0 : (h.state t).2 - Q (h.state t).1 =
        ((h.state t).2 - (h'.state t).2 - δ.2) + (δ.2 - Bt δ.1) + (Bt - Bt') δ.1 -
          Bt' ((h.state t).1 - (h'.state t).1 - δ.1) -
          (Q (h.state t).1 - Q (h'.state t).1 -
            fderiv ℝ Q (h'.state t).1 ((h.state t).1 - (h'.state t).1)) := by
      rw [hQd', hQz, map_sub Bt' _ δ.1, LinearMap.sub_apply]; abel
    rw [e0]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add₃_le)
      le_rfl)) le_rfl).trans ?_)
    have j1 : 0 ≤ g * e := by positivity
    have j2 : 2 * (C₁ * N) * (g * e) ≤ C * (g * e) := mul_le_mul_of_nonneg_right (by linarith) j1
    have j3 : D * D * (H * ε ^ (1 + γ)) ≤ C * (H * ε ^ (1 + γ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hHγ1
    have j4 : (K + m₀ * K + 2 * (C₁ * N)) * w ≤ C * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  · have j1 : C₁ * ε ≤ C * ε := mul_le_mul_of_nonneg_right (by linarith) hε0
    have j2 : D * (H * ε ^ γ) ≤ C * (H * ε ^ γ) := mul_le_mul_of_nonneg_right (by linarith) hHγ
    have j3 : 0 ≤ l * g + C * (ε + H * ε ^ γ) := by
      have : 0 ≤ C := by linarith
      positivity
    refine opN_le j3 fun v => ?_
    have e0 : (Bt - (fderiv ℝ Q (h.state t).1 : E3 →ₗ[ℝ] E3)) v = (Bt - Bt') v -
        (fderiv ℝ Q (h.state t).1 - fderiv ℝ Q (h'.state t).1) v := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_apply, hQd']
      simp only [ContinuousLinearMap.coe_coe]; abel
    rw [e0]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_apply_le_opN _ _)
      (ContinuousLinearMap.le_opNorm _ _)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Billiard3D
