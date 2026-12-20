module

public import Billiard3D.Coupling.JacGap
public import Billiard3D.Coupling.FlatPairsCore

/-!
# The Jacobians of the collisions at two nearby points (for Paper `lem:mismatch`)

`colJac_gap` is the form of Paper `lem:jac-gap` for two points with different positions, in terms of a
bound `g` of the gaps of `τ`, `cos φ`, `n`, `p`, `p₊`, and for different flight times after the
collision.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-- `η₊ = n - cos φ p₊` changes by at most `3g`. -/
lemma norm_etaOut_sub_le {n p n' p' : E3} {g : ℝ} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hn' : ‖n'‖ = 1)
    (hp' : ‖p'‖ = 1) (g2 : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ g) (g3 : ‖n - n'‖ ≤ g)
    (g4 : ‖reflOp n p - reflOp n' p'‖ ≤ g) : ‖etaOut n p - etaOut n' p'‖ ≤ 3 * g := by
  have e : etaOut n p - etaOut n' p' = (n - n') - ((-⟪p, n⟫) - (-⟪p', n'⟫)) • reflOp n p -
      (-⟪p', n'⟫) • (reflOp n p - reflOp n' p') := by
    unfold etaOut; module
  have h1 : |(-⟪p', n'⟫)| ≤ 1 := by rw [abs_neg]; exact abs_cos_le hn' hp'
  have hg : 0 ≤ g := (abs_nonneg _).trans g2
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h2 := norm_sub_le (n - n') (((-⟪p, n⟫) - (-⟪p', n'⟫)) • reflOp n p)
  rw [norm_smul, norm_reflOp hn, hp, mul_one, Real.norm_eq_abs] at h2
  rw [norm_smul, Real.norm_eq_abs]
  have h3 := mul_le_mul h1 g4 (norm_nonneg _) zero_le_one
  linarith

/-- The bound of Paper `lem:two-fronts` (the bound on `J₀`) for the whole Jacobian `J = J₀ / cos φ`, with `cos φ ≥ c`, which
gives the term `g / c`. For `J₀` see `Table.two_fronts`; see also the docstring of the file. -/
theorem colJac_gap {κ s S Tm m : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hsS : s ≤ S) (hT : 0 ≤ Tm)
    (hm : 0 ≤ m) : ∃ C, 1 ≤ C ∧
    ∀ (n p n' p' : E3) (τ τ' σ σ' b g c : ℝ) (B B' : E3 →ₗ[ℝ] E3),
      ‖n‖ = 1 → ‖p‖ = 1 → ‖n'‖ = 1 → ‖p'‖ = 1 → 0 ≤ τ → 0 ≤ τ' → τ' ≤ Tm → s ≤ σ → σ ≤ S →
      s ≤ σ' → σ' ≤ S → 0 < c → c ≤ -⟪p, n⟫ → c ≤ -⟪p', n'⟫ → 0 < b →
      (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B p = 0 → (∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) →
      (∀ w, ‖B w‖ ≤ m * ‖w‖) → (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' p' = 0 →
      (∀ w, 0 ≤ ⟪w, B' w⟫) → (∀ w, ‖B' w‖ ≤ m * ‖w‖) → ‖p - p'‖ ≤ g → |τ - τ'| ≤ g →
      |σ - σ'| ≤ g → |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ g → ‖n - n'‖ ≤ g →
      ‖reflOp n p - reflOp n' p'‖ ≤ g →
      0 < colJac κ n p τ σ B ∧ 0 < colJac κ n' p' τ' σ' B' ∧
      |Real.log (colJac κ n p τ σ B) - Real.log (colJac κ n' p' τ' σ' B')| ≤
        C * (opN (B - B') + g / c) := by
  have hS : 0 < S := hs.trans_le hsS
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = m + 4 * κ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (2 * κ * s / (1 + S * Λ) ^ 2) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 + m + m * m + (8 * m + 8 * κ) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + 2 * κ * (1 + S * (2 + S + Λ))) * Q / μ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨1 + 3 * (m + Tm) + 3 * (S * Q + Λ) + A + 1, ?_, ?_⟩
  · have : 0 ≤ 3 * (m + Tm) + 3 * (S * Q + Λ) + A := by positivity
    linarith
  intro n p n' p' τ τ' σ σ' b g c B B' hn hp hn' hp' hτ hτ' hτT hσ hσS hσ' hσS' hc hk hk' hb hBs hBp
    hB hBn hB's hB'p hB'0 hB'n hd g1 gσ g2 g3 g4
  have g5 := norm_etaOut_sub_le hn hp hn' hp' g2 g3 g4
  have hσ0 : 0 < σ := hs.trans_le hσ
  have hσ0' : 0 < σ' := hs.trans_le hσ'
  have hk0 : 0 < -⟪p, n⟫ := hc.trans_le hk
  have hk0' : 0 < -⟪p', n'⟫ := hc.trans_le hk'
  have hc1 : c ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hd
  obtain ⟨a, ha⟩ : ∃ a, a = g / c := ⟨_, rfl⟩
  have hga : g ≤ a := ha ▸ le_div_self hg0 hc hc1
  have ha0 : 0 ≤ a := hg0.trans hga
  obtain ⟨H, hH⟩ : ∃ H, H = opN (B - B') := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ opN_nonneg _
  rw [← ha, ← hH]
  have hB0 := nonneg_of_perp hp hb.le hBs hBp hB
  have hu := isUnit_one_add_smul hτ hB0
  have hu' := isUnit_one_add_smul hτ' hB'0
  have hX0 := Uop_nonneg hτ hu hB0
  have hX'0 := Uop_nonneg hτ' hu' hB'0
  have hT0 := thetaZero_nonneg hn hp hκ.le hk0 hX0
  have hT'0 := thetaZero_nonneg hn' hp' hκ.le hk0' hX'0
  have hTΛ : ∀ w, ‖thetaZero κ n p (Uop τ B) w‖ ≤ Λ * ‖w‖ := fun w => hΛ ▸
    norm_thetaZero_le hn hp hκ.le (norm_Uop_le hτ hu hB0 hm hBn) w
  have hT'Λ : ∀ w, ‖thetaZero κ n' p' (Uop τ' B') w‖ ≤ Λ * ‖w‖ := fun w => hΛ ▸
    norm_thetaZero_le hn' hp' hκ.le (norm_Uop_le hτ' hu' hB'0 hm hB'n) w
  have hmm : 0 ≤ m * m := mul_nonneg hm hm
  have hQ3 : 3 ≤ Q := by
    rw [hQ]; linarith [(by positivity : 0 ≤ m + m * m + (8 * m + 8 * κ))]
  have hGQ : 3 * g ≤ Q * (H + g) := mul_le_mul hQ3 (by linarith) hg0 hQ0
  have hTT : ∀ w, ‖thetaZero κ n p (Uop τ B) w -
      thetaZero κ n' p' (Uop τ' B') w‖ ≤ Q * (H + g) * ‖w‖ := fun w => by
    refine (thetaZero_gap hκ.le hn hp hn' hp' hτ hτ' hb hBs hBp hB hB's hB'p hB'0
      hm hBn hB'n hd g1 g2 g3 g4 w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hH, hQ]
    have h2 : 0 ≤ (2 + m + m * m + (8 * m + 8 * κ)) * H := by positivity
    linarith
  -- the first two factors
  obtain ⟨p1, p1', l1⟩ := abs_log_det_sub_le (ε := (m + Tm) * (H + g)) hτ hτ'
    hB0 hB'0 (by positivity) fun w => by
      have e : τ • B w - τ' • B' w = (τ - τ') • B w + τ' • (B - B') w := by
        rw [LinearMap.sub_apply]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ']
      have h1 := mul_le_mul g1 (hBn w) (norm_nonneg _) hg0
      have h2 := mul_le_mul hτT (hH ▸ norm_apply_le_opN (B - B') w) (norm_nonneg _) hT
      have h3 : 0 ≤ (m * H + Tm * g) * ‖w‖ := by positivity
      linarith
  obtain ⟨p2, p2', l2⟩ := abs_log_det_sub_le (ε := (S * Q + Λ) * (H + g)) hσ0.le hσ0'.le hT0 hT'0
    (by positivity) fun w => by
      obtain ⟨X, hX⟩ : ∃ X, X = thetaZero κ n p (Uop τ B) w := ⟨_, rfl⟩
      obtain ⟨X', hX'⟩ : ∃ X', X' = thetaZero κ n' p' (Uop τ' B') w := ⟨_, rfl⟩
      have h1 := hTT w
      have h2 := hT'Λ w
      rw [← hX, ← hX'] at h1 ⊢
      rw [← hX'] at h2
      have e : σ • X - σ' • X' = σ • (X - X') + (σ - σ') • X' := by module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ0]
      have h3 := mul_le_mul hσS h1 (norm_nonneg _) hS.le
      have h4 := mul_le_mul gσ h2 (norm_nonneg _) hg0
      have h5 : 0 ≤ Λ * H * ‖w‖ := by positivity
      linarith
  -- the last factor
  have t1 := tangFac_ge hκ le_rfl hs hσ hσS hn hp hk0 hX0 hΛ0 hTΛ
  have t2 := tangFac_ge hκ le_rfl hs hσ' hσS' hn' hp' hk0' hX'0 hΛ0 hT'Λ
  rw [← hμ] at t1 t2
  have t3 := abs_tangFac_sub_le (e := Q * (H + g)) hΛ0 hκ.le hσ0.le hσ0'.le hσS' hσS hn hp hn'
    hp' hk0 hk0' hX0 hX'0 hT'Λ (g2.trans (by linarith)) (gσ.trans (by linarith))
    (g5.trans hGQ) hTT
  have l3 := (abs_log_sub_le hμ0 t1 t2).trans (div_le_div_of_nonneg_right t3 hμ0.le)
  have e3 : (1 + 2 * κ * (1 + S * (2 + S + Λ))) * (Q * (H + g)) / μ = A * (H + g) := by
    rw [hA]; ring
  rw [e3] at l3
  -- `cos φ`
  have l4 := (abs_log_sub_le hc hk hk').trans (div_le_div_of_nonneg_right g2 hc.le)
  rw [← ha] at l4
  obtain ⟨q1, e1⟩ := log_colJac hn hk0 (isUnit_one_add_smul hσ0.le hT0) p1 p2 (hμ0.trans_le t1)
  obtain ⟨q2, e2⟩ := log_colJac hn' hk0' (isUnit_one_add_smul hσ0'.le hT'0) p1' p2'
    (hμ0.trans_le t2)
  refine ⟨q1, q2, ?_⟩
  rw [e1, e2]
  have hR : (3 * (m + Tm) + 3 * (S * Q + Λ) + A) * (H + g) ≤
      (3 * (m + Tm) + 3 * (S * Q + Λ) + A) * (H + a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [abs_le] at l1 l2 l3 l4 ⊢
  obtain ⟨l1, l1'⟩ := l1
  obtain ⟨l2, l2'⟩ := l2
  obtain ⟨l3, l3'⟩ := l3
  obtain ⟨l4, l4'⟩ := l4
  constructor <;> linarith

/-- The composition of two flights before the collision: `Id + τB = (Id + (τ-v)𝐔_v(B))(Id + vB)`. -/
lemma colJac_flight {κ τ σ v : ℝ} {n p : E3} {B : E3 →ₗ[ℝ] E3} (hv : IsUnit (1 + v • B))
    (hτ : IsUnit (1 + τ • B)) :
    colJac κ n p τ σ B = colJac κ n p (τ - v) σ (Uop v B) * |LinearMap.det (1 + v • B)| := by
  obtain ⟨-, e⟩ := Uop_Uop_sub hv hτ
  have e2 : (1 + τ • B) = (1 + (τ - v) • Uop v B) ∘ₗ (1 + v • B) := by
    refine LinearMap.ext fun w => ?_
    have h : (1 + v • B) w = w + v • B w := rfl
    have h' : (1 + (τ - v) • Uop v B) (w + v • B w) =
        w + v • B w + (τ - v) • Uop v B (w + v • B w) := rfl
    have h'' : (1 + τ • B) w = w + τ • B w := rfl
    rw [LinearMap.comp_apply, h, h', Uop_apply_add hv, h'']
    module
  rw [colJac, colJac, e, ← abs_mul, ← LinearMap.det_comp, e2]
  simp only [LinearMap.comp_assoc]

end Billiard3D
