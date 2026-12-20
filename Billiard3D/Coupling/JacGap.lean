module

public import Billiard3D.Steps.JacobianCore
public import Billiard3D.Coupling.CurvatureGap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The Jacobians of two partners (Paper `lem:jac-gap`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `J = |det E|`, `E = (Id + sΘ) 𝓡 (Id + τB)`: the factor by which a free flight of duration `τ`, a
collision and a free flight of duration `s` multiply the areas of a front with curvature `B`. -/
def colJac (κ : ℝ) (n p : E3) (τ s : ℝ) (B : E3 →ₗ[ℝ] E3) : ℝ :=
  |LinearMap.det ((1 + s • thetaOp κ n p (Uop τ B)) ∘ₗ reflOp n ∘ₗ (1 + τ • B))|

/-- Paper, proof of `lem:jac-gap`:
`J = det(Id+τB) det(Id+sΘ₀) (cos φ + 2κs⟪η₊,v⟫) / cos φ`, in logarithms. -/
lemma log_colJac {κ τ s : ℝ} {n p : E3} {B : E3 →ₗ[ℝ] E3} (hn : ‖n‖ = 1) (hk : 0 < -⟪p, n⟫)
    (hu : IsUnit (1 + s • thetaZero κ n p (Uop τ B)))
    (h1 : 0 < |LinearMap.det (1 + τ • B)|)
    (h2 : 0 < |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))|)
    (h3 : 0 < tangFac κ n p s (Uop τ B)) :
    0 < colJac κ n p τ s B ∧ Real.log (colJac κ n p τ s B) =
      Real.log |LinearMap.det (1 + τ • B)| +
        Real.log |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))| +
        Real.log (tangFac κ n p s (Uop τ B)) - Real.log (-⟪p, n⟫) := by
  have e1 : LinearMap.det (1 + s • thetaOp κ n p (Uop τ B)) =
      LinearMap.det (1 + s • thetaZero κ n p (Uop τ B)) * tangFac κ n p s (Uop τ B) /
        (-⟪p, n⟫) := by
    rw [eq_div_iff hk.ne', ← cos_mul_det hk.ne' hu, mul_comm]
  have e : colJac κ n p τ s B = |LinearMap.det (1 + τ • B)| *
      |LinearMap.det (1 + s • thetaZero κ n p (Uop τ B))| * tangFac κ n p s (Uop τ B) /
        (-⟪p, n⟫) := by
    rw [colJac, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul,
      abs_det_isometry (fun v => norm_reflOp hn v), one_mul, e1, abs_div, abs_mul, abs_of_pos h3,
      abs_of_pos hk]
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [Real.log_div (by positivity) hk.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul h1.ne' h2.ne']

/-- The gap of `Θ₀`, from a bound `g` of the gaps of `τ`, `cos φ`, `n`, `p₊`; `m` bounds `‖B‖`,
`‖B'‖` (Paper, proof of `lem:curv-points`). -/
lemma thetaZero_gap {κ τ τ' b m g d : ℝ} {n p n' p' : E3} {B B' : E3 →ₗ[ℝ] E3} (hκ : 0 ≤ κ)
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1) (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ')
    (hb : 0 < b) (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B p = 0)
    (hB : ∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫)
    (hB's : ∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) (hB'p : B' p' = 0) (hB'0 : ∀ w, 0 ≤ ⟪w, B' w⟫)
    (hm : 0 ≤ m) (hBm : ∀ w, ‖B w‖ ≤ m * ‖w‖) (hB'm : ∀ w, ‖B' w‖ ≤ m * ‖w‖) (hd : ‖p - p'‖ ≤ d)
    (g1 : |τ - τ'| ≤ g) (g2 : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ g) (g3 : ‖n - n'‖ ≤ g)
    (g4 : ‖reflOp n p - reflOp n' p'‖ ≤ g) (w : E3) :
    ‖thetaZero κ n p (Uop τ B) w - thetaZero κ n' p' (Uop τ' B') w‖ ≤
      (opN (B - B') + m * d + g * (m * m) + (8 * m + 8 * κ) * g) * ‖w‖ := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans g1
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hH0 := opN_nonneg (B - B')
  have hB0 := nonneg_of_perp hp hb.le hBs hBp hB
  have hu := isUnit_one_add_smul hτ hB0
  have hu' := isUnit_one_add_smul hτ' hB'0
  have hl : (1 + τ * b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_nonneg hτ hb.le])
  have hL : ∀ u v, |⟪Uop τ B u, v⟫ - ⟪u, Uop τ' B' v⟫| ≤
      (opN (B - B') + m * d + g * (m * m)) * (‖u‖ * ‖v‖) := by
    intro u v
    refine (X_bil hp hτ hτ' hb.le hu hu' hBs hBp hB hB's hB'p hB'0 hm hm hBm hB'm hH0
      (fun w => norm_apply_le_opN (B - B') w) hd u v).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_sub_comm τ']
    linarith [mul_le_mul_of_nonneg_right hl hH0,
      mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ m * m)]
  refine norm_le_of_inner_le (by positivity) fun u => ?_
  rw [inner_sub_left, thetaZero_symm κ (Uop_symm hu' hB's) w u, mul_assoc]
  exact thetaZero_bil hκ hn hp hn' hp' hm (Uop_symm hu' hB's)
    (norm_Uop_le hτ' hu' hB'0 hm hB'm) hL g2 g3 g4 w u

/-- **Paper `lem:jac-gap` (partial: the curvatures at `x` and at its partner are symmetric operators
`B`, `B'` with the bounds of `eq:B-section`)** Here `x = (q,p)` and its partner `z = (q,p')` hit the
same sphere, `s_♭ = τmin/4`, `𝔢 = ‖p - p'‖` and `𝔥 = ‖B - B'‖`. The assumptions `C𝔢 ≤ c³` and
`τ ≥ 3s_♭` are not used. -/
theorem jac_gap {r τmin Tm : ℝ} (hr : 0 < r) (hτmin : 0 < τmin) (hT : 0 ≤ Tm) : ∃ C, 1 ≤ C ∧
    ∀ (o q p p' : E3) (h : Hit o r (q, p)) (h' : Hit o r (q, p')) (c b : ℝ) (B B' : E3 →ₗ[ℝ] E3),
      ‖p‖ = 1 → ‖p'‖ = 1 → 3 * (τmin / 4) ≤ h.τ → h.τ ≤ Tm → h'.τ ≤ Tm → 0 < c →
      c ≤ -⟪p, h.normal⟫ → c ≤ -⟪p', h'.normal⟫ → C * ‖p - p'‖ ≤ c ^ 3 →
      0 < b → (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B p = 0 →
      (∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ (τmin / 4)⁻¹ →
      (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' p' = 0 → (∀ w, 0 ≤ ⟪w, B' w⟫) →
      opN B' ≤ 2 * (τmin / 4)⁻¹ →
      0 < colJac r⁻¹ h.normal p h.τ (τmin / 4) B ∧
      0 < colJac r⁻¹ h'.normal p' h'.τ (τmin / 4) B' ∧
      |Real.log (colJac r⁻¹ h.normal p h.τ (τmin / 4) B) -
        Real.log (colJac r⁻¹ h'.normal p' h'.τ (τmin / 4) B')| ≤
          C * (opN (B - B') + ‖p - p'‖ / c ^ 2) := by
  obtain ⟨G, hG, hgap⟩ := reg_gap (E := E3) hr hT
  obtain ⟨s, hs⟩ : ∃ s, s = τmin / 4 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs]
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = r⁻¹ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  rw [← hκd]
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * s⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hsm : s⁻¹ ≤ m := by rw [hm]; linarith [inv_pos.2 hs0]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = m + 4 * κ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (2 * κ * s / (1 + s * Λ) ^ 2) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + m + G * (m * m) + (8 * m + 8 * κ) * G + G := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + 2 * κ * (1 + s * (2 + s + Λ))) * Q / μ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨1 + 3 * (G * m + Tm) + 3 * (s * Q) + A + G, ?_, ?_⟩
  · have : 0 ≤ 3 * (G * m + Tm) + 3 * (s * Q) + A + G := by positivity
    linarith
  intro o q p p' h h' c b B B' hp hp' _ hτT hτ'T hc hk hk' _ hb hBs hBp hB hBm hB's hB'p hB'0 hB'm
  obtain ⟨g1, g2, g3, g4, g5⟩ := hgap o (q, p) (q, p') h h' c ‖p - p'‖ hp hp' hτT hτ'T hc hk hk'
    (by simp) le_rfl
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have hk0 : 0 < -⟪p, h.normal⟫ := hc.trans_le hk
  have hk0' : 0 < -⟪p', h'.normal⟫ := hc.trans_le hk'
  have hc1 : c ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  obtain ⟨d, hd⟩ : ∃ d, d = ‖p - p'‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  obtain ⟨a, ha⟩ : ∃ a, a = d / c := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = d / c ^ 2 := ⟨_, rfl⟩
  have hda : d ≤ a := ha ▸ le_div_self hd0 hc hc1
  have ha0 : 0 ≤ a := hd0.trans hda
  have haa : a₂ = a / c := by rw [ha₂, ha]; field_simp
  have ha2 : a ≤ a₂ := haa ▸ le_div_self ha0 hc hc1
  obtain ⟨H, hH⟩ : ∃ H, H = opN (B - B') := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ opN_nonneg _
  simp only [← hd, ← ha] at g1 g2 g3 g4 g5
  rw [← hd, ← ha₂, ← hH]
  have hB0 := nonneg_of_perp hp hb.le hBs hBp hB
  have hBn : ∀ w, ‖B w‖ ≤ m * ‖w‖ := fun w =>
    (norm_apply_le_opN B w).trans (mul_le_mul_of_nonneg_right (hBm.trans hsm) (norm_nonneg _))
  have hB'n : ∀ w, ‖B' w‖ ≤ m * ‖w‖ := fun w =>
    (norm_apply_le_opN B' w).trans
      (mul_le_mul_of_nonneg_right (hB'm.trans hm.ge) (norm_nonneg _))
  have hu := isUnit_one_add_smul h.τ_nonneg hB0
  have hu' := isUnit_one_add_smul h'.τ_nonneg hB'0
  have hX0 := Uop_nonneg h.τ_nonneg hu hB0
  have hX'0 := Uop_nonneg h'.τ_nonneg hu' hB'0
  have hT0 := thetaZero_nonneg hn hp hκ.le hk0 hX0
  have hT'0 := thetaZero_nonneg hn' hp' hκ.le hk0' hX'0
  have hTΛ : ∀ w, ‖thetaZero κ h.normal p (Uop h.τ B) w‖ ≤ Λ * ‖w‖ := fun w => hΛ ▸
    norm_thetaZero_le hn hp hκ.le (norm_Uop_le h.τ_nonneg hu hB0 hm0.le hBn) w
  have hT'Λ : ∀ w, ‖thetaZero κ h'.normal p' (Uop h'.τ B') w‖ ≤ Λ * ‖w‖ := fun w => hΛ ▸
    norm_thetaZero_le hn' hp' hκ.le (norm_Uop_le h'.τ_nonneg hu' hB'0 hm0.le hB'n) w
  -- the gaps
  have hGQ : G * a ≤ Q * (H + a) := by
    have h1 : G ≤ Q := by
      rw [hQ]; linarith [(by positivity : 0 ≤ 1 + m + G * (m * m) + (8 * m + 8 * κ) * G)]
    exact mul_le_mul h1 (by linarith) ha0 hQ0
  have hTT : ∀ w, ‖thetaZero κ h.normal p (Uop h.τ B) w -
      thetaZero κ h'.normal p' (Uop h'.τ B') w‖ ≤ Q * (H + a) * ‖w‖ := fun w => by
    refine (thetaZero_gap hκ.le hn hp hn' hp' h.τ_nonneg h'.τ_nonneg hb hBs hBp hB hB's hB'p hB'0
      hm0.le hBn hB'n hd.ge g1 g2 g3 g4 w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hH, hQ]
    have h1 := mul_le_mul_of_nonneg_left hda hm0.le
    have h2 : 0 ≤ (m + G * (m * m) + (8 * m + 8 * κ) * G + G) * H := by positivity
    have h3 : 0 ≤ (1 + G) * a := by positivity
    linarith
  -- the first two factors
  obtain ⟨p1, p1', l1⟩ := abs_log_det_sub_le (ε := (G * m + Tm) * (H + a)) h.τ_nonneg h'.τ_nonneg
    hB0 hB'0 (by positivity) fun w => by
      have e : h.τ • B w - h'.τ • B' w = (h.τ - h'.τ) • B w + h'.τ • (B - B') w := by
        rw [LinearMap.sub_apply]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h'.τ_nonneg]
      have h1 := mul_le_mul g1 (hBn w) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hτ'T (hH ▸ norm_apply_le_opN (B - B') w) (norm_nonneg _) hT
      have h3 : 0 ≤ (G * m * H + Tm * a) * ‖w‖ := by positivity
      linarith
  obtain ⟨p2, p2', l2⟩ := abs_log_det_sub_le (ε := s * (Q * (H + a))) hs0.le hs0.le hT0 hT'0
    (by positivity) fun w => by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hTT w) hs0.le
  -- the last factor
  have t1 := tangFac_ge hκ le_rfl hs0 le_rfl le_rfl hn hp hk0 hX0 hΛ0 hTΛ
  have t2 := tangFac_ge hκ le_rfl hs0 le_rfl le_rfl hn' hp' hk0' hX'0 hΛ0 hT'Λ
  rw [← hμ] at t1 t2
  have t3 := abs_tangFac_sub_le (e := Q * (H + a)) hΛ0 hκ.le hs0.le hs0.le le_rfl le_rfl hn hp hn'
    hp' hk0 hk0' hX0 hX'0 hT'Λ (g2.trans hGQ) (by rw [sub_self, abs_zero]; positivity)
    (g5.trans hGQ) hTT
  have l3 := (abs_log_sub_le hμ0 t1 t2).trans (div_le_div_of_nonneg_right t3 hμ0.le)
  have e3 : (1 + 2 * κ * (1 + s * (2 + s + Λ))) * (Q * (H + a)) / μ = A * (H + a) := by
    rw [hA]; ring
  rw [e3] at l3
  -- `cos φ`
  have l4 := (abs_log_sub_le hc hk hk').trans (div_le_div_of_nonneg_right g2 hc.le)
  rw [mul_div_assoc, ← haa] at l4
  obtain ⟨q1, e1⟩ := log_colJac hn hk0 (isUnit_one_add_smul hs0.le hT0) p1 p2 (hμ0.trans_le t1)
  obtain ⟨q2, e2⟩ := log_colJac hn' hk0' (isUnit_one_add_smul hs0.le hT'0) p1' p2'
    (hμ0.trans_le t2)
  refine ⟨q1, q2, ?_⟩
  rw [e1, e2]
  have hR : (3 * (G * m + Tm) + 3 * (s * Q) + A) * (H + a) ≤
      (3 * (G * m + Tm) + 3 * (s * Q) + A) * (H + a₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hGH : 0 ≤ G * H := by positivity
  have ha20 : 0 ≤ a₂ := ha0.trans ha2
  rw [abs_le] at l1 l2 l3 l4 ⊢
  obtain ⟨l1, l1'⟩ := l1
  obtain ⟨l2, l2'⟩ := l2
  obtain ⟨l3, l3'⟩ := l3
  obtain ⟨l4, l4'⟩ := l4
  constructor <;> linarith

end Billiard3D
