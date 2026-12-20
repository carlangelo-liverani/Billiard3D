module

public import Billiard3D.Coupling.CurvatureCore
public import Billiard3D.Setting.Tangency

/-!
# The curvatures of two points across one collision (Paper `lem:curv-points`, `lem:curv-gap`)

`reg_gap` is Paper `eq:reg-gap`; `curv_points`, `curv_gap` are the two lemmas at the level of two points
that collide with the same sphere. The estimates of the operators are in `CurvatureCore.lean`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The two collisions -/

/-- **Paper `eq:reg-gap`** (Stated for two `Hit`s on the same sphere, that is for two states with
their collision with the same obstacle; `d` bounds `‖q - q'‖` and `‖p - p'‖`. It is applied to the
points of two pairs in `Table.curv_points_pair`.) If both points collide with the sphere `S(o,r)` within the time `T`, with
`cos φ ≥ c > 0`, then the gaps of `τ`, `cos φ`, `n`, `p₊`, `η₊` are at most `G d / c`, where `G` depends
only on `r` and `T`. -/
theorem reg_gap {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) : ∃ G, 0 ≤ G ∧
    ∀ (o : E) (x z : E × E) (h : Hit o r x) (h' : Hit o r z) (c d : ℝ), ‖x.2‖ = 1 → ‖z.2‖ = 1 →
      h.τ ≤ T → h'.τ ≤ T → 0 < c → c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ →
      ‖x.1 - z.1‖ ≤ d → ‖x.2 - z.2‖ ≤ d →
      |h.τ - h'.τ| ≤ G * (d / c) ∧ |(-⟪x.2, h.normal⟫) - (-⟪z.2, h'.normal⟫)| ≤ G * (d / c) ∧
      ‖h.normal - h'.normal‖ ≤ G * (d / c) ∧
      ‖reflOp h.normal x.2 - reflOp h'.normal z.2‖ ≤ G * (d / c) ∧
      ‖etaOut h.normal x.2 - etaOut h'.normal z.2‖ ≤ G * (d / c) := by
  obtain ⟨R, hR⟩ : ∃ R, R = r + T := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨g₁, hg₁⟩ : ∃ g, g = 2 * R * (2 + R) / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = 1 + R + r * g₁ := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ g, g = r⁻¹ * (1 + g₂ + T) := ⟨_, rfl⟩
  obtain ⟨g₄, hg₄⟩ : ∃ g, g = 1 + 2 * g₁ + 2 * g₃ := ⟨_, rfl⟩
  have p1 : 0 ≤ g₁ := by rw [hg₁]; positivity
  have p2 : 0 ≤ g₂ := by rw [hg₂]; positivity
  have p3 : 0 ≤ g₃ := by rw [hg₃]; positivity
  have p4 : 0 ≤ g₄ := by rw [hg₄]; positivity
  refine ⟨g₁ + g₂ + g₃ + g₄, by positivity,
    fun o x z h h' c d hp hp' hτ hτ' hc hk hk' hq hpp => ?_⟩
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hq
  have hc1 : c ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  obtain ⟨a, ha⟩ : ∃ a, a = d / c := ⟨_, rfl⟩
  have hda : d ≤ a := by rw [ha, le_div_iff₀ hc]; nlinarith
  have hac : a * c = d := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := hd0.trans hda
  have hx : ‖x.1 - o‖ ≤ R := by simpa [hR] using h.norm_sub_le hp hτ (q := x.1) (d := 0) (by simp)
  have hz : ‖z.1 - o‖ ≤ R := by simpa [hR] using h'.norm_sub_le hp' hτ' (q := z.1) (d := 0) (by simp)
  obtain ⟨k, hkd⟩ : ∃ k, k = -⟪x.2, h.normal⟫ := ⟨_, rfl⟩
  obtain ⟨k', hkd'⟩ : ∃ k', k' = -⟪z.2, h'.normal⟫ := ⟨_, rfl⟩
  have eτ : h.τ = -tanS o x - r * k := by
    obtain ⟨e1, e2, -⟩ := h.tau_explicit hr hp
    rw [e2, tanTau, hkd, e1]
  have eτ' : h'.τ = -tanS o z - r * k' := by
    obtain ⟨e1, e2, -⟩ := h'.tau_explicit hr hp'
    rw [e2, tanTau, hkd', e1]
  have eh : ‖x.1 - o‖ ^ 2 - tanS o x ^ 2 - r ^ 2 = -(r * k) ^ 2 := by
    rw [← Billiard3D.tanH_eq hp, h.tanH_eq hr hp, hkd]; ring
  have eh' : ‖z.1 - o‖ ^ 2 - tanS o z ^ 2 - r ^ 2 = -(r * k') ^ 2 := by
    rw [← Billiard3D.tanH_eq hp', h'.tanH_eq hr hp', hkd']; ring
  rw [← hkd] at hk ⊢
  rw [← hkd'] at hk' ⊢
  have hk'1 : k' ≤ 1 := by rw [hkd']; linarith [(abs_le.1 (abs_cos_le hn' hp')).1]
  -- `⟪q,p⟫`
  have hS : |tanS o x - tanS o z| ≤ (1 + R) * d := by
    have e : tanS o x - tanS o z = ⟪x.1 - z.1, x.2⟫ + ⟪z.1 - o, x.2 - z.2⟫ := by
      simp only [tanS, inner_sub_left, inner_sub_right]; ring
    have h1 := abs_real_inner_le_norm (x.1 - z.1) x.2
    have h2 := abs_real_inner_le_norm (z.1 - o) (x.2 - z.2)
    rw [hp, mul_one] at h1
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [mul_le_mul hz hpp (norm_nonneg _) hR0.le]
  -- `cos φ`
  have hcos : |k - k'| ≤ g₁ * a := by
    have hN : |‖x.1 - o‖ - ‖z.1 - o‖| ≤ d := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rwa [sub_sub_sub_cancel_right]
    have e : r ^ 2 * ((k + k') * (k - k')) =
        (tanS o x + tanS o z) * (tanS o x - tanS o z) -
          (‖x.1 - o‖ + ‖z.1 - o‖) * (‖x.1 - o‖ - ‖z.1 - o‖) := by linarith
    have a1 : |tanS o x + tanS o z| ≤ 2 * R :=
      (abs_add_le _ _).trans (by linarith [abs_tanS_le hp hx, abs_tanS_le hp' hz])
    have a2 : |‖x.1 - o‖ + ‖z.1 - o‖| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have a3 : r ^ 2 * ((k + k') * |k - k'|) ≤ 2 * R * ((1 + R) * d) + 2 * R * d := by
      have e2 : r ^ 2 * ((k + k') * |k - k'|) = |r ^ 2 * ((k + k') * (k - k'))| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2),
          abs_of_pos (by linarith : 0 < k + k')]
      rw [e2, e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul a1 hS (abs_nonneg _) (by positivity))
        (mul_le_mul a2 hN (abs_nonneg _) (by positivity))
    have a4 : c * |k - k'| ≤ (k + k') * |k - k'| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have a5 : r ^ 2 * (c * |k - k'|) ≤ 2 * R * (2 + R) * (a * c) := by
      rw [hac]
      linarith [mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ r ^ 2)]
    rw [hg₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hc
    linarith
  -- `τ`
  have hτg : |h.τ - h'.τ| ≤ g₂ * a := by
    have e : h.τ - h'.τ = -(tanS o x - tanS o z) - r * (k - k') := by rw [eτ, eτ']; ring
    rw [e, hg₂]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left hcos hr.le,
      mul_le_mul_of_nonneg_left hda (by linarith : 0 ≤ 1 + R)]
  -- `n`
  have hng : ‖h.normal - h'.normal‖ ≤ g₃ * a := by
    have e : h.normal - h'.normal =
        r⁻¹ • ((x.1 - z.1) + (h.τ - h'.τ) • x.2 + h'.τ • (x.2 - z.2)) := by
      rw [Hit.normal, Hit.normal, Hit.point, Hit.point]; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), hg₃, mul_assoc]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) (inv_pos.2 hr).le
    rw [norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h'.τ_nonneg]
    linarith [mul_le_mul hτ' (hpp.trans hda) (norm_nonneg _) hT]
  -- `p₊`
  have hpg : ‖reflOp h.normal x.2 - reflOp h'.normal z.2‖ ≤ g₄ * a := by
    have e : reflOp h.normal x.2 - reflOp h'.normal z.2 =
        (x.2 - z.2) + (2 * (k - k')) • h.normal + (2 * k') • (h.normal - h'.normal) := by
      rw [reflOp_apply, reflOp_apply, hkd, hkd']; module
    rw [e, hg₄]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two,
      abs_of_nonneg (by linarith : 0 ≤ 2 * k')]
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * k' ≤ 2)
      (norm_nonneg (h.normal - h'.normal))
    linarith
  -- `η₊`
  have hηg : ‖etaOut h.normal x.2 - etaOut h'.normal z.2‖ ≤ (g₁ + g₃ + g₄) * a := by
    have e : etaOut h.normal x.2 - etaOut h'.normal z.2 = (h.normal - h'.normal) -
        (k - k') • reflOp h.normal x.2 - k' • (reflOp h.normal x.2 - reflOp h'.normal z.2) := by
      rw [etaOut, etaOut, ← hkd, ← hkd']; module
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_reflOp hn, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ k')]
    have := mul_le_mul_of_nonneg_right hk'1
      (norm_nonneg (reflOp h.normal x.2 - reflOp h'.normal z.2))
    linarith
  rw [← ha]
  have q1 := mul_nonneg p1 ha0
  have q2 := mul_nonneg p2 ha0
  have q3 := mul_nonneg p3 ha0
  have q4 := mul_nonneg p4 ha0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## The lemmas -/

/-- The operator norm. -/
def opN [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) : ℝ := ‖LinearMap.toContinuousLinearMap A‖

lemma opN_nonneg [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) : 0 ≤ opN A := norm_nonneg _

lemma norm_apply_le_opN [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (v : E) : ‖A v‖ ≤ opN A * ‖v‖ :=
  (LinearMap.toContinuousLinearMap A).le_opNorm v

lemma opN_le [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) : opN A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

/-- The bounds of the two lemmas in terms of a bound `g` of the gaps of `τ`, `cos φ`, `n`, `p₊`, `η₊`.
Here `s = s♭`, `m = 2/s`, `l ≥ (1 + τb)⁻¹`. -/
lemma curv_raw [FiniteDimensional ℝ E] {r s l g d b m σ : ℝ} {o : E} {x z : E × E} (hr : 0 < r)
    (hs0 : 0 < s) (hms : m = 2 * s⁻¹) (h : Hit o r x) (h' : Hit o r z) {B B' : E →ₗ[ℝ] E}
    (hp : ‖x.2‖ = 1) (hp' : ‖z.2‖ = 1) (hk : 0 < -⟪x.2, h.normal⟫) (hk' : 0 < -⟪z.2, h'.normal⟫)
    (hpp : ‖x.2 - z.2‖ ≤ d) (hb : 0 < b) (hl0 : 0 ≤ l) (hτl : (1 + h.τ * b)⁻¹ ≤ l)
    (hBs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBp : B x.2 = 0)
    (hB : ∀ w, ⟪w, x.2⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) (hBm : opN B ≤ s⁻¹)
    (hB's : ∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) (hB'p : B' z.2 = 0) (hB'0 : ∀ w, 0 ≤ ⟪w, B' w⟫)
    (hB'm : opN B' ≤ m) (g1 : |h.τ - h'.τ| ≤ g)
    (g2 : |(-⟪x.2, h.normal⟫) - (-⟪z.2, h'.normal⟫)| ≤ g) (g3 : ‖h.normal - h'.normal‖ ≤ g)
    (g4 : ‖reflOp h.normal x.2 - reflOp h'.normal z.2‖ ≤ g)
    (g5 : ‖etaOut h.normal x.2 - etaOut h'.normal z.2‖ ≤ g) (hσ : s / 2 ≤ σ) :
    (∀ u, ‖Uop s (thetaOp r⁻¹ h.normal x.2 (Uop h.τ B)) u -
        Uop σ (thetaOp r⁻¹ h'.normal z.2 (Uop h'.τ B')) u‖ ≤
      (l * opN (B - B') + (m * d + g * (m * m)) + coreC r⁻¹ (s / 2) m * g + |σ - s| * (m * m)) *
        ‖u‖) ∧
    ‖Uop s (thetaOp r⁻¹ h.normal x.2 (Uop h.τ B)) (etaOut h.normal x.2) -
        Uop σ (thetaOp r⁻¹ h'.normal z.2 (Uop h'.τ B')) (etaOut h.normal x.2)‖ ≤
      (l * opN (B - B') + (m * d + g * (m * m))) *
          (keyK r⁻¹ (s / 2) m * (-⟪x.2, h.normal⟫)) +
        coreC r⁻¹ (s / 2) m * g + |σ - s| * (m * m) := by
  have hm0 : 0 < m := by rw [hms]; positivity
  have hsm : s⁻¹ ≤ m := by rw [hms]; linarith [inv_pos.2 hs0]
  have hs2 : (s / 2)⁻¹ = m := by rw [hms]; field_simp
  have hg0 : 0 ≤ g := (abs_nonneg _).trans g1
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hpp
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have hB0 := nonneg_of_perp hp hb.le hBs hBp hB
  have hu := isUnit_one_add_smul h.τ_nonneg hB0
  have hu' := isUnit_one_add_smul h'.τ_nonneg hB'0
  have hBn : ∀ w, ‖B w‖ ≤ m * ‖w‖ := fun w =>
    (norm_apply_le_opN B w).trans (mul_le_mul_of_nonneg_right (hBm.trans hsm) (norm_nonneg _))
  have hB'n : ∀ w, ‖B' w‖ ≤ m * ‖w‖ := fun w =>
    (norm_apply_le_opN B' w).trans
      (mul_le_mul_of_nonneg_right (hB'm) (norm_nonneg _))
  obtain ⟨H, hH⟩ : ∃ H, H = opN (B - B') := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ opN_nonneg _
  rw [← hH]
  -- before the collision
  have hL : ∀ u v, |⟪Uop h.τ B u, v⟫ - ⟪u, Uop h'.τ B' v⟫| ≤
      (l * H + (m * d + g * (m * m))) * (‖u‖ * ‖v‖) := by
    intro u v
    have h1 := X_bil hp h.τ_nonneg h'.τ_nonneg hb.le hu hu' hBs hBp hB hB's hB'p hB'0 hm0.le hm0.le
      hBn hB'n hH0 (fun w => hH ▸ norm_apply_le_opN (B - B') w) hpp u v
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_sub_comm h'.τ]
    linarith [mul_le_mul_of_nonneg_right hτl hH0,
      mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ m * m)]
  have key := curv_core (σ₀ := s / 2) (σ := s) (σ' := σ) (δ := g) (M := m) (inv_pos.2 hr)
    (by positivity) (by linarith) hσ hm0.le (by positivity) hn hp hn' hp' hk
    hk' (Uop_symm hu hBs) (Uop_symm hu' hB's) (Uop_nonneg h.τ_nonneg hu hB0)
    (Uop_nonneg h'.τ_nonneg hu' hB'0) (norm_Uop_le h.τ_nonneg hu hB0 hm0.le hBn)
    (norm_Uop_le h'.τ_nonneg hu' hB'0 hm0.le hB'n) hL g2 g3 g4 g5
  rw [hs2] at key
  exact key

/-- Common form of Paper `lem:curv-points` and `lem:curv-gap`: the curvature at the second point is taken
at a time `σ ≥ s♭/2` after its collision, with `|σ - s♭| ≤ |τ - τ'|`. Here `s♭ = τmin/4`. -/
theorem curv_general [FiniteDimensional ℝ E] {r τmin T : ℝ} (hr : 0 < r) (hτmin : 0 < τmin)
    (hT : 0 ≤ T) : ∃ C, 1 ≤ C ∧
    ∀ (o : E) (x z : E × E) (h : Hit o r x) (h' : Hit o r z) (c d b : ℝ) (B B' : E →ₗ[ℝ] E),
      ‖x.2‖ = 1 → ‖z.2‖ = 1 → 3 * (τmin / 4) ≤ h.τ → h.τ ≤ T → h'.τ ≤ T → 0 < c →
      c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ → ‖x.1 - z.1‖ ≤ d → ‖x.2 - z.2‖ ≤ d →
      0 < b → (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B x.2 = 0 →
      (∀ w, ⟪w, x.2⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ (τmin / 4)⁻¹ →
      (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' z.2 = 0 → (∀ w, 0 ≤ ⟪w, B' w⟫) →
      opN B' ≤ 2 * (τmin / 4)⁻¹ →
      |h.τ - h'.τ| ≤ C * (d / c) ∧
      ∀ σ, τmin / 4 / 2 ≤ σ → |σ - τmin / 4| ≤ |h.τ - h'.τ| →
        let Θ := thetaOp r⁻¹ h.normal x.2 (Uop h.τ B)
        let Θ' := thetaOp r⁻¹ h'.normal z.2 (Uop h'.τ B')
        opN (Uop (τmin / 4) Θ - Uop σ Θ') ≤
          (1 + 1 / 2 * τmin * b)⁻¹ * opN (B - B') + C * (d / c) ∧
        ‖(Uop (τmin / 4) Θ - Uop σ Θ') (etaOut h.normal x.2)‖ ≤
          C * (-⟪x.2, h.normal⟫ * opN (B - B') + d / c) := by
  obtain ⟨G, hG, hgap⟩ := reg_gap (E := E) hr hT
  obtain ⟨s, hs⟩ : ∃ s, s = τmin / 4 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs]
  have hκ : 0 < r⁻¹ := inv_pos.2 hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * s⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = keyK r⁻¹ (s / 2) m := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    rw [hK, keyK]
    have : 0 ≤ ((s / 2)⁻¹ + (m + 4 * r⁻¹)) / r⁻¹ := by positivity
    linarith
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = coreC r⁻¹ (s / 2) m := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀, coreC, ← hK]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m + G * (m * m) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = C₀ * G + G * (m * m) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨1 + G + K + K * Q + Q + C₁, by nlinarith [mul_nonneg (by linarith : 0 ≤ K) hQ0], ?_⟩
  intro o x z h h' c d b B B' hp hp' hτ3 hτT hτ'T hc hk hk' hq hpp hb hBs hBp hB hBm hB's hB'p hB'0
    hB'm
  obtain ⟨g1, g2, g3, g4, g5⟩ := hgap o x z h h' c d hp hp' hτT hτ'T hc hk hk' hq hpp
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have hk1 : -⟪x.2, h.normal⟫ ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  obtain ⟨a, ha⟩ : ∃ a, a = d / c := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hq
  have hda : d ≤ a := by rw [ha, le_div_iff₀ hc]; nlinarith
  have ha0 : 0 ≤ a := hd0.trans hda
  rw [← ha] at g1 g2 g3 g4 g5 ⊢
  have hKQ : 0 ≤ K * Q := mul_nonneg (by linarith) hQ0
  refine ⟨g1.trans (mul_le_mul_of_nonneg_right (by linarith) ha0), fun σ hσ hσσ => ?_⟩
  intro Θ Θ'
  obtain ⟨H, hH⟩ : ∃ H, H = opN (B - B') := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ opN_nonneg _
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + 1 / 2 * τmin * b)⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hl1 : l ≤ 1 := by
    rw [hl]; exact inv_le_one_of_one_le₀ (by linarith [(by positivity : 0 < 1 / 2 * τmin * b)])
  have hτl : (1 + h.τ * b)⁻¹ ≤ l := by
    rw [hl]
    have : 1 / 2 * τmin * b ≤ h.τ * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
    exact inv_anti₀ (by positivity) (by linarith)
  obtain ⟨c1, c2⟩ := curv_raw hr hs0 hm h h' hp hp' (by linarith) (by linarith) hpp hb hl0 hτl hBs hBp
    hB hBm hB's hB'p hB'0 (hB'm.trans hm.ge) g1 g2 g3 g4 g5 hσ
  rw [← hC₀, ← hH] at c1
  rw [← hC₀, ← hK, ← hH] at c2
  have hQa : m * d + G * a * (m * m) ≤ Q * a := by
    rw [hQ]; linarith [mul_le_mul_of_nonneg_left hda hm0.le]
  have hlast : C₀ * (G * a) + |σ - s| * (m * m) ≤ C₁ * a := by
    rw [hC₁]
    linarith [mul_le_mul_of_nonneg_right (hσσ.trans g1) (by positivity : 0 ≤ m * m)]
  rw [← hH, ← hl]
  have hCa : 0 ≤ (1 + G + K + K * Q + Q + C₁) * a := by positivity
  constructor
  · refine opN_le (by positivity) fun u => ?_
    refine (c1 u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h5 : 0 ≤ (1 + G + K + K * Q) * a := by positivity
    linarith
  · refine c2.trans ?_
    obtain ⟨k, hkd⟩ : ∃ k, k = -⟪x.2, h.normal⟫ := ⟨_, rfl⟩
    rw [← hkd] at hk1 hk ⊢
    have hk0 : 0 ≤ k := by linarith
    have hkH : 0 ≤ k * H := mul_nonneg hk0 hH0
    have h1 : l * H * (K * k) ≤ K * (k * H) := by
      have := mul_le_mul_of_nonneg_right hl1 (by positivity : 0 ≤ K * (k * H))
      linarith
    have h2 : (m * d + G * a * (m * m)) * (K * k) ≤ K * Q * a := by
      have h6 := mul_le_mul_of_nonneg_right hQa (by positivity : 0 ≤ K * k)
      have h7 := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ K * Q * a)
      linarith
    have h3 : 0 ≤ (1 + G + K * Q + Q + C₁) * (k * H) := by positivity
    have h4 : 0 ≤ (1 + G + K + Q) * a := by positivity
    linarith

/-- **Paper `lem:curv-points` (partial: the curvatures `B_ℓ(x)`, `B_ℓ'(z)` enter as symmetric operators
`B`, `B'` with `B p = 0`, `B ≥ 𝔞` on `p^⊥`, `‖B‖ ≤ s♭⁻¹` (`eq:B-section`), and `B'p' = 0`, `B' ≥ 0`,
`‖B'‖ ≤ 2s♭⁻¹`, not as the curvatures of the fronts of two pairs; `x`, `z` are two `Hit`s on the
sphere `S(o,r)`, `r = κ⁻¹`)**. Here `s♭ = τmin/4`, `b = 𝔞`, `T = τ_max`, `λ = (1 + ½ τmin 𝔞)⁻¹`,
`B_t = 𝐔_{s♭}(Θ)`, `B_ℓ'(𝓕_♭ y) = 𝐔_{s♭}(Θ')`, and `d` bounds `‖q - q'‖` and `‖p - p'‖`, so one can take
`d = ‖x - z‖`. The constant `C` depends only on `κ`, `τmin`, `τ_max`, not on `𝔞`. The paper's assumption
`C_♭ d ≤ c³` is not needed. -/
theorem curv_points [FiniteDimensional ℝ E] {r τmin T : ℝ} (hr : 0 < r) (hτmin : 0 < τmin)
    (hT : 0 ≤ T) : ∃ C, 1 ≤ C ∧
    ∀ (o : E) (x z : E × E) (h : Hit o r x) (h' : Hit o r z) (c d b : ℝ) (B B' : E →ₗ[ℝ] E),
      ‖x.2‖ = 1 → ‖z.2‖ = 1 → 3 * (τmin / 4) ≤ h.τ → h.τ ≤ T → h'.τ ≤ T → 0 < c →
      c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ → ‖x.1 - z.1‖ ≤ d → ‖x.2 - z.2‖ ≤ d →
      0 < b → (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B x.2 = 0 →
      (∀ w, ⟪w, x.2⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ (τmin / 4)⁻¹ →
      (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' z.2 = 0 → (∀ w, 0 ≤ ⟪w, B' w⟫) →
      opN B' ≤ 2 * (τmin / 4)⁻¹ →
        let Θ := thetaOp r⁻¹ h.normal x.2 (Uop h.τ B)
        let Θ' := thetaOp r⁻¹ h'.normal z.2 (Uop h'.τ B')
        opN (Uop (τmin / 4) Θ - Uop (τmin / 4) Θ') ≤
          (1 + 1 / 2 * τmin * b)⁻¹ * opN (B - B') + C * (d / c) ∧
        ‖(Uop (τmin / 4) Θ - Uop (τmin / 4) Θ') (etaOut h.normal x.2)‖ ≤
          C * (-⟪x.2, h.normal⟫ * opN (B - B') + d / c) := by
  obtain ⟨C, hC, H⟩ := curv_general (E := E) hr hτmin hT
  refine ⟨C, hC, fun o x z h h' c d b B B' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    a17 a18 a19 => ?_⟩
  exact (H o x z h h' c d b B B' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    a19).2 (τmin / 4) (by linarith) (by rw [sub_self, abs_zero]; exact abs_nonneg _)

/-- **Paper `lem:curv-gap` (partial: as in `curv_points`, the curvatures are symmetric operators `B`, `B'`
with the bounds of `eq:B-section`, and the points are two `Hit`s on the same sphere)**. The points
have the same position `q`, and `𝔢 = ‖p - p'‖`, `𝔥 = ‖B - B'‖`. With `t = τ + s♭`, the second curvature is
`B'_t = 𝐔_{t-τ'}(Θ')`. The paper assumes `C_♭ 𝔢 ≤ c³` (`def:good-partner`); `C_♭ 𝔢 ≤ c` is enough, and it
is used only for `t - τ' ≥ s♭/2`. -/
theorem curv_gap [FiniteDimensional ℝ E] {r τmin T : ℝ} (hr : 0 < r) (hτmin : 0 < τmin)
    (hT : 0 ≤ T) : ∃ C, 1 ≤ C ∧
    ∀ (o : E) (x z : E × E) (h : Hit o r x) (h' : Hit o r z) (c b : ℝ) (B B' : E →ₗ[ℝ] E),
      ‖x.2‖ = 1 → ‖z.2‖ = 1 → x.1 = z.1 → 3 * (τmin / 4) ≤ h.τ → h.τ ≤ T → h'.τ ≤ T → 0 < c →
      c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ → C * ‖x.2 - z.2‖ ≤ c →
      0 < b → (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B x.2 = 0 →
      (∀ w, ⟪w, x.2⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ (τmin / 4)⁻¹ →
      (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' z.2 = 0 → (∀ w, 0 ≤ ⟪w, B' w⟫) →
      opN B' ≤ 2 * (τmin / 4)⁻¹ →
        let t := h.τ + τmin / 4
        let Θ := thetaOp r⁻¹ h.normal x.2 (Uop h.τ B)
        let Θ' := thetaOp r⁻¹ h'.normal z.2 (Uop h'.τ B')
        τmin / 4 / 2 ≤ t - h'.τ ∧
        opN (Uop (τmin / 4) Θ - Uop (t - h'.τ) Θ') ≤
          (1 + 1 / 2 * τmin * b)⁻¹ * opN (B - B') + C * (‖x.2 - z.2‖ / c) ∧
        ‖(Uop (τmin / 4) Θ - Uop (t - h'.τ) Θ') (etaOut h.normal x.2)‖ ≤
          C * (-⟪x.2, h.normal⟫ * opN (B - B') + ‖x.2 - z.2‖ / c) := by
  obtain ⟨C, hC, H⟩ := curv_general (E := E) hr hτmin hT
  have hC0 : 0 < C := by linarith
  refine ⟨C * (1 + 8 / τmin), ?_, ?_⟩
  · have : 0 ≤ C * (8 / τmin) := by positivity
    linarith
  intro o x z h h' c b B B' a1 a2 hq a3 a4 a5 a6 a7 a8 hsm a11 a12 a13 a14 a15 a16 a17 a18 a19
    t Θ Θ'
  obtain ⟨g, H⟩ := H o x z h h' c ‖x.2 - z.2‖ b B B' a1 a2 a3 a4 a5 a6 a7 a8
    (by rw [hq, sub_self, norm_zero]; exact norm_nonneg _) le_rfl a11 a12 a13 a14 a15 a16 a17 a18 a19
  have he := norm_nonneg (x.2 - z.2)
  have hCC : C ≤ C * (1 + 8 / τmin) := le_mul_of_one_le_right hC0.le (by
    linarith [(by positivity : 0 < 8 / τmin)])
  have hg : |h.τ - h'.τ| ≤ τmin / 4 / 2 := by
    refine g.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ a6]
    have h1 : C * (8 / τmin) * ‖x.2 - z.2‖ ≤ c := by
      linarith [mul_nonneg hC0.le he]
    have h2 : C * ‖x.2 - z.2‖ = τmin / 8 * (C * (8 / τmin) * ‖x.2 - z.2‖) := by field_simp
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ τmin / 8)]
  have hσ : τmin / 4 / 2 ≤ t - h'.τ := by
    have := (abs_le.1 hg).1
    show τmin / 4 / 2 ≤ h.τ + τmin / 4 - h'.τ
    linarith
  obtain ⟨b1, b2⟩ := H (t - h'.τ) hσ (le_of_eq (by
    congr 1
    show h.τ + τmin / 4 - h'.τ - τmin / 4 = h.τ - h'.τ
    ring))
  have hdc : 0 ≤ ‖x.2 - z.2‖ / c := by positivity
  have hkH : 0 ≤ -⟪x.2, h.normal⟫ * opN (B - B') := mul_nonneg (by linarith) (opN_nonneg _)
  exact ⟨hσ, b1.trans (by linarith [mul_le_mul_of_nonneg_right hCC hdc]),
    b2.trans (mul_le_mul_of_nonneg_right hCC (by linarith))⟩

end Billiard3D

end
