module

public import Billiard3D.Steps.JacobianCore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Determinants for Paper `lem:mismatch`

The area element of a front `x ↦ q(x) ∈ ℝ³`, `x ∈ ℝ²`, with momentum `p` is the determinant of
`(v,t) ↦ Dq v + t p`, a map from `ℝ² × ℝ` to `ℝ³`. It does not change if a multiple of `p` is added
to `Dq v`, hence it does not depend on the times at which the points of the front are taken.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-- A linear isomorphism of `ℝ³` with `ℝ² × ℝ`, used to define the determinants. -/
def frameEquiv : E3 ≃ₗ[ℝ] E2 × ℝ := LinearEquiv.ofFinrankEq _ _ (by simp)

/-- The determinant of `A : ℝ² × ℝ → ℝ³`, up to a constant factor. -/
def detT (A : E2 × ℝ →ₗ[ℝ] E3) : ℝ := LinearMap.det (A ∘ₗ (frameEquiv : E3 →ₗ[ℝ] E2 × ℝ))

lemma detT_comp_left (M : E3 →ₗ[ℝ] E3) (A : E2 × ℝ →ₗ[ℝ] E3) :
    detT (M ∘ₗ A) = LinearMap.det M * detT A := by
  rw [detT, detT, LinearMap.comp_assoc, LinearMap.det_comp]

lemma detT_comp_right (A : E2 × ℝ →ₗ[ℝ] E3) (S : E2 × ℝ →ₗ[ℝ] E2 × ℝ) :
    detT (A ∘ₗ S) = detT A * LinearMap.det S := by
  have h := LinearMap.det_conj S frameEquiv.symm
  rw [detT, detT, ← h, ← LinearMap.det_comp]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

lemma detT_ne_zero {A : E2 × ℝ →ₗ[ℝ] E3} (h : Function.Injective A) : detT A ≠ 0 := by
  intro h0
  have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h0
  have h2 : LinearMap.ker (A ∘ₗ (frameEquiv : E3 →ₗ[ℝ] E2 × ℝ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (h.comp frameEquiv.injective)
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- `(v,t) ↦ (v, m v + t)`. -/
def shearT (m : E2 →ₗ[ℝ] ℝ) : E2 × ℝ →ₗ[ℝ] E2 × ℝ :=
  LinearMap.transvection (m ∘ₗ LinearMap.fst ℝ E2 ℝ) ((0, 1) : E2 × ℝ)

lemma shearT_apply (m : E2 →ₗ[ℝ] ℝ) (x : E2 × ℝ) : shearT m x = (x.1, m x.1 + x.2) := by
  rw [shearT, LinearMap.transvection.apply]
  ext <;> simp [add_comm]

lemma det_shearT (m : E2 →ₗ[ℝ] ℝ) : LinearMap.det (shearT m) = 1 := by
  rw [shearT, LinearMap.transvection.det]; simp

/-- `(v,t) ↦ (L v, m v + t)` has the determinant of `L`. -/
lemma det_block (L : E2 →ₗ[ℝ] E2) (m : E2 →ₗ[ℝ] ℝ) {S : E2 × ℝ →ₗ[ℝ] E2 × ℝ}
    (hS : ∀ x, S x = (L x.1, m x.1 + x.2)) : LinearMap.det S = LinearMap.det L := by
  have e : S = LinearMap.prodMap L LinearMap.id ∘ₗ shearT m := by
    refine LinearMap.ext fun x => ?_
    rw [hS, LinearMap.comp_apply, shearT_apply]; rfl
  rw [e, LinearMap.det_comp, det_shearT, LinearMap.det_prodMap, LinearMap.det_id, mul_one, mul_one]

lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (|1 + x|)| ≤ 2 * |x| := by
  have h := abs_le.1 hx
  have h0 : 0 < 1 + x := by linarith
  rw [abs_of_pos h0]
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.one_sub_inv_le_log_of_pos h0
  have h3 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  have h4 : -(2 * |x|) ≤ x / (1 + x) := by
    rw [le_div_iff₀ h0]
    rcases abs_cases x with ⟨e, h5⟩ | ⟨e, h5⟩
    · rw [e]; nlinarith
    · rw [e]; nlinarith [mul_nonneg (neg_nonneg.2 h5.le) (by linarith : 0 ≤ 1 + 2 * x)]
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self x, abs_nonneg x]

/-- **The partner map.** Let `(v,t) ↦ M N (v,0) + (m v + t) p` be the derivative of a front in tube
coordinates, and `A (v,t) = M' N' (v,0) + (m' v + t) p'` that of another front. If the position of
the first front at `v` is that of the second one at `L v`, up to the flow, then `|det L| = |det M|
|det N| / (|det M'| |det N'|)`, up to a factor `1 + O(‖p - p'‖)`. -/
lemma log_det_partner {A N N' : E2 × ℝ →ₗ[ℝ] E3} {M M' : E3 →ₗ[ℝ] E3} {m m' m'' : E2 →ₗ[ℝ] ℝ}
    {p p' : E3} {L : E2 →ₗ[ℝ] E2} {κ a : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a)
    (hA : ∀ v t, A (v, t) = M' (N' (v, 0)) + (m' v + t) • p') (hN' : M' (N' (0, 1)) = p')
    (hN : M (N (0, 1)) = p) (hL : ∀ v, A (L v, m'' v) = M (N (v, 0)) + m v • p)
    (hMN : ∀ x, κ * ‖x‖ ≤ ‖M (N x)‖) (hm : ∀ v, |m v| ≤ a * ‖v‖)
    (hM' : LinearMap.det M' ≠ 0) (hN'0 : detT N' ≠ 0)
    (hs : (1 + a) * κ⁻¹ * ‖p - p'‖ ≤ 1 / 2) :
    LinearMap.det L ≠ 0 ∧ |Real.log (|LinearMap.det L|) - (Real.log (|LinearMap.det M|) +
      Real.log (|detT N|) - Real.log (|LinearMap.det M'|) - Real.log (|detT N'|))| ≤
        2 * ((1 + a) * κ⁻¹ * ‖p - p'‖) := by
  have key : ∀ (R : E3 →ₗ[ℝ] E3) (S : E2 × ℝ →ₗ[ℝ] E3) (w : E3), R (S (0, 1)) = w → ∀ v t,
      R (S (v, t)) = R (S (v, 0)) + t • w := fun R S w h v t => by
    have : ((v, t) : E2 × ℝ) = (v, 0) + t • (0, 1) := by ext <;> simp
    rw [this, map_add, map_add, map_smul, map_smul, h]
  have eA : A = (M' ∘ₗ N') ∘ₗ shearT m' := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, shearT_apply, LinearMap.comp_apply, key M' N' p' hN', ← hA]
  have dA : detT A = LinearMap.det M' * detT N' := by
    rw [eA, detT_comp_right, det_shearT, mul_one, detT_comp_left]
  -- the map `F₀`
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = (M ∘ₗ N) ∘ₗ shearT m := ⟨_, rfl⟩
  have dF₀ : detT F₀ = LinearMap.det M * detT N := by
    rw [hF₀, detT_comp_right, det_shearT, mul_one, detT_comp_left]
  have hinjMN : Function.Injective (M ∘ₗ N) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 := hMN x
    have h2 : M (N x) = 0 := hx
    rw [h2, norm_zero] at h1
    exact norm_le_zero_iff.1 (by nlinarith)
  have hinjS : Function.Injective (shearT m) := fun x y h => by
    rw [shearT_apply, shearT_apply, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (add_left_cancel h2)
  have hinj₀ : Function.Injective F₀ := by rw [hF₀]; exact hinjMN.comp hinjS
  have d0 := detT_ne_zero hinj₀
  obtain ⟨x, hx⟩ : ∃ x, F₀ x = p' - p :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj₀ (p' - p)
  have hx2 : |x.2| ≤ (1 + a) * κ⁻¹ * ‖p - p'‖ := by
    have h1 := hMN (shearT m x)
    have h2 : M (N (shearT m x)) = p' - p := by rw [← hx, hF₀]; rfl
    rw [h2, norm_sub_rev, ← le_inv_mul_iff₀ hκ] at h1
    rw [shearT_apply] at h1
    have h3 := (norm_fst_le (x.1, m x.1 + x.2)).trans h1
    have h4 : |m x.1 + x.2| ≤ _ := (norm_snd_le (x.1, m x.1 + x.2)).trans h1
    have h5 := (hm x.1).trans (mul_le_mul_of_nonneg_left h3 ha)
    have h6 : |x.2| ≤ |m x.1 + x.2| + |m x.1| := by
      have := abs_sub (m x.1 + x.2) (m x.1)
      rwa [add_sub_cancel_left] at this
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F, F = F₀ ∘ₗ LinearMap.transvection (LinearMap.snd ℝ E2 ℝ) x := ⟨_, rfl⟩
  have dF : detT F = LinearMap.det M * detT N * (1 + x.2) := by
    rw [hF, detT_comp_right, LinearMap.transvection.det, dF₀]; rfl
  obtain ⟨S, hS⟩ : ∃ S : E2 × ℝ →ₗ[ℝ] E2 × ℝ, ∀ y, S y = (L y.1, m'' y.1 + y.2) :=
    ⟨LinearMap.prodMap L LinearMap.id ∘ₗ shearT m'', fun y => by
      rw [LinearMap.comp_apply, shearT_apply]; rfl⟩
  have eF : F = A ∘ₗ S := by
    refine LinearMap.ext fun y => ?_
    have h1 : A (L y.1, m'' y.1 + y.2) = A (L y.1, m'' y.1) + y.2 • p' := by
      rw [hA, hA]; module
    rw [LinearMap.comp_apply, hS, h1, hL, hF, LinearMap.comp_apply, LinearMap.transvection.apply,
      map_add, map_smul, hx, hF₀, LinearMap.comp_apply, shearT_apply, LinearMap.comp_apply,
      key M N p hN, LinearMap.snd_apply]
    module
  have e : LinearMap.det M * detT N * (1 + x.2) = LinearMap.det M' * detT N' * LinearMap.det L := by
    rw [← dF, eF, detT_comp_right, dA, det_block L m'' hS]
  have hx3 := hx2.trans hs
  have h1x : 1 + x.2 ≠ 0 := by have := (abs_le.1 hx3).1; linarith
  rw [dF₀] at d0
  have hdL : LinearMap.det L ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at e
    exact (mul_ne_zero d0 h1x) e
  refine ⟨hdL, ?_⟩
  have e' := congrArg (fun z : ℝ => Real.log |z|) e
  simp only [abs_mul] at e'
  have n1 := abs_ne_zero.2 (left_ne_zero_of_mul d0)
  have n2 := abs_ne_zero.2 (right_ne_zero_of_mul d0)
  rw [Real.log_mul (mul_ne_zero n1 n2) (abs_ne_zero.2 h1x), Real.log_mul n1 n2,
    Real.log_mul (mul_ne_zero (abs_ne_zero.2 hM') (abs_ne_zero.2 hN'0)) (abs_ne_zero.2 hdL),
    Real.log_mul (abs_ne_zero.2 hM') (abs_ne_zero.2 hN'0)] at e'
  have e2 : Real.log (|LinearMap.det L|) - (Real.log (|LinearMap.det M|) +
      Real.log (|detT N|) - Real.log (|LinearMap.det M'|) - Real.log (|detT N'|)) =
      Real.log (|1 + x.2|) := by linarith
  rw [e2]
  exact (abs_log_one_add_le hx3).trans (mul_le_mul_of_nonneg_left hx2 zero_le_two)

/-- `ln |det|` is Lipschitz on the maps with inverse bounded by `κ⁻¹`. -/
lemma abs_log_detT_sub_le {A A' : E2 × ℝ →ₗ[ℝ] E3} {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε)
    (h : ∀ x, κ * ‖x‖ ≤ ‖A x‖) (h' : ∀ x, κ * ‖x‖ ≤ ‖A' x‖) (hd : ∀ x, ‖A x - A' x‖ ≤ ε * ‖x‖) :
    |Real.log (|detT A|) - Real.log (|detT A'|)| ≤ 3 * (κ⁻¹ * ε) := by
  have hinj : ∀ {A : E2 × ℝ →ₗ[ℝ] E3}, (∀ x, κ * ‖x‖ ≤ ‖A x‖) → Function.Injective A :=
    fun {A} h => by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 := h x
      rw [hx, norm_zero] at h1
      exact norm_le_zero_iff.1 (by nlinarith)
  have one : ∀ {A A' : E2 × ℝ →ₗ[ℝ] E3}, (∀ x, κ * ‖x‖ ≤ ‖A x‖) → (∀ x, κ * ‖x‖ ≤ ‖A' x‖) →
      (∀ x, ‖A x - A' x‖ ≤ ε * ‖x‖) →
      Real.log (|detT A|) - Real.log (|detT A'|) ≤ 3 * (κ⁻¹ * ε) := by
    intro A A' h h' hd
    let e := LinearEquiv.ofInjectiveOfFinrankEq A' (hinj h') (by simp)
    have he : ∀ x, e x = A' x := fun x => rfl
    obtain ⟨Y, hY⟩ : ∃ Y, Y = A ∘ₗ (e.symm : E3 →ₗ[ℝ] E2 × ℝ) := ⟨_, rfl⟩
    have e1 : A = Y ∘ₗ A' := by
      refine LinearMap.ext fun x => ?_
      rw [hY, LinearMap.comp_apply, LinearMap.comp_apply, ← he x]
      simp
    have hYn : ∀ v, ‖Y v‖ ≤ (1 + κ⁻¹ * ε) * ‖v‖ := fun v => by
      obtain ⟨x, rfl⟩ := e.surjective v
      have e2 : Y (e x) = A x := by rw [hY]; simp
      rw [e2, he]
      have h1 : ‖x‖ ≤ κ⁻¹ * ‖A' x‖ := (le_inv_mul_iff₀ hκ).2 (h' x)
      have h2 : ‖A x‖ ≤ ‖A x - A' x‖ + ‖A' x‖ := by simpa using norm_add_le (A x - A' x) (A' x)
      have h3 := mul_le_mul_of_nonneg_left h1 hε
      linarith [hd x]
    have hY3 := abs_det_le_pow (by positivity) hYn
    have d : detT A = LinearMap.det Y * detT A' := by
      conv_lhs => rw [e1]
      exact detT_comp_left _ _
    have d1 := detT_ne_zero (hinj h)
    have d2 := detT_ne_zero (hinj h')
    have d3 : LinearMap.det Y ≠ 0 := fun h0 => d1 (by rw [d, h0, zero_mul])
    rw [d, abs_mul, Real.log_mul (abs_ne_zero.2 d3) (abs_ne_zero.2 d2), add_sub_cancel_right]
    refine (Real.log_le_log (abs_pos.2 d3) hY3).trans ?_
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + κ⁻¹ * ε)
    push_cast
    linarith
  have h1 := one h h' hd
  have h2 := one h' h fun x => by rw [norm_sub_rev]; exact hd x
  exact abs_le.2 ⟨by linarith, h1⟩

end Billiard3D
