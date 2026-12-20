module

public import Mathlib

/-!
# Lagrangian subspaces (Paper, §3.2)

Formalisation of Lemma `eq:bound` (Lemma 3.4 of the paper).

The paper works with `𝐔_t(B) = (Id + tB)⁻¹ B` and
`𝐊(B) = 𝓡 B 𝓡 + 2κ cos φ Π* (Id - n⊗n) Π` on `p^⊥`.
To avoid inverses we parametrise a vector `v` as `v = w + t B w`; then `𝐔_t(B) v = B w`.
The map `w ↦ w + t B w` is bijective (`bijective_id_add_smul`), so this is no loss.
-/

@[expose] public section

open RealInnerProductSpace

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `B ≥ b Id` with `b ≥ 0`, then `‖B w‖² ≥ b ⟪B w, w⟫` (no self-adjointness needed). -/
lemma sq_norm_ge_of_coercive {B : E →ₗ[ℝ] E} {b : ℝ} (hb : 0 ≤ b)
    (hB : ∀ w, b * ‖w‖ ^ 2 ≤ ⟪B w, w⟫) (w : E) : b * ⟪B w, w⟫ ≤ ‖B w‖ ^ 2 := by
  have cs : ⟪B w, w⟫ ≤ ‖B w‖ * ‖w‖ := real_inner_le_norm _ _
  have h1 := hB w
  -- b‖w‖² ≤ ⟪Bw,w⟫ ≤ ‖Bw‖‖w‖, hence b‖w‖ ≤ ‖Bw‖, hence b⟪Bw,w⟫ ≤ b‖Bw‖‖w‖ ≤ ‖Bw‖²
  have h2 : b * ‖w‖ ≤ ‖B w‖ := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith
  nlinarith [norm_nonneg (B w), norm_nonneg w, mul_nonneg hb (norm_nonneg w)]

/-- **Paper `eq:bound`**, part `𝐔_t`. If `B ≥ b Id`, `b ≥ 0`, `t > 0`, and `v = w + t B w`, then
`b/(1+tb) ‖v‖² ≤ ⟪𝐔_t(B) v, v⟫ ≤ t⁻¹ ‖v‖²`, where `𝐔_t(B) v = B w`. -/
theorem U_bound {B : E →ₗ[ℝ] E} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (hB : ∀ w, b * ‖w‖ ^ 2 ≤ ⟪B w, w⟫) (w : E) :
    b / (1 + t * b) * ‖w + t • B w‖ ^ 2 ≤ ⟪B w, w + t • B w⟫ ∧
      ⟪B w, w + t • B w⟫ ≤ t⁻¹ * ‖w + t • B w‖ ^ 2 := by
  have hs := sq_norm_ge_of_coercive hb hB w
  have hw := hB w
  have hv : ‖w + t • B w‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * ⟪B w, w⟫ + t ^ 2 * ‖B w‖ ^ 2 := by
    rw [@norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  have hi : ⟪B w, w + t • B w⟫ = ⟪B w, w⟫ + t * ‖B w‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1tb : 0 < 1 + t * b := by positivity
  rw [hv, hi]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1tb]
    nlinarith [sq_nonneg (‖w‖), mul_nonneg ht.le hb, sq_nonneg t]
  · rw [← div_eq_inv_mul, le_div_iff₀ ht]
    nlinarith [sq_nonneg (‖w‖), mul_nonneg hb (sq_nonneg ‖w‖)]

/-- `w ↦ w + t B w` is injective when `B ≥ 0` and `t ≥ 0`. -/
lemma injective_id_add_smul {B : E →ₗ[ℝ] E} {t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ w, 0 ≤ ⟪B w, w⟫) : Function.Injective ((LinearMap.id : E →ₗ[ℝ] E) + t • B) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply] at hw
  have h : ⟪w + t • B w, w⟫ = 0 := by rw [hw, inner_zero_left]
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq] at h
  simp only [conj_trivial] at h
  have : ‖w‖ ^ 2 = 0 := by nlinarith [hB w, mul_nonneg ht (hB w), sq_nonneg ‖w‖]
  simpa using this

/-- In finite dimension, `w ↦ w + t B w` is bijective, so `𝐔_t(B)` is well defined. -/
lemma bijective_id_add_smul [FiniteDimensional ℝ E] {B : E →ₗ[ℝ] E} {t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ w, 0 ≤ ⟪B w, w⟫) : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) + t • B) :=
  (LinearMap.injective_iff_surjective.mp (injective_id_add_smul ht hB)) |>
    fun hs => ⟨injective_id_add_smul ht hB, hs⟩

/-- **Paper `eq:bound`** (used in part `𝐊`). The projection `Π(q,p) ξ = ξ - ⟪ξ,n⟫/⟪p,n⟫ p` does not shrink vectors orthogonal to `p`. -/
lemma norm_le_norm_proj {p n v : E} (hv : ⟪v, p⟫ = 0) :
    ‖v‖ ≤ ‖v - (⟪v, n⟫ / ⟪p, n⟫) • p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [@norm_sub_sq_real, inner_smul_right, hv, norm_smul]
  nlinarith [sq_nonneg (‖(⟪v, n⟫ / ⟪p, n⟫)‖ * ‖p‖)]

/-- Abstract form of the `𝐊` part of Lemma `eq:bound`; the full statement is `Kop_bound` in `FlowDerivative.lean`. Abstract form: if `𝓡` is an isometry, `B ≥ b Id` and
`‖P v‖ ≥ ‖v‖` (true for `P = Π(q₊,p₊)` on `p₊^⊥`, by `norm_le_norm_proj`), then
`⟪𝓡 v, B 𝓡 v⟫ + c ‖P v‖² ≥ (b + c) ‖v‖²` for `c = 2κ cos φ ≥ 0`. -/
theorem K_bound {B : E →ₗ[ℝ] E} {R P : E → E} {b c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ v, ‖R v‖ = ‖v‖) (hB : ∀ w, b * ‖w‖ ^ 2 ≤ ⟪B w, w⟫) (v : E) (hP : ‖v‖ ≤ ‖P v‖) :
    (b + c) * ‖v‖ ^ 2 ≤ ⟪B (R v), R v⟫ + c * ‖P v‖ ^ 2 := by
  have h1 := hB (R v)
  rw [hR] at h1
  have h2 : ‖v‖ ^ 2 ≤ ‖P v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

end Billiard3D
