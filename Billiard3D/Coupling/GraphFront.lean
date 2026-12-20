module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Billiard3D.Coupling.Fronts

/-!
# The front of a pair as a field of momenta (used in Paper `lem:partner-exists`, `lem:one-collision`)

The tube map `(ξ,u) ↦ 𝐆(ξ) + u 𝐏(ξ)` is invertible near `(ξ₀,u₀)`, if the front does not focus
between the leaf and the time `u₀`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## `Id + tB` for a time `t` before the focusing -/

section Coercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t κ : ℝ} {B : E →ₗ[ℝ] E}

/-- If `0 ≤ B ≤ σ⁻¹`, `σ + t ≥ s > 0` and `|t| ≤ V`, then `Id + tB ≥ s/(s+V)`. -/
lemma coercive_one_add_smul {σ s V : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ σ + t)
    (hV : |t| ≤ V) (hB : ∀ w, 0 ≤ ⟪w, B w⟫) (hBσ : ∀ w, ‖B w‖ ≤ σ⁻¹ * ‖w‖) (w : E) :
    s / (s + V) * ‖w‖ ^ 2 ≤ ⟪w, w + t • B w⟫ := by
  have hV0 : 0 ≤ V := (abs_nonneg t).trans hV
  have hx : ⟪w, B w⟫ ≤ σ⁻¹ * ‖w‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by nlinarith [hBσ w, norm_nonneg w])
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn := sq_nonneg ‖w‖
  rcases le_or_gt 0 t with ht | ht
  · have h1 : s / (s + V) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [mul_nonneg ht (hB w)]
  · have h1 : s / (s + V) ≤ 1 + t * σ⁻¹ := by
      have e : 1 + t * σ⁻¹ = (σ + t) / σ := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) hσ]
      have := (abs_le.1 hV).1
      nlinarith [mul_le_mul_of_nonneg_left hst hV0, mul_le_mul_of_nonneg_left this hs.le]
    have h2 : t * (σ⁻¹ * ‖w‖ ^ 2) ≤ t * ⟪w, B w⟫ := mul_le_mul_of_nonpos_left hx ht.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hn]

/-- `κ ‖w‖ ≤ ‖(Id + tB) w‖` if `Id + tB ≥ κ`. -/
lemma norm_le_of_coercive (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t • B w⟫) (w : E) :
    κ * ‖w‖ ≤ ‖w + t • B w‖ := by
  rcases (norm_nonneg w).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h
    calc ‖w‖ * (κ * ‖w‖) = κ * ‖w‖ ^ 2 := by ring
      _ ≤ _ := (hc w).trans (real_inner_le_norm _ _)

/-- `Id + tB` is invertible if `Id + tB ≥ κ > 0` (finite dimension). -/
lemma isUnit_of_coercive [FiniteDimensional ℝ E] (hκ : 0 < κ)
    (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t • B w⟫) : IsUnit (1 + t • B) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hw' : w + t • B w = 0 := hw
  have h := norm_le_of_coercive hc w
  rw [hw', norm_zero] at h
  exact norm_le_zero_iff.1 (by nlinarith)

/-- `‖(Id + tB)⁻¹ v‖ ≤ κ⁻¹ ‖v‖`. -/
lemma norm_resolvent_le [FiniteDimensional ℝ E] (hκ : 0 < κ)
    (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t • B w⟫) (v : E) :
    ‖Ring.inverse (1 + t • B) v‖ ≤ κ⁻¹ * ‖v‖ := by
  have hu := isUnit_of_coercive hκ hc
  obtain ⟨w, rfl⟩ := exists_resolvent hu v
  have e : Ring.inverse (1 + t • B) (w + t • B w) = w := by
    change Ring.inverse (1 + t • B) ((1 + t • B) w) = w
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  rw [e, inv_mul_eq_div, le_div_iff₀' hκ]
  exact norm_le_of_coercive hc w

/-- `‖𝐔_t(B) v‖ ≤ m κ⁻¹ ‖v‖` if `‖B‖ ≤ m`. -/
lemma norm_Uop_le_of_coercive [FiniteDimensional ℝ E] (hκ : 0 < κ) {m : ℝ} (hm : 0 ≤ m)
    (hBm : ∀ w, ‖B w‖ ≤ m * ‖w‖) (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t • B w⟫) (v : E) :
    ‖Uop t B v‖ ≤ m * κ⁻¹ * ‖v‖ := by
  have hu := isUnit_of_coercive hκ hc
  obtain ⟨w, rfl⟩ := exists_resolvent hu v
  rw [Uop_apply_add hu, mul_assoc]
  refine (hBm w).trans (mul_le_mul_of_nonneg_left ?_ hm)
  rw [inv_mul_eq_div, le_div_iff₀' hκ]
  exact norm_le_of_coercive hc w

/-- The bound on the variation of `𝐔_t(B)` (see `opN_Uop_sub_le`), also for negative times. -/
lemma norm_Uop_sub_le [FiniteDimensional ℝ E] (hκ : 0 < κ) {t' m d : ℝ} {B' : E →ₗ[ℝ] E}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hBm' : ∀ w, ‖B' w‖ ≤ m * ‖w‖)
    (hBB : ∀ w, ‖B w - B' w‖ ≤ d * ‖w‖) (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t • B w⟫)
    (hc' : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t' • B' w⟫)
    (hc'' : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + t • B' w⟫) (v : E) :
    ‖Uop t B v - Uop t' B' v‖ ≤ (κ⁻¹ ^ 2 * d + (m * κ⁻¹) ^ 2 * |t - t'|) * ‖v‖ := by
  have hκ' := (inv_pos.2 hκ).le
  have h1 : ‖Uop t B v - Uop t B' v‖ ≤ κ⁻¹ ^ 2 * d * ‖v‖ := by
    rw [← LinearMap.sub_apply, Uop_sub (isUnit_of_coercive hκ hc) (isUnit_of_coercive hκ hc''),
      mul_apply_eq_comp, mul_apply_eq_comp]
    calc _ ≤ κ⁻¹ * ‖(B - B') (Ring.inverse (1 + t • B') v)‖ := norm_resolvent_le hκ hc _
      _ ≤ κ⁻¹ * (d * (κ⁻¹ * ‖v‖)) := by
        gcongr
        exact (hBB _).trans (mul_le_mul_of_nonneg_left (norm_resolvent_le hκ hc'' v) hd)
      _ = _ := by ring
  have h2 : ‖Uop t B' v - Uop t' B' v‖ ≤ (m * κ⁻¹) ^ 2 * |t - t'| * ‖v‖ := by
    rw [Uop_sub_time (isUnit_of_coercive hκ hc'') (isUnit_of_coercive hκ hc'), norm_smul,
      Real.norm_eq_abs, abs_sub_comm t' t]
    calc _ ≤ |t - t'| * (m * κ⁻¹ * (m * κ⁻¹ * ‖v‖)) := by
          gcongr
          exact (norm_Uop_le_of_coercive hκ hm hBm' hc' _).trans
            (mul_le_mul_of_nonneg_left (norm_Uop_le_of_coercive hκ hm hBm' hc'' v) (by positivity))
      _ = _ := by ring
  calc _ = ‖(Uop t B v - Uop t B' v) + (Uop t B' v - Uop t' B' v)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- `𝐔_t(B) ≥ 0` for symmetric `0 ≤ B ≤ σ⁻¹` and `σ + t ≥ 0` (for `t ≥ 0` see `Uop_nonneg`). -/
lemma Uop_nonneg_of_le {σ : ℝ} (hσ : 0 < σ) (hst : 0 ≤ σ + t) (hB : ∀ w, 0 ≤ ⟪w, B w⟫)
    (hs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (hBσ : ∀ w, ‖B w‖ ≤ σ⁻¹ * ‖w‖)
    (hu : IsUnit (1 + t • B)) (v : E) : 0 ≤ ⟪v, Uop t B v⟫ := by
  obtain ⟨w, rfl⟩ := exists_resolvent hu v
  rw [Uop_apply_add hu, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 : ⟪B w, B (B w)⟫ ≤ σ⁻¹ * ‖B w‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by nlinarith [hBσ (B w), norm_nonneg (B w)])
  have h2 := hB (w - σ • B w)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ← hs w (B w),
    real_inner_self_eq_norm_sq] at h2
  have h3 : σ * (σ * ⟪B w, B (B w)⟫) ≤ σ * ‖B w‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hσ.le
    calc _ ≤ σ * (σ⁻¹ * ‖B w‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hσ.le
      _ = _ := by field_simp
  nlinarith [mul_nonneg hst (sq_nonneg ‖B w‖)]

end Coercive

/-! ## A quantitative inverse function theorem -/

/-- If `DΨ` has inverse bounded by `k⁻¹` and varies by at most `k/2` on `B(x₀,r)`, then `Ψ` has a
Lipschitz and differentiable right inverse on `B(Ψ(x₀), kr/4)`. -/
lemma exists_local_inverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ψ : X → Y} {Ψ' : X → X ≃L[ℝ] Y}
    {x₀ : X} {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hd : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt Ψ (Ψ' x : X →L[ℝ] Y) x)
    (hinv : ∀ x ∈ Metric.ball x₀ r, ∀ v, ‖(Ψ' x).symm v‖ ≤ k⁻¹ * ‖v‖)
    (hvar : ∀ x ∈ Metric.ball x₀ r, ‖(Ψ' x : X →L[ℝ] Y) - (Ψ' x₀ : X →L[ℝ] Y)‖ ≤ k / 2) :
    ∃ g : Y → X, g (Ψ x₀) = x₀ ∧ ∀ q ∈ Metric.ball (Ψ x₀) (k * r / 4),
      g q ∈ Metric.ball x₀ r ∧ Ψ (g q) = q ∧
      HasFDerivAt g ((Ψ' (g q)).symm : Y →L[ℝ] X) q ∧
      ∀ q' ∈ Metric.ball (Ψ x₀) (k * r / 4), ‖g q - g q'‖ ≤ 2 / k * ‖q - q'‖ := by
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have happ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖Ψ x - Ψ y - Ψ' x₀ (x - y)‖ ≤ k / 2 * ‖x - y‖ := fun x hx y hy =>
    (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := fun x => (Ψ' x : X →L[ℝ] Y)) (φ := (Ψ' x₀ : X →L[ℝ] Y))
      (fun z hz => (hd z hz).hasFDerivWithinAt) hvar hy hx
  have hlip : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖x - y‖ ≤ 2 / k * ‖Ψ x - Ψ y‖ := fun x hx y hy => by
    have h1 := hinv x₀ hx₀ (Ψ' x₀ (x - y))
    rw [ContinuousLinearEquiv.symm_apply_apply, inv_mul_eq_div, le_div_iff₀' hk] at h1
    have h2 : ‖Ψ' x₀ (x - y)‖ ≤ ‖Ψ x - Ψ y‖ + ‖Ψ x - Ψ y - Ψ' x₀ (x - y)‖ := by
      rw [norm_sub_rev (Ψ x - Ψ y)]
      calc _ = ‖(Ψ x - Ψ y) + (Ψ' x₀ (x - y) - (Ψ x - Ψ y))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith [happ x hx y hy]
  have hsurj : ∀ q ∈ Metric.ball (Ψ x₀) (k * r / 4), ∃ x ∈ Metric.ball x₀ r, Ψ x = q := by
    intro q hq
    have hA : ApproximatesLinearOn Ψ (Ψ' x₀ : X →L[ℝ] Y) (Metric.ball x₀ r)
        ⟨k / 2, by positivity⟩ :=
      fun x hx y hy => happ x hx y hy
    let R : (Ψ' x₀ : X →L[ℝ] Y).NonlinearRightInverse :=
      { toFun := (Ψ' x₀).symm
        nnNorm := ⟨k⁻¹, by positivity⟩
        bound' := hinv x₀ hx₀
        right_inv' := fun v => (Ψ' x₀).apply_symm_apply v }
    have hsub : Metric.closedBall x₀ (r / 2) ⊆ Metric.ball x₀ r :=
      Metric.closedBall_subset_ball (by linarith)
    obtain ⟨x, hx, e⟩ := hA.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) hsub
      (a := q) (by
        refine Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_of_eq ?_) hq)
        change k * r / 4 = ((k⁻¹)⁻¹ - k / 2) * (r / 2)
        rw [inv_inv]; ring)
    exact ⟨x, hsub hx, e⟩
  choose! g hg1 hg2 using hsurj
  have hΨ₀ : Ψ x₀ ∈ Metric.ball (Ψ x₀) (k * r / 4) := Metric.mem_ball_self (by positivity)
  have hgl : ∀ q ∈ Metric.ball (Ψ x₀) (k * r / 4), ∀ q' ∈ Metric.ball (Ψ x₀) (k * r / 4),
      ‖g q - g q'‖ ≤ 2 / k * ‖q - q'‖ := fun q hq q' hq' => by
    simpa only [hg2 q hq, hg2 q' hq'] using hlip _ (hg1 q hq) _ (hg1 q' hq')
  refine ⟨g, ?_, fun q hq => ⟨hg1 q hq, hg2 q hq, ?_, hgl q hq⟩⟩
  · have := hlip _ (hg1 _ hΨ₀) x₀ hx₀
    rw [hg2 _ hΨ₀, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · have hn : Metric.ball (Ψ x₀) (k * r / 4) ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds hq
    have hcont : ContinuousAt g q := by
      have hl : LipschitzOnWith ⟨2 / k, by positivity⟩ g (Metric.ball (Ψ x₀) (k * r / 4)) :=
        LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
          rw [dist_eq_norm, dist_eq_norm]; exact hgl a ha b hb
      exact hl.continuousOn.continuousAt hn
    exact HasFDerivAt.of_local_left_inverse hcont (hd _ (hg1 q hq))
      (by filter_upwards [hn] with y hy using hg2 y hy)

/-! ## The tube map -/

namespace StdGraph

variable (W : StdGraph)

/-- The tube map `(ξ,u) ↦ 𝐆(ξ) + u 𝐏(ξ)`. -/
def tube (x : E2 × ℝ) : E3 := W.pos x.1 + x.2 • W.vel x.1

/-- The derivative of the tube map: `(δξ,δu) ↦ D𝐆 δξ + u D𝐏 δξ + δu 𝐏`. -/
def dtube (x : E2 × ℝ) : E2 × ℝ →L[ℝ] E3 :=
  (W.dpos x.1 + x.2 • W.dvel x.1) ∘L ContinuousLinearMap.fst ℝ E2 ℝ +
    (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight (W.vel x.1)

variable {W}

lemma dtube_apply (x v : E2 × ℝ) :
    W.dtube x v = W.dpos x.1 v.1 + x.2 • W.dvel x.1 v.1 + v.2 • W.vel x.1 := rfl

lemma hasFDerivAt_tube {x : E2 × ℝ} (h : ContDiffAt ℝ 2 W.G x.1) :
    HasFDerivAt W.tube (W.dtube x) x := by
  have h1 : HasFDerivAt (fun x : E2 × ℝ => W.pos x.1) _ x :=
    (W.hasFDerivAt_pos h).comp x hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : E2 × ℝ => W.vel x.1) _ x :=
    (W.hasFDerivAt_vel h).comp x hasFDerivAt_fst
  have h3 : HasFDerivAt (fun x : E2 × ℝ => x.2) (ContinuousLinearMap.snd ℝ E2 ℝ) x :=
    hasFDerivAt_snd
  refine (h1.add (h3.smul h2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [dtube_apply]
  simp [add_assoc]

/-- `κ ‖v‖ ≤ ‖DΨ v‖` if `Id + uB ≥ κ`, `κ ≤ 1`. -/
lemma le_norm_dtube {x : E2 × ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + x.2 • (W.B x.1 : E3 →ₗ[ℝ] E3) w⟫) (v : E2 × ℝ) :
    κ * ‖v‖ ≤ ‖W.dtube x v‖ := by
  set a := W.dpos x.1 v.1 + x.2 • W.dvel x.1 v.1 with ha
  have h1 : κ * ‖v.1‖ ≤ ‖a‖ := by
    have := norm_le_of_coercive hc (W.dpos x.1 v.1)
    rw [ContinuousLinearMap.coe_coe, W.B_dpos] at this
    exact (mul_le_mul_of_nonneg_left (W.norm_le_norm_dpos _ _) hκ).trans this
  have h2 : ⟪a, W.vel x.1⟫ = 0 := by
    rw [ha, inner_add_left, real_inner_smul_left, W.inner_dpos_vel, W.inner_dvel_vel]; simp
  have h3 : ‖W.dtube x v‖ ^ 2 = ‖a‖ ^ 2 + |v.2| ^ 2 := by
    rw [dtube_apply, ← ha, norm_add_sq_real, real_inner_smul_right, h2, norm_smul, W.norm_vel,
      Real.norm_eq_abs]
    ring
  have h4 : ‖a‖ ≤ ‖W.dtube x v‖ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg |v.2|]) (norm_nonneg _)
  have h5 : |v.2| ≤ ‖W.dtube x v‖ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖a‖]) (norm_nonneg _)
  rw [Prod.norm_def, mul_max_of_nonneg _ _ hκ, Real.norm_eq_abs]
  exact max_le (h1.trans h4) ((mul_le_of_le_one_left (abs_nonneg _) hκ1).trans h5)

/-- `DΨ` as an isomorphism. -/
lemma exists_dtube_equiv {x : E2 × ℝ} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hc : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, w + x.2 • (W.B x.1 : E3 →ₗ[ℝ] E3) w⟫) :
    ∃ e : (E2 × ℝ) ≃L[ℝ] E3, (e : E2 × ℝ →L[ℝ] E3) = W.dtube x ∧
      ∀ v, ‖e.symm v‖ ≤ κ⁻¹ * ‖v‖ := by
  have hl := le_norm_dtube hκ.le hκ1 hc
  have hinj : Function.Injective (W.dtube x : E2 × ℝ →ₗ[ℝ] E3) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : W.dtube x v = 0 := hv
    have h := hl v
    rw [hv', norm_zero] at h
    exact norm_le_zero_iff.1 (by nlinarith)
  have hdim : Module.finrank ℝ (E2 × ℝ) = Module.finrank ℝ E3 := by simp
  let e := (LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv
  have he : ∀ v, e v = W.dtube x v := fun v => rfl
  refine ⟨e, ContinuousLinearMap.ext he, fun v => ?_⟩
  have := hl (e.symm v)
  rw [← he, e.apply_symm_apply] at this
  rwa [inv_mul_eq_div, le_div_iff₀' hκ]

end StdGraph

namespace Params.IsGraph

open scoped Gradient

variable {P : Params} {α : ℝ} {W : StdGraph}

/-- The derivative of the tube map is Hölder. -/
lemma norm_dtube_sub_le (h : P.IsGraph α W) (hα : 0 ≤ α) {x x₀ : E2 × ℝ} {r U : ℝ}
    (hx : x.1 ∈ W.D) (hx₀ : x₀.1 ∈ W.D) (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (h1 : ‖x.1 - x₀.1‖ ≤ r) (h2 : |x.2 - x₀.2| ≤ r) (hU : |x₀.2| ≤ U) :
    ‖W.dtube x - W.dtube x₀‖ ≤
      (4 * P.b⁻¹ + 2 * P.Z + U * (4 * P.Z * P.b⁻¹ + 2 * P.Z) + 2 * P.b⁻¹) * (2 * r) ^ P.γ := by
  have hb := inv_pos.2 P.b_pos
  have hZ := P.Z_pos
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hU
  have hs := h.smallLeaf hα
  set ρ := (2 * r) ^ P.γ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hrρ : r ≤ ρ := by
    have : 2 * r ≤ ρ := Real.self_le_rpow_of_le_one (by linarith) (by linarith)
      (by linarith [P.γ_lt])
    linarith
  have hgrad : ‖∇ W.G x.1 - ∇ W.G x₀.1‖ ≤ 4 * P.b⁻¹ * r :=
    (hs.norm_grad_sub_le hx₀ hx).trans (by gcongr)
  have hvel : ‖W.vel x.1 - W.vel x₀.1‖ ≤ 2 * P.b⁻¹ * r :=
    (hs.norm_vel_sub_le hx₀ hx).trans (by gcongr)
  have hB : ‖W.B x.1 - W.B x₀.1‖ ≤ P.Z * ρ := by
    refine (h.holder_B_le hx hx₀).trans ?_
    have := (hs.norm_pos_sub_le hx₀ hx).trans (mul_le_mul_of_nonneg_left h1 zero_le_two)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) this P.γ_pos.le) hZ.le
  have hdpos : ∀ ξ ∈ W.D, ∀ v, ‖W.dpos ξ v‖ ≤ 2 * ‖v‖ := fun ξ hξ v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [W.norm_sq_dpos]
    have h3 := abs_real_inner_le_norm (∇ W.G ξ) v
    have h4 : |⟪∇ W.G ξ, v⟫| ≤ ‖v‖ :=
      h3.trans (mul_le_of_le_one_left (norm_nonneg v) (hs.norm_grad_le_one hξ))
    have h5 := sq_le_sq' (by linarith [abs_nonneg ⟪∇ W.G ξ, v⟫, norm_nonneg v]) h4
    rw [sq_abs] at h5
    nlinarith [sq_nonneg ‖v‖]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  have e1 : ‖W.dpos x.1 v.1 - W.dpos x₀.1 v.1‖ ≤ 4 * P.b⁻¹ * r * ‖v‖ := by
    have e : W.dpos x.1 v.1 - W.dpos x₀.1 v.1 =
        ⟪∇ W.G x.1 - ∇ W.G x₀.1, v.1⟫ • W.rot e3 := by
      rw [W.dpos_apply, W.dpos_apply, ← map_sub, ← map_smul, inner_sub_left]
      congr 1; module
    rw [e, norm_smul, LinearIsometryEquiv.norm_map, norm_e3, mul_one]
    exact (norm_inner_le_norm _ _).trans (by gcongr)
  have e2 : ‖W.dvel x.1 v.1‖ ≤ 2 * P.Z * ‖v‖ := by
    rw [← W.B_dpos]
    calc _ ≤ P.Z * (2 * ‖v.1‖) := (W.B x.1).le_of_opNorm_le_of_le (h.norm_B_le hx) (hdpos _ hx _)
      _ ≤ _ := by nlinarith
  have e3' : ‖W.dvel x.1 v.1 - W.dvel x₀.1 v.1‖ ≤
      P.Z * (4 * P.b⁻¹ * r * ‖v‖) + P.Z * ρ * (2 * ‖v‖) := by
    have e : W.dvel x.1 v.1 - W.dvel x₀.1 v.1 =
        W.B x.1 (W.dpos x.1 v.1 - W.dpos x₀.1 v.1) +
          (W.B x.1 - W.B x₀.1) (W.dpos x₀.1 v.1) := by
      rw [map_sub, sub_apply, W.B_dpos, W.B_dpos]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (W.B x.1).le_of_opNorm_le_of_le (h.norm_B_le hx) e1
    · exact ContinuousLinearMap.le_of_opNorm_le_of_le _ hB
        ((hdpos _ hx₀ _).trans (by gcongr))
  have e : (W.dtube x - W.dtube x₀) v = (W.dpos x.1 v.1 - W.dpos x₀.1 v.1) +
      (x.2 - x₀.2) • W.dvel x.1 v.1 + x₀.2 • (W.dvel x.1 v.1 - W.dvel x₀.1 v.1) +
      v.2 • (W.vel x.1 - W.vel x₀.1) := by
    rw [sub_apply, StdGraph.dtube_apply, StdGraph.dtube_apply]; module
  have f2 : ‖(x.2 - x₀.2) • W.dvel x.1 v.1‖ ≤ r * (2 * P.Z * ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  have f3 : ‖x₀.2 • (W.dvel x.1 v.1 - W.dvel x₀.1 v.1)‖ ≤
      U * (P.Z * (4 * P.b⁻¹ * r * ‖v‖) + P.Z * ρ * (2 * ‖v‖)) := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  have f4 : ‖v.2 • (W.vel x.1 - W.vel x₀.1)‖ ≤ ‖v‖ * (2 * P.b⁻¹ * r) := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  rw [e]
  calc _ ≤ 4 * P.b⁻¹ * r * ‖v‖ + r * (2 * P.Z * ‖v‖) +
        U * (P.Z * (4 * P.b⁻¹ * r * ‖v‖) + P.Z * ρ * (2 * ‖v‖)) + ‖v‖ * (2 * P.b⁻¹ * r) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add e1 f2)) f3)) f4)
    _ ≤ 4 * P.b⁻¹ * ρ * ‖v‖ + ρ * (2 * P.Z * ‖v‖) +
        U * (P.Z * (4 * P.b⁻¹ * ρ * ‖v‖) + P.Z * ρ * (2 * ‖v‖)) + ‖v‖ * (2 * P.b⁻¹ * ρ) := by
        gcongr
    _ = _ := by ring

/-- `graph_front`, with the conditions on the constants made explicit. -/
lemma exists_front (h : P.IsGraph α W) (hα : 0 < α) {ξ₀ : E2} {r σ u₀ U s k C : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) (hrs : r ≤ s) (hD : Metric.ball ξ₀ r ⊆ W.D) (hσ : 0 < σ)
    (hBσ : ∀ ξ ∈ Metric.ball ξ₀ r, ∀ v, ‖W.B ξ v‖ ≤ σ⁻¹ * ‖v‖) (hσu : 2 * s ≤ σ + u₀)
    (hu₀ : |u₀| ≤ U) (hk : k = s / (s + (U + 1)))
    (hM : (4 * P.b⁻¹ + 2 * P.Z + U * (4 * P.Z * P.b⁻¹ + 2 * P.Z) + 2 * P.b⁻¹) * (2 * r) ^ P.γ ≤
      k / 2) (hC1 : 1 ≤ C) (hC2 : 4 / k ≤ C) (hC3 : P.Z * k⁻¹ ≤ C)
    (hC4 : k⁻¹ ^ 2 * (P.Z * (4 / k) ^ P.γ) + (P.Z * k⁻¹) ^ 2 * (2 / k) ≤ C) :
    ∃ Q : E3 → E3, IsFront Q (W.pos ξ₀ + u₀ • W.vel ξ₀) (r / C) C C P.γ ∧
      Q (W.pos ξ₀ + u₀ • W.vel ξ₀) = W.vel ξ₀ ∧
      (fderiv ℝ Q (W.pos ξ₀ + u₀ • W.vel ξ₀) : E3 →ₗ[ℝ] E3) = Uop u₀ (W.B ξ₀ : E3 →ₗ[ℝ] E3) ∧
      ∀ q ∈ Metric.ball (W.pos ξ₀ + u₀ • W.vel ξ₀) (r / C), ∃ ξ ∈ Metric.ball ξ₀ r, ∃ u,
        ‖ξ - ξ₀‖ ≤ C * ‖q - (W.pos ξ₀ + u₀ • W.vel ξ₀)‖ ∧
        |u - u₀| ≤ C * ‖q - (W.pos ξ₀ + u₀ • W.vel ξ₀)‖ ∧
        flow0 u (W.phase ξ) = (q, Q q) ∧
        (fderiv ℝ Q q : E3 →ₗ[ℝ] E3) = Uop u (W.B ξ : E3 →ₗ[ℝ] E3) := by
  have hs : 0 < s := hr.trans_le hrs
  have hU : 0 ≤ U := (abs_nonneg _).trans hu₀
  have hZ := P.Z_pos
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by rw [hk]; exact (div_le_one (by positivity)).2 (by linarith)
  have hC0 : 0 < C := by linarith
  set x₀ : E2 × ℝ := (ξ₀, u₀) with hx₀
  have hmem : ∀ x ∈ Metric.ball x₀ r, x.1 ∈ Metric.ball ξ₀ r ∧ |x.2 - u₀| < r := fun x hx => by
    rw [hx₀, ← ball_prod_same] at hx
    exact ⟨hx.1, by simpa [Real.dist_eq] using hx.2⟩
  have hx₀m : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  -- `Id + uB(ξ) ≥ k` on the whole domain
  have hco : ∀ ξ ∈ Metric.ball ξ₀ r, ∀ u, |u - u₀| < r →
      ∀ w, k * ‖w‖ ^ 2 ≤ ⟪w, w + u • (W.B ξ : E3 →ₗ[ℝ] E3) w⟫ := fun ξ hξ u hu w => by
    have hu' := abs_lt.1 hu
    rw [hk]
    refine coercive_one_add_smul hσ hs (by linarith) ?_ (h.B_nonneg' hα.le (hD hξ))
      (hBσ ξ hξ) w
    have : |u| ≤ |u - u₀| + |u₀| := by simpa using abs_add_le (u - u₀) u₀
    linarith
  have hex : ∀ x ∈ Metric.ball x₀ r, ∃ e : (E2 × ℝ) ≃L[ℝ] E3,
      (e : E2 × ℝ →L[ℝ] E3) = W.dtube x ∧ ∀ v, ‖e.symm v‖ ≤ k⁻¹ * ‖v‖ := fun x hx =>
    StdGraph.exists_dtube_equiv hk0 hk1 (hco x.1 (hmem x hx).1 x.2 (hmem x hx).2)
  obtain ⟨e₀, -⟩ := hex x₀ hx₀m
  have : Nonempty ((E2 × ℝ) ≃L[ℝ] E3) := ⟨e₀⟩
  choose! Ψ' hΨ1 hΨ2 using hex
  obtain ⟨g, hg0, hg⟩ := exists_local_inverse (Ψ := W.tube) (Ψ' := Ψ') hr hk0
    (fun x hx => by
      rw [hΨ1 x hx]
      exact StdGraph.hasFDerivAt_tube (h.contDiffAt_of_mem (hD (hmem x hx).1)))
    hΨ2 (fun x hx => by
      rw [hΨ1 x hx, hΨ1 x₀ hx₀m]
      exact (h.norm_dtube_sub_le hα.le (hD (hmem x hx).1) (hD (hmem x₀ hx₀m).1) hr hr2
        (mem_ball_iff_norm.1 (hmem x hx).1).le (hmem x hx).2.le hu₀).trans hM)
  have hq₀ : W.pos ξ₀ + u₀ • W.vel ξ₀ = W.tube x₀ := rfl
  rw [hq₀]
  set q₀ := W.tube x₀
  have hsub : Metric.ball q₀ (r / C) ⊆ Metric.ball q₀ (k * r / 4) := by
    refine Metric.ball_subset_ball ?_
    rw [div_le_iff₀ hk0] at hC2
    rw [div_le_div_iff₀ hC0 (by norm_num)]
    nlinarith
  have hq₀m : q₀ ∈ Metric.ball q₀ (r / C) := Metric.mem_ball_self (by positivity)
  have h2k : 2 / k ≤ C := le_trans (by gcongr; norm_num) hC2
  -- the derivative of `Q = 𝐏 ∘ ξ`
  have hQ : ∀ q ∈ Metric.ball q₀ (r / C), ∃ L : E3 →L[ℝ] E3,
      HasFDerivAt (fun q => W.vel (g q).1) L q ∧
      (L : E3 →ₗ[ℝ] E3) = Uop (g q).2 (W.B (g q).1 : E3 →ₗ[ℝ] E3) := fun q hq => by
    obtain ⟨h1, h2, h3, -⟩ := hg q (hsub hq)
    have h4 := hmem _ h1
    have hu := isUnit_of_coercive hk0 (hco _ h4.1 _ h4.2)
    have h5 : HasFDerivAt (fun q => (g q).1)
        (ContinuousLinearMap.fst ℝ E2 ℝ ∘L ((Ψ' (g q)).symm : E3 →L[ℝ] E2 × ℝ)) q :=
      (ContinuousLinearMap.fst ℝ E2 ℝ).hasFDerivAt.comp q h3
    have h6 : HasFDerivAt W.vel (W.dvel (g q).1) (g q).1 :=
      W.hasFDerivAt_vel (h.contDiffAt_of_mem (hD h4.1))
    refine ⟨_, HasFDerivAt.comp (g := W.vel) (f := fun q => (g q).1) q h6 h5,
      LinearMap.ext fun v => ?_⟩
    obtain ⟨y, rfl⟩ := (Ψ' (g q)).surjective v
    have e1 : Ψ' (g q) y = W.dtube (g q) y := congrArg (fun L : E2 × ℝ →L[ℝ] E3 => L y) (hΨ1 _ h1)
    have e2 : Uop (g q).2 (W.B (g q).1 : E3 →ₗ[ℝ] E3) (W.dtube (g q) y) =
        W.dvel (g q).1 y.1 := by
      rw [StdGraph.dtube_apply, ← W.B_dpos, map_add, map_smul]
      rw [Uop_apply_of_eq_zero (v := W.vel (g q).1) (W.B_vel _), smul_zero, add_zero]
      exact Uop_apply_add hu _
    rw [e1, e2, ← e1]
    simp
  have hfd : ∀ q ∈ Metric.ball q₀ (r / C),
      (fderiv ℝ (fun q => W.vel (g q).1) q : E3 →ₗ[ℝ] E3) =
        Uop (g q).2 (W.B (g q).1 : E3 →ₗ[ℝ] E3) := fun q hq => by
    obtain ⟨L, hL, e⟩ := hQ q hq
    rw [hL.fderiv, e]
  have hfd' : ∀ q ∈ Metric.ball q₀ (r / C), ∀ v, fderiv ℝ (fun q => W.vel (g q).1) q v =
      Uop (g q).2 (W.B (g q).1 : E3 →ₗ[ℝ] E3) v := fun q hq v =>
    congrArg (fun L : E3 →ₗ[ℝ] E3 => L v) (hfd q hq)
  have hgm : ∀ q ∈ Metric.ball q₀ (r / C), (g q).1 ∈ Metric.ball ξ₀ r ∧ |(g q).2 - u₀| < r :=
    fun q hq => hmem _ (hg q (hsub hq)).1
  have hun : ∀ q ∈ Metric.ball q₀ (r / C), IsUnit (1 + (g q).2 • (W.B (g q).1 : E3 →ₗ[ℝ] E3)) :=
    fun q hq => isUnit_of_coercive hk0 (hco _ (hgm q hq).1 _ (hgm q hq).2)
  have hBZ : ∀ q ∈ Metric.ball q₀ (r / C), ∀ w,
      ‖(W.B (g q).1 : E3 →ₗ[ℝ] E3) w‖ ≤ P.Z * ‖w‖ := fun q hq w =>
    (W.B (g q).1).le_of_opNorm_le (h.norm_B_le (hD (hgm q hq).1)) w
  refine ⟨fun q => W.vel (g q).1, ⟨fun q _ => W.norm_vel _, fun q hq => ?_, fun q hq u v => ?_,
    fun q hq v => ?_, fun q hq => ?_, fun q hq q' hq' => ?_⟩, ?_, ?_, fun q hq => ?_⟩
  · obtain ⟨L, hL, -⟩ := hQ q hq
    exact hL.differentiableAt
  · rw [hfd' q hq, hfd' q hq]
    exact Uop_symm (hun q hq) (StdGraph.B_symm (h.contDiffAt_of_mem (hD (hgm q hq).1))) u v
  · rw [hfd' q hq]
    have := abs_lt.1 (hgm q hq).2
    exact Uop_nonneg_of_le hσ (by linarith) (h.B_nonneg' hα.le (hD (hgm q hq).1))
      (StdGraph.B_symm (h.contDiffAt_of_mem (hD (hgm q hq).1))) (hBσ _ (hgm q hq).1) (hun q hq) v
  · refine ContinuousLinearMap.opNorm_le_bound _ hC0.le fun v => ?_
    rw [hfd' q hq]
    exact (norm_Uop_le_of_coercive hk0 hZ.le (hBZ q hq)
      (hco _ (hgm q hq).1 _ (hgm q hq).2) v).trans (by gcongr)
  · -- the Hölder bound
    have hl := (hg q (hsub hq)).2.2.2 q' (hsub hq')
    set d := ‖q - q'‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    have hd1 : d ≤ 1 := by
      have h1 := mem_ball_iff_norm.1 hq
      have h2 := mem_ball_iff_norm'.1 hq'
      have h3 : d ≤ ‖q - q₀‖ + ‖q₀ - q'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h4 : r / C ≤ r := div_le_self hr.le hC1
      linarith
    have hdγ : d ≤ d ^ P.γ := Real.self_le_rpow_of_le_one hd0 hd1 (by linarith [P.γ_lt])
    have hξ : ‖(g q).1 - (g q').1‖ ≤ 2 / k * d := (norm_fst_le (g q - g q')).trans hl
    have hu : |(g q).2 - (g q').2| ≤ 2 / k * d := (norm_snd_le (g q - g q')).trans hl
    have hBB : ‖W.B (g q).1 - W.B (g q').1‖ ≤ P.Z * ((4 / k) ^ P.γ * d ^ P.γ) := by
      refine (h.holder_B_le (hD (hgm q hq).1) (hD (hgm q' hq').1)).trans ?_
      rw [← Real.mul_rpow (by positivity) hd0]
      have h5 : ‖W.pos (g q).1 - W.pos (g q').1‖ ≤ 4 / k * d :=
        ((h.smallLeaf hα.le).norm_pos_sub_le (hD (hgm q' hq').1) (hD (hgm q hq).1)).trans
          (by calc _ ≤ 2 * (2 / k * d) := by gcongr
                _ = _ := by ring)
      gcongr
      exact P.γ_pos.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [sub_apply, hfd' q hq, hfd' q' hq']
    refine (norm_Uop_sub_le hk0 hZ.le (by positivity) (hBZ q' hq')
      (fun w => (W.B (g q).1 - W.B (g q').1).le_of_opNorm_le hBB w)
      (hco _ (hgm q hq).1 _ (hgm q hq).2) (hco _ (hgm q' hq').1 _ (hgm q' hq').2)
      (hco _ (hgm q' hq').1 _ (hgm q hq).2) v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    calc _ ≤ k⁻¹ ^ 2 * (P.Z * ((4 / k) ^ P.γ * d ^ P.γ)) +
          (P.Z * k⁻¹) ^ 2 * (2 / k * d ^ P.γ) := by
          gcongr
          exact hu.trans (by gcongr)
      _ = (k⁻¹ ^ 2 * (P.Z * (4 / k) ^ P.γ) + (P.Z * k⁻¹) ^ 2 * (2 / k)) * d ^ P.γ := by ring
      _ ≤ _ := by gcongr
  · change W.vel (g q₀).1 = _
    rw [hg0]
  · rw [hfd q₀ hq₀m, hg0]
  · have hl := ((hg q (hsub hq)).2.2.2 q₀ (hsub hq₀m)).trans
      (mul_le_mul_of_nonneg_right h2k (norm_nonneg _))
    rw [hg0] at hl
    exact ⟨(g q).1, (hgm q hq).1, (g q).2, (norm_fst_le (g q - x₀)).trans hl,
      (norm_snd_le (g q - x₀)).trans hl, Prod.ext (hg q (hsub hq)).2.1 rfl, hfd q hq⟩

end Params.IsGraph

/-- Let `(D,G) ∈ Γ`, with curvature at most `σ⁻¹` on the disc `B(ξ₀,r) ⊂ D`, where `σ` is the
time elapsed since the last collision, and let `σ + u₀ ≥ σ₀`, `|u₀| ≤ U`. Near the position of
`Φ^0_{u₀}(𝔾(ξ₀))` the orbits of the points of the disc define a front on a ball of radius `r/C`:
each `q` in the ball is the position of `Φ^0_u(𝔾(ξ))` for some `ξ` in the disc and `u` close to
`u₀`, and the curvature is `𝐔_u(B_G(ξ))`. The constants depend only on `b, Z, γ, σ₀, U`. -/
theorem graph_front {b Z γ σ₀ U : ℝ} (hb : 0 < b) (hZ : 0 < Z) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hU : 0 ≤ U) : ∃ C r₀, 1 ≤ C ∧ 0 < r₀ ∧
    ∀ (P : Params) (α : ℝ) (W : StdGraph), P.b = b → P.Z = Z → P.γ = γ → 0 < α → P.IsGraph α W →
    ∀ (ξ₀ : E2) (r σ u₀ : ℝ), 0 < r → r ≤ r₀ → Metric.ball ξ₀ r ⊆ W.D → 0 < σ →
      (∀ ξ ∈ Metric.ball ξ₀ r, ∀ v, ‖W.B ξ v‖ ≤ σ⁻¹ * ‖v‖) → σ₀ ≤ σ + u₀ → |u₀| ≤ U →
      ∃ Q : E3 → E3, IsFront Q (W.pos ξ₀ + u₀ • W.vel ξ₀) (r / C) C C γ ∧
        Q (W.pos ξ₀ + u₀ • W.vel ξ₀) = W.vel ξ₀ ∧
        (fderiv ℝ Q (W.pos ξ₀ + u₀ • W.vel ξ₀) : E3 →ₗ[ℝ] E3) = Uop u₀ (W.B ξ₀ : E3 →ₗ[ℝ] E3) ∧
        ∀ q ∈ Metric.ball (W.pos ξ₀ + u₀ • W.vel ξ₀) (r / C), ∃ ξ ∈ Metric.ball ξ₀ r, ∃ u,
          ‖ξ - ξ₀‖ ≤ C * ‖q - (W.pos ξ₀ + u₀ • W.vel ξ₀)‖ ∧
          |u - u₀| ≤ C * ‖q - (W.pos ξ₀ + u₀ • W.vel ξ₀)‖ ∧
          flow0 u (W.phase ξ) = (q, Q q) ∧
          (fderiv ℝ Q q : E3 →ₗ[ℝ] E3) = Uop u (W.B ξ : E3 →ₗ[ℝ] E3) := by
  set s := σ₀ / 2 with hs
  have hs0 : 0 < s := by positivity
  set k := s / (s + (U + 1)) with hk
  have hk0 : 0 < k := by positivity
  set M := 4 * b⁻¹ + 2 * Z + U * (4 * Z * b⁻¹ + 2 * Z) + 2 * b⁻¹ with hM
  have hM0 : 0 < M := by positivity
  have hH : 0 ≤ k⁻¹ ^ 2 * (Z * (4 / k) ^ γ) + (Z * k⁻¹) ^ 2 * (2 / k) := by positivity
  have h4k : 0 < 4 / k := by positivity
  have hZk : 0 < Z * k⁻¹ := by positivity
  refine ⟨1 + 4 / k + Z * k⁻¹ + (k⁻¹ ^ 2 * (Z * (4 / k) ^ γ) + (Z * k⁻¹) ^ 2 * (2 / k)),
    min (min (1 / 2) s) ((k / 2 / M) ^ γ⁻¹ / 2), by linarith, by positivity, ?_⟩
  intro P α W hPb hPZ hPγ hα h ξ₀ r σ u₀ hr hr₀ hD hσ hBσ hσu hu₀
  have hr1 : r ≤ 1 / 2 := hr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ s := hr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : 2 * r ≤ (k / 2 / M) ^ γ⁻¹ := by linarith [hr₀.trans (min_le_right _ _)]
  have hr4 : M * (2 * r) ^ γ ≤ k / 2 := by
    have := Real.rpow_le_rpow (by positivity) hr3 hγ.le
    rw [Real.rpow_inv_rpow (by positivity) hγ.ne', le_div_iff₀' hM0] at this
    exact this
  rw [← hPγ] at hH ⊢
  refine h.exists_front hα (s := s) (k := k) hr hr1 hr2 hD hσ hBσ (by linarith) hu₀ hk ?_
    (by linarith) (by linarith) ?_ ?_
  · rw [hPb, hPZ, hPγ]; exact hr4
  · rw [hPZ]; linarith
  · rw [hPZ, hPγ]; linarith

end Billiard3D
