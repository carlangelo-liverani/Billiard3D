module

public import Billiard3D.Persistence.MismatchDet
public import Billiard3D.Coupling.FlatPairs
public import Billiard3D.Coupling.GraphFront

/-!
# Tube coordinates about the points of a pair (for Paper `lem:mismatch`)

`tube_chart`: the map `(ξ,u) ↦ 𝐆(ξ) + u 𝐏(ξ)` of a pair is bi-Lipschitz on balls of radius `r₀`, as
long as the time elapsed since the last collision is at least `s_♭/2`, and it covers a ball of
comparable radius; the logarithm of the determinant of its derivative is Hölder.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-- The lower bound that comes with `exists_local_inverse`. -/
lemma norm_sub_le_of_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ψ : X → Y} {Ψ' : X → X →L[ℝ] Y}
    {x₀ : X} {r k : ℝ} (hk : 0 < k)
    (hd : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt Ψ (Ψ' x) x)
    (hinv : ∀ v, k * ‖v‖ ≤ ‖Ψ' x₀ v‖) (hvar : ∀ x ∈ Metric.ball x₀ r, ‖Ψ' x - Ψ' x₀‖ ≤ k / 2)
    {x y : X} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    ‖x - y‖ ≤ 2 / k * ‖Ψ x - Ψ y‖ := by
  have h0 : ‖Ψ x - Ψ y - Ψ' x₀ (x - y)‖ ≤ k / 2 * ‖x - y‖ :=
    (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hd z hz).hasFDerivWithinAt) hvar hy hx
  have h1 := hinv (x - y)
  have h2 : ‖Ψ' x₀ (x - y)‖ ≤ ‖Ψ x - Ψ y‖ + ‖Ψ x - Ψ y - Ψ' x₀ (x - y)‖ := by
    rw [norm_sub_rev (Ψ x - Ψ y)]
    calc _ = ‖(Ψ x - Ψ y) + (Ψ' x₀ (x - y) - (Ψ x - Ψ y))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  linarith

namespace Table

/-- See the docstring of the file. -/
theorem tube_chart (T : Table) (c : TableConst) {a b Z γ U : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) (hU : 0 ≤ U) : ∃ K r₀, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
      T.Adm P → T.IsPair P ℓ →
      (∀ ξ ∈ ℓ.D, ∀ u, P.sf / 2 ≤ T.back (ℓ.phase ξ) + u → |u| ≤ U →
        ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ.dtube (ξ, u) x‖) ∧
      (∀ ξ₀ r u₀, 0 < r → r ≤ r₀ → Metric.ball ξ₀ r ⊆ ℓ.D → P.sf / 2 ≤ T.back (ℓ.phase ξ₀) + u₀ →
        |u₀| ≤ U → (∀ x ∈ Metric.ball (ξ₀, u₀) r, ∀ y ∈ Metric.ball (ξ₀, u₀) r,
          ‖x - y‖ ≤ K * ‖ℓ.tube x - ℓ.tube y‖) ∧
        ∀ q, ‖q - ℓ.tube (ξ₀, u₀)‖ < r / K → ∃ x ∈ Metric.ball (ξ₀, u₀) r, ℓ.tube x = q) ∧
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ u v r, P.sf / 2 ≤ T.back (ℓ.phase ξ) + u → |u| ≤ U →
        P.sf / 2 ≤ T.back (ℓ.phase ζ) + v → |v| ≤ U → 0 < r → r ≤ r₀ → ‖ξ - ζ‖ ≤ r →
        |u - v| ≤ r → |Real.log (|detT (ℓ.dtube (ξ, u))|) -
          Real.log (|detT (ℓ.dtube (ζ, v))|)| ≤ K * r ^ γ) := by
  have hs := c.sf_pos
  obtain ⟨C, hC, hchart⟩ := T.flat_chart c ha hb
  obtain ⟨k, hk⟩ : ∃ k, k = c.sf / 4 / (c.sf / 4 + (U + 1)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by rw [hk]; exact (div_le_one (by positivity)).2 (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * b⁻¹ + 2 * Z + U * (4 * Z * b⁻¹ + 2 * Z) + 2 * b⁻¹ := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨ρ, hρ, hρM⟩ : ∃ ρ > 0, ∀ r, 0 < r → r ≤ ρ → M * (2 * r) ^ γ ≤ k / 2 := by
    refine ⟨(k / (2 * M)) ^ γ⁻¹ / 2, by positivity, fun r hr hrρ => ?_⟩
    have h1 : (2 * r) ^ γ ≤ ((k / (2 * M)) ^ γ⁻¹) ^ γ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one] at h1
    calc M * (2 * r) ^ γ ≤ M * (k / (2 * M)) := mul_le_mul_of_nonneg_left h1 hM0.le
      _ = k / 2 := by field_simp
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min (min ρ (1 / 2)) (c.sf / (4 * (C + 1))) := ⟨_, rfl⟩
  have hr0 : 0 < r₀ := by rw [hr₀]; positivity
  have r1 : r₀ ≤ ρ := hr₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r₀ ≤ 1 / 2 := hr₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r₀ * (4 * (C + 1)) ≤ c.sf :=
    (le_div_iff₀ (by positivity)).1 (hr₀ ▸ min_le_right _ _)
  have hki : 1 ≤ k⁻¹ := (one_le_inv₀ hk0).2 hk1
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * k⁻¹ + 3 * (k⁻¹ * (M * 2 ^ γ)) := ⟨_, rfl⟩
  have hK' : 0 ≤ 3 * (k⁻¹ * (M * 2 ^ γ)) := by positivity
  have hK4 : 4 * k⁻¹ ≤ K := by rw [hK]; linarith
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hKk : K⁻¹ ≤ k := by rw [inv_le_comm₀ hK0 hk0]; linarith
  refine ⟨K, r₀, hK1, hr0, by linarith, ?_⟩
  rintro P ℓ rfl rfl rfl rfl rfl hT h
  have hg := h.std.isGen.graph
  -- `Id + uB ≥ k`
  have hco : ∀ ξ ∈ ℓ.D, ∀ u, P.sf / 4 ≤ T.back (ℓ.phase ξ) + u → |u| ≤ U + 1 →
      ∀ x, k * ‖x‖ ≤ ‖ℓ.dtube (ξ, u) x‖ := fun ξ hξ u h1 h2 x => by
    obtain ⟨b1, -, -, b4⟩ := h.flat_point hT hξ
    refine StdGraph.le_norm_dtube hk0.le hk1 (fun w => ?_) x
    rw [hk]
    exact coercive_one_add_smul (hs.trans_le b1) (by positivity) h1 h2
      (hg.B_nonneg' P.a_pos.le hξ) b4 w
  have hvar : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ u v r, 0 < r → r ≤ r₀ → |v| ≤ U → ‖ξ - ζ‖ ≤ r → |u - v| ≤ r →
      ‖ℓ.dtube (ξ, u) - ℓ.dtube (ζ, v)‖ ≤ M * (2 * r) ^ P.γ :=
      fun ξ hξ ζ hζ u v r hr h1 h2 h3 h4 => by
    rw [hM]
    exact hg.norm_dtube_sub_le P.a_pos.le (x := (ξ, u)) (x₀ := (ζ, v)) hξ hζ hr (h1.trans r2) h3 h4
      h2
  refine ⟨fun ξ hξ u h1 h2 x => ?_, fun ξ₀ r u₀ hr hrr hD hu hu₀ => ?_,
    fun ξ hξ ζ hζ u v r u1 u2 v1 v2 hr hrr h1 h2 => ?_⟩
  · exact (mul_le_mul_of_nonneg_right hKk (norm_nonneg x)).trans
      (hco ξ hξ u (by linarith) (by linarith) x)
  · have hmem : ∀ x ∈ Metric.ball (ξ₀, u₀) r, x.1 ∈ Metric.ball ξ₀ r ∧ |x.2 - u₀| < r :=
      fun x hx => by
      rw [← ball_prod_same] at hx
      exact ⟨hx.1, by simpa [Real.dist_eq] using hx.2⟩
    have hξ₀ := hD (Metric.mem_ball_self hr)
    have hk2 : ∀ x ∈ Metric.ball (ξ₀, u₀) r, ∀ v, k * ‖v‖ ≤ ‖ℓ.dtube x v‖ := fun x hx v => by
      obtain ⟨x1, x2⟩ := hmem x hx
      have b1 := (hchart P ℓ rfl rfl rfl hT h ξ₀ hξ₀ x.1 (hD x1)).1
      have x1' := (mem_ball_iff_norm.1 x1).le
      rw [norm_sub_rev] at x1'
      have b2 := mul_le_mul_of_nonneg_left (x1'.trans hrr) (by linarith : 0 ≤ C)
      have b3 := (abs_le.1 b1).2
      have b4 := abs_lt.1 x2
      refine hco x.1 (hD x1) x.2 (by linarith) ?_ v
      have := abs_sub_abs_le_abs_sub x.2 u₀
      linarith
    have hd : ∀ x ∈ Metric.ball (ξ₀, u₀) r, HasFDerivAt ℓ.tube (ℓ.dtube x) x := fun x hx =>
      StdGraph.hasFDerivAt_tube (hg.contDiffAt_of_mem (hD (hmem x hx).1))
    have hv : ∀ x ∈ Metric.ball (ξ₀, u₀) r, ‖ℓ.dtube x - ℓ.dtube (ξ₀, u₀)‖ ≤ k / 2 := fun x hx =>
      (hvar x.1 (hD (hmem x hx).1) ξ₀ hξ₀ x.2 u₀ r hr hrr hu₀
        (mem_ball_iff_norm.1 (hmem x hx).1).le (hmem x hx).2.le).trans (hρM r hr (hrr.trans r1))
    have hx₀ : (ξ₀, u₀) ∈ Metric.ball (ξ₀, u₀) r := Metric.mem_ball_self hr
    refine ⟨fun x hx y hy => ?_, fun q hq => ?_⟩
    · refine (norm_sub_le_of_deriv hk0 hd (hk2 _ hx₀) hv hx hy).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_eq_mul_inv]; linarith
    · have hex : ∀ x ∈ Metric.ball (ξ₀, u₀) r, ∃ e : (E2 × ℝ) ≃L[ℝ] E3,
          (e : E2 × ℝ →L[ℝ] E3) = ℓ.dtube x ∧ ∀ v, ‖e.symm v‖ ≤ k⁻¹ * ‖v‖ := fun x hx => by
        have hinj : Function.Injective (ℓ.dtube x : E2 × ℝ →ₗ[ℝ] E3) := by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro v hv'
          have h1 := hk2 x hx v
          have h2 : ℓ.dtube x v = 0 := hv'
          rw [h2, norm_zero] at h1
          exact norm_le_zero_iff.1 (by nlinarith)
        let e := (LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by simp)).toContinuousLinearEquiv
        have he : ∀ v, e v = ℓ.dtube x v := fun v => rfl
        refine ⟨e, ContinuousLinearMap.ext he, fun v => ?_⟩
        have := hk2 x hx (e.symm v)
        rw [← he, e.apply_symm_apply] at this
        rwa [inv_mul_eq_div, le_div_iff₀' hk0]
      have : Nonempty ((E2 × ℝ) ≃L[ℝ] E3) := ⟨(hex _ hx₀).choose⟩
      choose! Ψ' h1 h2 using hex
      obtain ⟨g, -, hg'⟩ := exists_local_inverse (Ψ := ℓ.tube) (Ψ' := Ψ') hr hk0
        (fun x hx => by rw [h1 x hx]; exact hd x hx) h2
        (fun x hx => by rw [h1 x hx, h1 _ hx₀]; exact hv x hx)
      obtain ⟨g1, g2, -⟩ := hg' q (mem_ball_iff_norm.2 (hq.trans_le (by
        have : K⁻¹ ≤ k / 4 := by
          rw [inv_le_comm₀ hK0 (by positivity), inv_div, div_eq_mul_inv]; exact hK4
        rw [div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_left this hr.le])))
      exact ⟨g q, g1, g2⟩
  · refine (abs_log_detT_sub_le (ε := M * (2 * r) ^ P.γ) hk0 (by positivity)
      (hco ξ hξ u (by linarith) (by linarith)) (hco ζ hζ v (by linarith) (by linarith))
      fun x => ?_).trans ?_
    · exact (ℓ.dtube (ξ, u) - ℓ.dtube (ζ, v)).le_of_opNorm_le
        (hvar ξ hξ ζ hζ u v r hr hrr v2 h1 h2) x
    · rw [Real.mul_rpow zero_le_two hr.le, hK]
      have : 0 ≤ 4 * k⁻¹ * r ^ P.γ := by positivity
      linarith

end Table

end Billiard3D
