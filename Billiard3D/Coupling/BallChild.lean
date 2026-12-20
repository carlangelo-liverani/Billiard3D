module

public import Billiard3D.Coupling.Fronts

/-!
# Children whose domain is a disc (used in Paper `lem:one-collision`, `lem:grow`)
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Discs -/

private lemma lipschitz_circ {r : ℝ} (hr : 0 < r) :
    LipschitzWith (r.toNNReal + r.toNNReal) (circ r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : |Real.cos x - Real.cos y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  have h2 : |Real.sin x - Real.sin y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  rw [dist_eq_norm, Real.dist_eq, NNReal.coe_add, Real.coe_toNNReal r hr.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have e1 : (circ r x - circ r y) 0 = r * (Real.cos x - Real.cos y) := by simp [circ]; ring
  have e2 : (circ r x - circ r y) 1 = r * (Real.sin x - Real.sin y) := by simp [circ]; ring
  rw [e1, e2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr, mul_pow, mul_pow,
    mul_pow]
  have k1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have k2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have := sq_nonneg (r * |x - y|)
  nlinarith [mul_le_mul_of_nonneg_left k1 (sq_nonneg r), mul_le_mul_of_nonneg_left k2 (sq_nonneg r)]

private lemma sphere_subset {r : ℝ} (hr : 0 < r) :
    Metric.sphere (0 : E2) r ⊆ circ r '' Icc (-Real.pi) Real.pi := by
  intro x hx
  have h1 : ‖x‖ = r := by simpa using hx
  have h2 : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨x 0, x 1⟩ := ⟨_, rfl⟩
  have h3 : ‖w‖ = r := by
    rw [← Real.sqrt_sq hr.le, ← h2, Complex.norm_eq_sqrt_sq_add_sq, hw]
  refine ⟨w.arg, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩, ?_⟩
  ext j
  fin_cases j
  · show r * Real.cos w.arg = x 0
    rw [← h3, Complex.norm_mul_cos_arg, hw]
  · show r * Real.sin w.arg = x 1
    rw [← h3, Complex.norm_mul_sin_arg, hw]

/-- A disc is an admissible domain. -/
lemma admissible_ball {r : ℝ} (hr : 0 < r) : Admissible (Metric.ball (0 : E2) r) where
  isBounded := Metric.isBounded_ball
  isOpen := Metric.isOpen_ball
  length_lt_top := by
    rw [frontier_ball _ hr.ne']
    refine (measure_mono (sphere_subset hr)).trans_lt ?_
    refine ((lipschitz_circ hr).lipschitzOnWith.hausdorffMeasure_image_le zero_le_one).trans_lt ?_
    rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  rectifiable := ⟨fun _ => circ r, fun _ => ⟨_, lipschitz_circ hr⟩, by
    rw [frontier_ball _ hr.ne']
    exact fun x hx => mem_iUnion.2 ⟨0, image_subset_range _ _ (sphere_subset hr hx)⟩⟩

/-- A disc has no slits. -/
lemma noSlits_ball {r : ℝ} (hr : 0 < r) : NoSlits (Metric.ball (0 : E2) r) := by
  have h0 : NoSlits (univ : Set E2) := by simp [NoSlits]
  refine noSlits_of_level h0 isOpen_univ (subset_univ _) fun x hx => ?_
  have h1 : ‖x‖ = r := by
    have := hx.2
    rw [frontier_ball _ hr.ne'] at this
    simpa using this
  have hg : HasGradientAt (fun y : E2 => ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  refine ⟨fun y => ‖y‖ ^ 2, hg.differentiableAt, ?_, Eventually.of_forall fun y hy => ?_⟩
  · rw [hg.gradient]
    refine smul_ne_zero two_ne_zero fun h => ?_
    rw [h, norm_zero] at h1
    exact hr.ne h1
  · rw [mem_ball_zero_iff] at hy
    show ‖y‖ ^ 2 < ‖x‖ ^ 2
    rw [h1]
    exact pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero

/-- The image of a disc under a map `F` that expands the distances by `K` contains the disc of
radius `K r`. -/
lemma ball_subset_image {F : E2 → E2} {x₀ : E2} {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hF : ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ 1 F x)
    (hexp : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, K * ‖y - x‖ ≤ ‖F y - F x‖) :
    Metric.ball (F x₀) (K * r) ⊆ F '' Metric.ball x₀ r := by
  have hm := Metric.mem_ball_self (x := x₀) hr
  have ho := (inverse_of_expanding Metric.isOpen_ball hF hK hexp).2.1
  refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset ho
    ⟨F x₀, Metric.mem_ball_self (by positivity), x₀, hm, rfl⟩ ?_
  rintro ζ ⟨hζ, hζr⟩
  rw [Metric.mem_ball, ← div_lt_iff₀' hK] at hζr
  obtain ⟨r₁, h1, h2⟩ := exists_between hζr
  have hs : Metric.closedBall x₀ r₁ ⊆ Metric.ball x₀ r := Metric.closedBall_subset_ball h2
  have hc : IsClosed (F '' Metric.closedBall x₀ r₁) :=
    ((isCompact_closedBall x₀ r₁).image_of_continuousOn
      fun x hx => (hF x (hs hx)).continuousAt.continuousWithinAt).isClosed
  have hnear : ∀ᶠ y in 𝓝 ζ, dist y (F x₀) < K * r₁ :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds
      ((div_lt_iff₀' hK).1 h1)
  refine image_mono hs (hc.closure_subset (mem_closure_iff_frequently.2
    (((mem_closure_iff_frequently.1 hζ).and_eventually hnear).mono ?_)))
  rintro _ ⟨⟨x, hx, rfl⟩, hxr⟩
  have := hexp x₀ hm x hx
  rw [← dist_eq_norm, ← dist_eq_norm] at this
  exact ⟨x, Metric.mem_closedBall.2 (le_of_mul_le_mul_left (this.trans hxr.le) hK), rfl⟩

namespace Table

section Size

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3}

/-- In the chart based at `ξ₀`, the distance of the positions is at most `4/3` the distance in the
chart. -/
lemma RefStep.norm_imPos_sub_le (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b) {ξ ξ' : E2} (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ‖ ≤
      4 / 3 * ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ := by
  have k1 := h.chartStep.proj_bound hξ hξ'
  have k3 := small_sq' hδ
  have k4 : T.Cref P.toTableConst P.b ^ 2 * P.δ ≤ 1 / 4 := by
    have e0 : 0 ≤ T.Cref P.toTableConst P.b * √P.δ :=
      mul_nonneg (T.Cref_nonneg P.b_pos) (Real.sqrt_nonneg _)
    have : (T.Cref P.toTableConst P.b * √P.δ) ^ 2 = T.Cref P.toTableConst P.b ^ 2 * P.δ := by
      rw [mul_pow, Real.sq_sqrt P.δ_pos.le]
    nlinarith
  have k5 : 3 / 4 ≤ (1 - T.Cref P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have k6 := mul_le_mul_of_nonneg_right k5 (norm_nonneg
    (T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ))
  linarith

end Size

/-- Let `ℓ` be a descendant of a ready initial-standard pair and let the disc `B(ξ₀,r)` be
contained in `D_*`, with `r ≤ δ/4`. Then the image of the disc contains the leaf of a child `ℓ'` of
`ℓ`, centred at the image of `𝔾(ξ₀)`, whose domain is the disc `B(0,r)`. The inverse `Y` of the step
contracts by `ν = νe a < 1`. The density of `ℓ'` is constant. -/
theorem ball_child {T : Table} {P : Params} (hT : T.Adm P) {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k}
    {z : Fin 3 → ℤ} {Ds : Set E2} (h₀ : P.IsInitialPairOf T ℓ₀)
    (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph) (hd : T.Descends P ℓ₀ s ℓ)
    (h : T.StarStep P ℓ t i z Ds) {ξ₀ : E2} {r : ℝ} (hr : 0 < r) (hrδ : r ≤ P.δ / 4)
    (hball : Metric.ball ξ₀ r ⊆ Ds) :
    ∃ (ℓ' : StdPair) (Y : E2 → E2), ℓ'.D = Metric.ball 0 r ∧ P.IsStdPairOf T ℓ' ∧
      T.IsChild P ℓ t ℓ' ∧ Y 0 = ξ₀ ∧
      (∀ ζ ∈ ℓ'.D, Y ζ ∈ Metric.ball ξ₀ r ∧ ℓ'.phase ζ = T.flow t (ℓ.phase (Y ζ))) ∧
      ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  have hδ1 : P.δ ≤ T.δsq P.toTableConst P.a P.b := hT.δ_le.trans (min_le_left _ _)
  have hξ₀ : ξ₀ ∈ Ds := hball (Metric.mem_ball_self hr)
  obtain ⟨R, hRS⟩ := h.exists_refStep (hδ1.trans T.δsq_le_ref) (h.subset hξ₀)
  have hR := hRS.rot
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  -- the closed disc is in the image
  have hcov : Metric.closedBall (0 : E2) r ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds := by
    have k := ball_subset_image hr (inv_pos.2 hν) (fun x hx => h.contDiffAt_Fu (hball hx))
      fun x hx y hy => h.expansion_bound hξ₀ hR (hball hx) (hball hy)
    rw [Fu_base] at k
    exact (Metric.closedBall_subset_ball (lt_mul_of_one_lt_left hr ((one_lt_inv₀ hν).2 hν1))).trans
      (k.trans (image_mono hball))
  have hsub : Metric.ball (0 : E2) r ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds :=
    Metric.ball_subset_closedBall.trans hcov
  have h0 : (0 : E2) ∈ Metric.ball (0 : E2) r := Metric.mem_ball_self hr
  obtain ⟨-, -, hlip, ⟨-, -, hG0, hG1⟩, hph, -⟩ := image_graph h hξ₀ hR rfl rfl rfl
  have hY0 : T.Ups ℓ.toStdGraph t R ξ₀ Ds 0 = ξ₀ := by
    have := h.Ups_Fu hξ₀ hR hξ₀
    rwa [Fu_base] at this
  -- the graph over the disc
  obtain ⟨W, hW⟩ : ∃ W : StdGraph,
      W = { T.imGraph ℓ.toStdGraph t R ξ₀ Ds with D := Metric.ball 0 r } := ⟨_, rfl⟩
  have eD : W.D = Metric.ball 0 r := by rw [hW]
  have hphW : ∀ ζ ∈ W.D, W.phase ζ =
      T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) := fun ζ hζ => by
    rw [eD] at hζ; rw [hW]; exact hph ζ (hsub hζ)
  have hdist : ∀ ζ ∈ W.D, ‖W.pos ζ - W.center‖ ≤ P.δ / 2 := fun ζ hζ => by
    have e1 : W.pos ζ = T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) :=
      congrArg Prod.fst (hphW ζ hζ)
    have e2 : W.center = T.imPos ℓ.toStdGraph t ξ₀ := by rw [hW]; rfl
    rw [eD] at hζ
    have k := hRS.norm_imPos_sub_le hδ1 hξ₀ (StarStep.Ups_mem (hsub hζ))
    rw [StarStep.Fu_Ups (hsub hζ), Fu_base, sub_zero] at k
    rw [e1, e2]
    linarith [mem_ball_zero_iff.1 hζ, P.δ_pos]
  have hvol : 0 < volume.real (Metric.ball (0 : E2) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : StdPair, ℓ' =
      { toStdGraph := W, ρ := fun _ => (volume.real (Metric.ball (0 : E2) r))⁻¹ } := ⟨_, rfl⟩
  have eW : ℓ'.toStdGraph = W := by rw [hℓ']
  have eρ : ℓ'.ρ = fun _ => (volume.real (Metric.ball (0 : E2) r))⁻¹ := by rw [hℓ']
  have hC2 : ∀ ζ ∈ Metric.closedBall (0 : E2) r, ContDiffAt ℝ 2 W.G ζ := fun ζ hζ => by
    rw [hW]; exact h.contDiffAt_imGraph hξ₀ hR (hcov hζ)
  have hchild : T.IsChild P ℓ t ℓ' := by
    refine ⟨h.gen, ?_, i, z, Ds, h.step, h.star, ?_⟩
    · rw [eW, eD]
      exact fun ζ hζ => hC2 ζ (Metric.ball_subset_closedBall hζ)
    · rw [eW]
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [hphW ζ hζ]
      rw [eD] at hζ
      exact ⟨_, ⟨_, StarStep.Ups_mem (hsub hζ), rfl⟩, rfl⟩
  have hgraph : P.IsGraph P.a W :=
    { admissible := eD ▸ admissible_ball hr
      simplyConnected := by
        rw [eD]
        have := (convex_ball (0 : E2) r).contractibleSpace ⟨0, h0⟩
        exact (inferInstance : SimplyConnectedSpace (Metric.ball (0 : E2) r))
      noSlits := eD ▸ noSlits_ball hr
      zero_mem := eD ▸ h0
      contDiff := fun ζ hζ => hC2 ζ (Metric.closure_ball_subset_closedBall (eD ▸ hζ))
      G_zero := by rw [hW]; exact hG0
      grad_zero := by rw [hW]; exact hG1
      dist_lt' := ⟨P.δ / 2, half_lt_self P.δ_pos, hdist⟩
      holder_B := ((h.chartStep hξ₀ hR).graph_regularity hT.Z_ge hsub hW fun ζ hζ =>
        (hdist ζ (eD ▸ hζ)).trans_lt (half_lt_self P.δ_pos)).2
      cone := eW ▸ (history h.const h.small₀ h₀ hr₀ (hd.child hchild)).2 }
  have hlog : P.logHolder ℓ' ≤ ENNReal.ofReal P.c := by
    refine (StdGraph.holderSemi_le_iff P.c_pos.le).2 fun ζ _ ζ' _ => ?_
    simp only [eρ, sub_self, norm_zero]
    have := P.c_pos
    positivity
  have eD' : ℓ'.D = Metric.ball 0 r := by rw [eW, eD]
  refine ⟨ℓ', T.Ups ℓ.toStdGraph t R ξ₀ Ds, eD', ?_, hchild, hY0, fun ζ hζ => ⟨?_, ?_⟩,
    fun ζ hζ ζ' hζ' => hlip ζ (hsub (eD' ▸ hζ)) ζ' (hsub (eD' ▸ hζ'))⟩
  · exact
      { graph := eW ▸ hgraph
        ρ_pos := fun ζ _ => by rw [eρ]; exact inv_pos.2 hvol
        integral_one := by
          rw [eρ, eD', setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hvol.ne']
        logHolder_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlog
        logHolder_le := hlog
        inConfig := fun ζ hζ => by
          rw [eD'] at hζ
          rw [eW, hW]
          exact h.imGraph_inConfig ζ (hsub hζ) }
  · rw [eD'] at hζ
    have k := hlip ζ (hsub hζ) 0 (hsub h0)
    rw [hY0, sub_zero] at k
    rw [mem_ball_iff_norm]
    have k2 := mem_ball_zero_iff.1 hζ
    nlinarith [norm_nonneg ζ]
  · rw [eW] at hζ ⊢
    exact hphW ζ hζ

end Table

end Billiard3D
