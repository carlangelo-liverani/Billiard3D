module

public import Billiard3D.WStep.SideDefs
public import Billiard3D.WStep.DirectionsRef

/-!
# The weight of the boundary of one child (Paper `lem:child-weight` (`eq:child-weight`))

Let `V = Υ(U) ⊂ D_*` be the preimage of a child `ℓ_U`, and let `F` be the extension of `𝓕^u_G` to the
closure, in the chart of `U`.

* `Table.StarStep.child_weight`: `p_U 𝔓(ℓ_U) = ∫_{∂V} ρ ‖DF t̂‖ / |det DF| dℋ¹`, and the same for
  `p_U 𝔓_u(ℓ_U)`. All the boundary of the child is pulled back to `∂V`, in the chart of the child.
* `Table.RefStep.chart_compare`: at a point of `D_*` the factor `‖D𝓕^u_G t̂‖ / |det D𝓕^u_G|` in a chart based
  at a point of `D_*` is at most `(1 - C_p² δ)^{-1/2}` times the factor in any other chart.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- If the increments of `f` at `x` are bounded by those of `g`, the same holds for the differentials. -/
lemma mul_norm_fderiv_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}
    {g : E → G} {L : E →L[ℝ] F} {M : E →L[ℝ] G} {x : E} {k : ℝ} (hf : HasFDerivAt f L x)
    (hg : HasFDerivAt g M x) (hk : ∀ᶠ y in 𝓝 x, k * ‖f y - f x‖ ≤ ‖g y - g x‖) (v : E) :
    k * ‖L v‖ ≤ ‖M v‖ := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have e0 : x + (0 : ℝ) • v = x := by simp
  rw [← e0] at hf hg
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hf.comp_hasDerivAt (0 : ℝ) hl)).norm
  have h2 := (hasDerivAt_iff_tendsto_slope.1 (hg.comp_hasDerivAt (0 : ℝ) hl)).norm
  refine le_of_tendsto_of_tendsto (h1.const_mul k) h2 ?_
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), k * ‖f (x + s • v) - f x‖ ≤ ‖g (x + s • v) - g x‖ :=
    (show Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) by
      simpa using hl.continuousAt.tendsto).eventually hk
  filter_upwards [h3.filter_mono nhdsWithin_le_nhds] with s hs
  simp only [slope, vsub_eq_sub, sub_zero, norm_smul, Function.comp_apply, e0]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3}

/-- The density of the child on the boundary: `p_U ρ_U(F(x)) = ρ(x) |det DF(x)|⁻¹` for `x ∈ closure V`. -/
lemma StarStep.child_ρbar (h : T.StarStep P ℓ t i z Ds) {V : Set E2} (hV : IsOpen V)
    (hVD : V ⊆ Ds) (hcl : closure V ⊆ T.starCl ℓ.toStdGraph t i z Ds) (hξ : ξ₀ ∈ V)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F)
    {ℓ' : StdPair} (hs : (T.childOn t R ξ₀ V ℓ).SameOn ℓ') (hg : P.IsGenStdPair ℓ') {x : E2}
    (hx : x ∈ closure V) :
    massOn ℓ V * ℓ'.ρbar (F x) = ℓ.ρbar x * |(fderiv ℝ F x).det|⁻¹ := by
  have hne : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hp := h.massOn_pos hV hVD hξ
  have hD' : ℓ'.D = T.Fu ℓ.toStdGraph t R ξ₀ '' V := hs.D_eq
  have hc := (hF.c1 x (hcl hx)).continuousAt
  have hcF : Tendsto F (𝓝[V] x) (𝓝[ℓ'.D] (F x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hF.eqOn (hVD hy), hD']; exact mem_image_of_mem _ hy
  have hxc : F x ∈ closure ℓ'.D := mem_closure_iff_nhdsWithin_neBot.2 (hcF.neBot)
  have h1 := ((hg.tendsto_ρbar hxc).comp hcF).const_mul (massOn ℓ V)
  have h2 : Tendsto ℓ.ρ (𝓝[V] x) (𝓝 (ℓ.ρbar x)) :=
    (h.gen.tendsto_ρbar (closure_mono (hVD.trans h.subset) hx)).mono_left
      (nhdsWithin_mono _ (hVD.trans h.subset))
  have h3 : Tendsto (fderiv ℝ F) (𝓝[V] x) (𝓝 (fderiv ℝ F x)) :=
    ((hF.c1 x (hcl hx)).continuousAt_fderiv one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have h4 := h2.mul ((((ContinuousLinearMap.continuous_det.tendsto _).comp h3).abs).inv₀
    (abs_ne_zero.2 (hF.det_ne x (hcl hx))))
  refine tendsto_nhds_unique (h1.congr' ?_) h4
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyD := hVD hy
  have hm : T.Fu ℓ.toStdGraph t R ξ₀ y ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V := mem_image_of_mem _ hy
  have hfd : fderiv ℝ F y = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y := Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [h.isOpen.mem_nhds hyD] with w hw using hF.eqOn hw)
  have e1 : ℓ'.ρ (T.Fu ℓ.toStdGraph t R ξ₀ y) =
      (massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ V ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ y) := hs.ρ_eq hm
  simp only [Function.comp_apply]
  rw [hF.eqOn hyD, e1, h.ρ_eq hV hVD hξ hR hm, mul_inv_cancel_left₀ hp.ne', hfd]
  simp only [imPair]
  rw [(h.abs_det_Ups (hVD hξ) hR hyD).2, h.Ups_Fu (hVD hξ) hR hyD]

/-- The boundary functionals of a child, computed on `∂V`, `V = Υ(U)`, with the extension `F` of `𝓕^u_G` in
the chart of the child: `p_U 𝔓(ℓ_U) = ∫_{∂V} ρ ‖DF t̂‖ / |det DF|` and
`p_U 𝔓_u(ℓ_U) = ∫_{∂V} ρ |⟨DF t̂, u^⊥⟩| / |det DF|`. -/
theorem StarStep.child_weight (h : T.StarStep P ℓ t i z Ds) {V : Set E2} (ha : Admissible V)
    (hVD : V ⊆ Ds) (hcl : closure V ⊆ T.starCl ℓ.toStdGraph t i z Ds) (hξ : ξ₀ ∈ V)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F)
    {ℓ' : StdPair} (hs : (T.childOn t R ξ₀ V ℓ).SameOn ℓ') (hg : P.IsGenStdPair ℓ') :
    ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal ℓ'.bdry =
      ∫⁻ x in frontier V, ENNReal.ofReal (ℓ.ρbar x) * cwt F (Billiard3D.unitNormal (frontier V)) x ∂μH[1] ∧
    ∀ u : E2, ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (ℓ'.dirBdry u) =
      ∫⁻ x in frontier V, ENNReal.ofReal (ℓ.ρbar x) *
        cwtDir F (Billiard3D.unitNormal (frontier V)) u x ∂μH[1] := by
  classical
  have hV := ha.isOpen
  have hp := h.massOn_pos hV hVD hξ
  have hfS : frontier V ⊆ T.starCl ℓ.toStdGraph t i z Ds := frontier_subset_closure.trans hcl
  have hFc : ContinuousOn F (closure V) := fun x hx =>
    (hF.c1 x (hcl hx)).continuousAt.continuousWithinAt
  have hFi : InjOn F (closure V) := hF.injOn.mono hcl
  have e1 : F '' V = T.Fu ℓ.toStdGraph t R ξ₀ '' V := image_congr fun x hx => hF.eqOn (hVD hx)
  have hD' : ℓ'.D = F '' V := hs.D_eq.trans e1.symm
  have hfr : frontier ℓ'.D = F '' frontier V := by
    rw [hD']
    exact frontier_image ha.isBounded hV hFc hFi (hD' ▸ hg.graph.isOpen)
  have hσ : MeasurableSet (frontier V) := isClosed_frontier.measurableSet
  have hn := isUnitNormal_unitNormal hσ ha.curveCovered
  have hcur := hg.isCurve_frontier
  have hm' : MeasurableSet (F '' frontier V) := hfr ▸ hcur.measurableSet
  have hclD : frontier V ⊆ closure ℓ.D :=
    frontier_subset_closure.trans (closure_mono (hVD.trans h.subset))
  have hρ : Measurable ((frontier V).indicator fun x => ENNReal.ofReal (ℓ.ρbar x)) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
      (h.gen.continuousOn_ρbar.mono hclD)) continuousOn_const hσ
  have hY : ∀ x ∈ frontier V, Function.invFunOn F (frontier V) (F x) = x := fun x hx =>
    (hFi.mono frontier_subset_closure).leftInvOn_invFunOn hx
  have hdens : ∀ y ∈ F '' frontier V, ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (ℓ'.ρbar y) =
      ENNReal.ofReal (ℓ.ρbar (Function.invFunOn F (frontier V) y)) *
        ENNReal.ofReal |(fderiv ℝ F (Function.invFunOn F (frontier V) y)).det|⁻¹ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hY x hx, ← ENNReal.ofReal_mul hp.le,
      h.child_ρbar hV hVD hcl hξ hR hF hs hg (frontier_subset_closure hx),
      ENNReal.ofReal_mul (h.gen.ρbar_pos (hclD hx)).le]
  constructor
  · rw [StdPair.bdry, ofReal_bdryOn hg hcur, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfr,
      setLIntegral_congr_fun hm' hdens]
    exact h.curve_weight_of_ext hF.c1 hF.exp hF.det_ne hσ hfS ha.curveCovered hn
      (ρ := fun x => ENNReal.ofReal (ℓ.ρbar x)) hρ hY
  · intro u
    have hn' := hcur.isUnitNormal
    rw [StdPair.dirBdry, StdPair.dirBdryOn, ofReal_integral_eq_lintegral_ofReal
      (hg.integrableOn_dir hcur hn'.measurable hn'.norm_eq_one u) (by
        filter_upwards [ae_restrict_mem hcur.measurableSet] with x hx using
          mul_nonneg (hg.ρbar_pos (hcur.subset hx)).le (abs_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfr]
    rw [hfr] at hn'
    refine Eq.trans (setLIntegral_congr_fun hm' fun y hy => ?_)
      (Table.curve_weight_dir h hF hσ hfS ha.curveCovered hn hn'
        (ρ := fun x => ENNReal.ofReal (ℓ.ρbar x)) hρ hY u)
    have hy' : y ∈ closure ℓ'.D := hcur.subset (hfr ▸ hy)
    rw [ENNReal.ofReal_mul (hg.ρbar_pos hy').le, ← mul_assoc, hdens y hy]

/-- **Paper `eq:chart-compare`** The factors of `eq:curve-weight` at `ξ ∈ D_*`, in the chart based at `ξ₁ ∈ D_*` and in a reference
chart. Both differentials are projections of the differential of `q(t,·)`; the first one, by Paper `eq:proj`,
contracts at most by `(1 - C_p² δ)^{1/2}`. -/
theorem RefStep.chart_compare (h : T.RefStep P ℓ t i z Ds ξ₀ R) {ξ₁ : E2} (hξ₁ : ξ₁ ∈ Ds)
    {R₁ : E3 ≃ₗᵢ[ℝ] E3} (hR₁ : R₁ e3 = T.imVel ℓ.toStdGraph t ξ₁) {ξ : E2} (hξ : ξ ∈ Ds) {u : E2}
    (hu : ‖u‖ = 1) :
    ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R₁ ξ₁) ξ u‖ / |(fderiv ℝ (T.Fu ℓ.toStdGraph t R₁ ξ₁) ξ).det| ≤
      (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) *
      (‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u‖ / |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|) := by
  have h1 := h.st.chartStep hξ₁ hR₁
  have h2 := h.chartStep
  have hb : 0 < 1 - T.Cp P.toTableConst P.b ^ 2 * P.δ := by
    linarith [h1.small, P.νs_pos P.a_pos]
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ Real.rpow_pos_of_pos hb _
  have key : ∀ w, k * ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ w‖ ≤
      ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R₁ ξ₁) ξ w‖ := by
    refine mul_norm_fderiv_le (h2.hasFDerivAt_Fu hξ) (h1.hasFDerivAt_Fu hξ) ?_
    filter_upwards [h.st.isOpen.mem_nhds hξ] with y hy
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hk0.le) (hk ▸ h.st.proj_bound hξ₁ hR₁ hξ hy)
    rw [Fu, Fu, ← map_sub, ← map_sub, sub_sub_sub_cancel_right]
    exact (norm_projE_le _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ := ⟨_, rfl⟩
  have hd : 0 < |A.det| := abs_pos.2 (hA ▸ h2.det_ne_zero hξ)
  rw [Real.rpow_neg hb.le, ← hk, div_le_iff₀ (abs_pos.2 (h1.det_ne_zero hξ))]
  rw [← hA] at key ⊢
  refine norm_le_mul_abs_det _ hu fun w => ?_
  have e := (abs_inner_map_rot90 A u w).symm.le.trans (abs_real_inner_le_norm _ _)
  rw [norm_rot90] at e
  have e1 : |⟪rot90 u, w⟫| ≤ ‖A u‖ / |A.det| * ‖A w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]; exact e
  refine e1.trans ?_
  have e2 : ‖A w‖ ≤ k⁻¹ * ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R₁ ξ₁) ξ w‖ := by
    rw [le_inv_mul_iff₀ hk0]; exact key w
  exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq (by ring)

end Table

end Billiard3D
