module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Billiard3D.Steps.History
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# An admissible step of a standard pair (Paper `sec:graph`, first part)

`ℓ` is a generalized standard pair of the table `T`, `t` an admissible step for `ℓ` with the
obstacle `(i,z)`, and `Ds` is the paper's `D_*`: `D_c` or `D_f` for a step of type N, `D` for type F or T
(`Table.IsStar`). The points with `h = 0` are in neither `D_c` nor `D_f`. `D_*` may be disconnected:
no argument uses connectedness.

* `Table.imPos`, `Table.imVel`: `q(t,ξ)`, `p(t,ξ)`, the components of `Φ_t(𝔾(ξ))`.
* `Table.StarStep`: the hypotheses of the section, with "`δ` small enough" = `δ ≤ T.δgr c a b`.
* `Table.StarStep.contDiffAt_im`: `ξ ↦ Φ_t(𝔾(ξ))` is `𝒞¹` on `D_*`.
* `Table.StarStep.norm_imVel_sub_le`: the momenta of the image differ by at most `C_p δ^{1/2}`.
* `Table.StarStep.monotone_image`: the image of `D_*` is monotone.
* `Table.separation_star`: Paper `lem:separation`.
* `inverse_of_expanding`: the inverse function theorem for an expanding map of the plane.

Constants: `T.rmin` (a lower bound of the radii), `T.Cp c b`, `c.νs a = ν_*`,
`c.νe a = ν = ν_*^{1/2}` and the threshold `T.δgr c a b`. They depend only on the table, `a`, `b`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## Constants -/

namespace Table

lemma exists_rmin (T : Table) : ∃ r > 0, ∀ i, r ≤ T.radius i := by
  obtain ⟨r, h0, h⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  exact ⟨r, h0, fun i => h i (Finset.mem_univ i)⟩

/-- A positive lower bound for the radii of the obstacles. -/
def rmin (T : Table) : ℝ := T.exists_rmin.choose

lemma rmin_pos (T : Table) : 0 < T.rmin := T.exists_rmin.choose_spec.1

lemma rmin_le (T : Table) (i : Fin T.k) : T.rmin ≤ T.radius i := T.exists_rmin.choose_spec.2 i

/-- A bound, uniform in the obstacle, for the constant of Paper `eq:half-hoelder`. -/
def Cq (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  T.rmin⁻¹ * √(lipH b⁻¹ c.R₀) + 2 * (lipS b⁻¹ c.R₀ + √(lipH b⁻¹ c.R₀)) +
    (1 + (c.R₀ + c.κ⁻¹) * b⁻¹)

/-- The momenta of two points of the image differ by at most `C_p δ^{1/2}`. -/
def Cp (T : Table) (c : TableConst) (b : ℝ) : ℝ := √2 * (b⁻¹ + 4 * T.rmin⁻¹ * T.Cq c b)

end Table

/-- `ν_* = (1 + ½ τmin a)^{-1/2}`, the constant of Paper `lem:separation`. -/
def TableConst.νs (c : TableConst) (a : ℝ) : ℝ := (√(1 + 1 / 2 * c.τmin * a))⁻¹

/-- `ν = ν_*^{1/2}`, the constant of Paper `lem:expansion`. -/
def TableConst.νe (c : TableConst) (a : ℝ) : ℝ := √(c.νs a)

/-- The threshold for `δ` in Paper `sec:graph`; it depends only on the table, `a` and `b`. -/
def Table.δgr (T : Table) (c : TableConst) (a b : ℝ) : ℝ :=
  min (c.δ₀ b) ((1 - c.νs a) / (T.Cp c b ^ 2 + 1))

section Const

variable {T : Table} {c : TableConst} {a b : ℝ}

lemma TableConst.νs_pos (ha : 0 < a) : 0 < c.νs a := by
  have := c.τmin_pos
  unfold νs; positivity

lemma TableConst.νs_lt_one (ha : 0 < a) : c.νs a < 1 := by
  have := mul_pos c.τmin_pos ha
  exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; linarith)

lemma TableConst.νe_pos (ha : 0 < a) : 0 < c.νe a := Real.sqrt_pos.2 (c.νs_pos ha)

lemma TableConst.νe_lt_one (ha : 0 < a) : c.νe a < 1 := by
  rw [νe, Real.sqrt_lt' one_pos, one_pow]; exact c.νs_lt_one ha

lemma Table.Cq_nonneg (hb : 0 < b) : 0 ≤ T.Cq c b := by
  have := T.rmin_pos
  have := c.R₀_pos
  have := c.κ_pos
  have := c.lipS_nonneg hb
  unfold Cq; positivity

lemma Table.Cp_nonneg (hb : 0 < b) : 0 ≤ T.Cp c b := by
  have := T.rmin_pos
  have := T.Cq_nonneg (c := c) hb
  unfold Cp; positivity

lemma Table.IsConst.hoelC_le (h : T.IsConst c) (hb : 0 < b) (i : Fin T.k) :
    hoelC (T.radius i) b⁻¹ c.R₀ ≤ T.Cq c b := by
  have h1 := T.rmin_pos
  have h2 := inv_anti₀ h1 (T.rmin_le i)
  have h3 := h.radius_le i
  unfold hoelC Table.Cq
  gcongr

lemma Table.δgr_pos (ha : 0 < a) (hb : 0 < b) : 0 < T.δgr c a b := by
  have := c.νs_lt_one ha
  exact lt_min (c.δ₀_pos hb) (div_pos (by linarith) (by positivity))

/-- What `δ ≤ δgr` gives: `C_p² δ ≤ 1 - ν_*`. -/
lemma Table.small_gr {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ T.δgr c a b) :
    T.Cp c b ^ 2 * δ ≤ 1 - c.νs a := by
  have h := hδ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

end Const

/-! ## Regularity of the collision map -/

section Reg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : E} {r : ℝ} {y : E × E}

lemma contDiffAt_colTime (hD : 0 < colDisc c r y) (hp : y.2 ≠ 0) :
    ContDiffAt ℝ 1 (colTime c r) y := by
  have h1 : ContDiffAt ℝ 1 (fun y : E × E => y.1 - c) y := contDiffAt_fst.sub contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun y : E × E => y.2) y := contDiffAt_snd
  have h3 : ContDiffAt ℝ 1 (colDisc c r) y :=
    ((h1.inner ℝ h2).pow 2).sub ((h2.norm_sq ℝ).mul ((h1.norm_sq ℝ).sub contDiffAt_const))
  exact ((h1.inner ℝ h2).neg.sub (h3.sqrt hD.ne')).div (h2.norm_sq ℝ)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hp))

/-- Away from tangencies the state after one collision is a `𝒞¹` function. -/
lemma contDiffAt_flowOne (hD : 0 < colDisc c r y) (hp : y.2 ≠ 0) (t : ℝ) :
    ContDiffAt ℝ 1 (flowOne c r t) y := by
  have hτ := contDiffAt_colTime hD hp
  have h2 : ContDiffAt ℝ 1 (fun y : E × E => y.2) y := contDiffAt_snd
  have hq : ContDiffAt ℝ 1 (colPoint c r) y := contDiffAt_fst.add (hτ.smul h2)
  have hn : ContDiffAt ℝ 1 (colNormal c r) y := contDiffAt_const.smul (hq.sub contDiffAt_const)
  have hv : ContDiffAt ℝ 1 (colVel c r) y :=
    h2.sub ((contDiffAt_const.mul (h2.inner ℝ hn)).smul hn)
  exact (hq.add ((contDiffAt_const.sub hτ).smul hv)).prodMk hv

lemma measurable_flowOne (c : E3) (r t : ℝ) : Measurable (flowOne c r t) := by
  have hD : Measurable (colDisc c r) := by unfold colDisc; fun_prop
  have hτ : Measurable (colTime c r) := by unfold colTime; fun_prop
  have hq : Measurable (colPoint c r) := by unfold colPoint; fun_prop
  have hn : Measurable (colNormal c r) := by unfold colNormal; fun_prop
  have hv : Measurable (colVel c r) := by unfold colVel; fun_prop
  unfold flowOne; fun_prop

/-- The outgoing velocities of two collisions with the same sphere. -/
lemma Hit.norm_pout_sub_le {x x' : E × E} (hr : 0 < r) (h : Hit c r x) (h' : Hit c r x')
    (hp' : ‖x'.2‖ = 1) :
    ‖h.pout - h'.pout‖ ≤ ‖x.2 - x'.2‖ + 4 * r⁻¹ * ‖h.point - h'.point‖ := by
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have en : ‖h.normal - h'.normal‖ = r⁻¹ * ‖h.point - h'.point‖ := by
    rw [Hit.normal, Hit.normal, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr), sub_sub_sub_cancel_right]
  have e : h.pout - h'.pout = reflOp h.normal (x.2 - x'.2) -
      (2 : ℝ) • (⟪x'.2, h.normal - h'.normal⟫ • h.normal +
        ⟪x'.2, h'.normal⟫ • (h.normal - h'.normal)) := by
    simp only [Hit.pout, reflOp_apply, inner_sub_left, inner_sub_right]
    module
  have h1 := abs_real_inner_le_norm x'.2 (h.normal - h'.normal)
  have h2 := abs_real_inner_le_norm x'.2 h'.normal
  rw [hp', one_mul] at h1 h2
  rw [hn'] at h2
  have h3 := norm_add_le (⟪x'.2, h.normal - h'.normal⟫ • h.normal)
    (⟪x'.2, h'.normal⟫ • (h.normal - h'.normal))
  rw [norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (h.normal - h'.normal))
  have h5 := _root_.norm_sub_le (reflOp h.normal (x.2 - x'.2))
    ((2 : ℝ) • (⟪x'.2, h.normal - h'.normal⟫ • h.normal +
        ⟪x'.2, h'.normal⟫ • (h.normal - h'.normal)))
  rw [← e, norm_reflOp hn, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h5
  rw [mul_assoc, ← en]
  linarith

end Reg

lemma StdGraph.contDiffAt_phase {W : StdGraph} {ξ : E2} (h : ContDiffAt ℝ 2 W.G ξ) :
    ContDiffAt ℝ 1 W.phase ξ := by
  have hG : ContDiffAt ℝ 1 W.G ξ := h.of_le (by norm_num)
  have hg := contDiffAt_gradient h
  have hi : ∀ {f : E2 → E2}, ContDiffAt ℝ 1 f ξ → ContDiffAt ℝ 1 (fun x => inclE (f x)) ξ :=
    fun hf => inclE.contDiff.contDiffAt.comp ξ hf
  have hR : ∀ {f : E2 → E3}, ContDiffAt ℝ 1 f ξ → ContDiffAt ℝ 1 (fun x => W.rot (f x)) ξ :=
    fun hf => W.rot.contDiff.contDiffAt.comp ξ hf
  have hN : ContDiffAt ℝ 1 W.N ξ := by
    have hp : (0 : ℝ) < ‖∇ W.G ξ‖ ^ 2 + 1 := by positivity
    exact (((hg.norm_sq ℝ).add contDiffAt_const).sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  exact (contDiffAt_const.add (hR ((hi contDiffAt_id).add (hG.smul contDiffAt_const)))).prodMk
    (hR (hN.smul ((hi hg.neg).add contDiffAt_const)))

/-! ## The decomposition of `ℝ³` -/

lemma inclE_projE_add (v : E3) : inclE (projE v) + v 2 • e3 = v := by
  ext i; fin_cases i <;> simp [e3]

lemma inner_e3 (v : E3) : ⟪e3, v⟫ = v 2 := by
  simp [e3, EuclideanSpace.inner_single_left]

lemma norm_sq_projE (v : E3) : ‖projE v‖ ^ 2 = ‖v‖ ^ 2 - v 2 ^ 2 := by
  conv_rhs => rw [← inclE_projE_add v, norm_sq_inclE_add]
  simp [e3]

/-- For each unit vector `p` there is an isometry `R` with `R e₃ = p`. -/
lemma exists_rot {p : E3} (hp : ‖p‖ = 1) : ∃ R : E3 ≃ₗᵢ[ℝ] E3, R e3 = p :=
  ⟨Submodule.reflection (ℝ ∙ (e3 - p))ᗮ, Submodule.reflection_sub (by rw [norm_e3, hp])⟩

/-! ## Inverse functions -/

/-- A differentiable map with `K ‖y-x‖ ≤ ‖f y - f x‖` near `x` has `K ‖v‖ ≤ ‖Df(x) v‖`. -/
lemma le_norm_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} {x : E} {K : ℝ}
    (hf : HasFDerivAt f L x) (hK : ∀ᶠ y in 𝓝 x, K * ‖y - x‖ ≤ ‖f y - f x‖) (v : E) :
    K * ‖v‖ ≤ ‖L v‖ := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have e0 : x + (0 : ℝ) • v = x := by simp
  have hg : HasDerivAt (fun s : ℝ => f (x + s • v)) (L v) 0 := by
    rw [← e0] at hf
    exact hf.comp_hasDerivAt (0 : ℝ) hl
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).norm
  refine ge_of_tendsto h1 ?_
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), K * ‖(x + s • v) - x‖ ≤ ‖f (x + s • v) - f x‖ :=
    (show Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) by
      simpa using hl.continuousAt.tendsto).eventually hK
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hne
  have h0 : 0 < |s| := abs_pos.2 hne
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hs
  rw [slope_def_module, e0, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs,
    le_inv_mul_iff₀ h0]
  linarith

/-- The inverse function theorem for an expanding `𝒞¹` map `f` on an open set `s ⊂ ℝ²`, not
necessarily connected: `f(s)` is open and the inverse of `f` on `s` is `𝒞¹` on `f(s)`. -/
lemma inverse_of_expanding {f : E2 → E2} {s : Set E2} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) {K : ℝ} (hK : 0 < K)
    (hexp : ∀ x ∈ s, ∀ y ∈ s, K * ‖y - x‖ ≤ ‖f y - f x‖) :
    InjOn f s ∧ IsOpen (f '' s) ∧ ∀ ζ ∈ f '' s, ContDiffAt ℝ 1 (Function.invFunOn f s) ζ := by
  have inj : InjOn f s := fun x hx y hy e => by
    have := hexp x hx y hy
    rw [e, sub_self, norm_zero] at this
    have h0 : ‖y - x‖ ≤ 0 := by
      by_contra hc
      have := mul_pos hK (not_le.1 hc)
      linarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
  -- the derivative is invertible
  have hL : ∀ x ∈ s, ∃ L : E2 ≃L[ℝ] E2, HasStrictFDerivAt f (L : E2 →L[ℝ] E2) x := fun x hx => by
    have h1 := (hf x hx).hasStrictFDerivAt_fderiv one_ne_zero
    have h2 := le_norm_fderiv h1.hasFDerivAt
      (by filter_upwards [hs.mem_nhds hx] with y hy using hexp x hx y hy)
    have h3 : Function.Injective (fderiv ℝ f x) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have := h2 v
      rw [hv, norm_zero] at this
      by_contra hne
      have := mul_pos hK (norm_pos_iff.2 hne)
      linarith
    refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : E2 →ₗ[ℝ] E2) h3).toContinuousLinearEquiv,
      ?_⟩
    have e : ((LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : E2 →ₗ[ℝ] E2) h3).toContinuousLinearEquiv :
        E2 →L[ℝ] E2) = fderiv ℝ f x := by ext1 v; rfl
    rw [e]
    exact h1
  have hopen : ∀ u ⊆ s, IsOpen u → IsOpen (f '' u) := fun u hu ho => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L, hL⟩ := hL x (hu hx)
    rw [← hL.map_nhds_eq_of_equiv]
    exact image_mem_map (ho.mem_nhds hx)
  have hmem : ∀ ζ ∈ f '' s, Function.invFunOn f s ζ ∈ s := fun ζ hζ => Function.invFunOn_mem hζ
  have heq : ∀ ζ ∈ f '' s, f (Function.invFunOn f s ζ) = ζ := fun ζ hζ => Function.invFunOn_eq hζ
  have hcont : ContinuousOn (Function.invFunOn f s) (f '' s) := by
    have : LipschitzOnWith (Real.toNNReal K⁻¹) (Function.invFunOn f s) (f '' s) :=
      LipschitzOnWith.of_dist_le_mul fun ζ hζ ζ' hζ' => by
        have := hexp _ (hmem ζ' hζ') _ (hmem ζ hζ)
        rw [heq ζ hζ, heq ζ' hζ'] at this
        rw [Real.coe_toNNReal _ (inv_pos.2 hK).le, dist_eq_norm, dist_eq_norm,
          le_inv_mul_iff₀ hK]
        exact this
    exact this.continuousOn
  refine ⟨inj, hopen s subset_rfl hs, fun ζ hζ => ?_⟩
  let e : OpenPartialHomeomorph E2 E2 :=
    { toFun := f
      invFun := Function.invFunOn f s
      source := s
      target := f '' s
      map_source' := fun x hx => mem_image_of_mem f hx
      map_target' := hmem
      left_inv' := fun x hx => inj (hmem _ (mem_image_of_mem f hx)) hx
        (heq _ (mem_image_of_mem f hx))
      right_inv' := heq
      open_source := hs
      open_target := hopen s subset_rfl hs
      continuousOn_toFun := fun x hx => (hf x hx).continuousAt.continuousWithinAt
      continuousOn_invFun := hcont }
  obtain ⟨L, hL⟩ := hL _ (hmem ζ hζ)
  exact e.contDiffAt_symm (a := ζ) hζ hL.hasFDerivAt (hf _ (hmem ζ hζ))

/-! ## The setting of the section -/

namespace Table

/-- The hypotheses of Paper `sec:graph`: `ℓ` is a generalized standard pair of `T`, `t` an admissible
step for `ℓ` with the obstacle `(i,z)`, `Ds = D_*`, and `δ` is small (`δ ≤ T.δgr c a b`). -/
structure StarStep (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (Ds : Set E2) : Prop where
  const : T.IsConst P.toTableConst
  gen : P.IsGenStdPairOf T ℓ
  small : P.δ ≤ T.δgr P.toTableConst P.a P.b
  step : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z
  star : T.IsStar ℓ.toStdGraph P.δ t i z Ds

/-- `q(t,ξ)`, the position of `Φ_t(𝔾(ξ))`. -/
def imPos (T : Table) (W : StdGraph) (t : ℝ) (ξ : E2) : E3 := (T.flow t (W.phase ξ)).1

/-- `p(t,ξ)`, the momentum of `Φ_t(𝔾(ξ))`. -/
def imVel (T : Table) (W : StdGraph) (t : ℝ) (ξ : E2) : E3 := (T.flow t (W.phase ξ)).2

section Step

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2}

lemma continuousOn_hAt (hℓ : P.IsGenStdPairOf T ℓ) : ContinuousOn (T.hAt ℓ.toStdGraph i z) ℓ.D := by
  have h : Continuous (tanH (T.ctr i z) (T.radius i)) := by
    unfold tanH tanPerp tanS; fun_prop
  exact h.comp_continuousOn (hℓ.graph.continuousOn_phase.mono subset_closure)

/-- `D_c`, `D_f` and `D` are open. -/
lemma IsStar.isOpen (hℓ : P.IsGenStdPairOf T ℓ) (h : T.IsStar ℓ.toStdGraph P.δ t i z Ds) :
    IsOpen Ds := by
  have hc := continuousOn_hAt (i := i) (z := z) hℓ
  have ho := hℓ.graph.isOpen
  rcases h with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
  · exact hc.isOpen_inter_preimage ho (isOpen_Iio (a := (0 : ℝ)))
  · exact hc.isOpen_inter_preimage ho (isOpen_Ioi (a := (0 : ℝ)))
  · exact ho

namespace StarStep

variable (h : T.StarStep P ℓ t i z Ds)
include h

lemma small₀ : P.δ ≤ P.δ₀ P.b := h.small.trans (min_le_left _ _)

lemma subset : Ds ⊆ ℓ.D := (h.star.dichotomy h.const h.gen h.small₀ h.step).1

lemma isOpen : IsOpen Ds := h.star.isOpen h.gen

lemma t_nonneg : 0 ≤ t := by linarith [h.step.le_t, P.τmin_pos]

lemma mem_Omega (hξ : ξ ∈ Ds) : ℓ.phase ξ ∈ T.Omega :=
  h.gen.mem_Omega h.step.not_colNow (h.subset hξ)

lemma sameItin (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) : T.SameItin t (ℓ.phase ξ) (ℓ.phase ξ') :=
  h.star.sameItin h.const h.gen h.small₀ h.step hξ hξ'

lemma norm_imVel (hξ : ξ ∈ Ds) : ‖T.imVel ℓ.toStdGraph t ξ‖ = 1 :=
  norm_flow_snd (h.mem_Omega hξ) h.t_nonneg

/-- On `D_*` either `Φ_t` is the free flight, or each point has one collision, with the obstacle
of the step, at a non-tangent point of `D_c`. -/
lemma cases : (∀ ξ ∈ Ds, T.flow t (ℓ.phase ξ) = flow0 t (ℓ.phase ξ)) ∨
    ∀ ξ ∈ Ds, ξ ∈ T.Dc ℓ.toStdGraph i z ∧
      ∃ hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)), T.tau1 (ℓ.phase ξ) ≤ P.τmax ∧
        T.flow t (ℓ.phase ξ) = (hit hc).state t := by
  have hτ := P.τmin_pos
  rcases (h.star.dichotomy h.const h.gen h.small₀ h.step).2 with k | k
  · exact .inl fun ξ hξ => flow_eq_flow0 (k ξ hξ)
  · refine .inr fun ξ hξ => ?_
    obtain ⟨k1, -, k3, k4⟩ := h.step.col ξ (h.subset hξ) ((k ξ hξ).mono (by linarith))
    exact ⟨⟨h.subset hξ, (isCol_phase_iff.1 k1).2.1⟩, k1, by linarith [h.step.t_le],
      flow_eq_hit_state k1 (k ξ hξ).2 fun hc => k4 (hc.mono (by linarith))⟩

/-- On the points of `𝔾(D_*)`, `Φ_t` is given by one explicit function, which is Borel on the
whole space and `𝒞¹` near these points. -/
lemma exists_map : ∃ g : E3 × E3 → E3 × E3, Measurable g ∧
    ∀ ξ ∈ Ds, T.flow t (ℓ.phase ξ) = g (ℓ.phase ξ) ∧ ContDiffAt ℝ 1 g (ℓ.phase ξ) := by
  rcases h.cases with k | k
  · refine ⟨flow0 t, by unfold flow0; fun_prop, fun ξ hξ => ⟨k ξ hξ, ?_⟩⟩
    unfold flow0; fun_prop
  · refine ⟨flowOne (T.ctr i z) (T.radius i) t, measurable_flowOne _ _ _, fun ξ hξ => ?_⟩
    obtain ⟨-, hc, -, e⟩ := k ξ hξ
    have hr := T.radius_pos i
    have hin : ⟪(ℓ.phase ξ).2, (hit hc).normal⟫ < 0 :=
      ((hit hc).tangent_iff hr (ℓ.norm_vel ξ)).2.2 (isCol_phase_iff.1 hc).2.1
    obtain ⟨hD, hp⟩ := (hit hc).colDisc_pos hr hin
    exact ⟨e.trans ((hit hc).state_eq_flowOne hr hp t), contDiffAt_flowOne hD hp t⟩

/-- `ξ ↦ Φ_t(𝔾(ξ)) = (q(t,ξ), p(t,ξ))` is `𝒞¹` on `D_*`. -/
lemma contDiffAt_im (hξ : ξ ∈ Ds) : ContDiffAt ℝ 1 (fun ξ => T.flow t (ℓ.phase ξ)) ξ := by
  obtain ⟨g, -, hg⟩ := h.exists_map
  refine ((hg ξ hξ).2.comp ξ (StdGraph.contDiffAt_phase
    (h.gen.graph.contDiffAt_of_mem (h.subset hξ)))).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hξ] with x hx using (hg x hx).1

/-- Paper, proof of `lem:expansion`: the momenta of the points of the image differ by at most
`C_p δ^{1/2}`. -/
lemma norm_imVel_sub_le (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ'‖ ≤
      T.Cp P.toTableConst P.b * √P.δ := by
  have hb := P.b_pos
  have hb' := inv_pos.2 hb
  have hδ := P.δ_pos
  have hD := h.subset hξ
  have hD' := h.subset hξ'
  have h2 := h.const.two_δ_le i
  have hd := (h.gen.graph.norm_pos_sub_lt hD hD').le
  have hd0 := norm_nonneg (ℓ.pos ξ - ℓ.pos ξ')
  have hv := norm_vel_sub_le_inv P.a_pos.le h.gen.graph hD hD'
  have hs : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ≤ √2 * √P.δ := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact hd.trans (Real.le_sqrt_of_sq_le (by nlinarith))
  have hs' : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ (1 / 2 : ℝ) ≤ √2 * √P.δ := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hd
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hs hb'.le)
  have hC := T.Cq_nonneg (c := P.toTableConst) hb
  have hm := T.rmin_pos
  have hpos : 0 ≤ 4 * T.rmin⁻¹ * T.Cq P.toTableConst P.b * (√2 * √P.δ) := by positivity
  have e : T.Cp P.toTableConst P.b * √P.δ = P.b⁻¹ * (√2 * √P.δ) +
      4 * T.rmin⁻¹ * T.Cq P.toTableConst P.b * (√2 * √P.δ) := by rw [Cp]; ring
  rw [e]
  rcases h.cases with k | k
  · simp only [imVel, k ξ hξ, k ξ' hξ', flow0]
    exact hv'.trans (le_add_of_nonneg_right hpos)
  · obtain ⟨a1, hc, a2, e1⟩ := k ξ hξ
    obtain ⟨a1', hc', -, e1'⟩ := k ξ' hξ'
    have hr := T.radius_pos i
    have k1 := (hit hc).norm_pout_sub_le hr (hit hc') (ℓ.norm_vel ξ')
    have k2 := two_point_pair h.const P.a_pos.le h.gen.graph (meets_of_isCol hD hc a2) a1 a1'
    have k3 : ‖(hit hc).point - (hit hc').point‖ ≤ T.Cq P.toTableConst P.b * (√2 * √P.δ) := by
      rw [((hit hc).tau_explicit hr (ℓ.norm_vel ξ)).2.2,
        ((hit hc').tau_explicit hr (ℓ.norm_vel ξ')).2.2]
      refine (le_trans ?_ k2).trans (mul_le_mul (h.const.hoelC_le hb i) hs' (by positivity) hC)
      exact le_add_of_nonneg_left (by positivity)
    simp only [imVel, e1, e1', Hit.state]
    refine k1.trans (add_le_add hv' ?_)
    have k4 := inv_anti₀ hm (T.rmin_le i)
    calc 4 * (T.radius i)⁻¹ * ‖(hit hc).point - (hit hc').point‖
        ≤ 4 * T.rmin⁻¹ * (T.Cq P.toTableConst P.b * (√2 * √P.δ)) := by gcongr
      _ = _ := by ring

/-- Paper `lem:monotone-inv`: the image of `D_*` is monotone. -/
lemma monotone_image : IsMonotoneSet (T.flow t '' (ℓ.phase '' Ds)) := by
  refine monotone_inv_image (t := t) ?_ ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨ξ', hξ', rfl⟩
    exact h.gen.graph.monotone _ (ℓ.mem_leaf (h.subset hξ)) _ (ℓ.mem_leaf (h.subset hξ'))
  · rintro _ ⟨ξ, -, rfl⟩
    exact ℓ.norm_vel ξ
  · rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨ξ', hξ', rfl⟩
    exact (h.sameItin hξ hξ').itinChain

end StarStep

/-- **Paper `lem:separation`** Let `δ` be small enough, `δ ≤ c.δ₀ b`, a threshold which depends only on
the table and on `b`. For every
generalized standard pair `ℓ` of `T`, every admissible step `t` and all `ξ, ξ' ∈ D_*`,
`‖q(ξ')-q(ξ)‖ ≤ ν_* ‖q(t,ξ')-q(t,ξ)‖`, where `ν_* = (1 + ½ τmin a)^{-1/2} ∈ (0,1)` depends only on
the table and on the cone. -/
theorem separation_star (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hD : T.IsStar ℓ.toStdGraph P.δ t i z Ds) :
    (0 < P.νs P.a ∧ P.νs P.a < 1) ∧ ∀ ξ ∈ Ds, ∀ ξ' ∈ Ds,
      ‖ℓ.pos ξ' - ℓ.pos ξ‖ ≤
        P.νs P.a * ‖T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ‖ := by
  refine ⟨⟨P.νs_pos P.a_pos, P.νs_lt_one P.a_pos⟩, fun ξ hξ ξ' hξ' => ?_⟩
  have hsub := (hD.dichotomy hP hℓ hδ hs).1
  refine separation_pair P.τmin_pos.le P.a_pos.le hs.le_t (x := ℓ.phase ξ) (x' := ℓ.phase ξ')
    (ℓ.norm_vel ξ) (ℓ.norm_vel ξ') (hD.sameItin hP hℓ hδ hs hξ hξ') ?_
  have := hℓ.graph.cone.2 _ (ℓ.mem_leaf (hsub hξ)) _ (ℓ.mem_leaf (hsub hξ'))
  nlinarith [mul_nonneg P.b_pos.le (sq_nonneg ‖(ℓ.phase ξ').2 - (ℓ.phase ξ).2‖)]

end Step

end Table

end Billiard3D

end
