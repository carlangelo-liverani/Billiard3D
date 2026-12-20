module

public import Billiard3D.WStep.ChildFunctionals

/-!
# The colliding side (Paper `lem:old-boundary` (first bound))

Let the step be of type N and `D_* = D_c`. For each child `U` the weights `P_U^{old}`, `P_{U,u}^{old}` are
integrals on `∂V_U ∩ ∂D_c ⊂ A^c`, `V_U = Υ(U)`, in the chart of `ℓ_U` (`ChildFunctionals.lean`), which is based
at a point of `D_c`. Hence no change of chart is needed here.

* `RefStep.crushing_bdry`, `RefStep.aligned_bdry`: the crushing law and the alignment at the points of `A^c`.
* `SideStep.old_colliding_sum`: the estimate, with explicit errors.
* `old_boundary_colliding`: Paper `lem:old-boundary`, first bound.
* `colliding_side`: the sum of `p_U W(ℓ_U)` over the children that come from `D_c`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-! ## The pointwise bounds on the boundary of the colliding side -/

/-- If `u' ⟂ ς` are unit vectors and `n` is a unit vector, then `|⟪n^⊥,ς⟫| = |⟪n,u'⟫|`. -/
lemma abs_inner_rot90_eq {n e u' : E2} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hu : ‖u'‖ = 1) (h : ⟪e, u'⟫ = 0) :
    |⟪rot90 n, e⟫| = |⟪n, u'⟫| := by
  have := abs_inner_mul_norm (n := n) (u := u') (v := e) (w := rot90 n) hn hu he
    (by rw [real_inner_comm]; exact h) (by rw [real_inner_comm]; exact inner_rot90_self n)
  rw [norm_rot90, hn, mul_one] at this
  exact this.symm

/-- Paper `eq:crushing` on `closure D ∩ {h < 0}`, with `ς̂_G(0)` in place of `ς̂_G`, in a chart based at a point
of `D_c`. -/
lemma RefStep.crushing_bdry (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hξ₀ : ξ₀ ∈ Ds)
    (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hδ' : P.δ ≤ T.δtg P.toTableConst P.b)
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hDs : Ds = T.Dc ℓ.toStdGraph i z) {F : E2 → E2}
    (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F) {x : E2} (hx : x ∈ T.starCl ℓ.toStdGraph t i z Ds) {u : E2}
    (hu : ‖u‖ = 1) :
    ‖fderiv ℝ F x u‖ / |(fderiv ℝ F x).det| ≤
      P.νe P.a * |⟪u, T.normal₀ ℓ.toStdGraph i z⟫| + (T.thetaD ℓ.toStdGraph i z +
        T.Ccr P.toTableConst P.a P.b * (T.Ccos P.toTableConst P.b * √P.δ)) := by
  refine hF.norm_ratio_le h.st hx fun y hy => ?_
  have k1 := (((Table.crushing h.st.const h.st.gen hδ h.st.step h.st.star hξ₀ h.rot).2.2 y hy u hu).2 hN
    (hDs ▸ hy)).2
  have k2 := (nearPt h.st.const h.st.gen h.st.small₀ hδ' h.st.step hN (hDs ▸ hy)).cos_le
  have k3 := mul_le_mul_of_nonneg_left k2 (T.Ccr_nonneg (c := P.toTableConst) P.a_pos P.b_pos)
  have k4 := norm_sub_normal₀_le (T := T) (i := i) (z := z) ℓ.toStdGraph (h.st.subset hy)
  have k5 : |⟪u, T.unitNormal ℓ.toStdGraph i z y⟫| ≤ |⟪u, T.normal₀ ℓ.toStdGraph i z⟫| +
      T.thetaD ℓ.toStdGraph i z := by
    have e : ⟪u, T.unitNormal ℓ.toStdGraph i z y⟫ = ⟪u, T.normal₀ ℓ.toStdGraph i z⟫ +
        ⟪u, T.unitNormal ℓ.toStdGraph i z y - T.normal₀ ℓ.toStdGraph i z⟫ := by
      rw [inner_sub_right]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu, one_mul]; exact k4
  have k6 := T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph
  have k7 := mul_le_mul_of_nonneg_left k5 (P.νe_pos P.a_pos).le
  have k8 := mul_le_of_le_one_left k6 (P.νe_lt_one P.a_pos).le
  linarith

lemma RefStep.Cal_nonneg (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δtg P.toTableConst P.b)
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hDs : Ds = T.Dc ℓ.toStdGraph i z) {ξd : E2} (hξd : ξd ∈ Ds) :
    0 ≤ T.Cal P.toTableConst P.b (T.Cref P.toTableConst P.b) := by
  have hc := (nearPt h.st.const h.st.gen h.st.small₀ hδ h.st.step hN (hDs ▸ hξd)).cos_pos
  have := h.aligned_point hδ hN hDs hξd hξd (norm_dirU 0)
  exact nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans this) (by linarith [P.δ_pos])

/-- The bound for `T_U⁻¹ v_U` in the proof of Paper `lem:old-boundary` (first bound), on `closure D ∩ {h < 0}`. -/
lemma RefStep.aligned_bdry (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hδ : P.δ ≤ T.δtg P.toTableConst P.b)
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hDs : Ds = T.Dc ℓ.toStdGraph i z) {ξd : E2} (hξd : ξd ∈ Ds)
    {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F) {x : E2}
    (hx : x ∈ T.starCl ℓ.toStdGraph t i z Ds) {u : E2} (hu : ‖u‖ = 1) :
    |⟪fderiv ℝ F x u, rot90 (T.uStr ℓ.toStdGraph i z R ξd)⟫| / |(fderiv ℝ F x).det| ≤
      T.Cal P.toTableConst P.b (T.Cref P.toTableConst P.b) *
        (T.Ccos P.toTableConst P.b * √P.δ + P.δ) := by
  have hC := h.Cal_nonneg hδ hN hDs hξd
  refine hF.ratio_le h.st hx (g := fun _ => T.Cal P.toTableConst P.b (T.Cref P.toTableConst P.b) *
        (T.Ccos P.toTableConst P.b * √P.δ + P.δ)) continuousAt_const fun y hy => ?_
  refine (h.aligned_point hδ hN hDs hξd hy hu).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have k2 := (nearPt h.st.const h.st.gen h.st.small₀ hδ h.st.step hN (hDs ▸ hy)).cos_le
  linarith

/-! ## The sum over the children -/

/-- The error in Paper `lem:old-boundary` (first bound): `K = Λ`, `θ` bounds `θ_δ`. -/
def errC (T : Table) (P : Params) (K θ : ℝ) : ℝ :=
  θ + T.Ccr P.toTableConst P.a P.b * (T.Ccos P.toTableConst P.b * √P.δ) +
    K * (T.Cal P.toTableConst P.b (T.Cref P.toTableConst P.b) * (T.Ccos P.toTableConst P.b * √P.δ + P.δ))

/-- The first bound of Paper `lem:old-boundary`, with explicit errors; `v_U` is the stretched direction in the chart
of the child. -/
theorem SideStep.old_colliding_sum (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hDs : Ds = T.Dc ℓ.toStdGraph i z)
    (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hδ' : P.δ ≤ T.δtg P.toTableConst P.b) {u' : E2} (hu' : ‖u'‖ = 1)
    (hu'n : ⟪T.normal₀ ℓ.toStdGraph i z, u'⟫ = 0) {e : ℝ}
    (he : T.errC P w.Λ (T.thetaD ℓ.toStdGraph i z) ≤ e)
    {V : components 𝒮 → Set E2} (hV : ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : components 𝒮 → E2 → E2} (hF : ∀ U, T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) (F U)) :
    ∃ v : components 𝒮 → E2, (∀ U, ‖v U‖ = 1) ∧
      ∑' U, (pOld ℓ Ds (V U) (F U) + ENNReal.ofReal w.Λ * pOldDir ℓ Ds (V U) (F U) (v U)) ≤
        ENNReal.ofReal (P.νe P.a * ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) +
          e * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) := by
  classical
  have hg := h.hℓ.isGen
  obtain ⟨K, hK⟩ : ∃ K, K = w.Λ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ w.one_le_Λ
  rw [← hK] at he ⊢
  have hNT := ((types h.ref.st.const hg h.ref.st.small₀ h.ref.st.step).2 hN).1
  have hn₀1 : ‖T.normal₀ ℓ.toStdGraph i z‖ = 1 := (theta_delta h.ref.st.const hg hNT hδ').1
  have hA := isCurve_Ac (T := T) (i := i) (z := z) hg
  have hDo := h.ref.st.isOpen
  have hcl := starCl_Dc h.ref.st hN hDs
  have he0 : 0 ≤ e := by
    obtain ⟨ξd, hξd⟩ : ∃ ξd, ξd ∈ Ds := by
      obtain ⟨ξ, hξ, hc⟩ := hN.1
      refine ⟨ξ, ?_⟩
      rw [hDs, (one_obstacle_b h.ref.st.const hg h.ref.st.small₀ h.ref.st.step hN.1).1]
      exact ⟨hξ, hc⟩
    have hθ := T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph
    have hCal := h.ref.Cal_nonneg hδ' hN hDs hξd
    have hCc := T.Ccos_nonneg (c := P.toTableConst) (b := P.b)
    have hCr := T.Ccr_nonneg (c := P.toTableConst) P.a_pos P.b_pos
    have hδ0 := P.δ_pos
    refine le_trans ?_ he
    rw [errC]; positivity
  -- `∂D_c ∩ {h < 0} ⊂ A^c`
  have hbd : frontier Ds ∩ T.starCl ℓ.toStdGraph t i z Ds ⊆ T.Ac ℓ.toStdGraph i z := by
    rintro x ⟨hx, hx'⟩
    rw [hcl] at hx'
    rw [hDo.frontier_eq] at hx
    refine ⟨?_, hx'.2⟩
    rw [hg.graph.isOpen.frontier_eq]
    exact ⟨hx'.1, fun hD => hx.2 (hDs ▸ ⟨hD, hx'.2⟩)⟩
  obtain ⟨nA, hnA⟩ : ∃ nA, nA = Billiard3D.unitNormal (T.Ac ℓ.toStdGraph i z) := ⟨_, rfl⟩
  have hnA' : IsUnitNormal (T.Ac ℓ.toStdGraph i z) nA := hnA ▸ hA.isUnitNormal
  obtain ⟨f, hf⟩ : ∃ f : E2 → ℝ≥0∞, f = fun x => ENNReal.ofReal (ℓ.ρbar x) *
    ENNReal.ofReal (P.νe P.a * |⟪nA x, u'⟫| + e) := ⟨_, rfl⟩
  -- one child
  have key : ∀ U : components 𝒮, ‖T.uStr ℓ.toStdGraph i z (ch.rot U)
        (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U))‖ = 1 ∧
      pOld ℓ Ds (V U) (F U) + ENNReal.ofReal K * pOldDir ℓ Ds (V U) (F U)
        (T.uStr ℓ.toStdGraph i z (ch.rot U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U))) ≤
      ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] := by
    intro U
    obtain ⟨hξU, hU⟩ := h.child_ref ch U
    obtain ⟨-, v2, -, v4, v5⟩ := h.child_dom U (hV U)
    obtain ⟨u, hu⟩ : ∃ u, u = T.uStr ℓ.toStdGraph i z (ch.rot U)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) := ⟨_, rfl⟩
    have hu1 : ‖u‖ = 1 := hu ▸ (hU.u_const hδ' hN hDs hξU hξU).1
    rw [← hu]
    refine ⟨hu1, ?_⟩
    obtain ⟨nU, hnU⟩ : ∃ nU, nU = Billiard3D.unitNormal (frontier (V U)) := ⟨_, rfl⟩
    have hnU' : IsUnitNormal (frontier (V U)) nU :=
      hnU ▸ isUnitNormal_unitNormal isClosed_frontier.measurableSet v4.curveCovered
    have hσS : frontier (V U) ∩ frontier Ds ⊆ T.starCl ℓ.toStdGraph t i z Ds := fun x hx =>
      v5 (frontier_subset_closure hx.1)
    have hσA : frontier (V U) ∩ frontier Ds ⊆ T.Ac ℓ.toStdGraph i z := fun x hx => hbd ⟨hx.2, hσS hx⟩
    have hσm : MeasurableSet (frontier (V U) ∩ frontier Ds) :=
      isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
    -- the normals of `∂V` and of `A^c`
    have hae := (hnA'.mono hσA).ae_abs_inner_eq hσm (hA.covered.mono hσA)
      (hnU'.mono inter_subset_left)
    have hθ := T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph
    have hCal := hU.Cal_nonneg hδ' hN hDs hξU
    have hCc := T.Ccos_nonneg (c := P.toTableConst) (b := P.b)
    have hCr := T.Ccr_nonneg (c := P.toTableConst) P.a_pos P.b_pos
    have hδ0 := P.δ_pos
    have hν := P.νe_pos P.a_pos
    have hKt : 0 ≤ K * (T.Cal P.toTableConst P.b (T.Cref P.toTableConst P.b) *
        (T.Ccos P.toTableConst P.b * √P.δ + P.δ)) := by positivity
    have hcw : ∀ᵐ x ∂(μH[1] : Measure E2).restrict (frontier (V U) ∩ frontier Ds),
        ENNReal.ofReal (ℓ.ρbar x) * cwt (F U) nU x +
          ENNReal.ofReal K * (ENNReal.ofReal (ℓ.ρbar x) * cwtDir (F U) nU u x) ≤ f x := by
      filter_upwards [hae, ae_restrict_mem hσm] with x hx hxσ
      have k0 : ‖rot90 (nU x)‖ = 1 := (norm_rot90 _).trans (hnU'.norm_eq_one x)
      have k1 := hU.crushing_bdry hξU hδ hδ' hN hDs (hF U) (hσS hxσ) k0
      rw [abs_inner_rot90_eq (hnU'.norm_eq_one x) hn₀1 hu' hu'n, hx u'] at k1
      have k2 := hU.aligned_bdry hδ' hN hDs hξU (hF U) (hσS hxσ) k0
      rw [← hu] at k2
      have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ K)
      rw [mul_left_comm, ← mul_add, hf]
      refine mul_le_mul_right ?_ _
      rw [cwt, cwtDir, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [errC] at he
      linarith
    rw [pOld, pOldDir, ← hnU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (le_lintegral_add _ _).trans (lintegral_mono_ae hcw)
  -- the sum
  have hfA : ∫⁻ x in T.Ac ℓ.toStdGraph i z, f x ∂μH[1] =
      ENNReal.ofReal (P.νe P.a * ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) +
        e * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) := by
    have hν := (P.νe_pos P.a_pos).le
    have hi1 := (hg.integrableOn_dir hA hnA'.measurable hnA'.norm_eq_one u').const_mul (P.νe P.a)
    have hi2 := (hg.integrableOn_ρbar hA).const_mul e
    rw [hA.dirBdryOn_eq hnA' u', StdPair.bdryOn, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi1 hi2]
    refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal (hi1.add hi2) ?_).symm
    · refine setLIntegral_congr_fun hA.measurableSet fun x hx => ?_
      have := (hg.ρbar_pos (hA.subset hx)).le
      simp only [hf, Pi.add_apply]
      rw [← ENNReal.ofReal_mul this]
      congr 1; ring
    · filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
      have := (hg.ρbar_pos (hA.subset hx)).le
      show 0 ≤ P.νe P.a * (ℓ.ρbar x * |⟪nA x, u'⟫|) + e * ℓ.ρbar x
      positivity
  refine ⟨_, fun U => (key U).1, (tsum_le_tsum fun U => (key U).2).trans ?_⟩
  exact ((h.sum_frontier hV f).1.trans (lintegral_mono_set hbd)).trans_eq hfA

/-- The conditions on `δ` for the first bound of Paper `lem:old-boundary`: they hold for `δ ≤ δ₀`, and `δ₀` depends
only on the table, on the parameters other than `δ`, on `K = Λ` and on `ε`. -/
lemma exists_collSmall (T : Table) (P₀ : Params) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ →
      P.δ ≤ T.δcr P.toTableConst P.a P.b ∧ P.δ ≤ T.δtg P.toTableConst P.b ∧
      (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) ≤ 21 / 20 ∧
      ∀ θ ≤ 2 * T.Cn P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ, T.errC P K θ ≤ ε := by
  -- the error tends to zero with `δ`
  let g : ℝ → ℝ := fun d => 2 * T.Cn P₀.toTableConst P₀.b * (1 + P₀.Z) * d ^ P₀.γ +
    T.Ccr P₀.toTableConst P₀.a P₀.b * (T.Ccos P₀.toTableConst P₀.b * √d) +
    K * (T.Cal P₀.toTableConst P₀.b (T.Cref P₀.toTableConst P₀.b) *
      (T.Ccos P₀.toTableConst P₀.b * √d + d))
  have hg : Continuous g := by
    have := Real.continuous_rpow_const P₀.γ_pos.le
    fun_prop
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow P₀.γ_pos.ne']
  have e1 : ∀ᶠ d in 𝓝 (0 : ℝ), g d < ε := (hg.tendsto 0).eventually_lt_const (by rwa [hg0])
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), T.Cp P₀.toTableConst P₀.b ^ 2 * d < 1 / 12 :=
    ((continuous_const_mul (T.Cp P₀.toTableConst P₀.b ^ 2)).tendsto 0).eventually_lt_const (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨min (r / 2) (min (T.δcr P₀.toTableConst P₀.a P₀.b) (T.δtg P₀.toTableConst P₀.b)),
    lt_min (by linarith) (lt_min (T.δcr_pos P₀.a_pos P₀.b_pos) (T.δtg_pos P₀.b_pos)), ?_⟩
  rintro P ⟨q1, q2, q3, q4, q5, -⟩ hδ
  have hδ0 := P.δ_pos
  obtain ⟨b1, b2⟩ := hball (y := P.δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [hδ.trans (min_le_left _ _)])
  have d1 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d2 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  simp only [g, ← q1, ← q2, ← q3, ← q4, ← q5] at b1 b2 d1 d2
  refine ⟨d1, d2, ?_, fun θ hθ => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, y = 1 - T.Cp P.toTableConst P.b ^ 2 * P.δ := ⟨_, rfl⟩
    rw [← hy, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    have h1 : 20 / 21 ≤ √y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  · rw [errC]
    linarith

/-- **Paper `lem:old-boundary`** (part 1 of 2: first bound) Let the step be of type N, `ν = P.νe P.a` and let `u'` be
a unit vector orthogonal to `ς̂_G(0)`. For each `ε > 0` there is `δ₀ > 0`, which depends only on the table, on the
parameters other than `δ`, on `Λ` and on `ε`, such that, if `δ ≤ δ₀`, there is a unit vector `v_U` for each child
`U` that comes from `D_c`, with

`∑_U (P_U^{old} + Λ P_{U,v_U}^{old}) ≤ ν 𝔓_{u'}(A^c) + ε 𝔓(A^c)`. -/
theorem old_boundary_colliding (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒟 : T.CutData P) (𝒮 : Set (Set E2)),
      T.SideStep P ℓ₀ s ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮 →
      ∀ ch : T.Charts ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮, T.TypeN ℓ.toStdGraph P.δ t i z →
      ∀ u' : E2, ‖u'‖ = 1 → ⟪T.normal₀ ℓ.toStdGraph i z, u'⟫ = 0 →
      ∀ V : components 𝒮 → Set E2,
      (∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ (T.Dc ℓ.toStdGraph i z) '' U) →
      ∀ F : components 𝒮 → E2 → E2, (∀ U, T.ChartExt P ℓ t i z (T.Dc ℓ.toStdGraph i z)
        (T.Ups ℓ.toStdGraph t R ξ₀ (T.Dc ℓ.toStdGraph i z) (ch.base U)) (ch.rot U) (F U)) →
      ∃ v : components 𝒮 → E2, (∀ U, ‖v U‖ = 1) ∧
        ∑' U, (pOld ℓ (T.Dc ℓ.toStdGraph i z) (V U) (F U) +
            ENNReal.ofReal w.Λ * pOldDir ℓ (T.Dc ℓ.toStdGraph i z) (V U) (F U) (v U)) ≤
          ENNReal.ofReal (P.νe P.a * ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) +
            ε * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) := by
  obtain ⟨δ₀, hδ₀, hall⟩ := T.exists_collSmall P₀ w.Λ hε
  refine ⟨δ₀, hδ₀, fun P hP hδ ℓ₀ ℓ s t i z ξ₀ R 𝒟 𝒮 h ch hN u' hu' hu'n V hV F hF => ?_⟩
  obtain ⟨d1, d2, -, d4⟩ := hall P hP hδ
  have hNT := ((types h.ref.st.const h.ref.st.gen h.ref.st.small₀ h.ref.st.step).2 hN).1
  exact h.old_colliding_sum ch w hN rfl d1 d2 hu' hu'n
    (d4 _ (theta_delta h.ref.st.const h.ref.st.gen hNT d2).2.2) hV hF

/-- The first bound of Paper `lem:old-boundary`, together with Paper `lem:child-weight`. Let the step be of type N, `ν = P.νe P.a` and let `u'` be a unit vector orthogonal to `ς̂_G(0)`. For each `ε > 0` there is `δ₀ > 0`,
which depends only on the table, on the parameters other than `δ`, on `Λ` and on `ε`, such that, if `δ ≤ δ₀`,
the sum over the children `U` that come from `D_c` satisfies

`∑_U p_U W(ℓ_U) ≤ ν 𝔓_{u'}(A^c) + ε 𝔓(A^c) + (1 + Λ) (21/10) 𝔓(𝒯)`. -/
theorem colliding_side (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒟 : T.CutData P) (𝒮 : Set (Set E2))
      (h : T.SideStep P ℓ₀ s ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮)
      (ch : T.Charts ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮), T.TypeN ℓ.toStdGraph P.δ t i z →
      ∀ u' : E2, ‖u'‖ = 1 → ⟪T.normal₀ ℓ.toStdGraph i z, u'⟫ = 0 →
      (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
        ENNReal.ofReal (P.νe P.a * ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) +
          ε * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) +
        ENNReal.ofReal ((1 + w.Λ) * (21 / 10)) * T.cutW ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮 := by
  obtain ⟨δ₁, hδ₁, hall⟩ := T.exists_collSmall P₀ w.Λ hε
  obtain ⟨δ₂, hδ₂, hold⟩ := T.old_boundary_colliding P₀ w hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ ℓ₀ ℓ s t i z ξ₀ R 𝒟 𝒮 h ch hN u' hu' hu'n => ?_⟩
  obtain ⟨V, hV⟩ : ∃ V : components 𝒮 → Set E2, ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀
    (T.Dc ℓ.toStdGraph i z) '' U := ⟨_, fun _ => rfl⟩
  choose F hF using fun U => (h.child_ref ch U).2.chartStep.exists_ext
  obtain ⟨v, hv, hle⟩ := hold P hP (hδ.trans (min_le_right _ _)) ℓ₀ ℓ s t i z ξ₀ R 𝒟 𝒮 h ch hN u' hu' hu'n
    V hV F hF
  exact (h.W_le ch w hV hF hv (hall P hP (hδ.trans (min_le_left _ _))).2.2.1).trans (add_le_add_left hle _)

end Table

end Billiard3D
