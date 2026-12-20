module

public import Billiard3D.WStep.DirectionsAligned
public import Billiard3D.Steps.TangencyCut

/-!
# The weight of the level curves of `cos φ` (Paper `lem:level-curves`)

Let the step be of type N. For `x > 0` the curve `{cos φ = x} ⊂ D_c` is a level curve of `h`, with `h < 0`
(`Table.levelSet_eq`).

* `Table.lintegral_Strata_le`: the argument of Paper `lem:dir-projection` for the level curve `{h = b}`,
  `b ≤ 0`, in place of `𝒮₀`.
* `Table.ChartStep.crushing`: Paper `eq:crushing` in a chart with any base point, up to a factor 2.
* `Table.level_curves`: Paper `lem:level-curves`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- The threshold for `δ` in Paper `lem:level-curves`: the last term gives `e^{𝔠(2δ)^γ} ≤ 2`. -/
def δlev (T : Table) (P : Params) : ℝ :=
  min (T.δcr P.toTableConst P.a P.b) (min (T.δcut P.toTableConst P.b P.Z P.γ)
    ((Real.log 2 / P.c) ^ (1 / P.γ) / 2))

lemma δlev_pos (T : Table) (P : Params) : 0 < T.δlev P := by
  have h1 := P.c_pos
  have h2 := Real.log_pos one_lt_two
  exact lt_min (T.δcr_pos P.a_pos P.b_pos) (lt_min (T.δcut_pos P.b_pos P.Z_pos.le) (by positivity))

lemma distE_le_two {T : Table} {P : Params} (hδ : P.δ ≤ T.δlev P) : P.distE ≤ 2 := by
  have h1 := P.c_pos
  have h2 := Real.log_pos one_lt_two
  have h3 : 2 * P.δ ≤ (Real.log 2 / P.c) ^ (1 / P.γ) := by
    have := hδ.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have h4 := Real.rpow_le_rpow (by linarith [P.δ_pos]) h3 P.γ_pos.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel P.γ_pos.ne', Real.rpow_one,
    le_div_iff₀ h1] at h4
  rw [Params.distE, ← Real.le_log_iff_exp_le two_pos]
  linarith

variable {T : Table} {i : Fin T.k} {z : Fin 3 → ℤ} {P : Params} {ℓ : StdPair}

/-- For `x > 0`, `{cos φ = x} = {h = -(r x)²}`. -/
lemma levelSet_eq (W : StdGraph) {x : ℝ} (hx : 0 < x) :
    {ξ ∈ W.D | T.cosAt W i z ξ = x} = T.Strata W i z (-(T.radius i * x) ^ 2) := by
  have hr := T.radius_pos i
  ext ξ
  refine and_congr_right fun _ => ?_
  change (T.radius i)⁻¹ * √(-T.hAt W i z ξ) = x ↔ T.hAt W i z ξ = _
  rw [inv_mul_eq_iff_eq_mul₀ hr.ne']
  constructor
  · intro h
    have h1 : 0 < √(-T.hAt W i z ξ) := by rw [h]; positivity
    have h2 := Real.sq_sqrt (Real.sqrt_pos.1 h1).le
    rw [h] at h2; linarith
  · intro h
    rw [h, neg_neg, Real.sqrt_sq (by positivity)]

section Level

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
  (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z) {b : ℝ}

include hℓ in
lemma measurableSet_Strata : MeasurableSet (T.Strata ℓ.toStdGraph i z b) := by
  have h := (continuousOn_hAt_closure (T := T) (i := i) (z := z) hℓ).preimage_isClosed_of_isClosed
    isClosed_closure (isClosed_singleton (x := b))
  have e : T.Strata ℓ.toStdGraph i z b =
      ℓ.D ∩ (closure ℓ.D ∩ T.hAt ℓ.toStdGraph i z ⁻¹' {b}) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, subset_closure hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [e]
  exact hℓ.graph.measurableSet.inter h.measurableSet

include hP hℓ hN in
/-- The unit normal of `{h = b}` is `ς̂_G`. -/
lemma isUnitNormal_Strata (hδ : P.δ ≤ T.δtg P.toTableConst P.b) :
    IsUnitNormal (T.Strata ℓ.toStdGraph i z b) (T.nS ℓ.toStdGraph i z) := by
  classical
  have h0 := isUnitNormal_S₀ hP hℓ hN hδ
  refine IsUnitNormal.of_level (h := T.hAt ℓ.toStdGraph i z) (c := b) h0.measurable h0.norm_eq_one
    (fun x hx => hx.2)
    (fun x hx => (contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hx.1)).differentiableAt one_ne_zero)
    fun x hx w hw => ?_
  rw [nS, piecewise_eq_of_mem _ _ _ hx.1, unitNormal, real_inner_smul_left,
      ← fderiv_hAt_apply hℓ hx.1, hw, mul_zero]

include hP hℓ hN in
/-- The argument of Paper `lem:dir-projection`, with `v = ς̂_G(0)`, for the curve `{h = b}`, `b ≤ 0`: if
`g(x) ≤ E g(y)` on `closure D` then `(1 - θ_δ) ∫_{h = b} g ≤ E ∫_{A^c} g`. -/
lemma lintegral_Strata_le (hδ : P.δ ≤ T.δtg P.toTableConst P.b)
    (hθ : T.thetaD ℓ.toStdGraph i z < 1) (hb0 : b ≤ 0) {g : E2 → ℝ≥0∞} (hg : Measurable g)
    {E : ℝ≥0∞} (hgE : ∀ x ∈ closure ℓ.D, ∀ y ∈ closure ℓ.D, g x ≤ E * g y) (hE : E ≠ ∞) :
    ENNReal.ofReal (1 - T.thetaD ℓ.toStdGraph i z) *
        ∫⁻ x in T.Strata ℓ.toStdGraph i z b, g x ∂μH[1] ≤
      E * ∫⁻ x in T.Ac ℓ.toStdGraph i z, g x ∂μH[1] := by
  classical
  have hcov : CurveCovered (T.Strata ℓ.toStdGraph i z b) :=
    ((singularity hP hℓ hN hδ).2.1.2.2.2 b).curveCovered
  have hm := measurableSet_Strata (T := T) (i := i) (z := z) (b := b) hℓ
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = T.normal₀ ℓ.toStdGraph i z := ⟨_, rfl⟩
  have h1 : ‖n₀‖ = 1 := hn₀ ▸ (theta_delta hP hℓ hN hδ).1
  obtain ⟨v, hv⟩ : ∃ v, v = -n₀ := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_neg, h1]
  have hin : ⟪n₀, v⟫ = -1 := by rw [hv, inner_neg_right, real_inner_self_eq_norm_sq, h1]; norm_num
  have hw1 : ‖rot90 v‖ = 1 := (norm_rot90 v).trans hv1
  have hvw : ⟪v, rot90 v⟫ = 0 := by rw [real_inner_comm, inner_rot90_self]
  have hA := isCurve_Ac (T := T) (i := i) (z := z) hℓ
  have hnS := isUnitNormal_Strata (b := b) hP hℓ hN hδ
  have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; exact zero_ne_one hv1
  have hd : ∀ x ∈ ℓ.D, DifferentiableAt ℝ (T.hAt ℓ.toStdGraph i z) x := fun x hx =>
    (contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hx)).differentiableAt one_ne_zero
  have hts := tsum_line_le (S := T.Strata ℓ.toStdGraph i z b) (A := T.Ac ℓ.toStdGraph i z) (v := v)
    (g := fun x => T.hAt ℓ.toStdGraph i z x - b) hℓ.graph.isOpen hℓ.graph.admissible.isBounded
    hv0 hvw ((continuousOn_hAt_closure (T := T) (i := i) (z := z) hℓ).sub continuousOn_const)
    (fun x hx => (hd x hx).sub_const b)
    (fun x hx => by
      rw [fderiv_sub_const]
      exact fderiv_hAt_neg hP hℓ hN hδ hv1 (by rw [← hn₀, hin]; linarith) hx)
    (fun x hx => ⟨hx.1, sub_eq_zero.2 hx.2⟩) (fun x hx hlt => ⟨hx, by linarith⟩) hgE
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ x in T.Strata ℓ.toStdGraph i z b, ENNReal.ofReal (1 - T.thetaD ℓ.toStdGraph i z) * g x ∂μH[1]
      ≤ ∫⁻ x in T.Strata ℓ.toStdGraph i z b, g x * ‖⟪T.nS ℓ.toStdGraph i z x, v⟫‖ₑ ∂μH[1] := by
          refine setLIntegral_mono' hm fun x hx => ?_
          rw [mul_comm, ← ofReal_norm, Real.norm_eq_abs]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          rw [nS, piecewise_eq_of_mem _ _ _ hx.1]
          have e : |⟪T.unitNormal ℓ.toStdGraph i z x - n₀, v⟫| ≤ T.thetaD ℓ.toStdGraph i z := by
            refine (abs_real_inner_le_norm _ _).trans ?_
            rw [hv1, mul_one, hn₀]
            exact norm_sub_normal₀_le _ hx.1
          rw [inner_sub_left, hin] at e
          have := (abs_le.1 e).2
          rw [le_abs]; right; linarith
    _ = ∫⁻ r, ∑' x : {x | x ∈ T.Strata ℓ.toStdGraph i z b ∧ ⟪x, rot90 v⟫ = r}, g x :=
          hnS.crossing hm hcov hv1 hw1 hvw hg
    _ ≤ ∫⁻ r, E * ∑' x : {x | x ∈ T.Ac ℓ.toStdGraph i z ∧ ⟪x, rot90 v⟫ = r}, g x := lintegral_mono hts
    _ = E * ∫⁻ x in T.Ac ℓ.toStdGraph i z,
          g x * ‖⟪Billiard3D.unitNormal (T.Ac ℓ.toStdGraph i z) x, v⟫‖ₑ ∂μH[1] := by
          rw [lintegral_const_mul' _ _ hE,
            hA.isUnitNormal.crossing hA.measurableSet hA.covered hv1 hw1 hvw hg]
    _ ≤ _ := by
          refine mul_le_mul_right (lintegral_mono fun x => mul_le_of_le_one_right' ?_) _
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [hv1, Billiard3D.norm_unitNormal] using
            norm_inner_le_norm (𝕜 := ℝ) (Billiard3D.unitNormal (T.Ac ℓ.toStdGraph i z) x) v

include hP hℓ hN in
/-- `{h = b}` is a curve of finite length. -/
lemma isCurve_Strata (hδ : P.δ ≤ T.δtg P.toTableConst P.b)
    (hθ : T.thetaD ℓ.toStdGraph i z < 1) (hb0 : b ≤ 0) : ℓ.IsCurve (T.Strata ℓ.toStdGraph i z b) := by
  refine ⟨measurableSet_Strata hℓ, fun x hx => subset_closure hx.1, ?_,
    ((singularity hP hℓ hN hδ).2.1.2.2.2 b).curveCovered⟩
  have key := lintegral_Strata_le hP hℓ hN hδ hθ hb0 (g := fun _ => 1) measurable_const (E := 1)
    (fun _ _ _ _ => by simp) ENNReal.one_ne_top
  rw [setLIntegral_const, setLIntegral_const, one_mul, one_mul, one_mul] at key
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne'] at key
  exact absurd (isCurve_Ac (T := T) (i := i) (z := z) hℓ).length_lt_top (not_lt.2 key)

end Level

/-- `𝔓(Γ)` as a Lebesgue integral. -/
lemma ofReal_bdryOn (h : P.IsGenStdPair ℓ) {Γ : Set E2} (hΓ : ℓ.IsCurve Γ) :
    ENNReal.ofReal (ℓ.bdryOn Γ) = ∫⁻ x in Γ, ENNReal.ofReal (ℓ.ρbar x) ∂μH[1] := by
  rw [StdPair.bdryOn, ofReal_integral_eq_lintegral_ofReal (h.integrableOn_ρbar hΓ)]
  filter_upwards [ae_restrict_mem hΓ.measurableSet] with x hx using (h.ρbar_pos (hΓ.subset hx)).le

/-- `𝔓({h = b}) ≤ ϱ_δ 𝔓(A^c)` for `b ≤ 0`. -/
lemma bdryOn_Strata_le (hP : T.IsConst P.toTableConst) (hℓ : P.IsStdPairOf T ℓ)
    (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hθ : T.thetaD ℓ.toStdGraph i z < 1) {b : ℝ}
    (hb0 : b ≤ 0) : ℓ.bdryOn (T.Strata ℓ.toStdGraph i z b) ≤
      P.rhoD (T.thetaD ℓ.toStdGraph i z) * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) := by
  classical
  have hg := hℓ.isGen
  have hS := isCurve_Strata hP hg hN hδ hθ hb0
  have hA := isCurve_Ac (T := T) (i := i) (z := z) hg
  have hE : 0 ≤ P.distE := zero_le_one.trans P.one_le_distE
  let g : E2 → ℝ≥0∞ := (closure ℓ.D).piecewise (fun x => ENNReal.ofReal (ℓ.ρbar x)) fun _ => 0
  have hgm : Measurable g := ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn hg.continuousOn_ρbar) continuousOn_const
    isClosed_closure.measurableSet
  have hge : ∀ x ∈ closure ℓ.D, g x = ENNReal.ofReal (ℓ.ρbar x) := fun x hx =>
    piecewise_eq_of_mem _ _ _ hx
  have key := lintegral_Strata_le hP hg hN hδ hθ hb0 hgm (E := ENNReal.ofReal P.distE)
    (fun x hx y hy => by
      rw [hge x hx, hge y hy, ← ENNReal.ofReal_mul hE]
      exact ENNReal.ofReal_le_ofReal (hℓ.toIsStdPair.ρbar_le_distE hx hy)) ENNReal.ofReal_ne_top
  rw [setLIntegral_congr_fun hS.measurableSet fun x hx => hge x (hS.subset hx),
    setLIntegral_congr_fun hA.measurableSet fun x hx => hge x (hA.subset hx),
    ← ofReal_bdryOn hg.toIsGenStdPair hS, ← ofReal_bdryOn hg.toIsGenStdPair hA, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul hE,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE (hg.bdryOn_nonneg hA))] at key
  have h5 : 0 < 1 - T.thetaD ℓ.toStdGraph i z := by linarith
  rw [Params.rhoD, mul_assoc, mul_comm _⁻¹, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h5, mul_comm]
  exact key

/-! ## The image of the curve -/

variable {t : ℝ} {Ds : Set E2} {ξ ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {K : ℝ}

/-- Paper `eq:crushing` in a chart with any base point, up to a factor 2: the differentials of `𝓕^u_G` at
`ξ` in two charts are `π U` and `π' U`, with the same `U ⟂ p(t,ξ)`. -/
lemma ChartStep.crushing (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) (hξ : ξ ∈ Ds) {u : E2} (hu : ‖u‖ = 1) :
    ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u‖ / |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ≤
      2 * (P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z ξ⟫| +
        T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z ξ) := by
  have hst := h.st
  obtain ⟨R', hR'⟩ := exists_rot (hst.norm_imVel hξ)
  have hcr := (((Table.crushing hst.const hst.gen hδ hst.step hst.star hξ hR').2.2 ξ hξ u hu).2 hN
    (hDs ▸ hξ)).2
  have hd' := ((Table.crushing hst.const hst.gen hδ hst.step hst.star hξ hR').2.2 ξ hξ u hu).1.1
  obtain ⟨a, ha⟩ : ∃ a, a = P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z ξ⟫| +
        T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  rw [← ha] at hcr ⊢
  have hcol : ∀ ζ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ζ := fun ζ hζ =>
    colPt hst.const hst.gen hst.small₀ hst.step hN.1 (hDs ▸ hζ)
  rw [div_le_iff₀ (abs_pos.2 hd')] at hcr
  have ha0 : 0 ≤ a := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hcr) (abs_pos.2 hd')
  rw [div_le_iff₀ (abs_pos.2 (h.det_ne_zero hξ))]
  refine norm_le_mul_abs_det _ hu fun w => ?_
  have k1 : |⟪rot90 u, w⟫| ≤ a * ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R' ξ) ξ w‖ := by
    have e := abs_inner_map_rot90 (fderiv ℝ (T.Fu ℓ.toStdGraph t R' ξ) ξ) u w
    have e' := abs_real_inner_le_norm (fderiv ℝ (T.Fu ℓ.toStdGraph t R' ξ) ξ u)
      (rot90 (fderiv ℝ (T.Fu ℓ.toStdGraph t R' ξ) ξ w))
    rw [e, norm_rot90] at e'
    refine le_of_mul_le_mul_left (e'.trans ?_) (abs_pos.2 hd')
    exact (mul_le_mul_of_nonneg_right hcr (norm_nonneg _)).trans_eq (by ring)
  have k2 : ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R' ξ) ξ w‖ ≤
      2 * ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ w‖ := by
    obtain ⟨U, y, hU, hy, hUp, hF⟩ := hst.fderiv_col (R := R) (ξ₀ := ξ₀) hcol hξ w
    obtain ⟨U', y', hU', hy', -, hF'⟩ := hst.fderiv_col (R := R') (ξ₀ := ξ) hcol hξ w
    have ey : y = y' := by
      rw [← reflOp_reflOp (hcol ξ hξ).norm_n y, hy, ← hy', reflOp_reflOp (hcol ξ hξ).norm_n]
    have eU : U' = U := by rw [hU, hU', ey]
    have := half_norm_le_proj hUp (hst.norm_imVel hξ) (h.half_le_inner hξ)
    rw [hF, hF', eU]
    have n1 : ‖projE (R'.symm U)‖ ≤ ‖U‖ :=
      (norm_projE_le _).trans_eq (LinearIsometryEquiv.norm_map _ _)
    linarith
  exact k1.trans ((mul_le_mul_of_nonneg_left k2 ha0).trans_eq (by ring))

/-- Paper `eq:curve-weight` in a chart with any base point. -/
theorem curve_weight_star (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) {σ : Set E2}
    (hσ : MeasurableSet σ) (hσD : σ ⊆ Ds) (hσc : CurveCovered σ) {n : E2 → E2}
    (hn : IsUnitNormal σ n) {ρ : E2 → ℝ≥0∞} (hρ : Measurable (σ.indicator ρ)) :
    ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ, ρ (T.Ups ℓ.toStdGraph t R ξ₀ Ds y) *
        ENNReal.ofReal |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) y).det| ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal (‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x (rot90 (n x))‖ /
          |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|) ∂μH[1] := by
  obtain ⟨F, hF⟩ := h.exists_ext
  have hσS := hσD.trans h.st.subset_starCl
  have e : F '' σ = T.Fu ℓ.toStdGraph t R ξ₀ '' σ := image_congr fun x hx => hF.eqOn (hσD hx)
  have hfd : ∀ y ∈ Ds, fderiv ℝ F y = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [h.st.isOpen.mem_nhds hy] with w hw using hF.eqOn hw)
  have k := h.st.curve_weight_of_ext hF.c1 hF.exp hF.det_ne hσ hσS hσc hn hρ
    (Y := T.Ups ℓ.toStdGraph t R ξ₀ Ds)
    (fun x hx => by rw [hF.eqOn (hσD hx)]; exact (h.abs_det_Ups (hσD hx)).1)
  have hm := hF.measurableSet_image hσ hσS
  rw [e] at k hm
  refine Eq.trans (setLIntegral_congr_fun hm ?_) (k.trans (setLIntegral_congr_fun hσ ?_))
  · rintro _ ⟨x, hx, rfl⟩
    have g := h.abs_det_Ups (hσD hx)
    simp only [g.2, g.1, hfd x (hσD hx)]
  · intro x hx
    simp only [hfd x (hσD hx)]

/-- **Paper `lem:level-curves` (partial: in the second inequality the bound `‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}`
on `D_c` is the hypothesis `ChartStep.near`; it is proved for a base point in `D_c`)** (**Paper
`eq:level-curves` (partial: as `lem:level-curves`)**) Let the step be of type N, `ℓ` a standard pair and
`δ ≤ T.δlev P`, a positive threshold that depends only on the table, the cone, `Z`, `γ` and `𝔠`. For each
`x > 0`, `{cos φ = x} ⊂ D_c` is a curve of finite length and

`𝔓({cos φ = x}) ≤ ϱ_δ 𝔓(A^c)`, `𝔓({c = x}) ≤ C x 𝔓(A^c)`, `C = 8 T.Ccr c a b`,

where `c = cos φ∘Υ` on `D'_c = 𝓕^u_G(D_c)` and `𝔓({c = x})` is computed with the density `ρ_1` of the paper
`eq:density1`. -/
theorem level_curves (hℓ : P.IsStdPairOf T ℓ) (hδ : P.δ ≤ T.δlev P)
    (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) {x : ℝ} (hx : 0 < x) :
    0 < T.δlev P ∧ {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} ⊆ T.Dc ℓ.toStdGraph i z ∧
    ℓ.IsCurve {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} ∧
    ℓ.bdryOn {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} ≤
      P.rhoD (T.thetaD ℓ.toStdGraph i z) * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) ∧
    ∫⁻ y in {y ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dc ℓ.toStdGraph i z |
          T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds y) = x},
        ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] ≤
      ENNReal.ofReal (8 * T.Ccr P.toTableConst P.a P.b * x * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) := by
  classical
  have hg := hℓ.isGen
  have hP := h.st.const
  have hδcr := hδ.trans (min_le_left _ _)
  have hδc := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδt := hδc.trans (min_le_left _ _)
  have hNT := ((T.types hP hg h.st.small₀ h.st.step).2 hN).1
  have hθ := thetaD_le_half hP hg hNT hδc
  have hθ1 : T.thetaD ℓ.toStdGraph i z < 1 := by linarith
  have hb0 : -(T.radius i * x) ^ 2 ≤ 0 := neg_nonpos.2 (sq_nonneg _)
  have hbn : -(T.radius i * x) ^ 2 < 0 :=
    neg_lt_zero.2 (pow_pos (mul_pos (T.radius_pos i) hx) 2)
  have hσe := levelSet_eq (T := T) (i := i) (z := z) ℓ.toStdGraph hx
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} := ⟨_, rfl⟩
  rw [← hσd] at hσe ⊢
  have hσDc : σ ⊆ T.Dc ℓ.toStdGraph i z := fun ξ hξ => by
    rw [hσe] at hξ; exact ⟨hξ.1, by rw [hξ.2]; exact hbn⟩
  have hS : ℓ.IsCurve σ := hσe ▸ isCurve_Strata hP hg hNT hδt hθ1 hb0
  have h1 : ℓ.bdryOn σ ≤ P.rhoD (T.thetaD ℓ.toStdGraph i z) * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) :=
    hσe ▸ bdryOn_Strata_le hP hℓ hNT hδt hθ1 hb0
  refine ⟨T.δlev_pos P, hσDc, hS, h1, ?_⟩
  have hσDs : σ ⊆ Ds := hDs ▸ hσDc
  have hA0 := hg.bdryOn_nonneg (isCurve_Ac (T := T) (i := i) (z := z) hg)
  have hC := T.Ccr_nonneg (c := P.toTableConst) P.a_pos P.b_pos
  have hρ4 : P.rhoD (T.thetaD ℓ.toStdGraph i z) ≤ 4 := by
    have k1 := distE_le_two hδ
    have k2 : (1 - T.thetaD ℓ.toStdGraph i z)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have := mul_le_mul k1 k2 (inv_nonneg.2 (by linarith)) zero_le_two
    rw [Params.rhoD]; linarith
  have hn : IsUnitNormal σ (T.nS ℓ.toStdGraph i z) := hσe ▸ isUnitNormal_Strata hP hg hNT hδt
  have hset : {y ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dc ℓ.toStdGraph i z |
      T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds y) = x} =
      T.Fu ℓ.toStdGraph t R ξ₀ '' σ := by
    ext y
    constructor
    · rintro ⟨⟨ξ, hξ, rfl⟩, hy⟩
      rw [(h.abs_det_Ups (hDs ▸ hξ)).1] at hy
      exact ⟨ξ, hσd ▸ ⟨hξ.1, hy⟩, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨mem_image_of_mem _ (hσDc hξ), ?_⟩
      rw [(h.abs_det_Ups (hσDs hξ)).1]
      rw [hσd] at hξ; exact hξ.2
  have hρm : Measurable (σ.indicator fun x => ENNReal.ofReal (ℓ.ρ x)) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
      (hg.continuousOn_ρ.mono (hσDs.trans h.st.subset))) continuousOn_const hS.measurableSet
  have hFm : MeasurableSet (T.Fu ℓ.toStdGraph t R ξ₀ '' σ) :=
    hS.measurableSet.image_of_continuousOn_injOn
      (fun x hx => (h.st.contDiffAt_Fu (hσDs hx)).continuousAt.continuousWithinAt)
      fun a ha b hb e => by
        rw [← (h.abs_det_Ups (hσDs ha)).1, e, (h.abs_det_Ups (hσDs hb)).1]
  rw [hset]
  calc ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ, ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1]
      = ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ,
          ENNReal.ofReal (ℓ.ρ (T.Ups ℓ.toStdGraph t R ξ₀ Ds y)) *
            ENNReal.ofReal |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) y).det| ∂μH[1] := by
        refine setLIntegral_congr_fun hFm ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        have : 0 < ℓ.ρ ξ := hg.ρ_pos ξ (hσDc hξ).1
        simp only [imPair]
        rw [ENNReal.ofReal_mul (by rw [(h.abs_det_Ups (hσDs hξ)).1]; exact this.le)]
    _ = _ := curve_weight_star h hS.measurableSet hσDs hS.covered hn hρm
    _ ≤ ∫⁻ ξ in σ, ENNReal.ofReal (ℓ.ρbar ξ) *
          ENNReal.ofReal (2 * (T.Ccr P.toTableConst P.a P.b * x)) ∂μH[1] := by
        refine setLIntegral_mono' hS.measurableSet fun ξ hξ => ?_
        rw [hg.ρbar_eq (hσDc hξ).1]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        refine (h.crushing hδcr hN hDs (hσDs hξ)
          ((norm_rot90 _).trans (hn.norm_eq_one ξ))).trans_eq ?_
        have e1 : T.cosAt ℓ.toStdGraph i z ξ = x := by rw [hσd] at hξ; exact hξ.2
        rw [e1, nS, piecewise_eq_of_mem _ _ _ (hσDc hξ).1, inner_rot90_self, abs_zero, mul_zero,
          zero_add]
    _ = ENNReal.ofReal (ℓ.bdryOn σ * (2 * (T.Ccr P.toTableConst P.a P.b * x))) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_bdryOn hg.toIsGenStdPair hS,
          ENNReal.ofReal_mul (hg.bdryOn_nonneg hS)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hρ4 hA0))
          (by positivity : 0 ≤ 2 * (T.Ccr P.toTableConst P.a P.b * x))
        linarith

end Table

end Billiard3D
