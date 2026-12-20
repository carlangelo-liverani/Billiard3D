module

public import Billiard3D.WStep.Directions
public import Billiard3D.Steps.CurveWeightBoundary

/-!
# Directional weights and alignment (Paper `sec:aligned`)

Setting: `Table.ChartStep` (`Directions.lean`), a chart based at any `ξ₀` with
`‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_*`. `S = T.starCl ℓ t i z D_*` is the set of the points of
`closure D_*`, with `h < 0` if the points of `D_*` collide (`CurveWeightBoundary.lean`).

* `Table.ChartExt`, `Table.ChartStep.exists_ext`: the extension `F` of `𝓕^u_G` to `S`.
* `Table.curve_weight_dir`, `Table.curve_weight_dir_star`: Paper `eq:curve-weight`.
* `Table.aligned_point`: `|⟪n̂, T⁻¹ u_⋄⟫| ≤ C (cos φ + δ)`, proof of Paper `lem:old-boundary` (first bound).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {K : ℝ}

/-! ## The extension to the boundary -/

/-- `F` extends `𝓕^u_G` from `D_*` to `S = T.starCl ℓ t i z D_*`: it is `𝒞¹` near each point of `S`, with
invertible differential, and it satisfies the bound of Paper `lem:expansion` on `S`. On `S ⊂ closure D_*`,
`F` and `DF` are determined by `𝓕^u_G`. -/
structure ChartExt (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (F : E2 → E2) : Prop where
  eqOn : EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds
  c1 : ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ContDiffAt ℝ 1 F x
  exp : ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ∀ y ∈ T.starCl ℓ.toStdGraph t i z Ds,
    (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖
  det_ne : ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, (fderiv ℝ F x).det ≠ 0

/-- The extension of `𝓕^u_G` to `T.starCl`, that is to `closure D_*`, without the points with `h = 0` if the points
of `D_*` collide: Paper `lem:extension` on all the compact sets `K` at the same time. -/
lemma ChartStep.exists_ext (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) :
    ∃ F, T.ChartExt P ℓ t i z Ds ξ₀ R F := by
  set S := T.starCl ℓ.toStdGraph t i z Ds with hS
  have hν : 0 < (P.νe P.a)⁻¹ := inv_pos.2 (P.νe_pos P.a_pos)
  have hSD : Ds ⊆ S := h.st.subset_starCl
  obtain ⟨Φ, hΦ, hΦ1⟩ := h.st.exists_im_ext (K := S) (fun x hx => hx.1) fun hcb x hx => hx.2 hcb
  obtain ⟨F, hF⟩ : ∃ F : E2 → E2,
    F = fun ξ => projE (R.symm ((Φ ξ).1 - T.imPos ℓ.toStdGraph t ξ₀)) := ⟨_, rfl⟩
  have hFc : ∀ x ∈ S, ContDiffAt ℝ 1 F x := fun x hx => by
    rw [hF]
    exact projE.contDiff.contDiffAt.comp x (R.symm.contDiff.contDiffAt.comp x
      ((hΦ1 x (.inr hx)).self_of_nhds.1.fst.sub contDiffAt_const))
  have hFD : EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds := fun ξ hξ => by
    rw [hF]; simp only [Fu, hΦ ξ hξ, imPos]
  have hNe : ∀ x ∈ S, NeBot (𝓝[Ds] x) := fun x hx => mem_closure_iff_nhdsWithin_neBot.1 hx.1
  have hexp : ∀ x ∈ S, ∀ y ∈ S, (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖ := by
    intro x hx y hy
    have := hNe x hx
    have := hNe y hy
    have c1 : Tendsto F (𝓝[Ds] x) (𝓝 (F x)) :=
      (hFc x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c2 : Tendsto F (𝓝[Ds] y) (𝓝 (F y)) :=
      (hFc y hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c3 : Tendsto (fun p : E2 × E2 => ‖F p.2 - F p.1‖) (𝓝[Ds] x ×ˢ 𝓝[Ds] y)
        (𝓝 ‖F y - F x‖) := ((c2.comp tendsto_snd).sub (c1.comp tendsto_fst)).norm
    have c4 : Tendsto (fun p : E2 × E2 => (P.νe P.a)⁻¹ * ‖p.2 - p.1‖) (𝓝[Ds] x ×ˢ 𝓝[Ds] y)
        (𝓝 ((P.νe P.a)⁻¹ * ‖y - x‖)) :=
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst)).norm.const_mul _
    refine le_of_tendsto_of_tendsto c4 c3 ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin : Ds ∈ 𝓝[Ds] x)
      (self_mem_nhdsWithin : Ds ∈ 𝓝[Ds] y)] with p hp
    rw [hFD hp.1, hFD hp.2]
    exact h.expansion_bound hp.1 hp.2
  refine ⟨F, hFD, hFc, hexp, fun x hx => ?_⟩
  have := hNe x hx
  refine det_ne_zero_of_le hν fun v => ?_
  have c1 := ((hFc x hx).continuousAt_fderiv one_ne_zero).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ds))
  have c2 : Tendsto (fun y => ‖fderiv ℝ F y v‖) (𝓝[Ds] x) (𝓝 ‖fderiv ℝ F x v‖) :=
    ((ContinuousLinearMap.apply ℝ E2 v).continuous.tendsto _ |>.comp c1).norm
  refine ge_of_tendsto c2 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine le_norm_fderiv ((hFc y (hSD hy)).differentiableAt one_ne_zero).hasFDerivAt ?_ v
  filter_upwards [h.st.isOpen.mem_nhds hy] with w hw using hexp y (hSD hy) w (hSD hw)

namespace ChartExt

variable {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F)
include hF

lemma injOn : InjOn F (T.starCl ℓ.toStdGraph t i z Ds) := fun x hx y hy e => by
  have k := hF.exp x hx y hy
  rw [e, sub_self, norm_zero] at k
  have hν : 0 < (P.νe P.a)⁻¹ := inv_pos.2 (P.νe_pos P.a_pos)
  have h0 : ‖y - x‖ ≤ 0 := by
    by_contra hc
    have := mul_pos hν (not_le.1 hc)
    linarith
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

lemma measurableSet_image {σ : Set E2} (hσ : MeasurableSet σ)
    (hσS : σ ⊆ T.starCl ℓ.toStdGraph t i z Ds) : MeasurableSet (F '' σ) :=
  hσ.image_of_continuousOn_injOn
    (fun x hx => (hF.c1 x (hσS hx)).continuousAt.continuousWithinAt) (hF.injOn.mono hσS)

/-- A bound for `|⟪DF t̂, v⟫| / |det DF|` on `D_*` passes to `S`. -/
lemma ratio_le (h : T.StarStep P ℓ t i z Ds) {u v : E2} {g : E2 → ℝ} {x : E2}
    (hx : x ∈ T.starCl ℓ.toStdGraph t i z Ds) (hg : ContinuousAt g x)
    (hle : ∀ y ∈ Ds, |⟪fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y u, v⟫| /
      |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y).det| ≤ g y) :
    |⟪fderiv ℝ F x u, v⟫| / |(fderiv ℝ F x).det| ≤ g x := by
  have hne : NeBot (𝓝[Ds] x) := mem_closure_iff_nhdsWithin_neBot.1 hx.1
  have c1 : Tendsto (fderiv ℝ F) (𝓝[Ds] x) (𝓝 (fderiv ℝ F x)) :=
    ((hF.c1 x hx).continuousAt_fderiv one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun y => |⟪fderiv ℝ F y u, v⟫| / |(fderiv ℝ F y).det|) (𝓝[Ds] x)
      (𝓝 (|⟪fderiv ℝ F x u, v⟫| / |(fderiv ℝ F x).det|)) :=
    ((((ContinuousLinearMap.apply ℝ E2 u).continuous.tendsto _).comp c1).inner
      tendsto_const_nhds).abs.div
      ((ContinuousLinearMap.continuous_det.tendsto _).comp c1).abs (abs_ne_zero.2 (hF.det_ne x hx))
  refine le_of_tendsto_of_tendsto c2 (hg.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hfd : fderiv ℝ F y = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y := Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [h.isOpen.mem_nhds hy] with w hw using hF.eqOn hw)
  rw [hfd]; exact hle y hy

end ChartExt

/-! ## Paper `eq:curve-weight` -/

/-- **Paper `eq:curve-weight` (partial: the bound `‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_*` is the
hypothesis `ChartStep.near`, which gives the extension `F`, `ChartStep.exists_ext`; it is proved for a base
point in `D_*`)** Let `S` be the set of the points of `closure D_*`, with `h < 0` if the points of `D_*`
collide: `closure D ∩ {h < 0}` in type N with `D_* = D_c` (`starCl_Dc`), `closure D_*` if there are no
collisions (`starCl_free`), `closure D` in type T (`starCl_T`). Let `F` be the extension of `𝓕^u_G` to `S`.
For each Borel set `σ ⊂ S` contained in a countable union of Lipschitz curves, with unit normal `n`, hence
unit tangent `t̂ = n^⊥`, each Borel `ρ ≥ 0` on `σ`, each unit normal `n'` of `F(σ)` and the inverse `Y` of
`F`,

`𝔓_u(F(σ)) = ∫_{F(σ)} ρ∘Y |det DY| |⟪n',u⟫| dℋ¹ = ∫_σ ρ |⟪DF t̂, u^⊥⟫| / |det DF| dℋ¹`

for all `u`, with `det DY = (det DF∘Y)⁻¹`. See `curve_weight_dir_star` for `σ ⊂ D_*`, in terms of `𝓕^u_G`
and of the density of Paper `eq:density1`. -/
theorem curve_weight_dir (h : T.StarStep P ℓ t i z Ds) {F : E2 → E2}
    (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F) {σ : Set E2} (hσ : MeasurableSet σ)
    (hσS : σ ⊆ T.starCl ℓ.toStdGraph t i z Ds) (hσc : CurveCovered σ) {n n' : E2 → E2}
    (hn : IsUnitNormal σ n) (hn' : IsUnitNormal (F '' σ) n') {ρ : E2 → ℝ≥0∞}
    (hρ : Measurable (σ.indicator ρ)) {Y : E2 → E2} (hY : ∀ x ∈ σ, Y (F x) = x) (u : E2) :
    ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
        ENNReal.ofReal |⟪n' y, u⟫| ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal (|⟪fderiv ℝ F x (rot90 (n x)), rot90 u⟫| /
        |(fderiv ℝ F x).det|) ∂μH[1] :=
  curve_weight_dir_aux (fun x hx => hF.c1 x (hσS hx)) hσ hσc hn hn' hY (hF.measurableSet_image hσ hσS)
    (fun _ hρ' => h.curve_weight_of_ext hF.c1 hF.exp hF.det_ne hσ hσS hσc hn hρ' hY) hρ u

/-- If the integrand of Paper `eq:curve-weight` is bounded by `ρ g`, then `𝔓_u(F(σ)) ≤ ∫_σ ρ g`. -/
lemma curve_weight_dir_le (h : T.StarStep P ℓ t i z Ds) {F : E2 → E2}
    (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F) {σ : Set E2} (hσ : MeasurableSet σ)
    (hσS : σ ⊆ T.starCl ℓ.toStdGraph t i z Ds) (hσc : CurveCovered σ) {n n' : E2 → E2}
    (hn : IsUnitNormal σ n) (hn' : IsUnitNormal (F '' σ) n') {ρ : E2 → ℝ≥0∞}
    (hρ : Measurable (σ.indicator ρ)) {Y : E2 → E2} (hY : ∀ x ∈ σ, Y (F x) = x) {u : E2}
    {g : E2 → ℝ} (hg : ∀ x ∈ σ, |⟪fderiv ℝ F x (rot90 (n x)), rot90 u⟫| / |(fderiv ℝ F x).det| ≤ g x) :
    ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
        ENNReal.ofReal |⟪n' y, u⟫| ∂μH[1] ≤ ∫⁻ x in σ, ρ x * ENNReal.ofReal (g x) ∂μH[1] := by
  rw [curve_weight_dir h hF hσ hσS hσc hn hn' hρ hY u]
  exact setLIntegral_mono' hσ fun x hx => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hg x hx)) _

/-- `det DΥ = (det D𝓕^u_G)⁻¹`, in this chart. -/
lemma ChartStep.abs_det_Ups (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hξ : ξ ∈ Ds) :
    T.Ups ℓ.toStdGraph t R ξ₀ Ds (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = ξ ∧
    |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ ξ)).det| =
      |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det|⁻¹ := by
  obtain ⟨hinj, -, hY⟩ := inverse_of_expanding h.st.isOpen
    (fun x hx => h.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hx) (inv_pos.2 (P.νe_pos P.a_pos))
    fun x hx y hy => h.expansion_bound hx hy
  have hl : ∀ x ∈ Ds, T.Ups ℓ.toStdGraph t R ξ₀ Ds (T.Fu ℓ.toStdGraph t R ξ₀ x) = x :=
    fun x hx => hinj.leftInvOn_invFunOn hx
  refine ⟨hl ξ hξ, ?_⟩
  have h1 : HasFDerivAt (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (T.Fu ℓ.toStdGraph t R ξ₀ ξ)) (T.Fu ℓ.toStdGraph t R ξ₀ ξ) :=
    ((hY _ (mem_image_of_mem _ hξ)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun x => x) (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (T.Fu ℓ.toStdGraph t R ξ₀ ξ) ∘L fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ) ξ := by
    refine (h1.comp ξ (h.hasFDerivAt_Fu hξ)).congr_of_eventuallyEq ?_
    filter_upwards [h.st.isOpen.mem_nhds hξ] with x hx using (hl x hx).symm
  have h4 := congrArg ContinuousLinearMap.det (h3.unique (hasFDerivAt_id ξ))
  rw [show (ContinuousLinearMap.id ℝ E2).det = 1 from LinearMap.det_id] at h4
  have h5 : (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ ξ)).det *
      (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det = 1 := by
    rw [← h4]; exact (LinearMap.det_comp _ _).symm
  rw [← abs_inv]; congr 1; exact eq_inv_of_mul_eq_one_left h5

/-- Paper `eq:curve-weight` for `σ ⊂ D_*`: the weight on the left is computed with the density
`ρ∘Υ |det DΥ|` of Paper `eq:density1`. -/
theorem curve_weight_dir_star (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) {σ : Set E2}
    (hσ : MeasurableSet σ) (hσD : σ ⊆ Ds) (hσc : CurveCovered σ) {n n' : E2 → E2}
    (hn : IsUnitNormal σ n) (hn' : IsUnitNormal (T.Fu ℓ.toStdGraph t R ξ₀ '' σ) n')
    {ρ : E2 → ℝ≥0∞} (hρ : Measurable (σ.indicator ρ)) (u : E2) :
    ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ, ρ (T.Ups ℓ.toStdGraph t R ξ₀ Ds y) *
        ENNReal.ofReal |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) y).det| *
        ENNReal.ofReal |⟪n' y, u⟫| ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal
        (|⟪fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x (rot90 (n x)), rot90 u⟫| /
          |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|) ∂μH[1] := by
  obtain ⟨F, hF⟩ := h.exists_ext
  have hσS := hσD.trans h.st.subset_starCl
  have e : F '' σ = T.Fu ℓ.toStdGraph t R ξ₀ '' σ := image_congr fun x hx => hF.eqOn (hσD hx)
  have hfd : ∀ y ∈ Ds, fderiv ℝ F y = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [h.st.isOpen.mem_nhds hy] with w hw using hF.eqOn hw)
  have k := curve_weight_dir h.st hF hσ hσS hσc hn (e ▸ hn') hρ
    (Y := T.Ups ℓ.toStdGraph t R ξ₀ Ds)
    (fun x hx => by rw [hF.eqOn (hσD hx)]; exact (h.abs_det_Ups (hσD hx)).1) u
  have hm := hF.measurableSet_image hσ hσS
  rw [e] at k hm
  refine Eq.trans (setLIntegral_congr_fun hm ?_) (k.trans (setLIntegral_congr_fun hσ ?_))
  · rintro _ ⟨x, hx, rfl⟩
    have g := h.abs_det_Ups (hσD hx)
    simp only [g.2, g.1, hfd x (hσD hx)]
  · intro x hx
    simp only [hfd x (hσD hx)]

/-! ## The stretched direction on the colliding side -/

/-- The constant of `aligned_point`; it depends only on the table, on the cone and on `K`. -/
def Cal (T : Table) (c : TableConst) (b K : ℝ) : ℝ := 4 * T.Ckey c b + T.Cu c b K

/-- `‖T(ξ)⁻¹ π η̂₊(ξ)‖ ≤ 2 C_key cos φ(ξ)`, `T(ξ) = D𝓕^u_G(ξ)`. -/
lemma ChartStep.norm_preimage_etaHat_le (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) (hξ : ξ ∈ Ds) {x : E2}
    (hx : fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ x =
      projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ))) :
    ‖x‖ ≤ 2 * T.Ckey P.toTableConst P.b * T.cosAt ℓ.toStdGraph i z ξ := by
  have hcol : ∀ ζ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ζ := fun ζ hζ =>
    colPt h.st.const h.st.gen h.st.small₀ h.st.step hN.1 (hDs ▸ hζ)
  have c1 := hcol ξ hξ
  have g := nearPt h.st.const h.st.gen h.st.small₀ hδ h.st.step hN (hDs ▸ hξ)
  have hW := h.st.gen.graph
  have hα := P.a_pos.le
  obtain ⟨-, -, -, horth⟩ := h.norm_proj_etaHat_add_le hδ hN hDs hξ
  obtain ⟨U, y, hU, hy, hUp, hFU⟩ := h.st.fderiv_col (R := R) (ξ₀ := ξ₀) hcol hξ x
  have hp := h.st.norm_imVel hξ
  have hhalf := h.half_le_inner hξ
  have e1 : U = T.etaHat ℓ.toStdGraph i z ξ := by
    have k := norm_sub_le_of_proj_eq hUp horth hp hhalf hhalf (hFU.symm.trans hx)
    rw [sub_self, norm_zero, mul_zero, zero_mul] at k
    exact sub_eq_zero.1 (norm_le_zero_iff.1 k)
  obtain ⟨-, x2⟩ := c1.curvT_props hα hW
  have hu := isUnit_one_add_smul c1.s_nonneg x2
  have e2 : y = -(‖T.etaAt ℓ.toStdGraph i z ξ‖⁻¹ •
      Ring.inverse (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ)
        (T.etaAt ℓ.toStdGraph i z ξ)) := by
    have k : (1 + (t - T.tauAt ℓ.toStdGraph i z ξ) • T.curvT ℓ.toStdGraph i z ξ) y =
        -(‖T.etaAt ℓ.toStdGraph i z ξ‖⁻¹ • T.etaAt ℓ.toStdGraph i z ξ) := by
      rw [← etaHat, ← e1, hU]; rfl
    rw [← map_smul, ← map_neg, ← k, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu,
      one_apply_eq_self]
  have k1 := key_eta hα hW c1 c1.le_s
  have s0 := g.norm_eta
  have k2 : ‖y‖ ≤ 2 * (T.Ckey P.toTableConst P.b * T.cosAt ℓ.toStdGraph i z ξ) := by
    rw [e2, norm_neg, norm_smul, norm_inv, norm_norm]
    refine mul_le_mul ?_ k1 (norm_nonneg _) zero_le_two
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have k3 := (resolvent_bounds c1.tau_nonneg (hW.B_nonneg' hα c1.mem (ℓ.dpos ξ x))).1
  rw [← hy, norm_reflOp c1.norm_n] at k3
  linarith [ℓ.norm_le_norm_dpos ξ x]

/-- The bound for `T_U⁻¹ v_U` in the proof of Paper `lem:old-boundary` (first bound), by `eq:crushing` and
`eq:u-const`, written with Paper `eq:dual`. In a step of type N, let `u_⋄ = û(ξ_⋄)`,
`ξ_⋄ ∈ D_c`, and `v_⋄ = u_⋄^⊥`. For `δ` small, all `ξ ∈ D_c` and all unit vectors `t̂`,
`|⟪D𝓕^u_G(ξ) t̂, v_⋄⟫| / |det D𝓕^u_G(ξ)| ≤ C (cos φ(ξ) + δ)`, with `C = T.Cal c b K`. -/
theorem aligned_point (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) {ξd : E2} (hξd : ξd ∈ Ds) (hξ : ξ ∈ Ds) {u : E2}
    (hu : ‖u‖ = 1) :
    |⟪fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u, rot90 (T.uStr ℓ.toStdGraph i z R ξd)⟫| /
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ≤
      T.Cal P.toTableConst P.b K * (T.cosAt ℓ.toStdGraph i z ξ + P.δ) := by
  have hd := h.det_ne_zero hξ
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := exists_preimage hd (projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ)))
  obtain ⟨w, hw⟩ := exists_preimage hd
    (T.uStr ℓ.toStdGraph i z R ξd - T.uStr ℓ.toStdGraph i z R ξ)
  have k1 := h.norm_preimage_etaHat_le hδ hN hDs hξ hx
  obtain ⟨-, k2, -, -⟩ := h.norm_proj_etaHat_add_le hδ hN hDs hξ
  have k3 := (u_const h hδ hN hDs hξd hξ).2
  have k4 := h.norm_le_fderiv_Fu hξ w
  rw [hw] at k4
  obtain ⟨s, hs⟩ : ∃ s, s = ‖projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ))‖ := ⟨_, rfl⟩
  rw [← hs] at k2
  have e : fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ (s⁻¹ • x + w) = T.uStr ℓ.toStdGraph i z R ξd := by
    rw [map_add, map_smul, hx, hw, hs, ← uStr]; abel
  have key := abs_inner_div_det_le hd hu (s⁻¹ • x + w)
  rw [e] at key
  refine key.trans ((norm_add_le _ _).trans ?_)
  have s1 : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have s0 : 0 ≤ s⁻¹ := inv_nonneg.2 (by linarith)
  have hc := (nearPt h.st.const h.st.gen h.st.small₀ hδ h.st.step hN (hDs ▸ hξ)).cos_pos
  have hCk : 0 ≤ T.Ckey P.toTableConst P.b :=
    Finset.sum_nonneg fun j _ => keyK_nonneg (inv_pos.2 (T.radius_pos j))
      (by linarith [P.τmin_pos]) (inv_pos.2 P.b_pos).le
  have hCu : 0 ≤ T.Cu P.toTableConst P.b K * P.δ := (norm_nonneg _).trans k3
  have hCu' : 0 ≤ T.Cu P.toTableConst P.b K := nonneg_of_mul_nonneg_left hCu P.δ_pos
  have k5 : ‖s⁻¹ • x‖ ≤ 2 * (2 * T.Ckey P.toTableConst P.b * T.cosAt ℓ.toStdGraph i z ξ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s0]
    exact mul_le_mul s1 k1 (norm_nonneg _) zero_le_two
  have k6 : ‖w‖ ≤ T.Cu P.toTableConst P.b K * P.δ :=
    k4.trans ((mul_le_of_le_one_left (norm_nonneg _) (P.νe_lt_one P.a_pos).le).trans k3)
  have k7 := mul_nonneg hCk P.δ_pos.le
  have k8 := mul_nonneg hCu' hc.le
  rw [Cal]
  nlinarith

end Table

end Billiard3D
