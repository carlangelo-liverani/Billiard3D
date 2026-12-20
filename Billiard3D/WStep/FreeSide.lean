module

public import Billiard3D.WStep.ChildCuts

/-!
# The side that does not collide, and the steps of type F and T (Paper `lem:old-boundary` (second bound))

* `Table.ChartStep.free_directions_pt`: the pointwise bound behind Paper `lem:free-directions`.
* `Table.SideStep.side_sum`: the sum over the children of one side `D_*` of a step, for every `D_*`.
* `Table.bdryOn_frontier_Dm_le`: `∂D_f ⊂ A^n ∪ 𝒮₀` and the bounds for the functionals of `∂D_f`.
* `Table.missing_side`: the children that come from `D_f`; `Table.FT_side`: the same for types F and T.

With respect to the paper, each child is studied in its own chart, which is a reference chart based at a point of
`D_*`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)} {K : ℝ}

/-! ## Pointwise bounds on `S = starCl` -/

/-- `‖DF t̂‖ / |det DF| ≤ ν` on `S`, in every chart. -/
lemma ChartStep.cwt_le (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) {F n : E2 → E2}
    (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F) {x : E2} (hx : x ∈ T.starCl ℓ.toStdGraph t i z Ds)
    (hn : ‖n x‖ = 1) : cwt F n x ≤ ENNReal.ofReal (P.νe P.a) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have hν := P.νe_pos P.a_pos
  have hu : ‖rot90 (n x)‖ = 1 := (norm_rot90 _).trans hn
  obtain ⟨w, hw⟩ : ∃ w, w = fderiv ℝ F x (rot90 (n x)) := ⟨_, rfl⟩
  rw [← hw]
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero, zero_div]; exact hν.le
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have key := hF.ratio_le h.st (u := rot90 (n x)) (v := ‖w‖⁻¹ • w) (g := fun _ => P.νe P.a) hx
    continuousAt_const fun y hy => by
      have hd := h.det_ne_zero hy
      rw [div_le_iff₀ (abs_pos.2 hd)]
      refine ((abs_real_inner_le_norm _ _).trans_eq ?_).trans
        (norm_le_mul_abs_det (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y) hu (a := P.νe P.a) fun v => ?_)
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne', mul_one]
      · refine ((abs_real_inner_le_norm _ _).trans_eq ?_).trans (h.norm_le_fderiv_Fu hy v)
        rw [norm_rot90, hu, one_mul]
  rwa [← hw, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ hw0.ne',
    abs_of_pos hw0] at key

/-- The pointwise bound in the proof of Paper `lem:free-directions`: for each unit vector `u` there is a unit
vector `v` with `|⟪DF t̂, v^⊥⟫| / |det DF| ≤ ν |⟪n,u⟫| + C (1+Z) δ^γ` on `S`. -/
theorem ChartStep.free_directions_pt (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hne : Ds.Nonempty) {u : E2}
    (hu : ‖u‖ = 1) : 0 ≤ T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ ∧ ∃ v : E2, ‖v‖ = 1 ∧
      ∀ F n, T.ChartExt P ℓ t i z Ds ξ₀ R F → ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ‖n x‖ = 1 →
      cwtDir F n v x ≤
        ENNReal.ofReal (P.νe P.a * |⟪n x, u⟫| + T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ) := by
  obtain ⟨ξ₁, hξ₁⟩ := hne
  obtain ⟨C, hC⟩ : ∃ C, C = T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ (norm_nonneg _).trans (inverse_const h hξ₁ hξ₁).2
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ₁ := ⟨_, rfl⟩
  have hν := P.νe_pos P.a_pos
  have k1 := h.norm_le_fderiv_Fu hξ₁ u
  rw [hu, ← hA₁] at k1
  obtain ⟨N, hN⟩ : ∃ N, N = ‖A₁ u‖ := ⟨_, rfl⟩
  rw [← hN] at k1
  have hN0 : 0 < N := by
    by_contra hc
    have := mul_nonneg hν.le (neg_nonneg.2 (not_lt.1 hc)); linarith
  have hNν : N⁻¹ ≤ P.νe P.a := by rw [inv_le_iff_one_le_mul₀ hN0]; exact k1
  obtain ⟨v, hv⟩ : ∃ v, v = A₁ (N⁻¹ • u) := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := by
    rw [hv, map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hN0, ← hN,
      inv_mul_cancel₀ hN0.ne']
  rw [← hC]
  refine ⟨hC0, v, hv1, fun F n hF x hx hn => ENNReal.ofReal_le_ofReal ?_⟩
  refine hF.ratio_le h.st hx (g := fun _ => P.νe P.a * |⟪n x, u⟫| + C)
    continuousAt_const fun y hy => ?_
  have hd := h.det_ne_zero hy
  obtain ⟨w, hw⟩ := exists_preimage hd v
  have a := h.preimage_sub_le hy hξ₁ (x := w) (x' := N⁻¹ • u) (by rw [hw, hv, hA₁])
  rw [← hA₁, ← hv, hv1, mul_one, ← mul_assoc, ← hC] at a
  have e : |⟪fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y (rot90 (n x)), rot90 v⟫| /
      |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y).det| = |⟪n x, w⟫| := by
    rw [← hw, abs_inner_map_rot90, rot90_rot90, inner_neg_left, abs_neg,
      mul_div_cancel_left₀ _ (abs_ne_zero.2 hd)]
  rw [e, show w = N⁻¹ • u + (w - N⁻¹ • u) by abel, inner_add_right, real_inner_smul_right]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (inv_pos.2 hN0)]
    exact mul_le_mul_of_nonneg_right hNν (abs_nonneg _)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, one_mul]
    exact a

lemma Cinv_nonneg (T : Table) {c : TableConst} {b : ℝ} (hb : 0 < b) : 0 ≤ T.Cinv c b := by
  have h1 := c.τmin_pos
  have h2 : 0 < c.τmax := h1.trans_le c.τmin_le
  have h3 := T.Cp_nonneg (c := c) hb
  have h4 := T.Cgap_nonneg (c := c) hb
  have h5 := T.Cd_nonneg (c := c) hb
  have h6 := T.Ccurv_nonneg (c := c) hb
  unfold Cinv
  positivity

/-! ## The sum over the children of one side -/

/-- `𝔓_u(Γ)` as a Lebesgue integral. -/
lemma ofReal_dirBdryOn' (h : P.IsGenStdPair ℓ) {Γ : Set E2} (hΓ : ℓ.IsCurve Γ) (u : E2) :
    ENNReal.ofReal (ℓ.dirBdryOn u Γ) = ∫⁻ x in Γ, ENNReal.ofReal (ℓ.ρbar x) *
      ENNReal.ofReal |⟪Billiard3D.unitNormal Γ x, u⟫| ∂μH[1] := by
  rw [StdPair.dirBdryOn, ofReal_integral_eq_lintegral_ofReal
    (h.integrableOn_dir hΓ (measurable_unitNormal Γ) (norm_unitNormal Γ) u)]
  · refine setLIntegral_congr_fun hΓ.measurableSet fun x hx => ?_
    simp only [ENNReal.ofReal_mul (h.ρbar_pos (hΓ.subset hx)).le]
  · filter_upwards [ae_restrict_mem hΓ.measurableSet] with x hx using
      mul_nonneg (h.ρbar_pos (hΓ.subset hx)).le (abs_nonneg _)

/-- `∂D_*` is a curve of finite length. -/
lemma SideStep.isCurve_star (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) : ℓ.IsCurve (frontier Ds) :=
  have ha := h.star_dom.1
  ⟨isClosed_frontier.measurableSet, frontier_subset_closure.trans (closure_mono h.ref.st.subset),
    ha.length_lt_top, ha.curveCovered⟩

/-- One child: the boundary functionals of `ℓ_U` in terms of the old boundary `∂V ∩ ∂D_*`, `V = Υ(U)`, and of
the new one, `∂V ∩ D_*`. -/
lemma SideStep.one_child (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) {u : E2} (hu : ‖u‖ = 1) (U : components 𝒮) {V : Set E2}
    (hV : V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) F) {ℓU : StdPair}
    (hℓU : ℓU = (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U) :
    ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (w.pairW ℓU) ≤
      ∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) *
        (ENNReal.ofReal (P.νe P.a) + ENNReal.ofReal w.Λ * ENNReal.ofReal (P.νe P.a *
          |⟪Billiard3D.unitNormal (frontier Ds) x, u⟫| +
            T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ)) ∂μH[1] +
        ENNReal.ofReal (1 + w.Λ) * ∫⁻ x in frontier V ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
          cwt F (Billiard3D.unitNormal (frontier V)) x ∂μH[1] := by
  have hg := h.hℓ.isGen
  obtain ⟨o, hVD, hVc, hVa, hVcl⟩ := h.child_dom U hV
  have hb : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ V := hV ▸ mem_image_of_mem _ (ch.base_mem U)
  have hbD := hVD hb
  obtain ⟨-, ℓ', hs, hℓ'⟩ := children_densities h.hZ h.hc h.hδ h.h₀ h.hr₀ h.hd h.hℓ h.ref h.hS ch U
  rw [← hℓU] at hs
  have r : T.ChartStep P ℓ t i z Ds (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) _ :=
    h.ref.st.chartStep hbD (ch.rot_eq U)
  obtain ⟨hC0, v, hv, hdir⟩ := r.free_directions_pt ⟨_, hbD⟩ hu
  have hs' : (T.childOn t (ch.rot U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) V ℓ).SameOn ℓ' := by
    rw [hV]; rw [hℓU] at hs; exact hs
  have hg' := hℓ'.isGen.toIsGenStdPair
  obtain ⟨w1, w2⟩ := h.ref.st.child_weight hVa hVD hVcl hb (ch.rot_eq U) hF hs' hg'
  have k0 := w.pairW_le_add hg' hv
  have hκ0 : 0 ≤ w.Λ := w.Λ_pos.le
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = w.Λ := ⟨_, rfl⟩
  rw [← hκ] at k0 hκ0 ⊢
  have hfm : MeasurableSet (frontier V) := isClosed_frontier.measurableSet
  have hDo := h.ref.st.isOpen
  -- the two parts of `∂V`
  have split : ∀ f : E2 → ℝ≥0∞, ∫⁻ x in frontier V, f x ∂μH[1] =
      ∫⁻ x in frontier V ∩ frontier Ds, f x ∂μH[1] + ∫⁻ x in frontier V ∩ Ds, f x ∂μH[1] := fun f => by
    rw [← lintegral_union (hfm.inter hDo.measurableSet)]
    · congr 2
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left, union_comm, ← closure_eq_self_union_frontier]
      exact frontier_subset_closure.trans (closure_mono hVD)
    · refine disjoint_left.2 fun x h1 h2 => ?_
      have := h1.2; rw [hDo.frontier_eq] at this; exact this.2 h2.2
  obtain ⟨n, hn⟩ : ∃ n, n = Billiard3D.unitNormal (frontier V) := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = Billiard3D.unitNormal (frontier Ds) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := ⟨_, rfl⟩
  simp only [← hn] at w1 w2
  simp only [← hC] at hC0 hdir
  rw [← hn, ← hn₀, ← hC]
  have hn1 : ∀ x, ‖n x‖ = 1 := fun x => hn ▸ norm_unitNormal _ x
  have hstar := h.star_dom.1
  have hσm : MeasurableSet (frontier V ∩ frontier Ds) := hfm.inter isClosed_frontier.measurableSet
  have hσS : frontier V ∩ frontier Ds ⊆ T.starCl ℓ.toStdGraph t i z Ds := fun x hx =>
    hVcl (frontier_subset_closure hx.1)
  have hae := ((isUnitNormal_unitNormal isClosed_frontier.measurableSet hstar.curveCovered).mono
    (inter_subset_right (s := frontier V))).ae_abs_inner_eq hσm
      (hstar.curveCovered.mono inter_subset_right)
      ((isUnitNormal_unitNormal hfm hVa.curveCovered).mono (inter_subset_left (t := frontier Ds)))
  rw [← hn, ← hn₀] at hae
  -- the old and the new boundary
  obtain ⟨Nw, hNw⟩ : ∃ Nw, Nw = ∫⁻ x in frontier V ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) * cwt F n x ∂μH[1] :=
    ⟨_, rfl⟩
  have b1 : ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal ℓ'.bdry ≤
      ∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) * ENNReal.ofReal (P.νe P.a) ∂μH[1] +
        Nw := by
    rw [w1, split, ← hNw]
    refine add_le_add_left (setLIntegral_mono' hσm fun x hx => ?_) _
    exact mul_le_mul_right (r.cwt_le hF (hσS hx) (hn1 x)) _
  have b2 : ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (ℓ'.dirBdry v) ≤
      ∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) *
        ENNReal.ofReal (P.νe P.a * |⟪n₀ x, u⟫| + C) ∂μH[1] + Nw := by
    rw [w2, split, hNw]
    refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono fun x =>
      mul_le_mul_right (cwtDir_le_cwt hv x) _)
    filter_upwards [hae, ae_restrict_mem hσm] with x hx hxm
    rw [← hx u]
    exact mul_le_mul_right (hdir F n hF x (hσS hxm) (hn1 x)) _
  have hB := hg'.bdry_nonneg
  have hBv := hg'.dirBdry_nonneg v
  rw [← hs.pairW_eq w]
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (ℓ.ρbar x) * ENNReal.ofReal (P.νe P.a))
      (μH[1].restrict (frontier V ∩ frontier Ds)) := by
    refine AEMeasurable.mul_const (AEMeasurable.ennreal_ofReal ?_) _
    exact (hg.toIsGenStdPair.integrableOn_ρbar (h.isCurve_star.mono hσm inter_subset_right)).aemeasurable
  calc ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (w.pairW ℓ')
      ≤ ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (ℓ'.bdry + κ * ℓ'.dirBdry v) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal k0) _
    _ = ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal ℓ'.bdry +
          ENNReal.ofReal κ * (ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal (ℓ'.dirBdry v)) := by
        rw [ENNReal.ofReal_add hB (mul_nonneg hκ0 hBv), ENNReal.ofReal_mul hκ0]
        ring
    _ ≤ (∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) *
          ENNReal.ofReal (P.νe P.a) ∂μH[1] + Nw) + ENNReal.ofReal κ *
          (∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) *
            ENNReal.ofReal (P.νe P.a * |⟪n₀ x, u⟫| + C) ∂μH[1] + Nw) := by gcongr
    _ = _ := by
        rw [← hNw, ENNReal.ofReal_add zero_le_one hκ0, ENNReal.ofReal_one]
        have e : ∀ x, ENNReal.ofReal (ℓ.ρbar x) * (ENNReal.ofReal (P.νe P.a) + ENNReal.ofReal κ *
            ENNReal.ofReal (P.νe P.a * |⟪n₀ x, u⟫| + C)) = ENNReal.ofReal (ℓ.ρbar x) *
            ENNReal.ofReal (P.νe P.a) + ENNReal.ofReal κ * (ENNReal.ofReal (ℓ.ρbar x) *
            ENNReal.ofReal (P.νe P.a * |⟪n₀ x, u⟫| + C)) := fun x => by ring
        simp only [e]
        rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring

/-- The integral of the old boundary. -/
lemma SideStep.lintegral_old (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) {κ C : ℝ} (hκ0 : 0 ≤ κ)
    (hC0 : 0 ≤ C) (u : E2) : ∫⁻ x in frontier Ds ∩ T.starCl ℓ.toStdGraph t i z Ds,
      (fun x => ENNReal.ofReal (ℓ.ρbar x) * (ENNReal.ofReal (P.νe P.a) + ENNReal.ofReal κ *
        ENNReal.ofReal (P.νe P.a * |⟪Billiard3D.unitNormal (frontier Ds) x, u⟫| + C))) x ∂μH[1] ≤
      ENNReal.ofReal (P.νe P.a * ℓ.bdryOn (frontier Ds) +
        κ * (P.νe P.a * ℓ.dirBdryOn u (frontier Ds) + C * ℓ.bdryOn (frontier Ds))) := by
  have hgs := h.hℓ.isGen.toIsGenStdPair
  have hν := P.νe_pos P.a_pos
  have hB := h.isCurve_star
  have hB0 := hgs.bdryOn_nonneg hB
  have hBu := hgs.dirBdryOn_nonneg hB u
  refine (lintegral_mono_set inter_subset_left).trans_eq ?_
  have o1 := ofReal_bdryOn hgs hB
  have o2 := ofReal_dirBdryOn' hgs hB (u := u)
  have m1 : AEMeasurable (fun x => ENNReal.ofReal (ℓ.ρbar x)) (μH[1].restrict (frontier Ds)) :=
    (hgs.integrableOn_ρbar hB).aemeasurable.ennreal_ofReal
  have hnm := measurable_unitNormal (frontier Ds)
  obtain ⟨n, hn⟩ : ∃ n, n = Billiard3D.unitNormal (frontier Ds) := ⟨_, rfl⟩
  rw [← hn] at o2 hnm ⊢
  obtain ⟨g, hg⟩ : ∃ g : E2 → ℝ≥0∞, g = fun x => ENNReal.ofReal |⟪n x, u⟫| := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : E2 → ℝ≥0∞, r = fun x => ENNReal.ofReal (ℓ.ρbar x) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (continuous_abs.measurable.comp (hnm.inner_const (c := u))).ennreal_ofReal
  have e : ∀ x, ENNReal.ofReal (ℓ.ρbar x) * (ENNReal.ofReal (P.νe P.a) + ENNReal.ofReal κ *
      ENNReal.ofReal (P.νe P.a * |⟪n x, u⟫| + C)) = ENNReal.ofReal (P.νe P.a) * r x +
      ENNReal.ofReal κ * (ENNReal.ofReal (P.νe P.a) * (r x * g x) + ENNReal.ofReal C * r x) := fun x => by
    rw [hg, hr, ENNReal.ofReal_add (mul_nonneg hν.le (abs_nonneg _)) hC0, ENNReal.ofReal_mul hν.le]
    ring
  rw [← hr] at m1
  have m2 : AEMeasurable (fun x => r x * g x) (μH[1].restrict (frontier Ds)) := m1.mul hgm.aemeasurable
  have o1' : ENNReal.ofReal (ℓ.bdryOn (frontier Ds)) = ∫⁻ x in frontier Ds, r x ∂μH[1] := by rw [o1, hr]
  have o2' : ENNReal.ofReal (ℓ.dirBdryOn u (frontier Ds)) = ∫⁻ x in frontier Ds, r x * g x ∂μH[1] := by
    rw [o2, hr, hg]
  simp only [e]
  rw [lintegral_add_left' (m1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (m2.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← o1', ← o2', ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hκ0, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hν.le, ENNReal.ofReal_mul hν.le, ENNReal.ofReal_mul hC0]

/-- The sum over the children that come from `D_*`, with `C = C_inv (1+Z) δ^γ` and `u` a unit vector: Paper
`lem:child-weight` with `v_U` the vector of Paper `lem:free-directions`, in the chart of `U`:

`∑_U p_U W(ℓ_U) ≤ ν 𝔓(∂D_*) + Λ (ν 𝔓_u(∂D_*) + C 𝔓(∂D_*)) + (1+Λ) 2 (1 - C_p² δ)^{-1/2} 𝔓(𝒯)`. -/
theorem SideStep.side_sum (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) {u : E2} (hu : ‖u‖ = 1) {C : ℝ}
    (hC : C = T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ) :
    (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
      ENNReal.ofReal (P.νe P.a * ℓ.bdryOn (frontier Ds) +
        w.Λ * (P.νe P.a * ℓ.dirBdryOn u (frontier Ds) + C * ℓ.bdryOn (frontier Ds))) +
      ENNReal.ofReal ((1 + w.Λ) * (2 * (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ))) *
        T.cutW ℓ t Ds ξ₀ R 𝒮 := by
  have hg := h.hℓ.isGen
  have hgs := hg.toIsGenStdPair
  have hδ1 := h.hδ.trans (min_le_left _ _)
  have hν := P.νe_pos P.a_pos
  have hκ0 : 0 ≤ w.Λ := w.Λ_pos.le
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (T.Cinv_nonneg P.b_pos) (by linarith [P.Z_pos]))
      (Real.rpow_nonneg P.δ_pos.le _)
  obtain ⟨V, hV⟩ : ∃ V : components 𝒮 → Set E2, ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U :=
    ⟨_, fun _ => rfl⟩
  have hbD : ∀ U : components 𝒮, T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ Ds := fun U =>
    (h.child_dom U rfl).2.1 (mem_image_of_mem _ (ch.base_mem U))
  choose F hF using fun U : components 𝒮 => (h.ref.st.chartStep (hbD U) (ch.rot_eq U)).exists_ext
  obtain ⟨f, hf⟩ : ∃ f : E2 → ℝ≥0∞, f = fun x => ENNReal.ofReal (ℓ.ρbar x) *
      (ENNReal.ofReal (P.νe P.a) + ENNReal.ofReal w.Λ * ENNReal.ofReal (P.νe P.a *
        |⟪Billiard3D.unitNormal (frontier Ds) x, u⟫| + C)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    have h1 := T.small_gr P.δ_pos h.ref.st.small
    have h2 := P.νs_pos P.a_pos
    rw [hq]; exact mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _)
  have s1 := (h.sum_frontier hV f).1
  have s2 := h.sum_new ch hV hF
  rw [← hq] at s2 ⊢
  have hB := h.isCurve_star
  have hB0 := hgs.bdryOn_nonneg hB
  have hBu := hgs.dirBdryOn_nonneg hB u
  have hint := hf ▸ h.lintegral_old hκ0 hC0 u
  have hW : (sideColl h.ref hδ1 h.hS ch).W w = ∑' U : components 𝒮, ENNReal.ofReal (massOn ℓ (V U)) *
      ENNReal.ofReal (w.pairW ((sideColl h.ref hδ1 h.hS ch).pair U)) := by
    simp only [hV]; rfl
  rw [hW]
  refine (tsum_le_tsum fun U => h.one_child ch w hu U (hV U) (hF U) rfl).trans ?_
  rw [← hC, ← hf, tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_mul w.one_add_Λ_pos.le, mul_assoc]
  exact add_le_add (s1.trans hint) (mul_le_mul_right s2 _)

/-! ## The threshold for `δ` -/

/-- `x_δ = 2 C_n (1+Z) δ^γ`, the bound for `θ_δ` of Paper `eq:theta-delta`. -/
def xFree (T : Table) (P : Params) : ℝ := 2 * T.Cn P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ

/-- The conditions on `δ` for the side that does not collide and for types F, T. The last one says that the
error `o(1) 𝔓(ℓ)` of Paper `lem:old-boundary` (second bound) is at most `ε 𝔓(ℓ)`. -/
structure FreeSmall (T : Table) (P : Params) (w : WParams) (ε : ℝ) : Prop where
  cut : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ
  x_le : T.xFree P ≤ 1 / 2
  rho_le : P.rhoD (T.xFree P) ≤ 2
  dist_le : (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) ≤ 21 / 20
  err_le : w.Λ * (T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ) * 3 ≤ ε

/-- The conditions hold for `δ ≤ δ₀`, and `δ₀` depends only on the other parameters. -/
lemma exists_freeSmall (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.FreeSmall P w ε := by
  obtain ⟨c, hc⟩ : ∃ c, c = P₀.toTableConst := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun δ => 2 * T.Cn c P₀.b * (1 + P₀.Z) * δ ^ P₀.γ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun δ => Real.exp (P₀.c * (2 * δ) ^ P₀.γ) * (1 - X δ)⁻¹ := ⟨_, rfl⟩
  have hp : ∀ a : ℝ, Tendsto (fun δ : ℝ => (a * δ) ^ P₀.γ) (𝓝 0) (𝓝 0) := fun a => by
    have := ((continuous_const.mul continuous_id).rpow_const (f := fun δ : ℝ => a * δ) (p := P₀.γ)
      fun _ => .inr P₀.γ_pos.le).tendsto 0
    simpa [Real.zero_rpow P₀.γ_pos.ne'] using this
  have hp1 : Tendsto (fun δ : ℝ => δ ^ P₀.γ) (𝓝 0) (𝓝 0) := by simpa using hp 1
  have tX : Tendsto X (𝓝 0) (𝓝 0) := by rw [hX]; simpa using hp1.const_mul (2 * T.Cn c P₀.b * (1 + P₀.Z))
  have tQ : Tendsto Q (𝓝 0) (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto _).comp ((hp 2).const_mul P₀.c)
    have h2 := (tX.const_sub 1).inv₀ (by norm_num)
    rw [hQ]; simpa using h1.mul h2
  have tD : Tendsto (fun δ : ℝ => (1 - T.Cp c P₀.b ^ 2 * δ) ^ (-(1 / 2) : ℝ)) (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto (fun δ : ℝ => 1 - T.Cp c P₀.b ^ 2 * δ) (𝓝 0) (𝓝 1) := by
      have h0 : Tendsto (fun δ : ℝ => T.Cp c P₀.b ^ 2 * δ) (𝓝 0) (𝓝 (T.Cp c P₀.b ^ 2 * 0)) :=
        tendsto_id.const_mul _
      simpa using h0.const_sub 1
    simpa using h1.rpow_const (p := (-(1 / 2) : ℝ)) (.inl one_ne_zero)
  have tM : Tendsto (fun δ : ℝ => w.Λ * (T.Cinv c P₀.b * (1 + P₀.Z) * δ ^ P₀.γ) * 3) (𝓝 0) (𝓝 0) := by
    simpa using ((hp1.const_mul (T.Cinv c P₀.b * (1 + P₀.Z))).const_mul w.Λ).mul_const 3
  have hall := ((ge_mem_nhds (T.δcut_pos (c := c) (γ := P₀.γ) P₀.b_pos P₀.Z_pos.le)).and
    ((tX.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((tQ.eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
    ((tD.eventually_le_const (by norm_num : (1 : ℝ) < 21 / 20)).and (tM.eventually_le_const hε)))))
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r / 2, by positivity, fun P hP hδ => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hP
  obtain ⟨k1, k2, k3, k4, k5⟩ := hall (y := P.δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos P.δ_pos]; linarith)
  have eX : T.xFree P = X P.δ := by rw [xFree, hX, e1, e3, e4, e5, hc]
  have eQ : P.rhoD (T.xFree P) = Q P.δ := by rw [eX, Params.rhoD, Params.distE, hQ, e5, e6]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e3, e4, e5, ← hc]; exact k1
  · rw [eX]; exact k2
  · rw [eQ]; exact k3
  · rw [e1, e3, ← hc]; exact k4
  · rw [e1, e3, e4, e5, ← hc]; exact k5

/-- **Paper `lem:old-boundary`** (second bound), together with Paper `lem:child-weight` (`eq:child-weight` and `eq:new-weight`): if `𝔓(∂D_*) ≤ A`,
`𝔓_u(∂D_*) ≤ B` and `𝔓(∂D_*) ≤ 3 𝔓(ℓ)`, then the sum over the children that come from `D_*` satisfies
`∑_U p_U W(ℓ_U) ≤ ν (A + Λ B) + ε 𝔓(ℓ) + (1 + Λ) (21/10) 𝔓(𝒯)`. -/
theorem SideStep.side_bound (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) {ε : ℝ} (hδ : T.FreeSmall P w ε) {u : E2} (hu : ‖u‖ = 1) {A B : ℝ}
    (hA : ℓ.bdryOn (frontier Ds) ≤ A) (hB : ℓ.dirBdryOn u (frontier Ds) ≤ B)
    (hA3 : ℓ.bdryOn (frontier Ds) ≤ 3 * ℓ.bdry) :
    (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
      ENNReal.ofReal (P.νe P.a * (A + w.Λ * B) + ε * ℓ.bdry) +
      ENNReal.ofReal ((1 + w.Λ) * (21 / 10)) * T.cutW ℓ t Ds ξ₀ R 𝒮 := by
  have hgs := h.hℓ.isGen.toIsGenStdPair
  refine (h.side_sum ch w hu rfl).trans ?_
  obtain ⟨C, hC⟩ : ∃ C, C = T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := ⟨_, rfl⟩
  have herr := hδ.err_le
  have hq1 := hδ.dist_le
  rw [← hC] at herr ⊢
  have hΛ := w.Λ_pos
  have hν := P.νe_pos P.a_pos
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (T.Cinv_nonneg P.b_pos) (by linarith [P.Z_pos]))
      (Real.rpow_nonneg P.δ_pos.le _)
  gcongr ENNReal.ofReal ?_ + ENNReal.ofReal ?_ * _
  · have j1 := mul_le_mul_of_nonneg_left hA hν.le
    have j2 := mul_le_mul_of_nonneg_left hB (mul_nonneg hΛ.le hν.le)
    have j3 := mul_le_mul_of_nonneg_left hA3 (mul_nonneg hΛ.le hC0)
    have j4 := mul_le_mul_of_nonneg_right herr hgs.bdry_nonneg
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) w.one_add_Λ_pos.le

/-! ## The boundary of `D_f` -/

/-- `∂D_f ⊂ A^n ∪ 𝒮₀`. -/
lemma frontier_Dm_subset (hℓ : P.IsGenStdPairOf T ℓ) (ho : IsOpen (T.Dm ℓ.toStdGraph i z)) :
    frontier (T.Dm ℓ.toStdGraph i z) ⊆ T.An ℓ.toStdGraph i z ∪ T.S₀ ℓ.toStdGraph i z := by
  intro x hx
  rw [ho.frontier_eq] at hx
  have hxD : x ∈ closure ℓ.D := closure_mono (fun _ hy => And.left hy) hx.1
  have hne : NeBot (𝓝[T.Dm ℓ.toStdGraph i z] x) := mem_closure_iff_nhdsWithin_neBot.1 hx.1
  have hc := (continuousOn_hAt_closure (T := T) (i := i) (z := z) hℓ x hxD).mono_left
    (nhdsWithin_mono x (s := T.Dm ℓ.toStdGraph i z) fun _ hy => subset_closure (And.left hy))
  have hev : ∀ᶠ y in 𝓝[T.Dm ℓ.toStdGraph i z] x, 0 ≤ T.hAt ℓ.toStdGraph i z y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_of_lt (And.right hy)
  have hh : 0 ≤ T.hAt ℓ.toStdGraph i z x := ge_of_tendsto hc hev
  by_cases hD : x ∈ ℓ.D
  · exact .inr ⟨hD, le_antisymm (not_lt.1 fun k => hx.2 ⟨hD, k⟩) hh⟩
  · exact .inl ⟨by rw [hℓ.graph.isOpen.frontier_eq]; exact ⟨hxD, hD⟩, hh⟩

/-- `𝔓(∂D_f) ≤ 𝔓(A^n) + 𝔓(𝒮₀)`, and the same for `𝔓_u`. -/
theorem bdryOn_frontier_Dm_le (hP : T.IsConst P.toTableConst) (hℓ : P.IsStdPairOf T ℓ)
    (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)
    (hδ : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ) (hB : ℓ.IsCurve (frontier (T.Dm ℓ.toStdGraph i z)))
    (ho : IsOpen (T.Dm ℓ.toStdGraph i z)) (u₀ : E2) :
    ℓ.bdryOn (frontier (T.Dm ℓ.toStdGraph i z)) ≤
      ℓ.bdryOn (T.An ℓ.toStdGraph i z) + ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ∧
    ℓ.dirBdryOn u₀ (frontier (T.Dm ℓ.toStdGraph i z)) ≤
      ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) := by
  have hg := hℓ.isGen
  have hgs := hg.toIsGenStdPair
  have hS := (dir_projection hP hℓ hN hδ).2.2.1
  have hAn := isCurve_An (T := T) (i := i) (z := z) hg
  have hd : Disjoint (T.An ℓ.toStdGraph i z) (T.S₀ ℓ.toStdGraph i z) := disjoint_left.2 fun x h1 h2 => by
    have := h1.1; rw [hg.graph.isOpen.frontier_eq] at this; exact this.2 h2.1
  have hU : ℓ.IsCurve (T.An ℓ.toStdGraph i z ∪ T.S₀ ℓ.toStdGraph i z) :=
    ⟨hAn.measurableSet.union hS.measurableSet, union_subset hAn.subset hS.subset,
      measure_union_lt_top hAn.length_lt_top hS.length_lt_top, hAn.covered.union hS.covered⟩
  have hsub := frontier_Dm_subset (T := T) (i := i) (z := z) hg ho
  -- monotonicity
  have m1 : ℓ.bdryOn (frontier (T.Dm ℓ.toStdGraph i z)) ≤
      ℓ.bdryOn (T.An ℓ.toStdGraph i z) + ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) := by
    rw [← hgs.bdryOn_union hAn hS hd]
    refine setIntegral_mono_set (hgs.integrableOn_ρbar hU) ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx using (hgs.ρbar_pos (hU.subset hx)).le
  have m2 : ℓ.dirBdryOn u₀ (frontier (T.Dm ℓ.toStdGraph i z)) ≤
      ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) := by
    rw [← hgs.dirBdryOn_union hAn hS hU hd, hB.dirBdryOn_eq (hU.isUnitNormal.mono hsub) u₀]
    refine setIntegral_mono_set (hgs.integrableOn_dir hU (measurable_unitNormal _) (norm_unitNormal _) u₀) ?_
      (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx using
      mul_nonneg (hgs.ρbar_pos (hU.subset hx)).le (abs_nonneg _)
  exact ⟨m1, m2⟩

/-! ## The two estimates -/

/-- `ϱ_δ` is increasing in `θ_δ`. -/
lemma rhoD_mono {θ x : ℝ} (h : θ ≤ x) (hx : x ≤ 1 / 2) : P.rhoD θ ≤ P.rhoD x :=
  mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by linarith [P.one_le_distE])

/-- **Paper `lem:old-boundary`** (second bound) for `D_* = D_f`, together with Paper `lem:child-weight` (`eq:child-weight` and `eq:new-weight`). For all
`Λ` and `ε > 0` there is `δ₀ > 0`, that depends only on the table and on the parameters other than `δ`, such
that, for `δ ≤ δ₀`, in a step of type N the children of `ℓ` that come from `D_f` satisfy, for each unit vector
`u₀`,

`∑_U p_U W(ℓ_U) ≤ ν (𝔓(A^n) + 𝔓(𝒮₀) + Λ (𝔓_{u₀}(A^n) + 𝔓_{u₀}(𝒮₀))) + ε 𝔓(ℓ) + (1 + Λ) (21/10) 𝔓(𝒯)`,

where `𝔓(𝒯)` is the weight of the cuts in `D'_f`. -/
theorem missing_side (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒟 : T.CutData P) (𝒮 : Set (Set E2))
      (h : T.SideStep P ℓ₀ s ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮)
      (ch : T.Charts ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮), T.TypeN ℓ.toStdGraph P.δ t i z →
      ∀ u₀ : E2, ‖u₀‖ = 1 →
      (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
        ENNReal.ofReal (P.νe P.a *
            (ℓ.bdryOn (T.An ℓ.toStdGraph i z) + ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) +
              w.Λ * (ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z))) +
          ε * ℓ.bdry) +
        ENNReal.ofReal ((1 + w.Λ) * (21 / 10)) * T.cutW ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮 := by
  obtain ⟨δ₀, hδ₀, hall⟩ := T.exists_freeSmall P₀ w hε
  refine ⟨δ₀, hδ₀, fun P hP hδ ℓ₀ ℓ s t i z ξ₀ R 𝒟 𝒮 h ch hN u₀ hu₀ => ?_⟩
  have hsm := hall P hP hδ
  have hst := h.ref.st
  have hg := h.hℓ.isGen
  have hgs := hg.toIsGenStdPair
  have hNT := ((types hst.const hg hst.small₀ hst.step).2 hN).1
  have hδ' := hsm.cut.trans (min_le_left _ _)
  have hθx : T.thetaD ℓ.toStdGraph i z ≤ T.xFree P := (theta_delta hst.const hg hNT hδ').2.2
  obtain ⟨t1, t2⟩ := bdryOn_frontier_Dm_le hst.const h.hℓ hNT hsm.cut h.isCurve_star hst.isOpen u₀
  have hρ := rhoD_mono (P := P) hθx hsm.x_le
  have hAn := isCurve_An (T := T) (i := i) (z := z) hg
  have hAc := isCurve_Ac (T := T) (i := i) (z := z) hg
  have a1 := (bdryOn_Ac_add_An (T := T) (i := i) (z := z) hg).1
  have hAc0 := hgs.bdryOn_nonneg hAc
  have hAn0 := hgs.bdryOn_nonneg hAn
  refine h.side_bound ch w hsm hu₀ t1 t2 ?_
  have k := (dir_projection hst.const h.hℓ hNT hsm.cut).2.2.2.2
  have k1 : ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ 2 * ℓ.bdry := by
    refine k.trans (mul_le_mul (hρ.trans hsm.rho_le) ((min_le_left _ _).trans
      ((hgs.dirBdryOn_le hAc (theta_delta hst.const hg hNT hδ').1).trans (by linarith)))
      (le_min (hgs.dirBdryOn_nonneg hAc _) (hgs.dirBdryOn_nonneg hAn _)) zero_le_two)
  linarith

/-- **Paper `lem:old-boundary`** (second bound) for `D_* = D`, together with Paper `lem:child-weight` (`eq:child-weight` and `eq:new-weight`). For
`δ ≤ δ₀`, in a step of type F or T, `W(Φ_t ℓ) ≤ ν W(ℓ) + ε 𝔓(ℓ) + (1 + Λ) (21/10) 𝔓(𝒯)`. -/
theorem FT_side (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒟 : T.CutData P) (𝒮 : Set (Set E2))
      (h : T.SideStep P ℓ₀ s ℓ t i z ℓ.D ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t ℓ.D ξ₀ R 𝒮),
      (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
        ENNReal.ofReal (P.νe P.a * w.pairW ℓ + ε * ℓ.bdry) +
        ENNReal.ofReal ((1 + w.Λ) * (21 / 10)) * T.cutW ℓ t ℓ.D ξ₀ R 𝒮 := by
  obtain ⟨δ₀, hδ₀, hall⟩ := T.exists_freeSmall P₀ w hε
  refine ⟨δ₀, hδ₀, fun P hP hδ ℓ₀ ℓ s t i z ξ₀ R 𝒟 𝒮 h ch => ?_⟩
  have hgs := h.hℓ.isGen.toIsGenStdPair
  obtain ⟨u₀, hu₀, -, hW⟩ := w.exists_pairW_eq hgs
  rw [hW]
  refine h.side_bound ch w (hall P hP hδ) hu₀ (A := ℓ.bdry) (B := ℓ.dirBdry u₀) le_rfl le_rfl ?_
  change ℓ.bdry ≤ _
  linarith [hgs.bdry_nonneg]

end Table

end Billiard3D
