module

public import Billiard3D.WStep.ChildCuts

/-!
# The colliding side (Paper `lem:old-boundary` (first bound), with the new boundary of Paper `lem:child-weight`)

Let the step be of type N and `D_* = D_c`. For each child `U` the boundary functionals of `ℓ_U` are written
on `∂V_U ⊂ closure D_c`, `V_U = Υ(U)`, in the chart of `ℓ_U` (`StarStep.child_weight`), which is based at a
point of `D_c`. A change of chart is needed only for the cuts (`SideStep.sum_new`).

General lemmas, for any side `D_*`:

* `SideStep.child_data`: the chart of the child `U`, the extension `F_U` and the standard pair `ℓ_U`.
* `lintegral_frontier_split`: `∂V = (∂V ∩ ∂D_*) ∪ (∂V ∩ D_*)`.
* `ChartExt.norm_ratio_le`: bounds for `‖DF t̂‖ / |det DF|` pass from `D_*` to its closure.

The colliding side:

* `RefStep.crushing_bdry`, `RefStep.aligned_bdry`: the crushing law and the alignment at the points of `A^c`.
* `SideStep.colliding_sum`: the estimate, with explicit errors.
* `colliding_side`: the sum of `p_U W(ℓ_U)` over the children that come from `D_c`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## General lemmas -/

/-- If `V ⊂ D_*` is open, then `∂V = (∂V ∩ ∂D_*) ∪ (∂V ∩ D_*)`. -/
lemma lintegral_frontier_split {V Ds : Set E2} (hV : V ⊆ Ds) (hD : IsOpen Ds) (f : E2 → ℝ≥0∞) :
    ∫⁻ x in frontier V, f x ∂μH[1] = ∫⁻ x in frontier V ∩ frontier Ds, f x ∂μH[1] +
      ∫⁻ x in frontier V ∩ Ds, f x ∂μH[1] := by
  rw [← lintegral_union (isClosed_frontier.measurableSet.inter hD.measurableSet)]
  · congr 2
    rw [← inter_union_distrib_left, hD.frontier_eq, sdiff_union_self, eq_comm, inter_eq_left]
    exact fun x hx => .inl (closure_mono hV (frontier_subset_closure hx))
  · refine disjoint_left.2 fun x h1 h2 => ?_
    have := h1.2
    rw [hD.frontier_eq] at this
    exact this.2 h2.2

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-- A bound for `‖DF t̂‖ / |det DF|` on `D_*` passes to `S`. -/
lemma ChartExt.norm_ratio_le {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F)
    (h : T.StarStep P ℓ t i z Ds) {u : E2} {g : ℝ} {x : E2} (hx : x ∈ T.starCl ℓ.toStdGraph t i z Ds)
    (hle : ∀ y ∈ Ds, ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y u‖ /
      |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y).det| ≤ g) :
    ‖fderiv ℝ F x u‖ / |(fderiv ℝ F x).det| ≤ g := by
  obtain ⟨q, hq⟩ : ∃ q, q = fderiv ℝ F x u := ⟨_, rfl⟩
  obtain ⟨v, hv1, hv⟩ : ∃ v : E2, ‖v‖ ≤ 1 ∧ |⟪q, v⟫| = ‖q‖ := by
    rcases eq_or_ne q 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have h1 := norm_ne_zero_iff.2 h0
      refine ⟨‖q‖⁻¹ • q, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ h1, abs_norm]
  have := hF.ratio_le h (u := u) (v := v) hx (g := fun _ => g) continuousAt_const fun y hy =>
    (div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv1)) (abs_nonneg _)).trans (hle y hy)
  rwa [← hq, hv, hq] at this

/-- The chart of the child `U`, based at `ξ_U = Υ(ζ_U) ∈ D_*`, is a reference chart. -/
lemma SideStep.child_ref (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (U : components 𝒮) : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ Ds ∧
    T.RefStep P ℓ t i z Ds (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) := by
  have k := (h.child_dom U rfl).2.1 (mem_image_of_mem _ (ch.base_mem U))
  exact ⟨k, h.ref.st, h.ref.small, h.ref.st.subset k, ch.rot_eq U⟩

/-- The weight of the child `U` in `W(Φ_t ℓ)`: the pair `ℓ_U` can be replaced by a standard pair `ℓ'`, whose
boundary functionals are computed on `∂V`, `V = Υ(U)`, in the chart of the child. -/
lemma SideStep.child_data (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) (U : components 𝒮) {V : Set E2} (hV : V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) F) :
    ∃ ℓ', P.IsGenStdPair ℓ' ∧
      w.pairW ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U) = w.pairW ℓ' ∧
      ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
          ENNReal.ofReal ℓ'.bdry =
        ∫⁻ x in frontier V, ENNReal.ofReal (ℓ.ρbar x) *
          cwt F (Billiard3D.unitNormal (frontier V)) x ∂μH[1] ∧
      ∀ u : E2, ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
          ENNReal.ofReal (ℓ'.dirBdry u) =
        ∫⁻ x in frontier V, ENNReal.ofReal (ℓ.ρbar x) *
          cwtDir F (Billiard3D.unitNormal (frontier V)) u x ∂μH[1] := by
  obtain ⟨-, ℓ', hs, hg⟩ := children_densities h.hZ h.hc h.hδ h.h₀ h.hr₀ h.hd h.hℓ h.ref h.hS ch U
  obtain ⟨-, v2, -, v4, v5⟩ := h.child_dom U hV
  subst hV
  have hg' := hg.isGen.toIsGenStdPair
  obtain ⟨k1, k2⟩ := h.ref.st.child_weight v4 v2 v5 (mem_image_of_mem _ (ch.base_mem U))
    (ch.rot_eq U) hF hs hg'
  exact ⟨ℓ', hg', (hs.pairW_eq w).symm, k1, k2⟩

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

/-- The children that come from `D_c`, with explicit errors: Paper `lem:child-weight` (`eq:child-weight`) with `u = v_U`, the
stretched direction in the chart of the child, then Paper `lem:old-boundary` (first bound) for the old boundary and Paper
`lem:child-weight` (`eq:new-weight`) for the new one. -/
theorem SideStep.colliding_sum (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hDs : Ds = T.Dc ℓ.toStdGraph i z)
    (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hδ' : P.δ ≤ T.δtg P.toTableConst P.b)
    (hδ'' : T.Cp P.toTableConst P.b ^ 2 * P.δ ≤ 1 / 12) {u' : E2} (hu' : ‖u'‖ = 1)
    (hu'n : ⟪T.normal₀ ℓ.toStdGraph i z, u'⟫ = 0) {e : ℝ}
    (he : T.errC P w.Λ (T.thetaD ℓ.toStdGraph i z) ≤ e) :
    (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
      ENNReal.ofReal (P.νe P.a * ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) +
        e * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) +
      ENNReal.ofReal ((1 + w.Λ) * (21 / 10)) * T.cutW ℓ t Ds ξ₀ R 𝒮 := by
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
  obtain ⟨V, hV⟩ : ∃ V : components 𝒮 → Set E2, ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U :=
    ⟨_, fun _ => rfl⟩
  choose F hF using fun U => (h.child_ref ch U).2.chartStep.exists_ext
  obtain ⟨f, hf⟩ : ∃ f : E2 → ℝ≥0∞, f = fun x => ENNReal.ofReal (ℓ.ρbar x) *
    ENNReal.ofReal (P.νe P.a * |⟪nA x, u'⟫| + e) := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : components 𝒮 → ℝ≥0∞, N = fun U => ∫⁻ x in frontier (V U) ∩ Ds,
    ENNReal.ofReal (ℓ.ρbar x) * cwt (F U) (Billiard3D.unitNormal (frontier (V U))) x ∂μH[1] := ⟨_, rfl⟩
  -- one child
  have key : ∀ U : components 𝒮,
      ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
        ENNReal.ofReal (w.pairW ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U)) ≤
      ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] + ENNReal.ofReal (1 + K) * N U := by
    intro U
    obtain ⟨hξU, hU⟩ := h.child_ref ch U
    obtain ⟨ℓ', g1, g2, g3, g4⟩ := h.child_data ch w U (hV U) (hF U)
    obtain ⟨-, v2, -, v4, v5⟩ := h.child_dom U (hV U)
    obtain ⟨u, hu⟩ : ∃ u, u = T.uStr ℓ.toStdGraph i z (ch.rot U)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) := ⟨_, rfl⟩
    have hu1 : ‖u‖ = 1 := hu ▸ (hU.u_const hδ' hN hDs hξU hξU).1
    rw [g2]
    generalize ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) = p at g3 g4 ⊢
    obtain ⟨nU, hnU⟩ : ∃ nU, nU = Billiard3D.unitNormal (frontier (V U)) := ⟨_, rfl⟩
    have hnU' : IsUnitNormal (frontier (V U)) nU :=
      hnU ▸ isUnitNormal_unitNormal isClosed_frontier.measurableSet v4.curveCovered
    rw [← hnU] at g3 g4
    have hσS : frontier (V U) ∩ frontier Ds ⊆ T.starCl ℓ.toStdGraph t i z Ds := fun x hx =>
      v5 (frontier_subset_closure hx.1)
    have hσA : frontier (V U) ∩ frontier Ds ⊆ T.Ac ℓ.toStdGraph i z := fun x hx => hbd ⟨hx.2, hσS hx⟩
    have hσm : MeasurableSet (frontier (V U) ∩ frontier Ds) :=
      isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
    -- the normals of `∂V` and of `A^c`
    have hae := (hnA'.mono hσA).ae_abs_inner_eq hσm (hA.covered.mono hσA)
      (hnU'.mono inter_subset_left)
    have hNe : N U = ∫⁻ x in frontier (V U) ∩ Ds,
        ENNReal.ofReal (ℓ.ρbar x) * cwt (F U) nU x ∂μH[1] := by rw [hNd, hnU]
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
    have hO : ∫⁻ x in frontier (V U) ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) * cwt (F U) nU x ∂μH[1] +
        ENNReal.ofReal K * ∫⁻ x in frontier (V U) ∩ frontier Ds,
          ENNReal.ofReal (ℓ.ρbar x) * cwtDir (F U) nU u x ∂μH[1] ≤
        ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (le_lintegral_add _ _).trans (lintegral_mono_ae hcw)
    have hN2 : ∫⁻ x in frontier (V U) ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) * cwtDir (F U) nU u x ∂μH[1] ≤ N U := by
      rw [hNe]
      exact lintegral_mono fun x => mul_le_mul_right (cwtDir_le_cwt hu1 x) _
    have hK0 : 0 ≤ K := by linarith
    calc ENNReal.ofReal p * ENNReal.ofReal (w.pairW ℓ')
        ≤ ENNReal.ofReal p * ENNReal.ofReal ℓ'.bdry +
            ENNReal.ofReal K * (ENNReal.ofReal p * ENNReal.ofReal (ℓ'.dirBdry u)) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul hK0, ← mul_add, ← ENNReal.ofReal_add g1.bdry_nonneg
            (mul_nonneg hK0 (g1.dirBdry_nonneg u)), hK]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (w.pairW_le_add g1 hu1)) _
      _ = (∫⁻ x in frontier (V U) ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) * cwt (F U) nU x ∂μH[1] +
            ENNReal.ofReal K * ∫⁻ x in frontier (V U) ∩ frontier Ds,
              ENNReal.ofReal (ℓ.ρbar x) * cwtDir (F U) nU u x ∂μH[1]) +
          (N U + ENNReal.ofReal K * ∫⁻ x in frontier (V U) ∩ Ds,
              ENNReal.ofReal (ℓ.ρbar x) * cwtDir (F U) nU u x ∂μH[1]) := by
          rw [g3, g4, lintegral_frontier_split v2 hDo, lintegral_frontier_split v2 hDo, ← hNe]
          ring
      _ ≤ ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] + (N U + ENNReal.ofReal K * N U) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one hK0, ENNReal.ofReal_one]; ring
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
  have hsum : ∑' U, N U ≤ _ := hNd ▸ h.sum_new ch hV hF
  have hq : (1 + K) * (2 * (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ)) ≤
      (1 + K) * (21 / 10) := by
    obtain ⟨y, hy⟩ : ∃ y, y = 1 - T.Cp P.toTableConst P.b ^ 2 * P.δ := ⟨_, rfl⟩
    rw [← hy, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    have h1 : 20 / 21 ≤ √y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h2 : (√y)⁻¹ ≤ 21 / 20 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w
      ≤ ∑' U : components 𝒮, (∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] +
          ENNReal.ofReal (1 + K) * N U) := tsum_le_tsum key
    _ = ∑' U : components 𝒮, ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] +
          ENNReal.ofReal (1 + K) * ∑' U, N U := by rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        refine add_le_add (((h.sum_frontier hV f).1.trans (lintegral_mono_set hbd)).trans_eq hfA) ?_
        refine (mul_le_mul_right hsum _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hq) _

/-- **Paper `lem:old-boundary`** (first bound), together with Paper `lem:child-weight` (`eq:child-weight` and `eq:new-weight`). Let the step be of type
N, `ν = P.νe P.a` and let `u'` be a unit vector orthogonal to `ς̂_G(0)`. For each `ε > 0` there is `δ₀ > 0`,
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
  obtain ⟨K, hK⟩ : ∃ K, K = w.Λ := ⟨_, rfl⟩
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
  rintro P ⟨q1, q2, q3, q4, q5, -⟩ hδ ℓ₀ ℓ s t i z ξ₀ R 𝒟 𝒮 h ch hN u' hu' hu'n
  have hδ0 := P.δ_pos
  obtain ⟨b1, b2⟩ := hball (y := P.δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [hδ.trans (min_le_left _ _)])
  have d1 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d2 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  simp only [g, ← q1, ← q2, ← q3, ← q4, ← q5] at b1 b2 d1 d2
  have hNT := ((types h.ref.st.const h.ref.st.gen h.ref.st.small₀ h.ref.st.step).2 hN).1
  have hθ := (theta_delta h.ref.st.const h.ref.st.gen hNT d2).2.2
  refine h.colliding_sum ch w hN rfl d1 d2 b2.le hu' hu'n ?_
  rw [errC, ← hK]
  linarith

end Table

end Billiard3D
