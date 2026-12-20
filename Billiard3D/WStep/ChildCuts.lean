module

public import Billiard3D.WStep.ChildrenDomains
public import Billiard3D.WStep.ChildWeight

/-!
# The new boundary of the children (Paper `lem:child-weight` (`eq:new-weight`))

* `Table.SideStep.sum_new`: the parts of the boundaries of the children that come from the cuts, each
  computed in the chart of its child, weigh together at most `2 (1 - C_p² δ)^{-1/2} 𝔓(𝒯)`.

All is done on `D_*`: the sets `V_U = Υ(U)` are disjoint, so that `∂V_U ∩ D_*` is contained in
`Υ(𝒯) = D_* ∖ ⋃ V_U`, each point of which is in at most two of the `∂V_U`, up to null sets.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- A countable union of sets covered by curves is covered by curves. -/
lemma curveCovered_iUnion {ι : Type*} [Countable ι] {A : ι → Set E2} (h : ∀ j, CurveCovered (A j)) :
    CurveCovered (⋃ j, A j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty]
    exact ⟨fun _ _ => 0, fun _ => ⟨0, LipschitzWith.const 0⟩, empty_subset _⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    rw [← he.iUnion_comp]
    exact CurveCovered.iUnion fun k => h (e k)

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-- The factor `cwt` does not depend on the orientation of the normal. -/
lemma cwt_congr {F : E2 → E2} {n n' : E2 → E2} {x : E2} (h : n' x = n x ∨ n' x = -n x) :
    cwt F n' x = cwt F n x := by
  rcases h with e | e
  · rw [cwt, cwt, e]
  · rw [cwt, cwt, e, rot90_neg, map_neg, norm_neg]

/-- The new boundary of all the children is paid by twice the cuts. -/
theorem SideStep.sum_new (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    {V : components 𝒮 → Set E2} (hV : ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : components 𝒮 → E2 → E2} (hF : ∀ U, T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) (F U)) :
    ∑' U, ∫⁻ x in frontier (V U) ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
        cwt (F U) (Billiard3D.unitNormal (frontier (V U))) x ∂μH[1] ≤
      ENNReal.ofReal (2 * (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ)) *
        T.cutW ℓ t Ds ξ₀ R 𝒮 := by
  classical
  have hcs := h.ref.chartStep
  have hst := h.ref.st
  have hDo := hst.isOpen
  have hpc := (pieces_cutting h.ref (h.hδ.trans (min_le_left _ _)) h.hS).2
  have : Countable (components 𝒮) := hpc.2.1.to_subtype
  have hdom := fun U => h.child_dom U (hV U)
  -- the sets `V_U` are pairwise disjoint
  have hdisj : ∀ U U', U ≠ U' → Disjoint (V U) (V U') := fun U U' hne => by
    rw [hV, hV]
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', e⟩
    have h1 := hpc.1.subset U U.2 hζ
    have h2 := hpc.1.subset U' U'.2 hζ'
    have e1 : ζ' = ζ := by rw [← StarStep.Fu_Ups h1, ← StarStep.Fu_Ups h2, e]
    subst e1
    exact disjoint_left.1 (hpc.1.disjoint U.2 U'.2 fun e => hne (Subtype.ext e)) hζ hζ'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (Ds \ ⋃ U, V U) ∩ ⋃ U, frontier (V U) := ⟨_, rfl⟩
  have hσm : MeasurableSet σ := by
    rw [hσ]
    exact (hDo.measurableSet.diff (isOpen_iUnion fun U => (hdom U).1).measurableSet).inter
      (MeasurableSet.iUnion fun U => isClosed_frontier.measurableSet)
  have hσD : σ ⊆ Ds := fun x hx => by rw [hσ] at hx; exact hx.1.1
  have hσc : CurveCovered σ := (curveCovered_iUnion fun U => (hdom U).2.2.2.1.curveCovered).mono (by
    rw [hσ]; exact inter_subset_right)
  have hsub : ∀ U, frontier (V U) ∩ Ds ⊆ σ := fun U x hx => by
    rw [hσ]
    refine ⟨⟨hx.2, fun hm => ?_⟩, mem_iUnion.2 ⟨U, hx.1⟩⟩
    obtain ⟨U', hU'⟩ := mem_iUnion.1 hm
    rcases eq_or_ne U' U with rfl | hne
    · exact (hdom U').1.inter_frontier_eq.subset ⟨hU', hx.1⟩
    · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (frontier_subset_closure hx.1) _ (hdom U').1 hU'
      exact disjoint_left.1 (hdisj U' U hne) hy hy'
  have hn := isUnitNormal_unitNormal hσm hσc
  obtain ⟨n, hnn⟩ : ∃ n, n = Billiard3D.unitNormal σ := ⟨_, rfl⟩
  rw [← hnn] at hn
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    refine Real.rpow_nonneg ?_ _
    linarith [T.small_gr P.δ_pos hst.small, P.νs_pos P.a_pos]
  -- each integrand, in the reference chart
  have hone : ∀ U, ∫⁻ x in frontier (V U) ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
        cwt (F U) (Billiard3D.unitNormal (frontier (V U))) x ∂μH[1] ≤
      ENNReal.ofReal C * ∫⁻ x in frontier (V U) ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
        cwt (T.Fu ℓ.toStdGraph t R ξ₀) n x ∂μH[1] := fun U => by
    have hm : MeasurableSet (frontier (V U) ∩ Ds) :=
      isClosed_frontier.measurableSet.inter hDo.measurableSet
    have hcV := (hdom U).2.2.2.1.curveCovered
    have hnV := isUnitNormal_unitNormal isClosed_frontier.measurableSet hcV
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_iff' hm).2 ?_)
    filter_upwards [(hn.mono (hsub U)).ae_eq_or_eq_neg hm (hcV.mono inter_subset_left)
      (hnV.mono inter_subset_left)] with x hx hxm
    have hb : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ Ds :=
      (hdom U).2.1 (by rw [hV]; exact mem_image_of_mem _ (ch.base_mem U))
    have hfd : fderiv ℝ (F U) x = fderiv ℝ (T.Fu ℓ.toStdGraph t (ch.rot U)
        (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U))) x := Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hDo.mem_nhds hxm.2] with w hw using (hF U).eqOn hw)
    rw [cwt_congr (hx hxm), mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [cwt, cwt, ← ENNReal.ofReal_mul hC0, hfd, hC]
    exact ENNReal.ofReal_le_ofReal (h.ref.chart_compare hb (ch.rot_eq U) hxm.2
      ((norm_rot90 _).trans (hn.norm_eq_one x)))
  -- the sum, on `σ`
  have hsum := (h.sum_frontier hV fun x => ENNReal.ofReal (ℓ.ρbar x) *
    cwt (T.Fu ℓ.toStdGraph t R ξ₀) n x).2
  rw [← hσ] at hsum
  have hρm : Measurable (σ.indicator fun x => ENNReal.ofReal (ℓ.ρ x)) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn
      (hst.gen.continuousOn_ρ.mono (hσD.trans hst.subset))) continuousOn_const hσm
  have hcw := curve_weight_star hcs hσm hσD hσc hn hρm
  have himg : ∫⁻ x in σ, ENNReal.ofReal (ℓ.ρbar x) * cwt (T.Fu ℓ.toStdGraph t R ξ₀) n x ∂μH[1] ≤
      T.cutW ℓ t Ds ξ₀ R 𝒮 := by
    have hFm : MeasurableSet (T.Fu ℓ.toStdGraph t R ξ₀ '' σ) :=
      hσm.image_of_continuousOn_injOn
        (fun x hx => (hst.contDiffAt_Fu (hσD hx)).continuousAt.continuousWithinAt)
        fun a ha b hb e => by
          rw [← (hcs.abs_det_Ups (hσD ha)).1, e, (hcs.abs_det_Ups (hσD hb)).1]
    calc _ = ∫⁻ x in σ, ENNReal.ofReal (ℓ.ρ x) *
          ENNReal.ofReal (‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x (rot90 (n x))‖ /
            |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) x).det|) ∂μH[1] :=
          setLIntegral_congr_fun hσm fun x hx => by
            simp only [cwt]
            rw [hst.gen.ρbar_eq (hst.subset (hσD hx))]
      _ = _ := hcw.symm
      _ = ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' σ,
            ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] := by
          refine setLIntegral_congr_fun hFm ?_
          rintro _ ⟨ξ, hξ, rfl⟩
          have : 0 < ℓ.ρ ξ := hst.gen.ρ_pos ξ (hst.subset (hσD hξ))
          simp only [imPair]
          rw [ENNReal.ofReal_mul (by rw [(hcs.abs_det_Ups (hσD hξ)).1]; exact this.le)]
      _ ≤ _ := by
          refine lintegral_mono_set ?_
          have e : ⋃ U, V U = ⋃ U : components 𝒮, T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U := iUnion_congr hV
          rw [← h.image_cuts, ← e, hσ]
          exact image_mono inter_subset_left
  calc _ ≤ ∑' U, ENNReal.ofReal C * ∫⁻ x in frontier (V U) ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
        cwt (T.Fu ℓ.toStdGraph t R ξ₀) n x ∂μH[1] := tsum_le_tsum hone
    _ ≤ ENNReal.ofReal C * (2 * T.cutW ℓ t Ds ξ₀ R 𝒮) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hsum.trans (mul_le_mul_right himg _)) _
    _ = _ := by
        rw [← hC, mul_comm 2 C, ENNReal.ofReal_mul hC0, ENNReal.ofReal_ofNat, mul_assoc]

/-- **Paper `lem:child-weight`** (The weight of the children.) Let `V_U = Υ(U) ⊂ D_*` and let `F_U` be the extension
of `𝓕^u_G`, in the chart of the child `ℓ_U`, to the closure of `V_U`.
First, `p_U 𝔓(ℓ_U)` and `p_U 𝔓_u(ℓ_U)` are the integrals on `∂V_U` of `ρ` times the two factors of
`eq:curve-weight`, computed with `F_U`.
Second, `∂D_*` is covered at most once by the sets `∂V_U`: for each `f ≥ 0`, `∑_U ∫_{∂V_U ∩ ∂D_*} f ≤ ∫_{∂_*} f`, with
`∂_* = ∂D_* ∩ T.starCl`.
Third, the new boundary `∂V_U ∩ D_*` of all the children weighs at most `2 (1 - C_p² δ)^{-1/2} 𝔓(𝒯_*)`. -/
theorem SideStep.children_weight (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    {V : components 𝒮 → Set E2} (hV : ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : components 𝒮 → E2 → E2} (hF : ∀ U, T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) (F U)) :
    (∀ U, ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
        ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U).bdry =
        ∫⁻ x in frontier (V U), ENNReal.ofReal (ℓ.ρbar x) *
          cwt (F U) (Billiard3D.unitNormal (frontier (V U))) x ∂μH[1] ∧
      ∀ u : E2, ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
        ENNReal.ofReal (((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U).dirBdry u) =
        ∫⁻ x in frontier (V U), ENNReal.ofReal (ℓ.ρbar x) *
          cwtDir (F U) (Billiard3D.unitNormal (frontier (V U))) u x ∂μH[1]) ∧
    (∀ f : E2 → ℝ≥0∞, ∑' U, ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] ≤
      ∫⁻ x in frontier Ds ∩ T.starCl ℓ.toStdGraph t i z Ds, f x ∂μH[1]) ∧
    ∑' U, ∫⁻ x in frontier (V U) ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
        cwt (F U) (Billiard3D.unitNormal (frontier (V U))) x ∂μH[1] ≤
      ENNReal.ofReal (2 * (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ)) *
        T.cutW ℓ t Ds ξ₀ R 𝒮 := by
  refine ⟨fun U => ?_, fun f => (h.sum_frontier hV f).1, h.sum_new ch hV hF⟩
  obtain ⟨-, hVD, -, ha, hcl⟩ := h.child_dom U (hV U)
  obtain ⟨-, ℓ', hs, hℓ'⟩ :=
    children_densities h.hZ h.hc h.hδ h.h₀ h.hr₀ h.hd h.hℓ h.ref h.hS ch U
  have hb : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ V U := by
    rw [hV U]; exact mem_image_of_mem _ (ch.base_mem U)
  have hs' : (T.childOn t (ch.rot U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (V U) ℓ).SameOn ℓ' := by
    rw [hV U]; exact hs
  have k := h.ref.st.child_weight ha hVD hcl hb (ch.rot_eq U) (hF U) hs' hℓ'.isGen.toIsGenStdPair
  have ep : (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U = massOn ℓ (V U) := by
    rw [hV U]; rfl
  rw [ep, ← hs.bdry_eq]
  exact ⟨k.1, fun u => by rw [← hs.dirBdry_eq u]; exact k.2 u⟩

end Table

end Billiard3D
