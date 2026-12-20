module

public import Billiard3D.WStep.SideDefs
public import Billiard3D.Steps.CurveWeightBoundary

/-!
# The domains of the children in `D_*` (Paper `sec:pieces`, `lem:child-weight` (the disjoint pieces))

The children of one side `D_*` of a step correspond to the sets `V_U = Υ(U) ⊂ D_*`, `U` a connected
component of a piece of the cutting rule.

* `Table.SideStep.child_dom`: `V_U` is open, connected, admissible and `closure V_U ⊂ T.starCl ℓ t i z D_*`.
* `Table.SideStep.star_dom`: `D_*` is admissible and has no slits.
* `Table.SideStep.sum_frontier`: the sets `∂V_U` cover `∂D_*` at most once and `D_*` at most twice, up to
  `ℋ¹`-null sets (Paper `lem:domains` (c)).
* `Table.SideStep.image_cuts`: the image of `D_* ∖ ⋃ V_U` is the union `J_* ∖ ⋃ 𝒮` of the cuts.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- If almost every point belongs to at most `N` of the sets `A j ⊂ B`, then `∑_j ∫_{A j} f ≤ N ∫_B f`. The
function `f` is arbitrary. -/
lemma tsum_setLIntegral_le {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α} {A : ι → Set α}
    {B : Set α} (hA : ∀ j, MeasurableSet (A j)) (hAB : ∀ j, A j ⊆ B) {N : ℕ}
    (hN : ∀ᵐ x ∂μ, ∀ S : Finset ι, (∀ j ∈ S, x ∈ A j) → S.card ≤ N) (f : α → ℝ≥0∞) :
    ∑' j, ∫⁻ x in A j, f x ∂μ ≤ N * ∫⁻ x in B, f x ∂μ := by
  classical
  have key : Measure.sum (fun j => μ.restrict (A j)) ≤ (N : ℝ≥0∞) • μ.restrict B := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.sum_apply _ hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    have hU : MeasurableSet (s ∩ ⋃ j, A j) := hs.inter (MeasurableSet.iUnion hA)
    calc ∑' j, μ.restrict (A j) s = ∑' j, ∫⁻ x, (s ∩ A j).indicator 1 x ∂μ := by
          refine tsum_congr fun j => ?_
          rw [Measure.restrict_apply hs, lintegral_indicator_one (hs.inter (hA j))]
      _ = ∫⁻ x, ∑' j, (s ∩ A j).indicator 1 x ∂μ :=
          (lintegral_tsum fun j => (measurable_one.indicator (hs.inter (hA j))).aemeasurable).symm
      _ ≤ ∫⁻ x, (s ∩ ⋃ j, A j).indicator (fun _ => (N : ℝ≥0∞)) x ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hN] with x hx
          by_cases hxU : x ∈ s ∩ ⋃ j, A j
          · rw [indicator_of_mem hxU, tsum_eq_iSup_sum]
            refine iSup_le fun S => ?_
            have e : ∀ j, (s ∩ A j).indicator (1 : α → ℝ≥0∞) x = if x ∈ A j then 1 else 0 := fun j => by
              by_cases hj : x ∈ A j
              · rw [indicator_of_mem (show x ∈ s ∩ A j from ⟨hxU.1, hj⟩), ite_eq_left hj]; rfl
              · rw [indicator_of_notMem (show x ∉ s ∩ A j from fun h => hj h.2), ite_eq_right hj]
            simp only [e]
            rw [Finset.sum_boole]
            exact_mod_cast hx _ fun j hj => (Finset.mem_filter.1 hj).2
          · rw [indicator_of_notMem hxU]
            refine (tsum_eq_zero_iff.2 fun j => ?_).le
            exact indicator_of_notMem
              (show x ∉ s ∩ A j from fun h => hxU ⟨h.1, mem_iUnion.2 ⟨j, h.2⟩⟩) _
      _ = N * μ (s ∩ ⋃ j, A j) := lintegral_indicator_const hU _
      _ ≤ N * μ (s ∩ B) := by gcongr; exact iUnion_subset hAB
  calc ∑' j, ∫⁻ x in A j, f x ∂μ = ∫⁻ x, f x ∂(Measure.sum fun j => μ.restrict (A j)) :=
        (lintegral_sum_measure _ _).symm
    _ ≤ ∫⁻ x, f x ∂((N : ℝ≥0∞) • μ.restrict B) := lintegral_mono' key le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-- The sets `V = Υ(U)`, `U` a connected component of a piece: they are open, connected, admissible subsets
of `D_*`, and `h < 0` on `closure V` if the points of `D_*` collide. -/
theorem SideStep.child_dom (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (U : components 𝒮) {V : Set E2}
    (hV : V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) :
    IsOpen V ∧ V ⊆ Ds ∧ IsConnected V ∧ Admissible V ∧ closure V ⊆ T.starCl ℓ.toStdGraph t i z Ds := by
  have hδ1 := h.hδ.trans (min_le_left _ _)
  obtain ⟨o, hVD, hc⟩ := Ups_component h.ref hδ1 h.hS U
  obtain ⟨b, b', n, u, r, hb, hu, hp⟩ := h.hS.Ups_eq_piece h.ref U.2
  obtain ⟨ζ, hζ⟩ := (pieces_cutting h.ref hδ1 h.hS).2.1.nonempty U U.2
  obtain ⟨q1, q2, q3⟩ := hp ζ hζ
  have hgood := piece_props h.ref.st (h.hδ.trans (min_le_right _ _)) hb
    (fun _ hξ => h.ref.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hξ) (inv_pos.2 (P.νe_pos P.a_pos))
    (fun _ hξ _ hξ' => h.ref.expansion_bound hξ hξ') (h.ref.st.isBounded_Fu R ξ₀) hu q1 q2
  rw [← q3, ← hV] at hgood
  rw [← hV] at o hVD hc q3
  have hneg := hb.negOn h.ref.st (V := V) (q3 ▸ piece_subset)
  exact ⟨o, hVD, hc, hgood.2.1, fun x hx => ⟨closure_mono hVD hx, fun hcb => hneg hcb x hx⟩⟩

/-- `D_*` is admissible and has no slits. -/
theorem SideStep.star_dom (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) : Admissible Ds ∧ NoSlits Ds := by
  have hst := h.ref.st
  rcases hst.star with ⟨hN, e⟩ | ⟨-, e⟩
  · obtain ⟨k, em, ec⟩ := blocks_good hst.const hst.gen (h.hδ.trans (min_le_right _ _)) hst.step hN
    rcases e with e | e
    · rw [e, ← ec]; exact ⟨(k _ _).1, (k _ _).2.1⟩
    · rw [e, ← em]; exact ⟨(k _ _).1, (k _ _).2.1⟩
  · rw [e]; exact ⟨hst.gen.graph.admissible, hst.gen.graph.noSlits⟩

/-- The frontiers of the sets `V_U = Υ(U)` cover `∂D_*` at most once and the cuts at most twice. -/
theorem SideStep.sum_frontier (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) {V : components 𝒮 → Set E2}
    (hV : ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) (f : E2 → ℝ≥0∞) :
    ∑' U, ∫⁻ x in frontier (V U) ∩ frontier Ds, f x ∂μH[1] ≤
      ∫⁻ x in frontier Ds ∩ T.starCl ℓ.toStdGraph t i z Ds, f x ∂μH[1] ∧
    ∑' U, ∫⁻ x in frontier (V U) ∩ Ds, f x ∂μH[1] ≤
      2 * ∫⁻ x in (Ds \ ⋃ U, V U) ∩ ⋃ U, frontier (V U), f x ∂μH[1] := by
  classical
  have hc := (pieces_cutting h.ref (h.hδ.trans (min_le_left _ _)) h.hS).2
  have : Countable (components 𝒮) := hc.2.1.to_subtype
  have hd := fun U => h.child_dom U (hV U)
  obtain ⟨ha, hs⟩ := h.star_dom
  have hdisj : Pairwise fun U U' => Disjoint (V U) (V U') := fun U U' hne => by
    show Disjoint (V U) (V U')
    rw [disjoint_left, hV, hV]
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', e⟩
    have e1 : ζ' = ζ := by
      rw [← StarStep.Fu_Ups (hc.1.subset U U.2 hζ), ← StarStep.Fu_Ups (hc.1.subset U' U'.2 hζ'), e]
    subst e1
    exact disjoint_left.1 (hc.1.disjoint U.2 U'.2 fun e => hne (Subtype.ext e)) hζ hζ'
  have key := ae_frontier_le ha hs (fun U => (hd U).2.2.2.1) (fun U => (hd U).2.2.1.isPreconnected)
    (fun U => (hd U).2.1) hdisj
  constructor
  · have k := tsum_setLIntegral_le (μ := μH[1]) (A := fun U => frontier (V U) ∩ frontier Ds)
      (B := frontier Ds ∩ T.starCl ℓ.toStdGraph t i z Ds) (N := 1)
      (fun U => measurableSet_frontier.inter measurableSet_frontier)
      (fun U x hx => ⟨hx.2, (hd U).2.2.2.2 (frontier_subset_closure hx.1)⟩) ?_ f
    · simpa using k
    · filter_upwards [key] with x hx S hS
      exact Finset.card_le_one.2 fun U hU U' hU' => hx.1 (hS U hU).2 U U' (hS U hU).1 (hS U' hU').1
  · refine tsum_setLIntegral_le (μ := μH[1]) (A := fun U => frontier (V U) ∩ Ds) (N := 2)
      (fun U => measurableSet_frontier.inter ha.isOpen.measurableSet) (fun U x hx => ?_) ?_ f
    · refine ⟨⟨hx.2, fun hm => ?_⟩, mem_iUnion.2 ⟨U, hx.1⟩⟩
      obtain ⟨U', hU'⟩ := mem_iUnion.1 hm
      by_cases e : U' = U
      · subst e
        rw [(hd U').1.frontier_eq] at hx
        exact hx.1.2 hU'
      · exact disjoint_left.1 ((hdisj e).closure_right (hd U').1) hU' (frontier_subset_closure hx.1)
    · filter_upwards [key] with x hx S hS
      by_contra hlt
      obtain ⟨U₁, h1, U₂, h2, U₃, h3, n1, n2, n3⟩ := Finset.two_lt_card.1 (not_le.1 hlt)
      rcases hx.2 (hS _ h1).2 U₁ U₂ U₃ (hS _ h1).1 (hS _ h2).1 (hS _ h3).1 with e | e | e
      exacts [n1 e, n2 e, n3 e]

/-- The image of `D_* ∖ ⋃ Υ(U)` is `J_* ∖ ⋃ 𝒮`, the union of the cuts in `J_* = 𝓕^u_G(D_*)`. -/
theorem SideStep.image_cuts (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) :
    T.Fu ℓ.toStdGraph t R ξ₀ '' (Ds \ ⋃ U : components 𝒮, T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) =
      T.Fu ℓ.toStdGraph t R ξ₀ '' Ds \ ⋃₀ 𝒮 := by
  have hc := (pieces_cutting h.ref (h.hδ.trans (min_le_left _ _)) h.hS).2
  rw [← sUnion_components]
  ext y
  constructor
  · rintro ⟨ξ, ⟨h1, h2⟩, rfl⟩
    refine ⟨mem_image_of_mem _ h1, ?_⟩
    rintro ⟨U, hU, hm⟩
    exact h2 (mem_iUnion.2 ⟨⟨U, hU⟩, _, hm, h.ref.Ups_Fu h1⟩)
  · rintro ⟨⟨ξ, h1, rfl⟩, h2⟩
    refine ⟨ξ, ⟨h1, fun hm => ?_⟩, rfl⟩
    obtain ⟨U, ζ, hζ, rfl⟩ := mem_iUnion.1 hm
    exact h2 ⟨U, U.2, by rwa [StarStep.Fu_Ups (hc.1.subset U U.2 hζ)]⟩

end Table

end Billiard3D

end
