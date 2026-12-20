module

public import Billiard3D.Setting.TangencyGeometry
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Billiard3D.StandardPairs.BoundaryNormal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Curves in the plane and the lines that cross them

Tools for Paper `sec:onecut`.

* `IsC1Curve.curveCovered`: an embedded `𝒞¹` curve is contained in a countable union of Lipschitz
  curves; `CurveCovered.volume_eq_zero`: such a set is Lebesgue null.
* `exists_first_exit`: a half line from a point of a bounded open set `D` leaves `D` at a first time.
* `tsum_line_le`: if `g` is strictly decreasing in the direction `v` in `D`, then on each line
  parallel to `v` each point of `D ∩ {g = 0}` is sent, injectively, to the first exit point after it,
  which belongs to `∂D ∩ {g < 0}`. This is the geometric step of Paper `lem:dir-projection`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Embedded `𝒞¹` curves -/

/-- An embedded `𝒞¹` curve is contained in a countable union of Lipschitz curves. -/
lemma IsC1Curve.curveCovered {S : Set E2} (h : IsC1Curve S) : CurveCovered S := by
  have key : ∀ x ∈ S, ∃ σ : ℝ → E2, (∃ K : ℝ≥0, LipschitzWith K σ) ∧ range σ ∈ 𝓝[S] x := by
    intro x hx
    obtain ⟨e, hxe, he, he', hS⟩ := h x hx
    set f : ℝ → E2 := fun s => e.symm (0, s) with hf
    have h0 : (e x).1 = 0 := (hS x hxe).1 hx
    have hex : ((0 : ℝ), (e x).2) = e x := Prod.ext h0.symm rfl
    have hcd : ContDiffAt ℝ 1 f (e x).2 := by
      have h1 : ContDiffAt ℝ 1 e.symm ((0 : ℝ), (e x).2) := by
        rw [hex]
        exact he'.contDiffAt (e.open_target.mem_nhds (e.map_source hxe))
      exact h1.comp (e x).2 (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨K, t, ht, hL⟩ := hcd.exists_lipschitzOnWith
    obtain ⟨σ, hσ, hσt⟩ := hL.extend_finite_dimension
    refine ⟨σ, ⟨_, hσ⟩, ?_⟩
    have hc : ContinuousAt (fun y => (e y).2) x :=
      continuous_snd.continuousAt.comp (e.continuousAt hxe)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hxe),
      mem_nhdsWithin_of_mem_nhds (hc ht), self_mem_nhdsWithin] with y hy hyt hyS
    refine ⟨(e y).2, ?_⟩
    rw [← hσt hyt, hf]
    have : ((0 : ℝ), (e y).2) = e y := Prod.ext ((hS y hy).1 hyS).symm rfl
    simp only [this]
    exact e.left_inv hy
  choose! σ h1 h2 using key
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => range (σ x))
    (s := S) h2
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ _ => 0, fun _ => ⟨0, LipschitzWith.const _⟩, hcov.trans (by simp)⟩
  · obtain ⟨g, hg⟩ := htc.exists_eq_range hne
    refine ⟨fun n => σ (g n), fun n => h1 _ (htS (hg ▸ mem_range_self n)), hcov.trans ?_⟩
    rw [hg, biUnion_range]

/-- A subset of a countable union of Lipschitz curves is Lebesgue null in the plane. -/
lemma CurveCovered.volume_eq_zero {S : Set E2} (h : CurveCovered S) : volume S = 0 := by
  obtain ⟨σ, hσ, hS⟩ := h
  refine measure_mono_null hS (measure_iUnion_null fun n => ?_)
  obtain ⟨K, hK⟩ := hσ n
  set e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm with he
  have hvol := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h1 : volume (range (σ n)) ≤ volume (e '' range (σ n)) := by
    rw [← hvol.measure_preimage_equiv]
    exact measure_mono (subset_preimage_image _ _)
  refine le_antisymm (h1.trans ?_) zero_le
  have hL : ∃ K' : ℝ≥0, LipschitzWith K' (fun t => e (σ n t)) :=
    ⟨_, (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)).comp hK⟩
  obtain ⟨K', hK'⟩ := hL
  have h2 : dimH (range fun t => e (σ n t)) < (2 : ℝ≥0) := by
    refine hK'.dimH_range_le.trans_lt ?_
    rw [Real.dimH_univ]; norm_num
  have h3 := hausdorffMeasure_of_dimH_lt h2
  have h4 : (μH[((2 : ℝ≥0) : ℝ)] : Measure (Fin 2 → ℝ)) = volume := by
    rw [← hausdorffMeasure_pi_real]; norm_num
  rw [← range_comp]
  rw [h4] at h3
  exact h3.le

/-! ## The segments of `D` that cross a level set -/

/-- The line from `x ∈ D` in the direction `v` leaves `D` at a first time `s > 0`. -/
lemma exists_first_exit {D : Set E2} (hD : IsOpen D) (hb : Bornology.IsBounded D) {x v : E2}
    (hx : x ∈ D) (hv : v ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ x + s • v ∈ frontier D ∧ ∀ u, 0 ≤ u → u < s → x + u • v ∈ D := by
  set Z : Set ℝ := {s | 0 ≤ s ∧ x + s • v ∉ D} with hZ
  have hcl : IsClosed Z := by
    have : Continuous fun s : ℝ => x + s • v := by fun_prop
    exact isClosed_Ici.inter (hD.isClosed_compl.preimage this)
  have hne : Z.Nonempty := by
    obtain ⟨r, hr⟩ := hb.exists_norm_le
    have hv0 := norm_pos_iff.2 hv
    have hr0 : 0 ≤ r := (norm_nonneg x).trans (hr x hx)
    refine ⟨(2 * r + 1) / ‖v‖, by positivity, fun hmem => ?_⟩
    have h1 := hr _ hmem
    have h2 : ‖((2 * r + 1) / ‖v‖) • v‖ = 2 * r + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; field_simp
    have h3 : ‖((2 * r + 1) / ‖v‖) • v‖ ≤ ‖x + ((2 * r + 1) / ‖v‖) • v‖ + ‖x‖ := by
      simpa using norm_sub_le (x + ((2 * r + 1) / ‖v‖) • v) x
    linarith [hr x hx]
  have hbd : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  have hs := hcl.csInf_mem hne hbd
  have hin : ∀ u, 0 ≤ u → u < sInf Z → x + u • v ∈ D := fun u hu hlt => by
    by_contra hn
    exact absurd (csInf_le hbd ⟨hu, hn⟩) (not_le.2 hlt)
  have hpos : 0 < sInf Z := lt_of_le_of_ne hs.1 fun h0 => hs.2 (by rw [← h0]; simpa using hx)
  refine ⟨sInf Z, hpos, ?_, hin⟩
  rw [hD.frontier_eq]
  refine ⟨?_, hs.2⟩
  have hc : ContinuousWithinAt (fun u : ℝ => x + u • v) (Ico 0 (sInf Z)) (sInf Z) := by
    fun_prop
  refine hc.mem_closure ?_ fun u hu => hin u hu.1 hu.2
  rw [closure_Ico hpos.ne]
  exact right_mem_Icc.2 hpos.le

/-- If `g` is strictly decreasing in the direction `v` in `D`, then each line parallel to `v` carries
at most as much mass on `{g = 0}` as on `∂D ∩ {g < 0}`, up to the distortion of `ρ`. -/
lemma tsum_line_le {D S A : Set E2} (hD : IsOpen D) (hb : Bornology.IsBounded D) {v w : E2}
    (hv : v ≠ 0) (hvw : ⟪v, w⟫ = 0) {g : E2 → ℝ} (hg : ContinuousOn g (closure D))
    (hgd : ∀ x ∈ D, DifferentiableAt ℝ g x) (hgv : ∀ x ∈ D, fderiv ℝ g x v < 0)
    (hS : ∀ x ∈ S, x ∈ D ∧ g x = 0) (hA : ∀ x ∈ frontier D, g x < 0 → x ∈ A)
    {ρ : E2 → ℝ≥0∞} {E : ℝ≥0∞} (hρ : ∀ x ∈ closure D, ∀ y ∈ closure D, ρ x ≤ E * ρ y) (r : ℝ) :
    ∑' x : {x | x ∈ S ∧ ⟪x, w⟫ = r}, ρ x ≤ E * ∑' x : {x | x ∈ A ∧ ⟪x, w⟫ = r}, ρ x := by
  -- `g` is strictly decreasing up to the exit
  have hanti : ∀ x ∈ D, ∀ s : ℝ, 0 < s → x + s • v ∈ closure D →
      (∀ u, 0 ≤ u → u < s → x + u • v ∈ D) → ∀ u ∈ Ioc 0 s, g (x + u • v) < g x := by
    intro x hx s hs hcl hin u hu
    have hmaps : ∀ u ∈ Icc 0 s, x + u • v ∈ closure D := fun u hu => by
      rcases hu.2.lt_or_eq with h | rfl
      · exact subset_closure (hin u hu.1 h)
      · exact hcl
    have hder : ∀ u, 0 ≤ u → u < s →
        HasDerivAt (fun u : ℝ => g (x + u • v)) (fderiv ℝ g (x + u • v) v) u := fun u h0 h1 => by
      have e1 : HasDerivAt (fun u : ℝ => x + u • v) v u := by
        simpa using ((hasDerivAt_id u).smul_const v).const_add x
      exact (hgd _ (hin u h0 h1)).hasFDerivAt.comp_hasDerivAt u e1
    have hA : StrictAntiOn (fun u : ℝ => g (x + u • v)) (Icc 0 s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hg.comp (by fun_prop) hmaps) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hder u hu.1.le hu.2).deriv]
      exact hgv _ (hin u hu.1.le hu.2)
    simpa using hA (left_mem_Icc.2 hs.le) (Ioc_subset_Icc_self hu) hu.1
  choose! τ h1 h2 h3 using fun x (hx : x ∈ D) => exists_first_exit hD hb hx hv
  have hwv : ∀ (x : E2) (s : ℝ), ⟪x + s • v, w⟫ = ⟪x, w⟫ := fun x s => by
    rw [inner_add_left, real_inner_smul_left, hvw]; ring
  -- the exit point
  let F : {x | x ∈ S ∧ ⟪x, w⟫ = r} → {x | x ∈ A ∧ ⟪x, w⟫ = r} := fun x =>
    ⟨x.1 + τ x.1 • v, by
      have hx := hS _ x.2.1
      refine ⟨hA _ (h2 _ hx.1) ?_, (hwv _ _).trans x.2.2⟩
      have := hanti _ hx.1 _ (h1 _ hx.1) (frontier_subset_closure (h2 _ hx.1)) (h3 _ hx.1) _
        ⟨h1 _ hx.1, le_rfl⟩
      rwa [hx.2] at this⟩
  have hF : Function.Injective F := by
    -- two points of `S` on the same segment
    have aux : ∀ x ∈ S, ∀ y ∈ S, x + τ x • v = y + τ y • v → τ y < τ x → False := by
      intro x hx y hy hxy hlt
      have hx' := hS x hx
      have hy' := hS y hy
      have e : x + (τ x - τ y) • v = y := by
        rw [sub_smul, ← add_sub_assoc, hxy]; abel
      have := hanti _ hx'.1 _ (h1 _ hx'.1) (frontier_subset_closure (h2 _ hx'.1)) (h3 _ hx'.1)
        (τ x - τ y) ⟨by linarith, by linarith [h1 y hy'.1]⟩
      rw [e, hx'.2, hy'.2] at this
      exact lt_irrefl _ this
    intro x y hxy
    have hxy' : x.1 + τ x.1 • v = y.1 + τ y.1 • v := congrArg Subtype.val hxy
    rcases lt_trichotomy (τ x.1) (τ y.1) with h | h | h
    · exact (aux _ y.2.1 _ x.2.1 hxy'.symm h).elim
    · rw [h] at hxy'
      exact Subtype.ext (add_right_cancel hxy')
    · exact (aux _ x.2.1 _ y.2.1 hxy' h).elim
  calc ∑' x : {x | x ∈ S ∧ ⟪x, w⟫ = r}, ρ x
      ≤ ∑' x : {x | x ∈ S ∧ ⟪x, w⟫ = r}, E * ρ (F x) :=
        tsum_le_tsum fun x => hρ _ (subset_closure (hS _ x.2.1).1) _
          (frontier_subset_closure (h2 _ (hS _ x.2.1).1))
    _ = E * ∑' x : {x | x ∈ S ∧ ⟪x, w⟫ = r}, ρ (F x) := ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        exact tsum_comp_le_tsum_of_injective hF fun y : {x | x ∈ A ∧ ⟪x, w⟫ = r} => ρ y

end Billiard3D
