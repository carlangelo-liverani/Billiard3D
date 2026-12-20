module

public import Billiard3D.Setting.NearTangency
public import Billiard3D.StandardPairs.FlatBoundary
public import Billiard3D.WStep.LevelCurves
public import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The mass of a pair near one tangency (Paper `lem:tangency-mass`)

* `lintegral_slab_le`: if `g` decreases at least with speed `m` in the direction `v` in `D`, then the mass of
  `{α < g < β}` is at most `(β - α)/m` times the mass that the lines parallel to `v` carry on `∂D ∩ {g < β}`.
* `slab_mass_le`: if `g` decreases at least with speed `m` in a direction `v` in `D`, the mass of
  `{α < g < β}` is at most `2 m⁻¹ (β - α) 𝔓(ℓ)`. It replaces the coarea formula of the paper.
* `Table.varsigma_hoelder'`: Paper `eq:varsigma-hoelder` without the condition of near tangency.
* `Table.tangent_slab_mass`: the mass of `{|h_O| ≤ s}` for one obstacle `O`.
* `Table.exists_card_near`: the obstacles near a pair are boundedly many.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The constant of Paper `eq:varsigma-hoelder`, for the factor `1 + Z`, if `‖q‖ ≤ R` on `D`. -/
def slopeC (b R : ℝ) : ℝ :=
  2 * (2 * lipS b⁻¹ R + lipS b⁻¹ R * R + R ^ 2 + R * (2 * lipS b⁻¹ R)) + 2 * b⁻¹ * (R + R ^ 2)

lemma slopeC_nonneg {b R : ℝ} (hb : 0 < b) (hR : 0 < R) : 0 ≤ slopeC b R := by
  unfold slopeC lipS; positivity

/-! ## The mass of a slab -/

section Slab

variable {D A : Set E2} (hD : IsOpen D) (hb : Bornology.IsBounded D) {v : E2} (hv : ‖v‖ = 1) {g : E2 → ℝ}
  (hg : ContinuousOn g (closure D)) (hgd : ∀ x ∈ D, DifferentiableAt ℝ g x) {m : ℝ} (hm : 0 < m)
  (hgv : ∀ x ∈ D, fderiv ℝ g x v ≤ -m)

include hg hgd hgv in
/-- `g` decreases at least with speed `m` along a segment of `D` parallel to `v`, up to its endpoint. -/
lemma le_sub_of_segment {x : E2} {s : ℝ} (hcl : x + s • v ∈ closure D)
    (hin : ∀ u, 0 ≤ u → u < s → x + u • v ∈ D) {u : ℝ} (hu : u ∈ Icc 0 s) :
    g (x + u • v) ≤ g x - m * u := by
  have hmaps : ∀ u ∈ Icc 0 s, x + u • v ∈ closure D := fun u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · exact subset_closure (hin u hu.1 h)
    · exact hcl
  have hder : ∀ u, 0 ≤ u → u < s →
      HasDerivAt (fun u : ℝ => g (x + u • v) + m * u) (fderiv ℝ g (x + u • v) v + m) u :=
    fun u h0 h1 => by
      have e1 : HasDerivAt (fun u : ℝ => x + u • v) v u := by
        simpa using ((hasDerivAt_id u).smul_const v).const_add x
      have e2 : HasDerivAt (fun u : ℝ => m * u) m u := by simpa using (hasDerivAt_id u).const_mul m
      exact ((hgd _ (hin u h0 h1)).hasFDerivAt.comp_hasDerivAt u e1).add e2
  have hc : ContinuousOn (fun u : ℝ => g (x + u • v)) (Icc 0 s) := hg.comp (by fun_prop) hmaps
  have hA : AntitoneOn (fun u : ℝ => g (x + u • v) + m * u) (Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.add (by fun_prop)) (fun u hu => ?_)
      fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (hder u hu.1.le hu.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hder u hu.1.le hu.2).deriv]
      linarith [hgv _ (hin u hu.1.le hu.2)]
  have := hA (left_mem_Icc.2 (hu.1.trans hu.2)) hu hu.1
  simp only [zero_smul, add_zero, mul_zero] at this
  linarith

include hD hb hv hg hgd hm hgv in
/-- The bound on one line parallel to `v`: the points of the line in `{α < g < β}` that leave `D` at the
same point `y` are in an interval of length `(β - α)/m`. -/
lemma lintegral_slab_line_le {α β : ℝ} (hαβ : α < β) (hA : ∀ x ∈ frontier D, g x < β → x ∈ A)
    {ρ : E2 → ℝ≥0∞} (hρ0 : ∀ x ∈ closure D, ρ x ≠ 0) (hAD : A ⊆ closure D)
    {E : ℝ≥0∞} (hE : 1 ≤ E) (hρ : ∀ x ∈ closure D, ∀ y ∈ closure D, ρ x ≤ E * ρ y)
    (hL : MeasurableSet {x | x ∈ D ∧ α < g x ∧ g x < β}) (r : ℝ) :
    ∫⁻ s : ℝ, {x | x ∈ D ∧ α < g x ∧ g x < β}.indicator ρ (chart 0 v (s, r)) ≤
      ENNReal.ofReal ((β - α) / m) * (E * ∑' x : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r}, ρ x) := by
  have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  obtain ⟨L, hLd⟩ : ∃ L, L = {x | x ∈ D ∧ α < g x ∧ g x < β} := ⟨_, rfl⟩
  rw [← hLd] at hL ⊢
  have hlen : 0 < (β - α) / m := div_pos (by linarith) hm
  by_cases htop : ∑' x : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r}, ρ x = ∞
  · rw [htop, ENNReal.mul_top (one_pos.trans_le hE).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hlen).ne']
    exact le_top
  have hcount : Countable {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r} := by
    have h1 := Summable.countable_support_ennreal htop
    have h2 : Function.support (fun x : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r} => ρ x) = univ :=
      eq_univ_of_forall fun x => hρ0 _ (hAD x.2.1)
    rw [h2] at h1
    exact countable_univ_iff.1 h1
  choose! τ h1 h2 h3 using fun x (hx : x ∈ D) => exists_first_exit hD hb hx hv0
  obtain ⟨p, hp⟩ : ∃ p : ℝ → E2, p = fun s => chart 0 v (s, r) := ⟨_, rfl⟩
  have hpc : Continuous p := by
    rw [hp]; exact (continuous_chart 0 v).comp (by fun_prop)
  have hpadd : ∀ s u : ℝ, p s + u • v = p (s + u) := fun s u => by
    rw [hp]; simp only [chart]; module
  have hpr : ∀ s, ⟪p s, rot90 v⟫ = r := fun s => by
    rw [hp]; simpa using inner_chart_snd (x := 0) hv (s, r)
  have hpinj : ∀ s u : ℝ, p s = p u → s = u := fun s u h => by
    have a1 := inner_chart_fst (x := 0) hv (s, r)
    have a2 := inner_chart_fst (x := 0) hv (u, r)
    rw [hp] at h
    simp only at h
    rw [h] at a1
    exact a1.symm.trans a2
  have hLD : ∀ s, p s ∈ L → p s ∈ D := fun s hs => by rw [hLd] at hs; exact hs.1
  have hslope : ∀ s, p s ∈ D → ∀ u ∈ Icc 0 (τ (p s)), g (p (s + u)) ≤ g (p s) - m * u :=
    fun s hs u hu => by
      rw [← hpadd]
      exact le_sub_of_segment hg hgd hgv (frontier_subset_closure (h2 _ hs)) (h3 _ hs) hu
  -- the points that leave `D` at `y`
  let N : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r} → Set ℝ := fun y => {s | p s ∈ L ∧ p (s + τ (p s)) = y.1}
  have hcov : p ⁻¹' L ⊆ ⋃ y, N y := fun s hs => by
    have hsD := hLD s hs
    have hfr : p (s + τ (p s)) ∈ frontier D := by rw [← hpadd]; exact h2 _ hsD
    have hlt : g (p (s + τ (p s))) < β := by
      have a1 := hslope s hsD (τ (p s)) ⟨(h1 _ hsD).le, le_rfl⟩
      have a2 := mul_pos hm (h1 _ hsD)
      have a3 : g (p s) < β := by
        have hs' : p s ∈ L := hs
        rw [hLd] at hs'; exact hs'.2.2
      linarith
    exact mem_iUnion.2 ⟨⟨_, hA _ hfr hlt, hpr _⟩, hs, rfl⟩
  have hdiff : ∀ y, ∀ s ∈ N y, ∀ s' ∈ N y, s ≤ s' → s' - s ≤ (β - α) / m := by
    intro y s hs s' hs' hss
    have e := hpinj _ _ (hs.2.trans hs'.2.symm)
    have hpos := h1 _ (hLD _ hs'.1)
    have a1 := hslope s (hLD _ hs.1) (s' - s) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at a1
    have b1 := hs.1
    have b2 := hs'.1
    rw [hLd] at b1 b2
    rw [le_div_iff₀ hm]
    linarith [b1.2.2, b2.2.1]
  have hvol : ∀ y, volume (N y) ≤ ENNReal.ofReal ((β - α) / m) := fun y => by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun s hs s' hs' => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ?_)
    rcases le_total s s' with h | h
    · have := hdiff y s hs s' hs' h; constructor <;> linarith
    · have := hdiff y s' hs' s hs h; constructor <;> linarith
  have hind : (fun s : ℝ => L.indicator ρ (chart 0 v (s, r))) =
      (p ⁻¹' L).indicator fun s => ρ (p s) := by
    rw [hp]; rfl
  rw [hind, lintegral_indicator (hpc.measurable hL)]
  calc ∫⁻ s in p ⁻¹' L, ρ (p s) ≤ ∫⁻ s in ⋃ y, N y, ρ (p s) := lintegral_mono_set hcov
    _ ≤ ∑' y, ∫⁻ s in N y, ρ (p s) := lintegral_iUnion_le _ _
    _ ≤ ∑' y : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r}, ENNReal.ofReal ((β - α) / m) * (E * ρ y) := by
        refine tsum_le_tsum fun y => ?_
        calc ∫⁻ s in N y, ρ (p s) ≤ ∫⁻ _ in N y, E * ρ y :=
              setLIntegral_mono measurable_const fun s hs =>
                hρ _ (subset_closure (hLD s hs.1)) _ (hAD y.2.1)
          _ = E * ρ y * volume (N y) := setLIntegral_const _ _
          _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_left (hvol y) _
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

include hD hb hv hg hgd hm hgv in
/-- The mass of `{α < g < β}` is at most `(β - α)/m` times the mass that the lines parallel to `v` carry
on `A ⊃ ∂D ∩ {g < β}`, up to the distortion of `ρ`. -/
lemma lintegral_slab_le {α β : ℝ} (hαβ : α < β) (hA : ∀ x ∈ frontier D, g x < β → x ∈ A)
    {ρ : E2 → ℝ≥0∞} (hρm : Measurable ρ) (hρ0 : ∀ x ∈ closure D, ρ x ≠ 0) (hAD : A ⊆ closure D)
    {E : ℝ≥0∞} (hE : 1 ≤ E) (hE' : E ≠ ∞) (hρ : ∀ x ∈ closure D, ∀ y ∈ closure D, ρ x ≤ E * ρ y)
    (hL : MeasurableSet {x | x ∈ D ∧ α < g x ∧ g x < β}) :
    ∫⁻ x in {x | x ∈ D ∧ α < g x ∧ g x < β}, ρ x ≤
      ENNReal.ofReal ((β - α) / m) * (E * ∫⁻ r, ∑' x : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r}, ρ x) := by
  have hpm := measurePreserving_chart (x := 0) hv
  have hm1 := hρm.indicator hL
  have hF := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _
    (hm1.comp hpm.measurable).aemeasurable
  rw [← lintegral_indicator hL, ← hpm.lintegral_comp hm1, Measure.volume_eq_prod]
  refine (le_of_eq hF).trans ?_
  rw [← lintegral_const_mul' _ _ hE', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun r =>
    lintegral_slab_line_le hD hb hv hg hgd hm hgv hαβ hA hρ0 hAD hE hρ hL r

end Slab

/-- The mass of a slab `{α < g < β}`, if `g` has slope at least `m` in the direction `v`: the
argument on the lines parallel to `v` of `lintegral_slab_le`, with the whole boundary of `D`. -/
lemma slab_mass_le {P : Params} {ℓ : StdPair} (hℓ : P.IsStdPair ℓ) (hE2 : P.distE ≤ 2) {g : E2 → ℝ}
    (hg : ContinuousOn g (closure ℓ.D)) (hgd : ∀ x ∈ ℓ.D, DifferentiableAt ℝ g x) {v : E2}
    (hv : ‖v‖ = 1) {m : ℝ} (hm : 0 < m) (hgv : ∀ x ∈ ℓ.D, fderiv ℝ g x v ≤ -m) {α β : ℝ}
    (hαβ : α < β) :
    ∫⁻ x in {x | x ∈ ℓ.D ∧ α < g x ∧ g x < β}, ENNReal.ofReal (ℓ.ρ x) ≤
      ENNReal.ofReal (2 * ((β - α) / m) * ℓ.bdry) := by
  classical
  have hG := hℓ.toIsGenStdPair
  have hL : MeasurableSet {x | x ∈ ℓ.D ∧ α < g x ∧ g x < β} :=
    ((hg.mono subset_closure).isOpen_inter_preimage hℓ.graph.isOpen isOpen_Ioo).measurableSet
  have hA := hG.isCurve_frontier
  have hE : 1 ≤ P.distE := P.one_le_distE
  let f : E2 → ℝ≥0∞ := (closure ℓ.D).piecewise (fun x => ENNReal.ofReal (ℓ.ρbar x)) fun _ => 0
  have hfm : Measurable f := ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn hG.continuousOn_ρbar) continuousOn_const
    isClosed_closure.measurableSet
  have hfe : ∀ x ∈ closure ℓ.D, f x = ENNReal.ofReal (ℓ.ρbar x) := fun x hx =>
    piecewise_eq_of_mem _ _ _ hx
  have key := lintegral_slab_le (A := frontier ℓ.D) hℓ.graph.isOpen hℓ.graph.admissible.isBounded hv
    hg hgd hm hgv hαβ (fun x hx _ => hx) hfm
    (fun x hx => by rw [hfe x hx]; exact (ENNReal.ofReal_pos.2 (hG.ρbar_pos hx)).ne') hA.subset
    (E := ENNReal.ofReal P.distE) (ENNReal.one_le_ofReal.2 hE) ENNReal.ofReal_ne_top
    (fun x hx y hy => by
      rw [hfe x hx, hfe y hy, ← ENNReal.ofReal_mul (zero_le_one.trans hE)]
      exact ENNReal.ofReal_le_ofReal (hℓ.ρbar_le_distE hx hy)) hL
  have hcross : ∫⁻ r, ∑' x : {x | x ∈ frontier ℓ.D ∧ ⟪x, rot90 v⟫ = r}, f x ≤
      ENNReal.ofReal ℓ.bdry := by
    rw [← hA.isUnitNormal.crossing hA.measurableSet hA.covered hv ((norm_rot90 v).trans hv)
      (by rw [real_inner_comm, inner_rot90_self]) hfm, StdPair.bdry, Table.ofReal_bdryOn hG hA]
    refine setLIntegral_mono' hA.measurableSet fun x hx => ?_
    rw [hfe x (hA.subset hx)]
    refine mul_le_of_le_one_right' ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [hv, Billiard3D.norm_unitNormal] using
      norm_inner_le_norm (𝕜 := ℝ) (Billiard3D.unitNormal (frontier ℓ.D) x) v
  have h0 : 0 ≤ (β - α) / m := div_nonneg (by linarith) hm.le
  calc _ = ∫⁻ x in {x | x ∈ ℓ.D ∧ α < g x ∧ g x < β}, f x :=
        setLIntegral_congr_fun hL fun x hx => by
          rw [hfe x (subset_closure hx.1), hG.ρbar_eq hx.1]
    _ ≤ _ := key
    _ ≤ ENNReal.ofReal ((β - α) / m) * (ENNReal.ofReal 2 * ENNReal.ofReal ℓ.bdry) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul h0]
        congr 1; ring

/-- `1 ≤ 4 δ 𝔓(ℓ)`: Paper `lem:iso-layer` with `ε = δ`. -/
lemma one_le_bdry {P : Params} {ℓ : StdPair} (hℓ : P.IsStdPair ℓ) (hE2 : P.distE ≤ 2) :
    1 ≤ 4 * P.δ * ℓ.bdry := by
  obtain ⟨v, hv⟩ : ∃ v : E2, ‖v‖ = 1 := ⟨dirU 0, norm_dirU 0⟩
  have hd : ∀ x, HasFDerivAt (fun x : E2 => -⟪v, x⟫) (-(innerSL ℝ v)) x := fun x =>
    (innerSL ℝ v).hasFDerivAt.neg
  have h := slab_mass_le hℓ hE2 (g := fun x => -⟪v, x⟫) (by fun_prop)
    (fun x _ => (hd x).differentiableAt) hv one_pos (fun x _ => by
      rw [(hd x).fderiv]
      simp [hv]) (α := -P.δ) (β := P.δ) (by linarith [P.δ_pos])
  have hs : {x | x ∈ ℓ.D ∧ -P.δ < -⟪v, x⟫ ∧ -⟪v, x⟫ < P.δ} = ℓ.D := by
    refine Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, ?_⟩
    have h1 := abs_real_inner_le_norm v x
    rw [hv, one_mul] at h1
    have h2 := abs_le.1 (h1.trans (hℓ.graph.norm_lt hx).le)
    have h3 := hℓ.graph.norm_lt hx
    have h4 := abs_lt.1 (h1.trans_lt h3)
    constructor <;> linarith [h4.1, h4.2]
  rw [hs, ← ofReal_integral_eq_lintegral_ofReal hℓ.integrableOn_ρ
    ((ae_restrict_mem hℓ.graph.measurableSet).mono fun x hx => (hℓ.ρ_pos x hx).le),
    hℓ.integral_one] at h
  have h5 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith [P.δ_pos])
    hℓ.toIsGenStdPair.bdry_nonneg)).1 h
  linarith

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {i : Fin T.k} {z : Fin 3 → ℤ} {ξ ξ' : E2}

/-- Paper `eq:varsigma-hoelder`, if `‖q‖ ≤ R` at the two points: the proof is that of
`varsigma_hoelder`, which uses the condition of near tangency only for this bound. -/
theorem varsigma_hoelder' (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ) {R : ℝ}
    (hR : 0 < R) (hξ : ξ ∈ ℓ.D) (hξ' : ξ' ∈ ℓ.D) (hq : ‖ℓ.pos ξ - T.ctr i z‖ ≤ R)
    (hq' : ‖ℓ.pos ξ' - T.ctr i z‖ ≤ R) :
    ‖T.varsigma ℓ.toStdGraph i z ξ - T.varsigma ℓ.toStdGraph i z ξ'‖ ≤
      slopeC P.b R * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ := by
  have hb := inv_pos.2 P.b_pos
  have hZ := P.Z_pos
  have hL0 : 0 ≤ lipS P.b⁻¹ R := by unfold lipS; positivity
  have hv := norm_vel_sub_le_inv P.a_pos.le hℓ.graph hξ hξ'
  have hS := abs_tanS_sub_le (c := T.ctr i z) (y := ℓ.phase ξ) (y' := ℓ.phase ξ')
    (ℓ.norm_vel ξ) hq' hv
  have hSb := abs_tanS_le (c := T.ctr i z) (y := ℓ.phase ξ) (ℓ.norm_vel ξ) hq
  have hSb' := abs_tanS_le (c := T.ctr i z) (y := ℓ.phase ξ') (ℓ.norm_vel ξ') hq'
  have hB := hℓ.graph.norm_B_le hξ
  have hB' := hℓ.graph.norm_B_le hξ'
  have hBB := hℓ.graph.holder_B_le hξ hξ'
  have hgr := (hℓ.graph.smallLeaf P.a_pos.le).norm_grad_sub_le_vel hξ' hξ
  have hgr1 := (hℓ.graph.smallLeaf P.a_pos.le).norm_grad_le_one hξ
  have hd1 : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ≤ 1 :=
    (hℓ.graph.norm_pos_sub_lt hξ hξ').le.trans (hP.two_δ_le i)
  change ‖ℓ.pos ξ - T.ctr i z‖ ≤ _ at hq
  change ‖ℓ.pos ξ' - T.ctr i z‖ ≤ _ at hq'
  change _ ≤ _ * ‖ℓ.pos ξ - ℓ.pos ξ'‖ at hS
  obtain ⟨d, hd⟩ : ∃ d, d = ‖ℓ.pos ξ - ℓ.pos ξ'‖ := ⟨_, rfl⟩
  obtain ⟨dγ, hdγ⟩ : ∃ dγ, dγ = d ^ P.γ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  rw [← hd] at hv hS hBB hd1 ⊢
  rw [← hdγ] at hBB ⊢
  have hγ0 : 0 ≤ dγ := hdγ ▸ Real.rpow_nonneg hd0 _
  have hdd : d ≤ dγ := by
    rw [hdγ]
    exact Real.self_le_rpow_of_le_one hd0 hd1 (by linarith [P.γ_lt])
  obtain ⟨L, hL⟩ : ∃ L, L = lipS P.b⁻¹ R := ⟨_, rfl⟩
  have hLdef : L = 1 + R * P.b⁻¹ := hL
  rw [← hL] at hS hL0
  obtain ⟨S, hSd⟩ : ∃ S, S = tanS (T.ctr i z) (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨S', hSd'⟩ : ∃ S', S' = tanS (T.ctr i z) (ℓ.phase ξ') := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = tanPerp (T.ctr i z) (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = tanPerp (T.ctr i z) (ℓ.phase ξ') := ⟨_, rfl⟩
  rw [← hSd, ← hSd'] at hS
  rw [← hSd] at hSb
  rw [← hSd'] at hSb'
  have hub : ∀ y : E3 × E3, ‖y.2‖ = 1 → ‖y.1 - T.ctr i z‖ ≤ R →
      ‖tanPerp (T.ctr i z) y‖ ≤ R := fun y hy hy' => by
    refine le_trans ?_ hy'
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_tanPerp_sq hy]
    linarith [sq_nonneg (tanS (T.ctr i z) y)]
  have hu1 : ‖u‖ ≤ R := hu ▸ hub (ℓ.phase ξ) (ℓ.norm_vel ξ) hq
  have hu1' : ‖u'‖ ≤ R := hu' ▸ hub (ℓ.phase ξ') (ℓ.norm_vel ξ') hq'
  -- `q_⊥`
  have huu : ‖u - u'‖ ≤ 2 * L * d := by
    have e : u - u' = (ℓ.pos ξ - ℓ.pos ξ') - ((S - S') • ℓ.vel ξ + S' • (ℓ.vel ξ - ℓ.vel ξ')) := by
      rw [hu, hu', tanPerp, tanPerp, ← hSd, ← hSd']
      simp only [StdGraph.phase]
      module
    have h1 := norm_sub_le (ℓ.pos ξ - ℓ.pos ξ') ((S - S') • ℓ.vel ξ + S' • (ℓ.vel ξ - ℓ.vel ξ'))
    have h2 := norm_add_le ((S - S') • ℓ.vel ξ) (S' • (ℓ.vel ξ - ℓ.vel ξ'))
    rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 := mul_le_mul hSb' hv (norm_nonneg _) hR.le
    rw [← e, ← hd] at h1
    have h4 : R * (P.b⁻¹ * d) = (L - 1) * d := by rw [hLdef]; ring
    rw [h4] at h3
    linarith
  -- `w`
  obtain ⟨w, hw⟩ : ∃ w, w = T.impactW ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = T.impactW ℓ.toStdGraph i z ξ' := ⟨_, rfl⟩
  have hBu : ‖ℓ.B ξ u‖ ≤ P.Z * R :=
    ((ℓ.B ξ).le_opNorm u).trans (mul_le_mul hB hu1 (norm_nonneg _) hZ.le)
  have hBu' : ‖ℓ.B ξ' u'‖ ≤ P.Z * R :=
    ((ℓ.B ξ').le_opNorm u').trans (mul_le_mul hB' hu1' (norm_nonneg _) hZ.le)
  have hww : ‖w - w'‖ ≤ (2 * L + L * R + R ^ 2 + R * (2 * L)) * (1 + P.Z) * dγ := by
    have e : w - w' = (u - u') - ((S - S') • ℓ.B ξ u + S' • ((ℓ.B ξ - ℓ.B ξ') u) +
        S' • ℓ.B ξ' (u - u')) := by
      rw [hw, hw', impactW_eq, impactW_eq, ← hSd, ← hSd', ← hu, ← hu', sub_apply, map_sub]
      module
    have h1 := norm_sub_le (u - u') ((S - S') • ℓ.B ξ u + S' • ((ℓ.B ξ - ℓ.B ξ') u) +
        S' • ℓ.B ξ' (u - u'))
    have h2 := norm_add₃_le (a := (S - S') • ℓ.B ξ u) (b := S' • ((ℓ.B ξ - ℓ.B ξ') u))
      (c := S' • ℓ.B ξ' (u - u'))
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 := mul_le_mul hS hBu (norm_nonneg _) (by positivity)
    have h4 : ‖(ℓ.B ξ - ℓ.B ξ') u‖ ≤ P.Z * dγ * R :=
      ((ℓ.B ξ - ℓ.B ξ').le_opNorm u).trans (mul_le_mul hBB hu1 (norm_nonneg _) (by positivity))
    have h5 := mul_le_mul hSb' h4 (norm_nonneg _) hR.le
    have h6 : ‖ℓ.B ξ' (u - u')‖ ≤ P.Z * (2 * L * d) :=
      ((ℓ.B ξ').le_opNorm _).trans (mul_le_mul hB' huu (norm_nonneg _) hZ.le)
    have h7 := mul_le_mul hSb' h6 (norm_nonneg _) hR.le
    rw [← e] at h1
    have k1 : 2 * L * d ≤ 2 * L * dγ := by gcongr
    have k2 : L * d * (P.Z * R) ≤ L * dγ * (P.Z * R) := by gcongr
    have k3 : R * (P.Z * (2 * L * d)) ≤ R * (P.Z * (2 * L * dγ)) := by gcongr
    have k4 : 0 ≤ (L * R + R ^ 2 + R * (2 * L)) * dγ + 2 * L * P.Z * dγ := by positivity
    linarith
  have hwb : ‖w'‖ ≤ (R + R ^ 2) * (1 + P.Z) := by
    have h1 := norm_sub_le u' (S' • ℓ.B ξ' u')
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul hSb' hBu' (norm_nonneg _) hR.le
    rw [hw', impactW_eq, ← hSd', ← hu']
    have : 0 ≤ R * P.Z + R ^ 2 := by positivity
    linarith
  -- `ς_G`
  have e : T.varsigma ℓ.toStdGraph i z ξ - T.varsigma ℓ.toStdGraph i z ξ' =
      projE (ℓ.rot.symm (w - w')) + (⟪ℓ.rot.symm (w - w'), e3⟫ • ∇ ℓ.G ξ +
        ⟪ℓ.rot.symm w', e3⟫ • (∇ ℓ.G ξ - ∇ ℓ.G ξ')) := by
    rw [varsigma, varsigma, ← hw, ← hw', map_sub, map_sub, inner_sub_left]
    module
  have he3 : ∀ x : E3, |⟪ℓ.rot.symm x, e3⟫| ≤ ‖x‖ := fun x => by
    have := abs_real_inner_le_norm (ℓ.rot.symm x) e3
    rwa [norm_e3, mul_one, LinearIsometryEquiv.norm_map] at this
  have h1 := norm_add_le (projE (ℓ.rot.symm (w - w'))) (⟪ℓ.rot.symm (w - w'), e3⟫ • ∇ ℓ.G ξ +
        ⟪ℓ.rot.symm w', e3⟫ • (∇ ℓ.G ξ - ∇ ℓ.G ξ'))
  have h2 := norm_add_le (⟪ℓ.rot.symm (w - w'), e3⟫ • ∇ ℓ.G ξ)
    (⟪ℓ.rot.symm w', e3⟫ • (∇ ℓ.G ξ - ∇ ℓ.G ξ'))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  have h3 := (norm_projE_le (ℓ.rot.symm (w - w'))).trans (LinearIsometryEquiv.norm_map _ _).le
  have h4 := mul_le_mul (he3 (w - w')) hgr1 (norm_nonneg _) (norm_nonneg _)
  have h5 : ‖∇ ℓ.G ξ - ∇ ℓ.G ξ'‖ ≤ 2 * (P.b⁻¹ * dγ) :=
    hgr.trans (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hdd hb.le))
      two_pos.le)
  have h6 := mul_le_mul ((he3 w').trans hwb) h5 (norm_nonneg _) (by positivity)
  rw [e, slopeC, ← hL]
  linarith

/-- `‖∇h‖ ≥ 2‖w‖`. -/
lemma two_mul_impactW_le (hG : ContDiffAt ℝ 2 ℓ.G ξ) :
    2 * ‖T.impactW ℓ.toStdGraph i z ξ‖ ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by
  obtain ⟨w, hw⟩ : ∃ w, w = T.impactW ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  have hperp : ⟪w, ℓ.vel ξ⟫ = 0 := by
    rw [hw, impactW_eq, inner_sub_left, real_inner_smul_left, StdGraph.inner_B_vel hG, mul_zero,
      sub_zero]
    exact inner_tanPerp' (y := ℓ.phase ξ) (ℓ.norm_vel ξ)
  obtain ⟨v, hv⟩ : ∃ v, v = projE (ℓ.rot.symm w) := ⟨_, rfl⟩
  have hd : ℓ.dpos ξ v = w := by rw [hv]; exact StdGraph.dpos_projE hperp
  have h2 := ((gradient_hAt (T := T) (i := i) (z := z) hG).1 v).2.2
  rw [hd, ← hw, real_inner_self_eq_norm_sq] at h2
  have h3 := ℓ.norm_le_norm_dpos ξ v
  rw [hd] at h3
  have h4 := real_inner_le_norm (∇ (T.hAt ℓ.toStdGraph i z) ξ) v
  rw [← hw]
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (∇ (T.hAt ℓ.toStdGraph i z) ξ))
    nlinarith

/-- The proof of Paper `lem:singularity` (the lower bound on `∇h`) when the closest point to the centre may be in the past:
if `⟪q,p⟫ ≤ (1 - θ) t` and `0 ≤ B ≤ t⁻¹` on `p^⊥`, then `‖w‖ ≥ θ ‖q_⊥‖`. -/
lemma mul_norm_tanPerp_le {c : E3} {y : E3 × E3} {B : E3 →ₗ[ℝ] E3} (hp : ‖y.2‖ = 1)
    (hB : ∀ v, ⟪v, y.2⟫ = 0 → 0 ≤ ⟪v, B v⟫) {t θ : ℝ} (ht : 0 < t) (hθ : θ ≤ 1)
    (hBt : ∀ v, ‖B v‖ ≤ t⁻¹ * ‖v‖) (hs : tanS c y ≤ (1 - θ) * t) :
    θ * ‖tanPerp c y‖ ≤ ‖tanW c B y‖ := by
  obtain ⟨u, hu⟩ : ∃ u, u = tanPerp c y := ⟨_, rfl⟩
  have h0 : 0 ≤ ⟪u, B u⟫ := hB u (by rw [hu]; exact inner_tanPerp' hp)
  have h1 : ⟪u, B u⟫ ≤ t⁻¹ * ‖u‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hBt u) (norm_nonneg u)
    nlinarith
  have h2 : tanS c y * ⟪u, B u⟫ ≤ (1 - θ) * ‖u‖ ^ 2 := by
    calc tanS c y * ⟪u, B u⟫ ≤ (1 - θ) * t * ⟪u, B u⟫ := mul_le_mul_of_nonneg_right hs h0
      _ ≤ (1 - θ) * t * (t⁻¹ * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) ht.le)
      _ = _ := by field_simp
  have h3 : θ * ‖u‖ ^ 2 ≤ ⟪u, tanW c B y⟫ := by
    rw [tanW, ← hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have h4 := h3.trans (real_inner_le_norm _ _)
  rw [← hu]
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h
    nlinarith

/-- The mass of `{|h| ≤ s}` for one obstacle: if at one point `ξ₀` of `D` the gradient of `h` is at
least `m`, and `δ` is small, `h` has slope at least `m/2` on `D` in the direction `-∇h(ξ₀)`. -/
lemma tangent_slab_mass (hP : T.IsConst P.toTableConst) (hℓ : P.IsStdPairOf T ℓ)
    (hE2 : P.distE ≤ 2) {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hq : ∀ ξ ∈ ℓ.D, ‖ℓ.pos ξ - T.ctr i z‖ ≤ R)
    (hδ : 2 * (slopeC P.b R * (1 + P.Z) * (2 * P.δ) ^ P.γ) ≤ m / 2) {ξ₀ : E2} (hξ₀ : ξ₀ ∈ ℓ.D)
    (hg : m ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ₀‖) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in {x | x ∈ ℓ.D ∧ -s < T.hAt ℓ.toStdGraph i z x ∧ T.hAt ℓ.toStdGraph i z x < s},
      ENNReal.ofReal (ℓ.ρ x) ≤ ENNReal.ofReal (8 * s / m * ℓ.bdry) := by
  have hG := hℓ.isGen
  obtain ⟨n, hn⟩ : ∃ n, n = ∇ (T.hAt ℓ.toStdGraph i z) ξ₀ := ⟨_, rfl⟩
  rw [← hn] at hg
  have hn0 : 0 < ‖n‖ := hm.trans_le hg
  obtain ⟨v, hv⟩ : ∃ v, v = -(‖n‖⁻¹ • n) := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  have hnv : ⟪n, v⟫ = -‖n‖ := by
    rw [hv, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hslope : ∀ x ∈ ℓ.D, fderiv ℝ (T.hAt ℓ.toStdGraph i z) x v ≤ -(m / 2) := fun x hx => by
    rw [fderiv_hAt_apply hG hx]
    have h1 := varsigma_hoelder' hP hG hR hx hξ₀ (hq x hx) (hq ξ₀ hξ₀)
    have hC := slopeC_nonneg P.b_pos hR
    have h2 : ‖ℓ.pos x - ℓ.pos ξ₀‖ ^ P.γ ≤ (2 * P.δ) ^ P.γ :=
      Real.rpow_le_rpow (norm_nonneg _) (hG.graph.norm_pos_sub_lt hx hξ₀).le P.γ_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (by linarith [P.Z_pos] : 0 ≤ 1 + P.Z))
    have h4 : ‖∇ (T.hAt ℓ.toStdGraph i z) x - n‖ ≤ m / 2 := by
      rw [hn, (gradient_hAt (hG.graph.contDiffAt_of_mem hx)).2,
        (gradient_hAt (hG.graph.contDiffAt_of_mem hξ₀)).2, ← smul_sub, norm_smul]
      norm_num
      linarith
    have h5 := (real_inner_le_norm (∇ (T.hAt ℓ.toStdGraph i z) x - n) v)
    rw [hv1, mul_one, inner_sub_left, hnv] at h5
    linarith
  refine (slab_mass_le hℓ.toIsStdPair hE2 (continuousOn_hAt_closure hG)
    (fun x hx => (contDiffAt_hAt (hG.graph.contDiffAt_of_mem hx)).differentiableAt one_ne_zero) hv1
    (by positivity) hslope (by linarith : -s < s)).trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

/-- The obstacles at a bounded distance from a point are boundedly many, uniformly in the point. -/
lemma exists_card_near (T : Table) (R : ℝ) : ∃ N : ℕ, ∀ a : E3,
    ∃ F : Finset (Fin T.k × (Fin 3 → ℤ)), F.card ≤ N ∧ ∀ b, ‖a - T.ctr b.1 b.2‖ ≤ R → b ∈ F := by
  classical
  have hfin := T.finite_near 0 fun _ => R + 2
  refine ⟨hfin.toFinset.card, fun a => ?_⟩
  obtain ⟨v, hv⟩ := exists_lattice_near a
  refine ⟨hfin.toFinset.image fun b => (b.1, b.2 + v), Finset.card_image_le, fun b hb => ?_⟩
  refine Finset.mem_image.2 ⟨(b.1, b.2 - v), hfin.mem_toFinset.2 ?_, by simp⟩
  have e1 : T.ctr b.1 b.2 = T.ctr b.1 (b.2 - v) + lattice v := by
    rw [← ctr_add_lattice, sub_add_cancel]
  have e : 0 - T.ctr b.1 (b.2 - v) = (a - T.ctr b.1 b.2) - (a - lattice v) := by rw [e1]; abel
  show ‖0 - T.ctr b.1 (b.2 - v)‖ ≤ R + 2
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add hb hv)

/-- A line that enters an obstacle transversally meets its interior. -/
lemma exists_mem_interior {y p : E3} (hp : ‖p‖ = 1) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hy : ‖y - T.ctr i z‖ = T.radius i) (hneg : ⟪p, y - T.ctr i z⟫ < 0) :
    ∃ u : ℝ, y + u • p ∈ interior T.scatterers := by
  refine ⟨-⟪p, y - T.ctr i z⟫, ?_⟩
  have h1 := line_sq (q := y) (c := T.ctr i z) hp (-⟪p, y - T.ctr i z⟫)
  rw [hy] at h1
  have h2 : ‖y + -⟪p, y - T.ctr i z⟫ • p - T.ctr i z‖ < T.radius i :=
    lt_of_pow_lt_pow_left₀ 2 (T.radius_pos i).le (by nlinarith)
  refine interior_mono (subset_iUnion₂ (s := fun i z => T.obstacle i z) i z)
    (Metric.ball_subset_interior_closedBall ?_)
  rw [mem_ball_iff_norm]
  exact h2

/-- If every orbit has a collision, then the table has finite horizon. -/
lemma IsConst.finiteHorizon {c : TableConst} (h : T.IsConst c) : T.FiniteHorizon := by
  intro q v hv
  obtain ⟨p, hpd⟩ : ∃ p, p = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have hv0 := norm_pos_iff.2 hv
  have hp : ‖p‖ = 1 := by rw [hpd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  suffices hs : ∃ t : ℝ, q + t • p ∈ interior T.scatterers by
    obtain ⟨t, ht⟩ := hs
    exact ⟨t * ‖v‖⁻¹, by rwa [mul_smul, ← hpd]⟩
  by_cases hq : q ∈ interior T.scatterers
  · exact ⟨0, by simpa using hq⟩
  by_cases hout : ∀ i z, ‖q - T.ctr i z‖ = T.radius i → 0 ≤ ⟪p, q - T.ctr i z⟫
  · obtain ⟨t, i, z, hc⟩ := (h.flight (q, p) ⟨hq, hp, hout⟩).1
    obtain ⟨u, hu⟩ := exists_mem_interior hp hc.2.1 hc.2.2
    exact ⟨t + u, by rwa [add_smul, ← add_assoc]⟩
  · push Not at hout
    obtain ⟨i, z, h1, h2⟩ := hout
    exact exists_mem_interior hp h1 h2

/-- A point of `𝔖_{-1}` has a tangential contact ahead, with an obstacle at bounded distance. -/
lemma exists_tangent_ahead {τmax s : ℝ} (h0 : 0 < s)
    (hmax : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax) {w : E3 × E3} (hw : w ∈ T.Sing s (-1))
    (hT : T.FiniteHorizon) {τmin : ℝ} (hg : T.SepBound τmin) (hs : s < τmin) :
    ‖w.2‖ = 1 ∧ ∃ b : Fin T.k × (Fin 3 → ℤ), tanH (T.ctr b.1 b.2) (T.radius b.1) w = 0 ∧
      tanS (T.ctr b.1 b.2) w ≤ 0 ∧ ‖w.1 - T.ctr b.1 b.2‖ ≤ T.radius b.1 + τmax := by
  have hwO := sigma_subset_Omega h0.le hw.1
  have hn : ¬ T.NoTang w := ((mem_sing_neg_one hT hg h0 hs).1 hw).2
  unfold NoTang at hn
  push Not at hn
  obtain ⟨t, ht0, ht1, i, z, h1, h2⟩ := hn
  have hp := hwO.2.1
  have h1' : ‖w.1 + t • w.2 - T.ctr i z‖ = T.radius i := h1
  have h2' : ⟪w.2, w.1 + t • w.2 - T.ctr i z⟫ = 0 := h2
  rw [line_inner hp, real_inner_comm, ← tanS] at h2'
  refine ⟨hp, (i, z), ?_, by show tanS (T.ctr i z) w ≤ 0; linarith, ?_⟩
  · have e1 := norm_line_sq (c := T.ctr i z) (r := T.radius i) hp t
    rw [h1', add_comm t, h2'] at e1
    show tanH (T.ctr i z) (T.radius i) w = 0
    linarith
  · have e : w.1 - T.ctr i z = (w.1 + t • w.2 - T.ctr i z) - t • w.2 := by abel
    show ‖w.1 - T.ctr i z‖ ≤ T.radius i + τmax
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h1', norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    linarith [(hmax w hwO).2]

end Table

end Billiard3D
