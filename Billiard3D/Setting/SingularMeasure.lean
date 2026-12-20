module

public import Billiard3D.Setting.BilliardMeasure
public import Billiard3D.Setting.SingularSets

/-!
# The measure of the singular sets (Paper `lem:sing` (second statement))

`μ^♭ = Table.muFlat s`, `𝔖_n = Table.Sing s n`; `0 < s < τmin`, the paper has `s = s_♭ = τmin/4`.

* `Table.muFlat_cthickening_sing`: `μ^♭{dist(·,𝔖_{-1}) ≤ r} ≤ C r`, with `C` depending only on the table
  (not even on `s`). As in the paper, a point of `Σ_♭` at distance `≤ r` from `𝔖_{-1}` has `|h_O| ≤ Const r` for
  one of finitely many obstacles `O`. The paper then bounds, for each `x`, the area of a set of velocities `p`, which
  needs `-⟪x - c_O, p⟫ ≥ 3 s_♭`. Here the lines with `|h_O| ≤ η` are measured directly: `μ` is `dω(p)` times
  the area of the disc of the lines parallel to `p`, and for each `p` those lines form an annulus, of area
  proportional to `η` (`lineMeasure_tanH_le`). No lower bound on the time of the tangency is needed.
* `Table.muFlat_sing`: `μ^♭(𝔖_n) = 0` for all `n ∈ ℤ`, by the invariance of `μ` under `𝓕` and `*`, as in the paper.
* `Table.tendsto_muFlat_sing`: `μ^♭{dist(·,𝔖_n) ≤ r} → 0`.
* `Table.singular_sets_measure`: the full statement of Paper `lem:sing` (both statements).

**Distances.** `ℝ³ × ℝ³` has in Mathlib the distance `max(‖q-q'‖, ‖p-p'‖)`, which is at most the one of
`ℝ⁶` used in the paper; so the sets `{dist ≤ r}` here contain those of the paper, and the estimates here imply those of the paper
with the same constants. The distance in the lift from the `ℤ³`-invariant set `𝔖_n` is the distance in the
torus. `Metric.cthickening r 𝔖` is `{dist(·,𝔖) ≤ r}` (empty if `𝔖` is).
-/

@[expose] public section

open Metric RealInnerProductSpace MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## The annulus of the lines almost tangent to a ball -/

section Annulus

variable {p : E3}

/-- The cylinder of height `1` over the disc `‖q_⊥‖² < a` of `p^⊥`. -/
def tube (p : E3) (a : ℝ) : Set E3 := {q | |⟪p, q⟫| < 1 / 2 ∧ ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 < a}

lemma measurableSet_tube (a : ℝ) : MeasurableSet (tube p a) := by
  have e : tube p a = {q | |⟪p, q⟫| < 1 / 2} ∩ {q | ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 < a} := rfl
  rw [e]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

lemma volume_tube (hp : ‖p‖ = 1) {a : ℝ} (ha : 0 < a) :
    volume (tube p a) = ENNReal.ofReal a * volume (tube p 1) := by
  obtain ⟨R, hR⟩ : ∃ R, R = √a := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ Real.sqrt_pos.2 ha
  have hR2 : R ^ 2 = a := by rw [hR]; exact Real.sq_sqrt ha.le
  let L : E3 →L[ℝ] E3 := R • ContinuousLinearMap.id ℝ E3 + (innerSL ℝ p).smulRight ((1 - R) • p)
  have hL : ∀ v, L v = R • v + ((1 - R) * ⟪p, v⟫) • p := by
    intro v
    simp only [L, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    module
  have hdet : L.det = a := by
    rw [det_rankTwo R ((1 - R) • p) 0 p L (fun v => by rw [hL, inner_zero_left]; module)]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hp, inner_zero_left]
    rw [← hR2]; ring
  have e : L ⁻¹' tube p a = tube p 1 := by
    ext v
    have e1 : ⟪p, L v⟫ = ⟪p, v⟫ := by
      rw [hL, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp]; ring
    have e2 : ‖L v‖ ^ 2 - ⟪p, v⟫ ^ 2 = a * (‖v‖ ^ 2 - ⟪p, v⟫ ^ 2) := by
      rw [hL, @norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hp, real_inner_comm, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        ← hR2]
      ring
    show |⟪p, L v⟫| < 1 / 2 ∧ ‖L v‖ ^ 2 - ⟪p, L v⟫ ^ 2 < a ↔ |⟪p, v⟫| < 1 / 2 ∧ ‖v‖ ^ 2 - ⟪p, v⟫ ^ 2 < 1
    rw [e1, e2]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h; by_contra h'; nlinarith [not_lt.1 h']
    · intro h; nlinarith
  have hne : LinearMap.det (L : E3 →ₗ[ℝ] E3) ≠ 0 := by
    have : LinearMap.det (L : E3 →ₗ[ℝ] E3) = a := hdet
    rw [this]; exact ha.ne'
  have h := Measure.addHaar_preimage_linearMap (volume : Measure E3) hne (tube p a)
  have hd : LinearMap.det (L : E3 →ₗ[ℝ] E3) = a := hdet
  have h' : volume (tube p 1) = ENNReal.ofReal a⁻¹ * volume (tube p a) := by
    rw [hd, abs_of_pos (inv_pos.2 ha)] at h
    rw [← e]
    exact h
  rw [h', ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

/-- A constant: the volume of a ball of radius `2`. -/
def volK : ℝ≥0∞ := volume (ball (0 : E3) 2)

lemma volK_lt_top : volK < ∞ := measure_ball_lt_top

lemma volume_tube_one_le : volume (tube p 1) ≤ volK := by
  refine measure_mono fun q hq => ?_
  rw [mem_ball_zero_iff]
  have h1 := abs_lt.1 hq.1
  have h2 := hq.2
  nlinarith [norm_nonneg q]

/-- The cylinder of height `1` over the annulus `|‖q_⊥‖² - ρ²| ≤ η` of `p^⊥`. -/
def annulus (p : E3) (ρ η : ℝ) : Set E3 :=
  {q | |⟪p, q⟫| < 1 / 2 ∧ |‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 - ρ ^ 2| ≤ η}

/-- The lines parallel to `p` with `|‖q_⊥‖² - ρ²| ≤ η`: the area of an annulus. -/
lemma volume_annulus (hp : ‖p‖ = 1) (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    volume (annulus p ρ η) ≤ ENNReal.ofReal (3 * η) * volK := by
  have hb : 0 < ρ ^ 2 + 2 * η := by positivity
  have hfin : volume (tube p 1) ≠ ∞ := (volume_tube_one_le.trans_lt volK_lt_top).ne
  refine le_trans ?_ (mul_le_mul_right (volume_tube_one_le (p := p)) _)
  have h1 : annulus p ρ η ⊆ tube p (ρ ^ 2 + 2 * η) := fun q hq =>
    ⟨hq.1, by linarith [(abs_le.1 hq.2).2]⟩
  rcases le_or_gt (ρ ^ 2) η with h | h
  · calc _ ≤ volume (tube p (ρ ^ 2 + 2 * η)) := measure_mono h1
      _ ≤ _ := by
        rw [volume_tube hp hb]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · have ha : 0 < ρ ^ 2 - η := by linarith
    have hsub : tube p (ρ ^ 2 - η) ⊆ tube p (ρ ^ 2 + 2 * η) := fun q hq => ⟨hq.1, by
      linarith [hq.2]⟩
    have h2 : annulus p ρ η ⊆ tube p (ρ ^ 2 + 2 * η) \ tube p (ρ ^ 2 - η) := fun q hq =>
      ⟨h1 hq, fun h' => by linarith [(abs_le.1 hq.2).1, h'.2]⟩
    calc _ ≤ volume (tube p (ρ ^ 2 + 2 * η) \ tube p (ρ ^ 2 - η)) := measure_mono h2
      _ = _ := by
        rw [measure_sdiff hsub (measurableSet_tube _).nullMeasurableSet
          (by rw [volume_tube hp ha]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
          volume_tube hp hb, volume_tube hp ha, ← ENNReal.sub_mul fun _ _ => hfin,
          ← ENNReal.ofReal_sub _ ha.le]
        congr 2; ring

end Annulus

/-- `h` is constant along the line. -/
lemma tanH_line {c : E3} {ρ : ℝ} {q p : E3} (hp : ‖p‖ = 1) (t : ℝ) :
    tanH c ρ (q + t • p, p) = tanH c ρ (q, p) := by
  have h1 : tanS c (q + t • p, p) = tanS c (q, p) + t := by
    have : q + t • p - c = (q - c) + t • p := by abel
    simp only [tanS, this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
    ring
  have h2 : tanPerp c (q + t • p, p) = tanPerp c (q, p) := by
    simp only [tanPerp, h1]; module
  rw [tanH, tanH, h2]

/-- The measure of the lines with `|h| ≤ η` for the ball `B(c,ρ)`. -/
lemma lineMeasure_tanH_le (c : E3) (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    lineMeasure {y | |tanH c ρ y| ≤ η} ≤ ENNReal.ofReal (3 * η) * volK * area univ := by
  have hA : MeasurableSet {y : E3 × E3 | |tanH c ρ y| ≤ η} := by
    have h := measurable_tanH (c := c) (r := ρ)
    exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [lineMeasure, Measure.restrict_apply hA, Measure.prod_apply_symm (hA.inter measurableSet_lineSlab),
    ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_area] with p hp
  refine le_trans (le_of_eq ?_) (volume_annulus hp ρ hη)
  obtain ⟨w, hw⟩ : ∃ w, w = c - ⟪p, c⟫ • p := ⟨_, rfl⟩
  rw [← measure_preimage_add_right volume w]
  congr 1
  ext q
  have e1 : ⟪p, q + w⟫ = ⟪p, q⟫ := by
    rw [hw, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have e0 : q + w - c = q - ⟪p, c⟫ • p := by rw [hw]; abel
  have e2 : tanS c (q + w, p) = ⟪p, q⟫ - ⟪p, c⟫ := by
    simp only [tanS, e0, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp,
      real_inner_comm p q]
    ring
  have e3 : tanH c ρ (q + w, p) = ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 - ρ ^ 2 := by
    rw [tanH_eq (y := (q + w, p)) hp, e2]
    simp only [e0]
    rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs,
      real_inner_comm p q]
    ring
  show |tanH c ρ (q + w, p)| ≤ η ∧ |⟪p, q + w⟫| < 1 / 2 ↔
    |⟪p, q⟫| < 1 / 2 ∧ |‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 - ρ ^ 2| ≤ η
  rw [e1, e3, and_comm]

/-- The measure `⟪p,n⟫ dA dω` of the states that leave `B(c,r)` along a line with `|h| ≤ η` for another
ball `B(c',ρ)`. -/
lemma outMeasure_tanH_le {c : E3} {r : ℝ} (hr : 0 < r) (c' : E3) (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    outMeasure c r {x | |tanH c' ρ x| ≤ η} ≤ ENNReal.ofReal (3 * η) * volK * area univ := by
  have hA : MeasurableSet {y : E3 × E3 | |tanH c' ρ y| ≤ η} := by
    have h := measurable_tanH (c := c') (r := ρ)
    exact measurableSet_le (by fun_prop) (by fun_prop)
  refine le_trans ?_ (lineMeasure_tanH_le c' ρ hη)
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_exitAt hr (measurable_one.indicator hA)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_lineMeasure] with y hy
  refine (indicator_le_self _ _ y).trans (le_of_eq ?_)
  have e : tanH c' ρ (exitAt c r y) = tanH c' ρ y := tanH_line hy _
  have e' : exitAt c r y ∈ {y : E3 × E3 | |tanH c' ρ y| ≤ η} ↔ y ∈ {y : E3 × E3 | |tanH c' ρ y| ≤ η} := by
    simp only [mem_ofPred_eq, e]
  by_cases h : y ∈ {y : E3 × E3 | |tanH c' ρ y| ≤ η}
  · rw [indicator_of_mem h, indicator_of_mem (e'.2 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (mt e'.1 h)]

/-- `h` is Lipschitz on bounded sets. -/
lemma abs_tanH_sub_le' {c : E3} {ρ R d : ℝ} {y y' : E3 × E3} (hp : ‖y.2‖ = 1) (hp' : ‖y'.2‖ = 1)
    (hq : ‖y.1 - c‖ ≤ R) (hq' : ‖y'.1 - c‖ ≤ R) (h1 : ‖y.1 - y'.1‖ ≤ d) (h2 : ‖y.2 - y'.2‖ ≤ d) :
    |tanH c ρ y - tanH c ρ y'| ≤ (4 * R + 2 * R ^ 2) * d := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hq
  have hd : 0 ≤ d := (norm_nonneg _).trans h1
  have s1 := abs_tanS_le hp hq
  have s2 := abs_tanS_le hp' hq'
  have s3 : |tanS c y - tanS c y'| ≤ d + R * d := by
    have e : tanS c y - tanS c y' = ⟪y.1 - y'.1, y.2⟫ + ⟪y'.1 - c, y.2 - y'.2⟫ := by
      have : y.1 - y'.1 = (y.1 - c) - (y'.1 - c) := by abel
      rw [this, inner_sub_left, inner_sub_right, tanS, tanS]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hp, mul_one]; exact h1
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hq' h2 (norm_nonneg _) hR)
  have n1 : |‖y.1 - c‖ - ‖y'.1 - c‖| ≤ d := by
    have := abs_norm_sub_norm_le (y.1 - c) (y'.1 - c)
    rw [sub_sub_sub_cancel_right] at this
    exact this.trans h1
  have n2 : |‖y.1 - c‖ + ‖y'.1 - c‖| ≤ 2 * R := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have s4 : |tanS c y + tanS c y'| ≤ 2 * R := (abs_add_le _ _).trans (by linarith)
  have e : tanH c ρ y - tanH c ρ y' = (‖y.1 - c‖ + ‖y'.1 - c‖) * (‖y.1 - c‖ - ‖y'.1 - c‖) -
      (tanS c y + tanS c y') * (tanS c y - tanS c y') := by
    rw [tanH_eq hp, tanH_eq hp']; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul n2 n1 (abs_nonneg _) (by positivity)
  have a2 := mul_le_mul s4 s3 (abs_nonneg _) (by positivity)
  linarith

namespace Table

variable {T : Table}

/-! ## Time reversal on `Σ_♭` -/

lemma measurable_starb (s : ℝ) : Measurable (T.starb s) :=
  (continuous_flow0 s).measurable.comp (measurable_star.comp (continuous_flow0 (-s)).measurable)

/-- `μ^♭` is invariant under `z ↦ z^*` (proof of Paper `lem:sing`). -/
theorem muFlat_preimage_starb {τmin s : ℝ} (hg : T.SepBound τmin) (hs : s < τmin)
    {A : Set (E3 × E3)} (hA : MeasurableSet A) : T.muFlat s (T.starb s ⁻¹' A) = T.muFlat s A := by
  have hm := (continuous_flow0 s).measurable hA
  rw [muFlat_apply hg hs (measurable_starb s hA), muFlat_apply hg hs hA,
    ← measurePreserving_star.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext x
  show T.starb s (flow0 s x) ∈ A ↔ flow0 s (T.star x) ∈ A
  rw [starb_flow0]

/-! ## The neighbourhoods of `𝔖_{-1}` -/

/-- A point of `𝔖_{-1}` is on a line tangent to an obstacle at bounded distance. -/
lemma exists_tangent_of_sing (hT : T.FiniteHorizon) {τmin s τmax : ℝ} (hg : T.SepBound τmin)
    (h0 : 0 < s) (hs : s < τmin) (hmax : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax)
    {w : E3 × E3} (hw : w ∈ T.Sing s (-1)) :
    ‖w.2‖ = 1 ∧ ∃ b : Fin T.k × (Fin 3 → ℤ), tanH (T.ctr b.1 b.2) (T.radius b.1) w = 0 ∧
      ‖w.1 - T.ctr b.1 b.2‖ ≤ T.radius b.1 + τmax := by
  have hwO := sigma_subset_Omega h0.le hw.1
  have hn : ¬ T.NoTang w := by
    intro hn
    refine hw.2 ?_
    have e := reg_neg (T := T) s (m := 1) le_rfl
    rw [Nat.cast_one] at e
    rw [e, mem_regF_iff hT hg h0 hs]
    exact ⟨hw.1, fwd_succ.2 ⟨hn, fwd_zero _⟩⟩
  unfold NoTang at hn
  push Not at hn
  obtain ⟨t, ht0, ht1, i, z, h1, h2⟩ := hn
  have hp := hwO.2.1
  have h1' : ‖w.1 + t • w.2 - T.ctr i z‖ = T.radius i := h1
  have h2' : ⟪w.2, w.1 + t • w.2 - T.ctr i z⟫ = 0 := h2
  refine ⟨hp, (i, z), ?_, ?_⟩
  · have e1 := norm_line_sq (c := T.ctr i z) (r := T.radius i) hp t
    rw [line_inner hp, real_inner_comm, ← tanS] at h2'
    rw [h1', add_comm t, h2'] at e1
    show tanH (T.ctr i z) (T.radius i) w = 0
    linarith
  · have e : w.1 - T.ctr i z = (w.1 + t • w.2 - T.ctr i z) - t • w.2 := by abel
    show ‖w.1 - T.ctr i z‖ ≤ T.radius i + τmax
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h1', norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    linarith [(hmax w hwO).2]

/-- The linear bound of Paper `lem:sing` (second statement): `μ^♭{dist(·,𝔖_{-1}) ≤ r} ≤ C r` for all `r > 0`. The constant depends only on the table. -/
theorem muFlat_cthickening_sing (hT : T.FiniteHorizon) :
    ∃ C : ℝ, 0 < C ∧ ∀ τmin s, T.SepBound τmin → 0 < s → s < τmin → ∀ r > 0,
      T.muFlat s (cthickening r (T.Sing s (-1))) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨τmax, hmax⟩ := exists_tau1_le hT
  obtain ⟨R₀, hR₀⟩ := Finite.bddAbove_range T.radius
  have hR₀' : ∀ i, T.radius i ≤ R₀ := fun i => hR₀ ⟨i, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = |R₀| + |τmax| + 2 := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = (4 * R + 2 * R ^ 2) * 2 := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; positivity
  have hBfin : ∀ i : Fin T.k, {b : Fin T.k × (Fin 3 → ℤ) | ‖T.ctr i 0 - T.ctr b.1 b.2‖ ≤
      T.radius b.1 + (T.radius i + 2 * τmax + 2)}.Finite := fun i =>
    T.finite_near (T.ctr i 0) fun j => T.radius j + (T.radius i + 2 * τmax + 2)
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0∞, D = (T.cellMeasure univ)⁻¹ * ∑' i : Fin T.k,
      ((hBfin i).toFinset.card : ℝ≥0∞) * (ENNReal.ofReal (3 * L) * volK * area univ) := ⟨_, rfl⟩
  have hDfin : D ≠ ∞ := by
    rw [hD, tsum_fintype]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (cell_ne_zero hT)) (ENNReal.sum_ne_top.2 ?_)
    exact fun i _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volK_lt_top.ne) (measure_ne_top _ _))
  refine ⟨D.toReal + 1, by positivity, fun τmin s hg h0 hs r hr => ?_⟩
  have hprob := isProbabilityMeasure_muFlat hg hs hT
  rcases le_or_gt 1 r with hr1 | hr1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [ENNReal.toReal_nonneg (a := D)])
  have hm : MeasurableSet (cthickening r (T.Sing s (-1))) := isClosed_cthickening.measurableSet
  have hm' := (continuous_flow0 s).measurable hm
  have key : ∀ i : Fin T.k, T.outO (i, 0) (flow0 s ⁻¹' cthickening r (T.Sing s (-1)))
      ≤ ((hBfin i).toFinset.card : ℝ≥0∞) *
        (ENNReal.ofReal (3 * (L * r)) * volK * area univ) := by
    intro i
    have hincl : ∀ᵐ x ∂T.outO (i, 0), x ∈ flow0 s ⁻¹' cthickening r (T.Sing s (-1)) →
        x ∈ ⋃ b ∈ (hBfin i).toFinset, {x | |tanH (T.ctr b.1 b.2) (T.radius b.1) x| ≤ L * r} := by
      filter_upwards [ae_outO (T := T) (i, 0)] with x hx hxr
      have hxM := MPos_subset_M hx.1
      have hp : ‖x.2‖ = 1 := hx.1.1
      have hxs : ‖x.1 - T.ctr i 0‖ = T.radius i := hx.2
      have hlt : infEDist (flow0 s x) (T.Sing s (-1)) < ENNReal.ofReal (2 * r) :=
        lt_of_le_of_lt (mem_cthickening_iff.1 hxr)
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
      obtain ⟨w, hw, hd⟩ := infEDist_lt_iff.1 hlt
      rw [edist_lt_ofReal, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd
      obtain ⟨hwp, b, hb1, hb2⟩ := exists_tangent_of_sing hT hg h0 hs hmax hw
      have hsτ : s ≤ τmax := hs.le.trans ((hg.le_tau1 hxM (hmax x (M_subset_Omega hxM)).1).trans
        (hmax x (M_subset_Omega hxM)).2)
      have hz : ‖(flow0 s x).1 - T.ctr b.1 b.2‖ ≤ T.radius b.1 + τmax + 2 := by
        have e : (flow0 s x).1 - T.ctr b.1 b.2
            = ((flow0 s x).1 - w.1) + (w.1 - T.ctr b.1 b.2) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        linarith [hd.1]
      have hx1 : ‖T.ctr i 0 - T.ctr b.1 b.2‖ ≤ T.radius b.1 + (T.radius i + 2 * τmax + 2) := by
        have e : T.ctr i 0 - T.ctr b.1 b.2
            = ((flow0 s x).1 - T.ctr b.1 b.2) - s • x.2 - (x.1 - T.ctr i 0) := by
          simp only [flow0]; abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have := norm_sub_le ((flow0 s x).1 - T.ctr b.1 b.2) (s • x.2)
        rw [norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos h0] at this
        rw [hxs]
        linarith
      refine mem_iUnion₂.2 ⟨b, (hBfin i).mem_toFinset.2 hx1, ?_⟩
      have hRb : T.radius b.1 + τmax + 2 ≤ R := by
        rw [hR]; linarith [hR₀' b.1, le_abs_self R₀, le_abs_self τmax]
      have hLip := abs_tanH_sub_le' (c := T.ctr b.1 b.2) (ρ := T.radius b.1) (R := R) (d := 2 * r)
        (y := flow0 s x) (y' := w) hp hwp (hz.trans hRb) (by linarith) hd.1.le hd.2.le
      rw [hb1, sub_zero] at hLip
      have e : tanH (T.ctr b.1 b.2) (T.radius b.1) (flow0 s x)
          = tanH (T.ctr b.1 b.2) (T.radius b.1) x := tanH_line hp s
      rw [e] at hLip
      show |_| ≤ L * r
      refine hLip.trans (le_of_eq ?_)
      rw [hL]; ring
    refine (measure_mono_ae hincl).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ fun b _ =>
      outMeasure_tanH_le (T.radius_pos i) (T.ctr b.1 b.2) (T.radius b.1) (mul_pos hLpos hr)).trans ?_
    rw [nsmul_eq_mul]
  have hfinal : T.mu (flow0 s ⁻¹' cthickening r (T.Sing s (-1))) ≤ D * ENNReal.ofReal r := by
    rw [← lintegral_indicator_one hm', lintegral_mu, hD, mul_assoc, ← ENNReal.tsum_mul_right]
    refine mul_le_mul_right (tsum_le_tsum fun i => ?_) _
    rw [lintegral_indicator_one hm']
    refine (key i).trans (le_of_eq ?_)
    rw [← mul_assoc 3 L r, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * L)]
    ring
  rw [muFlat_apply hg hs hm]
  refine hfinal.trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_toReal hDfin]
  exact ENNReal.ofReal_le_ofReal (by simp)

/-! ## The singular sets have measure zero -/

section
variable (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hT hg h0 hs

lemma muFlat_sing_one : T.muFlat s (T.Sing s (-1)) = 0 := by
  obtain ⟨C, hC, h⟩ := muFlat_cthickening_sing hT
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r)) (𝓝 0) (𝓝 (ENNReal.ofReal (C * 0))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (self_subset_cthickening _)).trans (h τmin s hg h0 hs r hr)

/-- For `μ`-almost every state, no flight in the future has a tangential contact. -/
lemma ae_fwd : ∀ᵐ x ∂T.mu, ∀ m, T.Fwd m x := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = flow0 s ⁻¹' T.Sing s (-1) := ⟨_, rfl⟩
  have hSm : MeasurableSet (T.Sing s (-1)) := (sing_closed hT hg h0 hs (-1)).measurableSet
  have hQm : MeasurableSet Q := hQ ▸ (continuous_flow0 s).measurable hSm
  have hper : IsPeriodic Q := by
    have h1 : ∀ v x, x ∈ Q → tshift v x ∈ Q := by
      intro v x hx
      rw [hQ, mem_preimage] at hx ⊢
      rw [flow0_tshift]
      exact sing_tshift hT hg h0 hs (-1) v _ hx
    refine fun v x => ⟨fun hx => ?_, h1 v x⟩
    have h2 := h1 (-v) _ hx
    have e : tshift (-v) (tshift v x) = x := by
      have e1 : lattice v + lattice (-v) = 0 := by
        rw [← lattice_add, add_neg_cancel, lattice_zero]
      simp only [tshift, add_assoc, e1, add_zero]
    rwa [e] at h2
  have hiter : ∀ j, MeasurableSet (T.F^[j] ⁻¹' Q) ∧ T.mu (T.F^[j] ⁻¹' Q) = 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨hQm, ?_⟩
      show T.mu Q = 0
      rw [hQ, ← muFlat_apply hg hs hSm]
      exact muFlat_sing_one hT hg h0 hs
    | succ j ih =>
      have e : T.F^[j + 1] ⁻¹' Q = T.F ⁻¹' (T.F^[j] ⁻¹' Q) := by
        ext x; simp only [mem_preimage, Function.iterate_succ_apply]
      rw [e]
      refine ⟨measurable_F ih.1, ?_⟩
      rw [mu_preimage_F hT ih.1 fun v x => ?_]
      · exact ih.2
      · rw [mem_preimage, iterate_F_tshift, hper v, mem_preimage]
  have hall : ∀ᵐ x ∂T.mu, ∀ j, x ∉ T.F^[j] ⁻¹' Q :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (hiter j).2
  filter_upwards [hall, ae_mu] with x hx hxM m j _
  have hy := MPos_subset_M (iterate_mem_MPos hT hxM j)
  by_contra hn
  refine hx j ?_
  rw [mem_preimage, hQ, mem_preimage]
  refine ⟨hg.flow0_mem_sigma hs hy, fun hreg => hn ?_⟩
  have e := reg_neg (T := T) s (m := 1) le_rfl
  rw [Nat.cast_one] at e
  rw [e, mem_regF_iff hT hg h0 hs] at hreg
  exact (hg.noTang_flow0 h0 hs hy (hasCol_M hT hy)).1 (fwd_succ.1 hreg.2).1

/-- Paper `lem:sing` (second statement): the singular sets have measure zero. -/
theorem muFlat_sing (n : ℤ) : T.muFlat s (T.Sing s n) = 0 := by
  rw [muFlat_apply hg hs (sing_closed hT hg h0 hs n).measurableSet,
    measure_eq_zero_iff_ae_notMem]
  have h1 := ae_fwd hT hg h0 hs
  have h2 : ∀ᵐ x ∂T.mu, ∀ m, T.Fwd m (T.star x) :=
    measurePreserving_star.quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2, ae_mu] with x k1 k2 hx hxS
  have hM := MPos_subset_M hx
  refine hxS.2 ?_
  cases n with
  | ofNat n => exact (flow0_mem_regB_iff hT hg h0 hs hM).2 ⟨hx, k2 n⟩
  | negSucc m =>
    exact (mem_regF_iff hT hg h0 hs).2
      ⟨hg.flow0_mem_sigma hs hM, (fwd_flow0 hT hg h0 hs hM).2 (k1 _)⟩

/-- Paper `lem:sing` (second statement): `μ^♭{dist(·,𝔖_n) ≤ r} → 0` as `r → 0`. -/
theorem tendsto_muFlat_sing (n : ℤ) :
    Tendsto (fun r => T.muFlat s (cthickening r (T.Sing s n))) (𝓝 0) (𝓝 0) := by
  have := isProbabilityMeasure_muFlat hg hs hT
  have h := tendsto_measure_cthickening_of_isClosed (μ := T.muFlat s) (s := T.Sing s n)
    ⟨1, one_pos, measure_ne_top _ _⟩ (sing_closed hT hg h0 hs n)
  rwa [muFlat_sing hT hg h0 hs n] at h

end

/-- **Paper `lem:sing`** Let `T` be a table with finite horizon; there is `C`, depending only on `T`, such that,
if the obstacles are at distance at least `τmin` from each other and `0 < s < τmin` (Paper: `s = s_♭ = τmin/4`):
* `ℜ_n` is open in `Σ_♭`, `n ∈ ℤ`; on `ℜ_{-m}`, `m ≥ 1`, the maps `𝓕_♭^j`, `j ≤ m`, are continuous and the
  obstacles of the first `m` collisions are locally constant; on `ℜ_n`, `n ≥ 0`, the maps `𝓕_♭^{-j}`, `j ≤ n`,
  are well defined and continuous, and the obstacles of the last `n + 1` collisions are locally constant;
* `𝔖_n` is compact (in the torus), `μ^♭(𝔖_n) = 0`, `μ^♭{dist(·,𝔖_n) ≤ r} → 0` as `r → 0`, and
  `μ^♭{dist(·,𝔖_{-1}) ≤ r} ≤ C r` for all `r > 0`.

The distance is `max(‖q-q'‖, ‖p-p'‖)`, at most the one of `ℝ⁶`: see the beginning of the file. -/
theorem singular_sets_measure (hT : T.FiniteHorizon) :
    ∃ C : ℝ, 0 < C ∧ ∀ τmin s, T.SepBound τmin → 0 < s → s < τmin →
      (∀ n : ℤ, ∃ O, IsOpen O ∧ T.Reg s n = T.Sigma s ∩ O) ∧
      (∀ m : ℕ, 1 ≤ m →
        (∀ j ≤ m, ContinuousOn (T.Fb s)^[j] (T.Reg s (-m))) ∧
        ∀ z ∈ T.Reg s (-m), ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ j < m, ∀ i v,
          T.IsCol (T.F^[j] y) i v (T.tau1 (T.F^[j] y)) ↔
            T.IsCol (T.F^[j] z) i v (T.tau1 (T.F^[j] z))) ∧
      (∀ n : ℕ,
        (∀ j ≤ n, ContinuousOn (T.Fbinv s j) (T.Reg s n)) ∧
        (∀ j ≤ n, ∀ z ∈ T.Reg s n, T.Fbinv s j z ∈ T.Sigma s ∧ (T.Fb s)^[j] (T.Fbinv s j z) = z ∧
          ∀ y ∈ T.Sigma s, (T.Fb s)^[j] y = z → y = T.Fbinv s j z) ∧
        ∀ z ∈ T.Reg s n, ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ j ≤ n, ∀ i v,
          T.LastObs s (T.Fbinv s j y) i v ↔ T.LastObs s (T.Fbinv s j z) i v) ∧
      (∀ n : ℤ, IsCompact (torusProj '' T.Sing s n) ∧ T.muFlat s (T.Sing s n) = 0 ∧
        Tendsto (fun r => T.muFlat s {z ∈ T.Sigma s | z ∈ cthickening r (T.Sing s n)})
          (𝓝[>] 0) (𝓝 0)) ∧
      ∀ r > 0, T.muFlat s {z ∈ T.Sigma s | z ∈ cthickening r (T.Sing s (-1))}
        ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨C, hC, h⟩ := muFlat_cthickening_sing hT
  refine ⟨C, hC, fun τmin s hg h0 hs => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := singular_sets hT hg h0 hs
  have hsub : ∀ (n : ℤ) (r : ℝ), {z ∈ T.Sigma s | z ∈ cthickening r (T.Sing s n)}
      ⊆ cthickening r (T.Sing s n) := fun _ _ _ hz => hz.2
  refine ⟨a1, a2, a3, fun n => ⟨(a4 n).2.2, muFlat_sing hT hg h0 hs n, ?_⟩, fun r hr =>
    (measure_mono (hsub _ _)).trans (h τmin s hg h0 hs r hr)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_muFlat_sing hT hg h0 hs n).mono_left nhdsWithin_le_nhds) (fun _ => zero_le)
    fun r => measure_mono (hsub _ _)

end Table

end Billiard3D

end
