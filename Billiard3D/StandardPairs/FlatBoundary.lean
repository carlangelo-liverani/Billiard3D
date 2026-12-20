module

public import Billiard3D.StandardPairs.Tangents
public import Billiard3D.StandardPairs.BoundaryConnected

/-!
# The boundary of an admissible set near almost every point (for Paper `app:density`)

In the coordinates `(z₁,z₂)` with origin `x ∈ ∂D` and axis `e` (`chart x e`), `FlatAt D x e r ε η`
says that the points of `∂D` with `|z₁|, |z₂| ≤ r` are of two kinds: those of a set `E`, contained in
`|z₂| ≤ ε |z₁|` and with at most one point on each line `z₁ = const`; the others, whose projections
on the axes have measure at most `η r`. At `ℋ¹`-almost every point of `∂D` this holds, for each
`ε, η > 0`, if `r` is small (`ae_flatAt`).

* Densities: most of the vertical and horizontal segments in `{ε r < z₂ < r, |z₁| < r}` do not meet
  `∂D`, so they are either contained in `D` or disjoint from it, all in the same way
  (`FlatAt.half_box`).
* `app:density`: if the density is zero, there are a horizontal and a vertical segment, near `x`,
  that do not meet `D` (`FlatAt.exists_lines`).
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Coordinates -/

/-- The coordinates with origin `x` and axes `e`, `rot90 e`. -/
def chart (x e : E2) (z : ℝ × ℝ) : E2 := x + (z.1 • e + z.2 • rot90 e)

lemma continuous_chart (x e : E2) : Continuous (chart x e) := by unfold chart; fun_prop

lemma rot90_neg (e : E2) : rot90 (-e) = -rot90 e := by ext i; fin_cases i <;> simp

section Chart

variable {x e : E2}

lemma chart_neg (z : ℝ × ℝ) : chart x (-e) z = chart x e (-z) := by
  simp [chart, rot90_neg]

lemma inner_rot90_rot90 : ⟪rot90 e, rot90 e⟫ = ⟪e, e⟫ := by simp

lemma inner_self_rot90 : ⟪e, rot90 e⟫ = 0 := by simp [inner_E2]; ring

lemma inner_chart_fst (he : ‖e‖ = 1) (z : ℝ × ℝ) : ⟪chart x e z - x, e⟫ = z.1 := by
  rw [chart, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_rot90_self, real_inner_self_eq_norm_sq, he]; ring

lemma inner_chart_snd (he : ‖e‖ = 1) (z : ℝ × ℝ) : ⟪chart x e z - x, rot90 e⟫ = z.2 := by
  rw [chart, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_rot90_rot90, inner_self_rot90, real_inner_self_eq_norm_sq, he]; ring

lemma chart_inner (he : ‖e‖ = 1) (y : E2) : chart x e (⟪y - x, e⟫, ⟪y - x, rot90 e⟫) = y := by
  have h := norm_sq_E2 e
  rw [he] at h
  ext i
  fin_cases i
  · simp [chart, inner_E2]; linear_combination (x 0 - y 0) * h
  · simp [chart, inner_E2]; linear_combination (x 1 - y 1) * h

lemma dist_chart_sq (he : ‖e‖ = 1) (z : ℝ × ℝ) : dist (chart x e z) x ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [dist_eq_norm, chart, add_sub_cancel_left, norm_add_sq_real, norm_smul, norm_smul,
    norm_rot90, he, real_inner_smul_left, real_inner_smul_right, inner_self_rot90]
  simp [sq_abs]

lemma chart_mem_ball (he : ‖e‖ = 1) {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r) :
    chart x e z ∈ ball x r ↔ z.1 ^ 2 + z.2 ^ 2 < r ^ 2 := by
  rw [mem_ball, ← dist_chart_sq he, sq_lt_sq₀ dist_nonneg hr.le]

lemma measurePreserving_chart (he : ‖e‖ = 1) : MeasurePreserving (chart x e) := by
  let L : E2 →ₗ[ℝ] E2 :=
    { toFun := fun w => w 0 • e + w 1 • rot90 e
      map_add' := fun v w => by simp only [PiLp.add_apply]; module
      map_smul' := fun c w => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  let U : E2 →ₗᵢ[ℝ] E2 := ⟨L, fun w => by
    have h : ‖L w‖ ^ 2 = ‖w‖ ^ 2 := by
      change ‖w 0 • e + w 1 • rot90 e‖ ^ 2 = _
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_rot90, he, real_inner_smul_left,
        real_inner_smul_right, inner_self_rot90, norm_sq_E2]
      simp [sq_abs]
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h⟩
  have h1 : MeasurePreserving (U.toLinearIsometryEquiv rfl) := LinearIsometryEquiv.measurePreserving _
  have h2 : MeasurePreserving (fun z : ℝ × ℝ => (!₂[z.1, z.2] : E2)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have h3 := (measurePreserving_add_left (volume : Measure E2) x).comp (h1.comp h2)
  exact h3

end Chart

/-! ## The structure of the boundary near a point -/

/-- In the box `|z₁|, |z₂| ≤ r` of the coordinates `chart x e`, the points of `∂D` are either in a set
`E`, contained in the cone `|z₂| ≤ ε |z₁|` and with at most one point on each line `z₁ = const`, or
their projections are in the sets `N₁`, `N₂` of measure at most `η r`. -/
def FlatAt (D : Set E2) (x e : E2) (r ε η : ℝ) : Prop :=
  ∃ (N₁ N₂ : Set ℝ) (E : Set (ℝ × ℝ)), volume N₁ ≤ ENNReal.ofReal (η * r) ∧
    volume N₂ ≤ ENNReal.ofReal (η * r) ∧ (∀ z ∈ E, ∀ z' ∈ E, z.1 = z'.1 → z = z') ∧
    ∀ z, chart x e z ∈ frontier D → |z.1| ≤ r → |z.2| ≤ r →
      (z ∈ E ∧ |z.2| ≤ ε * |z.1|) ∨ (z.1 ∈ N₁ ∧ z.2 ∈ N₂)

/-- The projection of a set on a direction has measure at most the length of the set. -/
lemma volume_image_inner_le {x u : E2} (hu : ‖u‖ = 1) (B : Set E2) :
    volume ((fun y => ⟪y - x, u⟫) '' B) ≤ μH[1] B := by
  have h : LipschitzWith 1 fun y : E2 => ⟪y - x, u⟫ := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul, dist_eq_norm,
      sub_sub_sub_cancel_right]
    have := abs_real_inner_le_norm (y - y') u
    rwa [hu, mul_one] at this
  have := h.hausdorffMeasure_image_le zero_le_one B
  rwa [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at this

/-- For `ℋ¹`-almost every `x ∈ ∂D`, the boundary is flat at all small scales. -/
theorem ae_flatAt {D : Set E2} (hD : Admissible D) : ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ frontier D →
    ∃ e : E2, ‖e‖ = 1 ∧ ∀ ε > 0, ∀ η > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      FlatAt D x e r ε η ∧ FlatAt D x (-e) r ε η := by
  filter_upwards [exists_tangent isClosed_frontier.measurableSet hD.curveCovered hD.length_lt_top]
    with x hx hxD
  obtain ⟨e, E, he, hE, hinj, hcone, hsmall⟩ := hx hxD
  refine ⟨e, he, fun ε hε η hη => ?_⟩
  have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) := (continuous_const_mul 2).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (0 : ℝ) < r := hr
      simp only [mem_Ioi]; linarith
  have key : ∀ u : E2, u = e ∨ u = -e → ∀ r : ℝ, 0 < r →
      (∀ y ∈ E, dist y x ≤ 2 * r → |⟪y - x, rot90 e⟫| ≤ ε * |⟪y - x, e⟫|) →
      μH[1] ((frontier D \ E) ∩ closedBall x (2 * r)) ≤ ENNReal.ofReal (η / 2 * (2 * r)) →
      FlatAt D x u r ε η := by
    intro u hu r hr h1 h2
    have hun : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp [he]
    set B := (frontier D \ E) ∩ closedBall x (2 * r) with hB
    have e1 : η / 2 * (2 * r) = η * r := by ring
    rw [e1] at h2
    have habs : ∀ w : E2, |⟪w, u⟫| = |⟪w, e⟫| ∧ |⟪w, rot90 u⟫| = |⟪w, rot90 e⟫| := fun w => by
      rcases hu with rfl | rfl <;> simp [rot90_neg, inner_neg_right, abs_neg]
    refine ⟨(fun y => ⟪y - x, u⟫) '' B, (fun y => ⟪y - x, rot90 u⟫) '' B, chart x u ⁻¹' E,
      (volume_image_inner_le hun B).trans h2,
      (volume_image_inner_le (by rw [norm_rot90, hun]) B).trans h2, fun z hz z' hz' hzz => ?_,
      fun z hz hz1 hz2 => ?_⟩
    · have h3 := hinj _ hz _ hz' (by
        have h4 : ⟪chart x u z - chart x u z', u⟫ = 0 := by
          rw [← sub_sub_sub_cancel_right _ _ x, inner_sub_left, inner_chart_fst hun,
            inner_chart_fst hun, hzz, sub_self]
        have := (habs (chart x u z - chart x u z')).1
        rw [h4, abs_zero] at this
        exact abs_eq_zero.1 this.symm)
      refine Prod.ext hzz ?_
      have := congrArg (fun y => ⟪y - x, rot90 u⟫) h3
      simpa only [inner_chart_snd hun] using this
    · have hd : dist (chart x u z) x ≤ 2 * r := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [dist_chart_sq hun]
        have a1 := sq_le_sq' (by linarith [neg_abs_le z.1]) ((le_abs_self z.1).trans hz1)
        have a2 := sq_le_sq' (by linarith [neg_abs_le z.2]) ((le_abs_self z.2).trans hz2)
        nlinarith
      by_cases hzE : chart x u z ∈ E
      · refine Or.inl ⟨hzE, ?_⟩
        have := h1 _ hzE hd
        rwa [← (habs _).1, ← (habs _).2, inner_chart_fst hun, inner_chart_snd hun] at this
      · exact Or.inr ⟨⟨_, ⟨⟨hz, hzE⟩, hd⟩, inner_chart_fst hun z⟩,
          ⟨_, ⟨⟨hz, hzE⟩, hd⟩, inner_chart_snd hun z⟩⟩
  filter_upwards [h2.eventually (hcone ε hε), h2.eventually (hsmall (η / 2) (half_pos hη)),
    self_mem_nhdsWithin] with r h1 h3 hr
  exact ⟨key e (Or.inl rfl) r hr h1 h3, key (-e) (Or.inr rfl) r hr h1 h3⟩

/-! ## Segments that do not meet the boundary -/

/-- A connected set that does not meet `∂D` is contained in `D` or disjoint from it. -/
lemma subset_or_disjoint {D : Set E2} (hD : IsOpen D) {x e : E2} {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (h : ∀ z ∈ S, chart x e z ∉ frontier D) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ S)
    (hz₀D : chart x e z₀ ∈ D) : ∀ z ∈ S, chart x e z ∈ D := by
  intro z hz
  by_contra hzD
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := exists_mem_frontier hD
    (hS.image _ (continuous_chart x e).continuousOn) (mem_image_of_mem _ hz₀) hz₀D
    (mem_image_of_mem _ hz) hzD
  exact h w hw hy

lemma isPreconnected_vert (a p q : ℝ) : IsPreconnected ({a} ×ˢ Ioo p q : Set (ℝ × ℝ)) :=
  isPreconnected_singleton.prod isPreconnected_Ioo

lemma isPreconnected_hor (b p q : ℝ) : IsPreconnected (Ioo p q ×ˢ {b} : Set (ℝ × ℝ)) :=
  isPreconnected_Ioo.prod isPreconnected_singleton

/-- In the upper half of the box, out of the cone, `D` has either almost zero or almost full
measure. -/
lemma FlatAt.half_box {D : Set E2} (hD : IsOpen D) {x e : E2} {r ε η : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (h : FlatAt D x e r ε η) :
    volume (chart x e ⁻¹' D ∩ Ioo (-r) r ×ˢ Ioo (ε * r) r) ≤ ENNReal.ofReal (2 * r * (η * r)) ∨
    volume ((Ioo (-r) r ×ˢ Ioo (ε * r) r) \ chart x e ⁻¹' D) ≤
      ENNReal.ofReal (2 * r * (η * r)) := by
  obtain ⟨N₁, N₂, E, h1, h2, -, h4⟩ := h
  -- a boundary point in the half box is of the second kind
  have hbad : ∀ a ∈ Ioo (-r) r, ∀ b ∈ Ioo (ε * r) r, chart x e (a, b) ∈ frontier D →
      a ∈ N₁ ∧ b ∈ N₂ := by
    intro a ha b hb hab
    have hb0 : 0 < b := (mul_pos hε hr).trans hb.1
    have ha' : |a| ≤ r := (abs_lt.2 ha).le
    rcases h4 (a, b) hab ha' (by rw [abs_of_pos hb0]; exact hb.2.le) with ⟨-, h⟩ | h
    · simp only [abs_of_pos hb0] at h
      have := mul_le_mul_of_nonneg_left ha' hε.le
      linarith [hb.1]
    · exact h
  by_cases hex : ∃ a ∈ Ioo (-r) r, a ∉ N₁ ∧ ∃ b ∈ Ioo (ε * r) r, chart x e (a, b) ∈ D
  · right
    obtain ⟨a, ha, haN, b₀, hb₀, hab⟩ := hex
    have hvert : ∀ b ∈ Ioo (ε * r) r, chart x e (a, b) ∈ D := fun b hb =>
      subset_or_disjoint hD (isPreconnected_vert a (ε * r) r) (by
        rintro ⟨a', b'⟩ ⟨rfl, hb'⟩ hf
        exact haN (hbad _ ha _ hb' hf).1) (z₀ := (a, b₀)) ⟨rfl, hb₀⟩ hab (a, b) ⟨rfl, hb⟩
    have hsub : (Ioo (-r) r ×ˢ Ioo (ε * r) r) \ chart x e ⁻¹' D ⊆ Ioo (-r) r ×ˢ N₂ := by
      rintro ⟨a', b⟩ ⟨⟨ha', hb⟩, hout⟩
      refine ⟨ha', ?_⟩
      by_contra hbN
      exact hout (subset_or_disjoint hD (isPreconnected_hor b (-r) r) (by
        rintro ⟨a'', b'⟩ ⟨ha'', rfl⟩ hf
        exact hbN (hbad _ ha'' _ hb hf).2) (z₀ := (a, b)) ⟨ha, rfl⟩ (hvert b hb) (a', b) ⟨ha', rfl⟩)
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, ENNReal.ofReal_mul (by positivity)]
    gcongr
    linarith
  · left
    push Not at hex
    have hsub : chart x e ⁻¹' D ∩ Ioo (-r) r ×ˢ Ioo (ε * r) r ⊆ N₁ ×ˢ Ioo (ε * r) r := by
      rintro ⟨a, b⟩ ⟨hD', ha, hb⟩
      refine ⟨?_, hb⟩
      by_contra haN
      exact hex a ha haN b hb hD'
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, mul_comm,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    nlinarith [mul_pos hε hr]

/-- If `D` has small measure in the box of half side `2s`, then there are a horizontal and a
vertical segment at distance in `(s/2, s)` from `x`, through the whole box, that do not meet `D`. -/
lemma FlatAt.exists_lines {D : Set E2} (hD : IsOpen D) {x e : E2} {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hη8 : η < 1 / 16) (h : FlatAt D x e (2 * s) (1 / 4) η)
    (hvol : volume (chart x e ⁻¹' D ∩ Ioo (-(2 * s)) (2 * s) ×ˢ Ioo (-(2 * s)) (2 * s)) ≤
      ENNReal.ofReal (η * s ^ 2)) :
    (∃ b ∈ Ioo (s / 2) s, ∀ a ∈ Ioo (-(2 * s)) (2 * s), chart x e (a, b) ∉ D) ∧
    ∃ a ∈ Ioo (s / 2) s, ∀ b ∈ Ioo (-(2 * s)) (2 * s), chart x e (a, b) ∉ D := by
  obtain ⟨N₁, N₂, E, h1, h2, h3, h4⟩ := h
  have hsI : ∀ b ∈ Ioo (s / 2) s, b ∈ Ioo (-(2 * s)) (2 * s) := fun b hb =>
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  -- the measure of the parameters that are not bad
  have hgood : ∀ N : Set ℝ, volume N ≤ ENNReal.ofReal (η * (2 * s)) →
      ENNReal.ofReal (s / 4) < volume (Ioo (s / 2) s \ N) := by
    intro N hN
    have h5 : volume (Ioo (s / 2) s) ≤ volume (Ioo (s / 2) s \ N) + volume N :=
      (measure_mono (by rw [sdiff_union_self]; exact subset_union_left)).trans (measure_union_le _ _)
    rw [Real.volume_Ioo] at h5
    by_contra! hcon
    have h6 := h5.trans (add_le_add hcon hN)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    nlinarith
  constructor
  · by_contra! hcon
    have hsub : Ioo (-(2 * s)) (2 * s) ×ˢ (Ioo (s / 2) s \ N₂) ⊆
        chart x e ⁻¹' D ∩ Ioo (-(2 * s)) (2 * s) ×ˢ Ioo (-(2 * s)) (2 * s) := by
      rintro ⟨a, b⟩ ⟨ha, hb, hbN⟩
      refine ⟨?_, ha, hsI b hb⟩
      obtain ⟨a₀, ha₀, hab⟩ := hcon b hb
      refine subset_or_disjoint hD (isPreconnected_hor b (-(2 * s)) (2 * s)) ?_ (z₀ := (a₀, b))
        ⟨ha₀, rfl⟩ hab (a, b) ⟨ha, rfl⟩
      rintro ⟨a', b'⟩ ⟨ha', rfl⟩ hf
      have hb0 : 0 < b' := by linarith [hb.1]
      have ha'' : |a'| ≤ 2 * s := (abs_lt.2 ha').le
      rcases h4 _ hf ha'' (abs_lt.2 (hsI _ hb)).le with ⟨-, h⟩ | h
      · simp only [abs_of_pos hb0] at h
        linarith [hb.1]
      · exact hbN h.2
    have h5 := (measure_mono hsub).trans hvol
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo] at h5
    have h6 : ENNReal.ofReal (2 * s - -(2 * s)) * ENNReal.ofReal (s / 4) ≤
        ENNReal.ofReal (η * s ^ 2) := (mul_le_mul_right (hgood N₂ h2).le _).trans h5
    rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    nlinarith [mul_pos hs hs]
  · by_contra! hcon
    -- each good line contains one of the two segments `s < |z₂| < 2s`
    have hsplit : Ioo (s / 2) s \ N₁ ⊆ {a ∈ Ioo (s / 2) s | ∀ b ∈ Ioo s (2 * s), chart x e (a, b) ∈ D} ∪
        {a ∈ Ioo (s / 2) s | ∀ b ∈ Ioo (-(2 * s)) (-s), chart x e (a, b) ∈ D} := by
      rintro a ⟨ha, haN⟩
      obtain ⟨q, hq, haq⟩ := hcon a ha
      have ha0 : 0 < a := by linarith [ha.1]
      have hE : ∀ b ∈ Ioo (-(2 * s)) (2 * s), chart x e (a, b) ∈ frontier D →
          (a, b) ∈ E ∧ |b| ≤ 1 / 4 * a := by
        intro b hb hf
        rcases h4 _ hf (abs_lt.2 (hsI _ ha)).le (abs_lt.2 hb).le with h | h
        · simpa only [abs_of_pos ha0] using h
        · exact absurd h.1 haN
      by_cases hc : ∃ c ∈ Ioo (-(2 * s)) (2 * s), chart x e (a, c) ∈ frontier D
      · obtain ⟨c, hcI, hcf⟩ := hc
        obtain ⟨hcE, hcs⟩ := hE c hcI hcf
        have hcs' := abs_le.1 hcs
        have huniq : ∀ b ∈ Ioo (-(2 * s)) (2 * s), chart x e (a, b) ∈ frontier D → b = c :=
          fun b hb hf => congrArg Prod.snd (h3 _ (hE b hb hf).1 _ hcE rfl)
        rcases lt_trichotomy q c with hqc | rfl | hqc
        · refine Or.inr ⟨ha, fun b hb => subset_or_disjoint hD
            (isPreconnected_vert a (-(2 * s)) c) ?_ (z₀ := (a, q)) ⟨rfl, hq.1, hqc⟩ haq (a, b)
            ⟨rfl, hb.1, by linarith [hb.2, ha.2]⟩⟩
          rintro ⟨a', b'⟩ ⟨rfl, hb'⟩ hf
          exact hb'.2.ne (huniq b' ⟨hb'.1, hb'.2.trans hcI.2⟩ hf)
        · rw [hD.frontier_eq] at hcf; exact absurd haq hcf.2
        · refine Or.inl ⟨ha, fun b hb => subset_or_disjoint hD
            (isPreconnected_vert a c (2 * s)) ?_ (z₀ := (a, q)) ⟨rfl, hqc, hq.2⟩ haq (a, b)
            ⟨rfl, by linarith [hb.1, ha.2], hb.2⟩⟩
          rintro ⟨a', b'⟩ ⟨rfl, hb'⟩ hf
          exact hb'.1.ne' (huniq b' ⟨hcI.1.trans hb'.1, hb'.2⟩ hf)
      · refine Or.inl ⟨ha, fun b hb => subset_or_disjoint hD
          (isPreconnected_vert a (-(2 * s)) (2 * s)) ?_ (z₀ := (a, q)) ⟨rfl, hq⟩ haq (a, b)
          ⟨rfl, by linarith [hb.1], hb.2⟩⟩
        rintro ⟨a', b'⟩ ⟨rfl, hb'⟩ hf
        exact hc ⟨b', hb', hf⟩
    -- both sets of lines are small
    have hsmall : ∀ (G : Set ℝ) (p : ℝ), G ⊆ Ioo (s / 2) s → -(2 * s) ≤ p → p + s ≤ 2 * s →
        (∀ a ∈ G, ∀ b ∈ Ioo p (p + s), chart x e (a, b) ∈ D) →
        volume G ≤ ENNReal.ofReal (s / 16) := by
      intro G p hG hp hp' hGD
      have hsub : G ×ˢ Ioo p (p + s) ⊆
          chart x e ⁻¹' D ∩ Ioo (-(2 * s)) (2 * s) ×ˢ Ioo (-(2 * s)) (2 * s) := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact ⟨hGD a ha b hb, hsI a (hG ha), by linarith [hb.1], by linarith [hb.2]⟩
      have h5 := (measure_mono hsub).trans hvol
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, add_sub_cancel_left] at h5
      have h6 := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hs).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 h5
      refine h6.trans ?_
      rw [← ENNReal.ofReal_div_of_pos hs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hs]
      nlinarith [mul_pos hs hs]
    have h7 := hsmall _ s (sep_subset _ _) (by linarith) (by linarith)
      (fun a (ha : a ∈ {a ∈ Ioo (s / 2) s | ∀ b ∈ Ioo s (2 * s), chart x e (a, b) ∈ D}) b hb =>
        ha.2 b ⟨hb.1, by linarith [hb.2]⟩)
    have h8 := hsmall _ (-(2 * s)) (sep_subset _ _) le_rfl (by linarith)
      (fun a (ha : a ∈ {a ∈ Ioo (s / 2) s | ∀ b ∈ Ioo (-(2 * s)) (-s), chart x e (a, b) ∈ D})
        b hb => ha.2 b ⟨hb.1, by linarith [hb.2]⟩)
    have h9 := (hgood N₁ h1).trans_le (((measure_mono hsplit).trans (measure_union_le _ _)).trans
      (add_le_add h7 h8))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h9
    linarith

end Billiard3D

end
