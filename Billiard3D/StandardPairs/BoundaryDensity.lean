module

public import Billiard3D.StandardPairs.FlatBoundary

/-!
# Density at the boundary of a plane set (Paper `app:density`)

Let `D ⊂ ℝ²` be admissible. The paper quotes De Giorgi and Federer (Ambrosio–Fusco–Pallara, Prop. 3.62 and
Thm. 3.61) for: `ℋ¹`-almost every point is a point of density `0`, `1/2` or `1` of `D`. Here it is
proved (`ae_hasDensity`) from `ae_flatAt`, without sets of finite perimeter. The same tool gives
Paper `app:density` (`ae_not_hasDensity_zero`): if `D` is connected, almost no point of `∂D` is a point
of density zero, since otherwise four segments that do not meet `D` form a frame that separates it.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Densities -/

/-- One of two complementary monotone functions is `o(r²)` if at each small scale one of them is
small. -/
lemma tendsto_of_dichotomy {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf0 : ∀ r, 0 ≤ f r)
    (hg0 : ∀ r, 0 ≤ g r) (hg : ∀ r r', 0 < r → r ≤ r' → g r ≤ g r')
    (hsum : ∀ r, 0 < r → f r + g r = c * r ^ 2)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≤ η * r ^ 2 ∨ g r ≤ η * r ^ 2) :
    Tendsto (fun r => f r / r ^ 2) (𝓝[>] 0) (𝓝 0) ∨
      Tendsto (fun r => g r / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hlim : ∀ k : ℝ → ℝ, (∀ r, 0 ≤ k r) →
      (∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), k r ≤ η * r ^ 2) →
      Tendsto (fun r => k r / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    intro k hk0 hk
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hk (ε / 2) (half_pos hε), self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hk0 r; positivity),
      div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hr0' 2]
  obtain ⟨r₀, hr₀, hsm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h (c / 8) (by positivity))
  have hr₀' : (0 : ℝ) < r₀ := hr₀
  by_cases hex : ∃ r₁ ∈ Ioc 0 r₀, g r₁ ≤ c / 8 * r₁ ^ 2
  · right
    obtain ⟨r₁, hr₁, hg1⟩ := hex
    -- the property propagates to the smaller scales
    have hstep : ∀ n : ℕ, ∀ r, r₁ / 2 ^ n ≤ r → r ≤ r₁ → g r ≤ c / 8 * r ^ 2 := by
      have hone : ∀ ρ, 0 < ρ → ρ ≤ r₁ → g ρ ≤ c / 8 * ρ ^ 2 → ∀ r, ρ / 2 ≤ r → r ≤ ρ →
          g r ≤ c / 8 * r ^ 2 := by
        intro ρ hρ hρ1 hgρ r hr hr'
        have hr0 : 0 < r := by linarith
        rcases hsm ⟨hr0, hr'.trans (hρ1.trans hr₁.2)⟩ with h1 | h1
        · have h2 := hg r ρ hr0 hr'
          have h3 := hsum r hr0
          have h4 : ρ ^ 2 ≤ 4 * r ^ 2 := by nlinarith
          have h5 : 0 < c * r ^ 2 := by positivity
          nlinarith
        · exact h1
      intro n
      induction n with
      | zero =>
        intro r h1 h2
        rw [pow_zero, div_one] at h1
        rw [le_antisymm h2 h1]; exact hg1
      | succ n ih =>
        intro r h1 h2
        have hp : 0 < r₁ / 2 ^ n := div_pos hr₁.1 (by positivity)
        by_cases h3 : r₁ / 2 ^ n ≤ r
        · exact ih r h3 h2
        · push Not at h3
          have h4 : r₁ / 2 ^ n ≤ r₁ := div_le_self hr₁.1.le (one_le_pow₀ (by norm_num))
          refine hone _ hp h4 (ih _ le_rfl h4) r ?_ h3.le
          rw [div_div, ← pow_succ]; exact h1
    have hall : ∀ r, 0 < r → r ≤ r₁ → g r ≤ c / 8 * r ^ 2 := by
      intro r h1 h2
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r₁ / r) (one_lt_two : (1 : ℝ) < 2)
      refine hstep n r ?_ h2
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn
      linarith
    refine hlim g hg0 fun η hη => ?_
    filter_upwards [h (min η (c / 8)) (lt_min hη (by positivity)), Ioc_mem_nhdsGT hr₁.1] with r h1 h2
    have h5 : 0 < r ^ 2 := pow_pos h2.1 2
    have m1 := mul_le_mul_of_nonneg_right (min_le_left η (c / 8)) h5.le
    have m2 := mul_le_mul_of_nonneg_right (min_le_right η (c / 8)) h5.le
    rcases h1 with h1 | h1
    · have h3 := hsum r h2.1
      have h4 := hall r h2.1 h2.2
      nlinarith
    · exact h1.trans m1
  · left
    push Not at hex
    refine hlim f hf0 fun η hη => ?_
    filter_upwards [h (min η (c / 8)) (lt_min hη (by positivity)), Ioc_mem_nhdsGT hr₀'] with r h1 h2
    have h5 : 0 < r ^ 2 := pow_pos h2.1 2
    have m1 := mul_le_mul_of_nonneg_right (min_le_left η (c / 8)) h5.le
    have m2 := mul_le_mul_of_nonneg_right (min_le_right η (c / 8)) h5.le
    rcases h1 with h1 | h1
    · exact h1.trans m1
    · linarith [hex r h2]

/-- The open half plane above the line through `x` with direction `e`. -/
def upper (x e : E2) : Set E2 := {y | 0 < ⟪y - x, rot90 e⟫}

lemma isOpen_upper (x e : E2) : IsOpen (upper x e) :=
  isOpen_lt continuous_const (by fun_prop)

lemma volume_line {x e : E2} (he : ‖e‖ = 1) : volume {y : E2 | ⟪y - x, rot90 e⟫ = 0} = 0 := by
  have hm : MeasurableSet {y : E2 | ⟪y - x, rot90 e⟫ = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [← (measurePreserving_chart (x := x) he).measure_preimage hm.nullMeasurableSet]
  have : chart x e ⁻¹' {y : E2 | ⟪y - x, rot90 e⟫ = 0} = univ ×ˢ {0} := by
    ext z; simp [inner_chart_snd he]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- A set in a ball is divided in two parts by a line through the centre. -/
lemma volume_real_split {D : Set E2} (hD : MeasurableSet D) {x e : E2} (he : ‖e‖ = 1) (r : ℝ) :
    volume.real (D ∩ ball x r) = volume.real (D ∩ (ball x r ∩ upper x e)) +
      volume.real (D ∩ (ball x r ∩ upper x (-e))) := by
  have hd : Disjoint (D ∩ (ball x r ∩ upper x e)) (D ∩ (ball x r ∩ upper x (-e))) := by
    rw [disjoint_left]
    rintro y ⟨-, -, h1⟩ ⟨-, -, h2⟩
    simp only [upper, mem_ofPred_eq, rot90_neg, inner_neg_right] at h1 h2
    linarith
  have hfin : ∀ S : Set E2, volume (D ∩ (ball x r ∩ S)) ≠ ∞ := fun S =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (inter_subset_right.trans inter_subset_left))
  rw [← measureReal_union hd (hD.inter (isOpen_ball.inter (isOpen_upper x _)).measurableSet)
    (hfin _) (hfin _)]
  refine measureReal_congr ?_
  have h0 : ∀ᵐ y : E2, ⟪y - x, rot90 e⟫ ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (volume_line he)
  filter_upwards [h0] with y hy
  refine ⟨fun h => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hy with h1 | h1
    · refine Or.inr ⟨h.1, h.2, ?_⟩
      simp only [upper, mem_ofPred_eq, rot90_neg, inner_neg_right]; linarith
    · exact Or.inl ⟨h.1, h.2, h1⟩
  · rintro (h | h)
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩

lemma volume_real_ball (x : E2) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = Real.pi * r ^ 2 := by
  have := Real.pi_pos
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  exact mul_comm _ _

lemma volume_real_half_ball {x e : E2} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r ∩ upper x e) = Real.pi / 2 * r ^ 2 := by
  have h1 := volume_real_split MeasurableSet.univ (x := x) he r
  simp only [univ_inter] at h1
  have h2 : volume (ball x r ∩ upper x (-e)) = volume (ball x r ∩ upper x e) := by
    rw [← (Measure.measurePreserving_sub_left (volume : Measure E2) (x + x)).measure_preimage
      (isOpen_ball.inter (isOpen_upper x e)).measurableSet.nullMeasurableSet]
    congr 1
    ext y
    have e1 : x + x - y - x = -(y - x) := by abel
    simp only [mem_inter_iff, mem_ball, dist_eq_norm, upper, mem_ofPred_eq, rot90_neg,
      inner_neg_right, mem_preimage, e1, norm_neg, inner_neg_left]
  have h3 : volume.real (ball x r ∩ upper x (-e)) = volume.real (ball x r ∩ upper x e) :=
    congrArg ENNReal.toReal h2
  rw [volume_real_ball x hr, h3] at h1
  linarith

/-- In the half ball above the tangent, `D` has density `0` or `1`. -/
lemma half_density {D : Set E2} (hD : IsOpen D) {x e : E2} (he : ‖e‖ = 1)
    (h : ∀ ε > 0, ∀ η > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), FlatAt D x e r ε η) :
    Tendsto (fun r : ℝ => volume.real (D ∩ (ball x r ∩ upper x e)) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 0) ∨
      Tendsto (fun r : ℝ => volume.real (D ∩ (ball x r ∩ upper x e)) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hπ := Real.pi_pos
  set H := upper x e with hH
  have hHm : MeasurableSet H := (isOpen_upper x e).measurableSet
  set f : ℝ → ℝ := fun r => volume.real (D ∩ (ball x r ∩ H)) with hf
  set g : ℝ → ℝ := fun r => volume.real ((ball x r ∩ H) \ D) with hg
  have hfin : ∀ r, volume (ball x r ∩ H) ≠ ∞ := fun r =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hsum : ∀ r, 0 < r → f r + g r = Real.pi / 2 * r ^ 2 := fun r hr => by
    rw [← volume_real_half_ball he hr, hf, hg]
    simp only [inter_comm D]
    exact measureReal_inter_add_sdiff hD.measurableSet (hfin r)
  have hdich : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≤ η * r ^ 2 ∨ g r ≤ η * r ^ 2 := by
    intro η hη
    filter_upwards [h (η / 4) (by positivity) (η / 4) (by positivity), self_mem_nhdsWithin]
      with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    set R : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (η / 4 * r) r with hR
    set R' : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioc 0 (η / 4 * r) with hR'
    have hcov : chart x e ⁻¹' (ball x r ∩ H) ⊆ R ∪ R' := by
      rintro z ⟨hz1, hz2⟩
      have hz1' := (chart_mem_ball he hr0').1 hz1
      have hz2' : 0 < z.2 := by
        have : 0 < ⟪chart x e z - x, rot90 e⟫ := hz2
        rwa [inner_chart_snd he] at this
      have a1 : z.1 ∈ Ioo (-r) r := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) hr0'.le)
      have a2 : z.2 < r := by nlinarith
      rcases le_or_gt z.2 (η / 4 * r) with h1 | h1
      · exact Or.inr ⟨a1, hz2', h1⟩
      · exact Or.inl ⟨a1, h1, a2⟩
    have hR'v : volume R' ≤ ENNReal.ofReal (2 * r * (η / 4 * r)) := by
      rw [hR', Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioc,
        ENNReal.ofReal_mul (by positivity)]
      gcongr <;> linarith
    have hfinal : ∀ S : Set E2, MeasurableSet S → ∀ T : Set (ℝ × ℝ), chart x e ⁻¹' S ⊆ T ∪ R' →
        volume T ≤ ENNReal.ofReal (2 * r * (η / 4 * r)) → volume.real S ≤ η * r ^ 2 := by
      intro S hS T hST hT
      have h1 : volume S ≤ ENNReal.ofReal (η * r ^ 2) := by
        rw [← (measurePreserving_chart (x := x) he).measure_preimage hS.nullMeasurableSet]
        refine ((measure_mono hST).trans (measure_union_le _ _)).trans ((add_le_add hT hR'v).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have hbm : MeasurableSet (ball x r ∩ H) := isOpen_ball.measurableSet.inter hHm
    rcases hr.half_box hD hr0' (by positivity) with h1 | h1
    · refine Or.inl (hfinal _ (hD.measurableSet.inter hbm) _ ?_ h1)
      rintro z ⟨hzD, hz⟩
      rcases hcov hz with h2 | h2
      · exact Or.inl ⟨hzD, h2⟩
      · exact Or.inr h2
    · refine Or.inr (hfinal _ (hbm.diff hD.measurableSet) _ ?_ h1)
      rintro z ⟨hz, hzD⟩
      rcases hcov hz with h2 | h2
      · exact Or.inl ⟨h2, hzD⟩
      · exact Or.inr h2
  have hgm : ∀ r r', 0 < r → r ≤ r' → g r ≤ g r' := fun r r' _ hrr =>
    measureReal_mono (sdiff_subset_sdiff_left (inter_subset_inter_left _ (ball_subset_ball hrr)))
      (ne_top_of_le_ne_top (hfin r') (measure_mono sdiff_subset))
  rcases tendsto_of_dichotomy (by positivity) (fun r => measureReal_nonneg)
    (fun r => measureReal_nonneg) hgm hsum hdich with h1 | h1
  · left
    have h2 := h1.div_const Real.pi
    rw [zero_div] at h2
    refine h2.congr fun r => ?_
    rw [div_div, mul_comm (r ^ 2)]
  · right
    have h2 := (h1.div_const Real.pi).const_sub (1 / 2)
    rw [zero_div, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    have h3 := hsum r hr'
    have h4 : volume.real (D ∩ (ball x r ∩ H)) = Real.pi / 2 * r ^ 2 - g r := by
      rw [← h3]; ring
    rw [h4]
    field_simp
    rfl

lemma hasDensity_one_of_mem {D : Set E2} (hD : IsOpen D) {x : E2} (hx : x ∈ D) :
    HasDensity D x 1 := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hD x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  rw [inter_eq_right.2 ((ball_subset_ball hr.2.le).trans hsub), volume_real_ball x hr.1, div_self]
  have := Real.pi_pos
  have := hr.1
  positivity

lemma hasDensity_zero_of_notMem {D : Set E2} {x : E2} (hx : x ∉ closure D) :
    HasDensity D x 0 := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have : D ∩ ball x r = ∅ := by
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun y hy hyr => hsub (ball_subset_ball hr.2.le hyr) (subset_closure hy)
  rw [this, measureReal_empty, zero_div]

/-- If `D` is admissible, `ℋ¹`-almost every point of `ℝ²` is a point of density `0`, `1/2` or `1`
of `D` (text before Paper `def:no-slits`, where De Giorgi and Federer are quoted). -/
theorem ae_hasDensity {D : Set E2} (hD : Admissible D) : ∀ᵐ x ∂(μH[1] : Measure E2),
    HasDensity D x 0 ∨ HasDensity D x (1 / 2) ∨ HasDensity D x 1 := by
  filter_upwards [ae_flatAt hD] with x hx
  by_cases hxf : x ∈ frontier D
  · obtain ⟨e, he, h⟩ := hx hxf
    have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
    have h1 := half_density hD.isOpen he fun ε hε η hη => (h ε hε η hη).mono fun r hr => hr.1
    have h2 := half_density hD.isOpen he' fun ε hε η hη => (h ε hε η hη).mono fun r hr => hr.2
    have key : ∀ a b : ℝ, Tendsto (fun r : ℝ => volume.real (D ∩ (ball x r ∩ upper x e)) /
        (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 a) → Tendsto (fun r : ℝ =>
          volume.real (D ∩ (ball x r ∩ upper x (-e))) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 b) →
        HasDensity D x (a + b) := fun a b ha hb => by
      refine (ha.add hb).congr fun r => ?_
      rw [volume_real_split hD.isOpen.measurableSet he, add_div]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; simpa using key _ _ h1 h2
    · right; left; simpa using key _ _ h1 h2
    · right; left; simpa using key _ _ h1 h2
    · right; right
      have := key _ _ h1 h2
      norm_num at this
      exact this
  · by_cases hxD : x ∈ D
    · exact Or.inr (Or.inr (hasDensity_one_of_mem hD.isOpen hxD))
    · refine Or.inl (hasDensity_zero_of_notMem fun hc => hxf ?_)
      rw [hD.isOpen.frontier_eq]; exact ⟨hc, hxD⟩

/-! ## Connected sets -/

/-- **Paper `app:density`** If `D` is admissible and connected, the points of `∂D` that are points of
density zero of `D` form an `ℋ¹`-null set. The paper uses the blow-ups of `ℋ¹⌞∂D` and a path in `D`; here
`D` is separated by a frame of four segments. -/
theorem ae_not_hasDensity_zero {D : Set E2} (hD : Admissible D) (hc : IsPreconnected D) :
    ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ frontier D → ¬ HasDensity D x 0 := by
  filter_upwards [ae_flatAt hD] with x hx hxf h0
  obtain ⟨e, he, h⟩ := hx hxf
  have hπ := Real.pi_pos
  have hxD : x ∉ D := by rw [hD.isOpen.frontier_eq] at hxf; exact hxf.2
  obtain ⟨p, hp⟩ : D.Nonempty := closure_nonempty_iff.1 ⟨x, frontier_subset_closure hxf⟩
  have hpx : 0 < dist p x := dist_pos.2 fun h => hxD (h ▸ hp)
  have htend : ∀ k : ℝ, 0 < k → Tendsto (fun s : ℝ => k * s) (𝓝[>] 0) (𝓝[>] 0) := fun k hk => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => k * r) (𝓝 0) (𝓝 (k * 0)) := (continuous_const_mul k).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hk hr
  have h1 := (htend 2 two_pos).eventually (h (1 / 4) (by norm_num) (1 / 32) (by norm_num))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real (D ∩ ball x r) / (Real.pi * r ^ 2) <
      1 / 32 / (16 * Real.pi) := h0.eventually_lt_const (by positivity)
  obtain ⟨s, ⟨hs1, hs2⟩, hs3, hs4⟩ := (h1.and (((htend 4 four_pos).eventually h2).and
    (Ioo_mem_nhdsGT (half_pos hpx)))).exists
  have hs : 0 < s := hs4.1
  have hvol : volume (D ∩ ball x (4 * s)) ≤ ENNReal.ofReal (1 / 32 * s ^ 2) := by
    rw [div_lt_iff₀ (by positivity)] at hs3
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono inter_subset_right)) (by positivity)]
    refine hs3.le.trans (le_of_eq ?_)
    field_simp; ring
  have hbox : ∀ u : E2, ‖u‖ = 1 → volume (chart x u ⁻¹' D ∩
      Ioo (-(2 * s)) (2 * s) ×ˢ Ioo (-(2 * s)) (2 * s)) ≤ ENNReal.ofReal (1 / 32 * s ^ 2) := by
    intro u hu
    refine le_trans (measure_mono ?_) (((measurePreserving_chart (x := x) hu).measure_preimage
      (hD.isOpen.inter isOpen_ball).measurableSet.nullMeasurableSet).le.trans hvol)
    rintro z ⟨hzD, h1, h2⟩
    refine ⟨hzD, (chart_mem_ball hu (by positivity)).2 ?_⟩
    have a1 := sq_lt_sq' h1.1 h1.2
    have a2 := sq_lt_sq' h2.1 h2.2
    nlinarith
  obtain ⟨⟨b₁, hb₁, hb₁D⟩, a₁, ha₁, ha₁D⟩ :=
    hs1.exists_lines hD.isOpen hs (by norm_num) (by norm_num) (hbox e he)
  obtain ⟨⟨b₂, hb₂, hb₂D⟩, a₂, ha₂, ha₂D⟩ :=
    hs2.exists_lines hD.isOpen hs (by norm_num) (by norm_num) (hbox (-e) (by rw [norm_neg, he]))
  -- the frame `a₁, -a₂, b₁, -b₂`
  let Y : E2 → ℝ × ℝ := fun y => (⟪y - x, e⟫, ⟪y - x, rot90 e⟫)
  have hY1 : Continuous fun y : E2 => ⟪y - x, e⟫ := by fun_prop
  have hY2 : Continuous fun y : E2 => ⟪y - x, rot90 e⟫ := by fun_prop
  have hYc : ∀ y, chart x e (Y y) = y := chart_inner he
  have hYd : ∀ y, dist y x ^ 2 = (Y y).1 ^ 2 + (Y y).2 ^ 2 := fun y => by
    have := dist_chart_sq (x := x) he (Y y)
    rwa [hYc] at this
  set W : Set E2 := {y | (-a₂ < (Y y).1 ∧ (Y y).1 < a₁) ∧ -b₂ < (Y y).2 ∧ (Y y).2 < b₁} with hW
  set W' : Set E2 := ({y | (Y y).1 < -a₂} ∪ {y | a₁ < (Y y).1}) ∪
    ({y | (Y y).2 < -b₂} ∪ {y | b₁ < (Y y).2}) with hW'
  have hWo : IsOpen W := ((isOpen_lt continuous_const hY1).inter (isOpen_lt hY1 continuous_const)).inter
    ((isOpen_lt continuous_const hY2).inter (isOpen_lt hY2 continuous_const))
  have hWo' : IsOpen W' := ((isOpen_lt hY1 continuous_const).union
    (isOpen_lt continuous_const hY1)).union ((isOpen_lt hY2 continuous_const).union
      (isOpen_lt continuous_const hY2))
  have hcov : D ⊆ W ∪ W' := by
    intro y hy
    by_contra hcon
    simp only [hW, hW', mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨hcon1, ⟨c1, c2⟩, c3, c4⟩ := hcon
    have hbd : (Y y).1 = -a₂ ∨ (Y y).1 = a₁ ∨ (Y y).2 = -b₂ ∨ (Y y).2 = b₁ := by
      by_contra! hne
      obtain ⟨n1, n2, n3, n4⟩ := hne
      exact hcon1 ⟨⟨lt_of_le_of_ne c1 (Ne.symm n1), lt_of_le_of_ne c2 n2⟩,
        lt_of_le_of_ne c3 (Ne.symm n3), lt_of_le_of_ne c4 n4⟩
    have hy' : chart x e ((Y y).1, (Y y).2) ∈ D := by
      have := hYc y
      change chart x e (Y y) ∈ D
      rw [this]; exact hy
    rcases hbd with h3 | h3 | h3 | h3
    · refine ha₂D (-(Y y).2) ⟨by linarith [hb₁.2], by linarith [hb₂.2]⟩ ?_
      rw [chart_neg, Prod.neg_mk, neg_neg, ← h3]; exact hy'
    · refine ha₁D (Y y).2 ⟨by linarith [hb₂.2], by linarith [hb₁.2]⟩ ?_
      rw [← h3]; exact hy'
    · refine hb₂D (-(Y y).1) ⟨by linarith [ha₁.2], by linarith [ha₂.2]⟩ ?_
      rw [chart_neg, Prod.neg_mk, neg_neg, ← h3]; exact hy'
    · refine hb₁D (Y y).1 ⟨by linarith [ha₂.2], by linarith [ha₁.2]⟩ ?_
      rw [← h3]; exact hy'
  have hne : (D ∩ W).Nonempty := by
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hxf) (s / 2)
      (half_pos hs)
    rw [dist_comm] at hyd
    have h3 := hYd y
    have h4 : dist y x ^ 2 < (s / 2) ^ 2 := pow_lt_pow_left₀ hyd dist_nonneg two_ne_zero
    have h5 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := (Y y).1) (by nlinarith [sq_nonneg (Y y).2])
      (half_pos hs).le)
    have h6 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := (Y y).2) (by nlinarith [sq_nonneg (Y y).1])
      (half_pos hs).le)
    exact ⟨y, hy, ⟨by linarith [ha₂.1], by linarith [ha₁.1]⟩, by linarith [hb₂.1],
      by linarith [hb₁.1]⟩
  have hne' : (D ∩ W').Nonempty := by
    refine ⟨p, hp, ?_⟩
    by_contra hcon
    simp only [hW', mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hcon
    have h3 := hYd p
    have h4 : (Y p).1 ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [ha₂.2]) (by linarith [ha₁.2])
    have h5 : (Y p).2 ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [hb₂.2]) (by linarith [hb₁.2])
    have h6 : 2 * s < dist p x := by linarith [hs4.2]
    nlinarith
  obtain ⟨y, -, hy, hy'⟩ := hc W W' hWo hWo' hcov hne hne'
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hy
  rcases hy' with (h3 | h3) | h3 | h3
  · exact absurd d1 (not_lt.2 (le_of_lt h3))
  · exact absurd d2 (not_lt.2 (le_of_lt h3))
  · exact absurd d3 (not_lt.2 (le_of_lt h3))
  · exact absurd d4 (not_lt.2 (le_of_lt h3))

end Billiard3D

end
