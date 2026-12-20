module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Billiard3D.StandardPairs.BoundaryNormal

/-!
# Tangents of rectifiable plane sets (for Paper `app:density`)

The paper uses that, at `ℋ¹`-almost every point of `∂U`, the blow-ups of `ℋ¹⌞∂U` converge to `ℋ¹⌞T` for a
line `T` (Ambrosio–Fusco–Pallara, Thm. 2.83). Here we prove a simpler statement, which is enough
for the densities (`exists_tangent`). Let `A` be a Borel set with `ℋ¹(A) < ∞`, contained in a
countable union of Lipschitz curves. Then, for `ℋ¹`-almost every `x ∈ A`, there are a unit vector
`e` and a set `E ⊆ A` such that
* the projection of `E` on the direction `e` is injective;
* `E`, near `x`, is contained in each double cone with vertex `x` and axis `e`;
* `ℋ¹((A \ E) ∩ B(x,r)) = o(r)`.

`E` is the image of a set where a curve is close to an affine map; the last item follows from the
Besicovitch differentiation theorem, applied to `ℋ¹⌞(A \ E)` and `ℋ¹⌞E`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Function

noncomputable section

namespace Billiard3D

/-- The regular points of a curve are a countable union of Borel sets on which the curve is close to
an affine map with non zero derivative. -/
lemma exists_flat_pieces (σ : ℝ → E2) : ∃ (P : ℕ → Set ℝ) (a : ℕ → E2),
    (∀ m, MeasurableSet (P m)) ∧ (reg σ ⊆ ⋃ m, P m) ∧ (∀ m, P m ⊆ reg σ) ∧
    ∀ m, (P m).Nonempty → a m ≠ 0 ∧
      (∀ s ∈ P m, ∀ t ∈ P m, ‖σ s - σ t - (s - t) • a m‖ ≤ ‖a m‖ / 4 * |s - t|) ∧
      ∀ᵐ t, t ∈ P m → ‖deriv σ t - a m‖ ≤ ‖a m‖ / 4 := by
  classical
  obtain ⟨T, A, h1, h2, h3, h4, h5⟩ := exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    σ (reg σ) (fun t => fderiv ℝ σ t) (fun t ht => ht.1.hasFDerivAt.hasFDerivWithinAt)
    (fun A => if A 1 = 0 then 1 else ‖A 1‖₊ / 4) (fun A => by
      split_ifs with h
      · exact one_ne_zero
      · exact div_ne_zero (nnNorm_ne_zero_iff.2 h) four_ne_zero)
  refine ⟨fun m => reg σ ∩ T m, fun m => A m 1, fun m => (measurableSet_reg σ).inter (h2 m),
    by rw [← inter_iUnion, inter_eq_left.2 h3], fun m => inter_subset_left, fun m hne => ?_⟩
  obtain ⟨y, hy, hA⟩ := h5 (hne.mono inter_subset_left) m
  have hA1 : A m 1 ≠ 0 := by rw [hA, fderiv_apply_one_eq_deriv]; exact hy.2
  have h6 := h4 m
  rw [ite_eq_right hA1] at h6
  refine ⟨hA1, fun s hs t ht => ?_, ?_⟩
  · have h7 := h6 s hs t ht
    have : A m (s - t) = (s - t) • A m 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, Real.norm_eq_abs] at h7
    simpa using h7
  · filter_upwards [ae_norm_deriv_sub_le h6] with t ht htm
    simpa using ht htm htm.1.1

/-- The density of a set `A \ E` at almost every point of a disjoint set `E`, with respect to the
measure of `E`. -/
lemma ae_restrict_diff_le {A E : Set E2} (hE : MeasurableSet E)
    (hEA : E ⊆ A) (hfin : μH[1] A < ∞) : ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ E →
      ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μH[1] ((A \ E) ∩ closedBall x r) ≤ η * μH[1] (E ∩ closedBall x r) := by
  set μ : Measure E2 := (μH[1]).restrict E with hμ
  set ρ : Measure E2 := (μH[1]).restrict (A \ E) with hρ
  have hf1 : IsFiniteMeasure μ :=
    ⟨by rw [hμ, Measure.restrict_apply_univ]; exact (measure_mono hEA).trans_lt hfin⟩
  have hf2 : IsFiniteMeasure ρ :=
    ⟨by rw [hρ, Measure.restrict_apply_univ]; exact (measure_mono sdiff_subset).trans_lt hfin⟩
  have hs : ρ ⟂ₘ μ := by
    refine ⟨E, hE, ?_, ?_⟩
    · rw [hρ, Measure.restrict_apply hE, inter_sdiff_self, measure_empty]
    · rw [hμ, Measure.restrict_apply hE.compl, compl_inter_self, measure_empty]
  have key : ∀ᵐ x ∂μ, ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μH[1] ((A \ E) ∩ closedBall x r) ≤ η * μH[1] (E ∩ closedBall x r) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ μ, hs.rnDeriv_ae_eq_zero] with x hx hx0 η hη
    rw [hx0] at hx
    rcases eq_or_ne η ∞ with rfl | hηt
    · have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ρ (closedBall x r) / μ (closedBall x r) < 1 :=
        hx.eventually_lt_const (by simp)
      filter_upwards [h1] with r hr
      have := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero)).1 hr.le
      rw [hρ, hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm, inter_comm _ E] at this
      exact this.trans (by gcongr; exact le_top)
    · have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ρ (closedBall x r) / μ (closedBall x r) < η :=
        hx.eventually_lt_const hη
      filter_upwards [h1] with r hr
      have := (ENNReal.div_le_iff_le_mul (Or.inr hηt) (Or.inr hη.ne')).1 hr.le
      rwa [hρ, hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm, inter_comm _ E] at this
  rwa [hμ, ae_restrict_iff' hE] at key

/-- The projection on the tangent direction is injective on a flat piece. -/
lemma inner_ne_of_flat {σ : ℝ → E2} {a d : E2} (ha : a ≠ 0) (hd : ‖d - a‖ ≤ ‖a‖ / 4) {s t : ℝ}
    (hst : s ≠ t) (h : ‖σ s - σ t - (s - t) • a‖ ≤ ‖a‖ / 4 * |s - t|) :
    ⟪σ s - σ t, d⟫ ≠ 0 := by
  have ha0 := norm_pos_iff.2 ha
  have hst0 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
  intro h0
  have hd1 : ‖d‖ ≤ 5 / 4 * ‖a‖ := by
    have := norm_le_norm_add_norm_sub' d a
    linarith
  have e1 : ⟪σ s - σ t, d⟫ = ⟪σ s - σ t - (s - t) • a, d⟫ + (s - t) * (‖a‖ ^ 2 + ⟪a, d - a⟫) := by
    rw [inner_sub_left (σ s - σ t), real_inner_smul_left, inner_sub_right a d a,
      real_inner_self_eq_norm_sq]
    ring
  have h1 : |⟪σ s - σ t - (s - t) • a, d⟫| ≤ ‖a‖ / 4 * |s - t| * (5 / 4 * ‖a‖) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h2 : |⟪a, d - a⟫| ≤ ‖a‖ * (‖a‖ / 4) := (abs_real_inner_le_norm _ _).trans (by gcongr)
  rw [h0] at e1
  have e2 : |s - t| * |‖a‖ ^ 2 + ⟪a, d - a⟫| = |⟪σ s - σ t - (s - t) • a, d⟫| := by
    rw [← abs_mul, ← abs_neg]; congr 1; linarith
  have h3 : 3 / 4 * ‖a‖ ^ 2 ≤ |‖a‖ ^ 2 + ⟪a, d - a⟫| := by
    refine le_trans ?_ (le_abs_self _)
    have := (abs_le.1 h2).1
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hst0.le
  have h5 : 0 < |s - t| * ‖a‖ ^ 2 := by positivity
  nlinarith

/-- Near a point of differentiability, the points of the curve with parameter at distance `O(r)`
are in a narrow cone. -/
lemma eventually_cone {σ : ℝ → E2} {d : E2} {t : ℝ} (hd : HasDerivAt σ d t) (hd0 : d ≠ 0)
    {P : Set ℝ} {c : ℝ} (hc : 0 < c) (hP : ∀ s ∈ P, c * |s - t| ≤ ‖σ s - σ t‖) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ σ '' P, dist y (σ t) ≤ r →
      |⟪y - σ t, rot90 (‖d‖⁻¹ • d)⟫| ≤ ε * |⟪y - σ t, ‖d‖⁻¹ • d⟫| := by
  have hdn := norm_pos_iff.2 hd0
  set k := ε * ‖d‖ / (1 + ε) with hk
  have hk0 : 0 < k := by positivity
  have h1 := (hasDerivAt_iff_isLittleO.1 hd).def hk0
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc hρ)] with r hr
  rintro _ ⟨s, hs, rfl⟩ hdist
  rw [dist_eq_norm] at hdist
  have h3 : |s - t| < ρ := by
    have := (hP s hs).trans hdist
    by_contra! hcon
    have := mul_le_mul_of_nonneg_left hcon hc.le
    linarith [hr.2]
  have h4 := h2 (y := s) (by rw [Real.dist_eq]; exact h3)
  rw [Real.norm_eq_abs] at h4
  set w := σ s - σ t - (s - t) • d with hw
  have hun : ‖‖d‖⁻¹ • d‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
  have e0 : σ s - σ t = w + (s - t) • d := by rw [hw]; abel
  have e1 : ⟪d, rot90 (‖d‖⁻¹ • d)⟫ = 0 := by
    rw [inner_E2]; simp; ring
  have e2 : ⟪d, ‖d‖⁻¹ • d⟫ = ‖d‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have a1 : |⟪σ s - σ t, rot90 (‖d‖⁻¹ • d)⟫| ≤ k * |s - t| := by
    rw [e0, inner_add_left, real_inner_smul_left, e1, mul_zero, add_zero]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_rot90, hun, mul_one]; exact h4
  have a2 : (‖d‖ - k) * |s - t| ≤ |⟪σ s - σ t, ‖d‖⁻¹ • d⟫| := by
    rw [e0, inner_add_left, real_inner_smul_left, e2]
    have b1 : |⟪w, ‖d‖⁻¹ • d⟫| ≤ k * |s - t| := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hun, mul_one]; exact h4
    have b2 := abs_sub_abs_le_abs_sub ((s - t) * ‖d‖) (-⟪w, ‖d‖⁻¹ • d⟫)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos hdn, add_comm ((s - t) * ‖d‖)] at b2
    linarith
  refine a1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a2 hε.le))
  rw [hk]; field_simp; ring

/-- The tangent of a rectifiable set at almost every point. -/
theorem exists_tangent {A : Set E2} (hA : MeasurableSet A) (hc : CurveCovered A)
    (hfin : μH[1] A < ∞) : ∀ᵐ x ∂(μH[1] : Measure E2), x ∈ A →
      ∃ (e : E2) (E : Set E2), ‖e‖ = 1 ∧ E ⊆ A ∧ (∀ y ∈ E, ∀ y' ∈ E, ⟪y - y', e⟫ = 0 → y = y') ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ E, dist y x ≤ r →
          |⟪y - x, rot90 e⟫| ≤ ε * |⟪y - x, e⟫|) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
          μH[1] ((A \ E) ∩ closedBall x r) ≤ ENNReal.ofReal (η * r) := by
  obtain ⟨σ, hσ, hcov⟩ := hc
  choose K hK using hσ
  choose P a h1 h2 h3 h4 using fun n => exists_flat_pieces (σ n)
  -- the bad set
  have hcrit : ∀ᵐ x ∂(μH[1] : Measure E2), ∀ n, x ∉ σ n '' (reg (σ n))ᶜ :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hausdorff_image_crit (hK n))
  have hpiece : ∀ᵐ x ∂(μH[1] : Measure E2), ∀ n m, x ∈ σ n '' (P n m ∩ σ n ⁻¹' A) →
      ∃ (e : E2) (E : Set E2), ‖e‖ = 1 ∧ E ⊆ A ∧ (∀ y ∈ E, ∀ y' ∈ E, ⟪y - y', e⟫ = 0 → y = y') ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ E, dist y x ≤ r →
          |⟪y - x, rot90 e⟫| ≤ ε * |⟪y - x, e⟫|) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
          μH[1] ((A \ E) ∩ closedBall x r) ≤ ENNReal.ofReal (η * r) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    set F := P n m ∩ σ n ⁻¹' A with hF
    set E := σ n '' F with hE
    rcases F.eq_empty_or_nonempty with hemp | hne
    · refine Eventually.of_forall fun x hx => ?_
      rw [hE, hemp, image_empty] at hx; exact hx.elim
    obtain ⟨ha, hflat, hder⟩ := h4 n m (hne.mono inter_subset_left)
    have hlow : ∀ s ∈ P n m, ∀ t ∈ P n m, 3 / 4 * ‖a n m‖ * |s - t| ≤ ‖σ n s - σ n t‖ := by
      intro s hs t ht
      have b1 := hflat s hs t ht
      have b2 := norm_sub_norm_le ((s - t) • a n m) (σ n s - σ n t)
      rw [norm_sub_rev ((s - t) • a n m), norm_smul, Real.norm_eq_abs] at b2
      linarith
    have ha0 := norm_pos_iff.2 ha
    have hc0 : 0 < 3 / 4 * ‖a n m‖ := by positivity
    have hinj : InjOn (σ n) F := fun s hs t ht hst => by
      have := hlow s hs.1 t ht.1
      rw [hst, sub_self, norm_zero] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right this hc0))
    have hFm : MeasurableSet F := (h1 n m).inter ((hK n).continuous.measurable hA)
    have hEm : MeasurableSet E := hFm.image_of_continuousOn_injOn (hK n).continuous.continuousOn hinj
    have hEA : E ⊆ A := by rintro _ ⟨t, ht, rfl⟩; exact ht.2
    set N := {t | ¬ (t ∈ P n m → ‖deriv (σ n) t - a n m‖ ≤ ‖a n m‖ / 4)} with hN
    have hN0 : μH[1] (σ n '' N) = 0 :=
      hausdorff_image_null (hK n) (by rw [hausdorffMeasure_real]; exact hder)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, ae_restrict_diff_le hEm hEA hfin]
      with x hxN hxE hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hdt : ‖deriv (σ n) t - a n m‖ ≤ ‖a n m‖ / 4 := by
      by_contra hcon
      exact hxN ⟨t, fun h => hcon (h ht.1), rfl⟩
    have htr := h3 n m ht.1
    set d := deriv (σ n) t with hd
    have hdn := norm_pos_iff.2 htr.2
    refine ⟨‖d‖⁻¹ • d, E, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne'], hEA,
      ?_, fun ε hε => ?_, fun η hη => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ h0
      by_contra hne'
      have hss : s ≠ s' := fun h => hne' (by rw [h])
      rw [real_inner_smul_right, mul_eq_zero, or_iff_right (inv_ne_zero hdn.ne')] at h0
      exact inner_ne_of_flat ha hdt hss (hflat s hs.1 s' hs'.1) h0
    · exact eventually_cone htr.1.hasDerivAt htr.2 (P := F) hc0 (fun s hs => hlow s hs.1 t ht.1) hε
    · -- `ℋ¹(E ∩ B(x,r)) ≤ C r`
      set c := (3 / 4 * ‖a n m‖)⁻¹ with hc
      have hcpos : 0 < c := inv_pos.2 hc0
      set C : ℝ := K n * (2 * c) with hC
      have hC0 : 0 ≤ C := by positivity
      have hbound : ∀ r : ℝ, 0 < r →
          μH[1] (E ∩ closedBall (σ n t) r) ≤ ENNReal.ofReal (C * r) := by
        intro r hr
        have hsub : E ∩ closedBall (σ n t) r ⊆ σ n '' closedBall t (c * r) := by
          rintro _ ⟨⟨s, hs, rfl⟩, hy⟩
          refine mem_image_of_mem _ ?_
          rw [mem_closedBall, dist_eq_norm] at hy
          rw [mem_closedBall, Real.dist_eq, hc, inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
          exact (hlow s hs.1 t ht.1).trans hy
        refine (measure_mono hsub).trans (((hK n).hausdorffMeasure_image_le zero_le_one _).trans ?_)
        rw [hausdorffMeasure_real, Real.volume_closedBall, ENNReal.rpow_one,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hC]; ring))
      have hη' : 0 < η / (C + 1) := by positivity
      filter_upwards [hxE ⟨t, ht, rfl⟩ (ENNReal.ofReal (η / (C + 1)))
        (ENNReal.ofReal_pos.2 hη'), self_mem_nhdsWithin] with r hr hr0
      refine hr.trans ((mul_le_mul_right (hbound r hr0) _).trans ?_)
      rw [← ENNReal.ofReal_mul hη'.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr0' : (0 : ℝ) < r := hr0
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hη hr0']
  filter_upwards [hcrit, hpiece] with x hx1 hx2 hxA
  obtain ⟨n, t, rfl⟩ := mem_iUnion.1 (hcov hxA)
  have htr : t ∈ reg (σ n) := by
    by_contra h
    exact hx1 n (mem_image_of_mem _ h)
  obtain ⟨m, hm⟩ := mem_iUnion.1 (h2 n htr)
  exact hx2 n m ⟨t, ⟨hm, hxA⟩, rfl⟩

end Billiard3D

end
