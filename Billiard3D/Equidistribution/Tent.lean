module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Billiard3D.StandardPairs.StandardGraph
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.CategoryTheory.Category.Init

/-!
# The continuous partition in pieces (Paper `sec:proof-E`, "The pieces")

Instead of the partition `∑_j φ_j = 1`, `j ∈ ℤ²`, of the paper, we use the translates of one tent
function, with all the centres `c ∈ ℝ²`: `∫ φ(ξ - c) dc` does not depend on `ξ`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The tent function of radius `ρ`. -/
def tentE (ρ : ℝ) (x : E2) : ℝ := max 0 (1 - ‖x‖ / ρ)

lemma tentE_nonneg (ρ : ℝ) (x : E2) : 0 ≤ tentE ρ x := le_max_left _ _

lemma tentE_le_one {ρ : ℝ} (hρ : 0 < ρ) (x : E2) : tentE ρ x ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg (norm_nonneg x) hρ.le])

lemma tentE_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : E2} (h : ρ ≤ ‖x‖) : tentE ρ x = 0 :=
  max_eq_left (by linarith [(one_le_div hρ).2 h])

lemma abs_tentE_sub {ρ : ℝ} (hρ : 0 < ρ) (x y : E2) : |tentE ρ x - tentE ρ y| ≤ ρ⁻¹ * ‖x - y‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  rw [show 1 - ‖x‖ / ρ - (1 - ‖y‖ / ρ) = ρ⁻¹ * (‖y‖ - ‖x‖) by ring, abs_mul,
    abs_of_pos (inv_pos.2 hρ), norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (inv_pos.2 hρ).le

lemma continuous_tentE (ρ : ℝ) : Continuous (tentE ρ) := by unfold tentE; fun_prop

/-- The integral of the tent function. -/
def tentZ (ρ : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (tentE ρ x)

lemma tentZ_lt_top {ρ : ℝ} (hρ : 0 < ρ) : tentZ ρ < ∞ := by
  have h : tentZ ρ ≤ volume (Metric.closedBall (0 : E2) ρ) := by
    rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : E2) ρ
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.2 (tentE_le_one hρ x)
    · rw [tentE_eq_zero hρ (by simpa using (not_le.1 (by simpa using hx)).le), ENNReal.ofReal_zero]
      exact zero_le
  exact h.trans_lt (isCompact_closedBall _ _).measure_lt_top

lemma tentZ_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < tentZ ρ := by
  have h : ENNReal.ofReal (1 / 2) * volume (Metric.ball (0 : E2) (ρ / 2)) ≤ tentZ ρ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx => ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (le_max_of_le_right ?_)
    rw [mem_ball_zero_iff] at hx
    have : ‖x‖ / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
    linarith
  refine lt_of_lt_of_le ?_ h
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    (Metric.measure_ball_pos _ _ (by positivity)).ne'

/-- The partition: the average of the translates. -/
lemma lintegral_tentE_sub (ρ : ℝ) (ξ : E2) :
    ∫⁻ c, ENNReal.ofReal (tentE ρ (ξ - c)) = tentZ ρ :=
  lintegral_sub_left_eq_self (fun x => ENNReal.ofReal (tentE ρ x)) ξ

/-- A continuous open map on a disc that does not contract the distances from the centre too much
covers a disc. -/
lemma ball_subset_image_of_expand {Y : E2 → E2} {r K ρ : ℝ} {c : E2} (hr : 0 < r) (hρ : 0 < ρ)
    (hc : ContinuousOn Y (Metric.ball 0 r))
    (ho : ∀ U ⊆ Metric.ball (0 : E2) r, IsOpen U → IsOpen (Y '' U)) (h0 : Y 0 = c)
    (hK : ∀ ζ ∈ Metric.ball (0 : E2) r, ‖ζ‖ ≤ K * ‖Y ζ - c‖) (hK0 : 0 ≤ K) (hKρ : K * ρ < r) :
    Metric.ball c ρ ⊆ Y '' Metric.ball 0 r := by
  have hsub : Metric.closedBall (0 : E2) (K * ρ) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball hKρ
  have hC : IsCompact (Y '' Metric.closedBall (0 : E2) (K * ρ)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hc.mono hsub)
  have hmem : ∀ x ∈ Y '' Metric.ball 0 r ∩ Metric.ball c ρ,
      x ∈ Y '' Metric.closedBall (0 : E2) (K * ρ) := by
    rintro _ ⟨⟨ζ, hζ, rfl⟩, hx⟩
    refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((hK ζ hζ).trans ?_))
    exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hx).le hK0
  have key := (convex_ball c ρ).isPreconnected.subset_left_of_subset_union
    ((ho _ subset_rfl Metric.isOpen_ball).inter Metric.isOpen_ball) hC.isClosed.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (hmem x hx)) (fun x hx => by
      by_cases h : x ∈ Y '' Metric.closedBall (0 : E2) (K * ρ)
      · exact .inl ⟨image_mono hsub h, hx⟩
      · exact .inr h)
    ⟨c, Metric.mem_ball_self hρ, ⟨0, Metric.mem_ball_self hr, h0⟩, Metric.mem_ball_self hρ⟩
  exact fun x hx => (key hx).1

end Billiard3D
