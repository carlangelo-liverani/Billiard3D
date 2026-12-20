module

public import Billiard3D.Equidistribution.CosLast
public import Billiard3D.FirstEncounter.FirstCells

/-!
# Regular balls (Paper `lem:reg-balls`)

`Σ_♭ = Table.Sigma s`, `𝓕_♭ = Table.Fb s`, `0 < s < τmin` (Paper: `s = s_♭ = τmin/4`). `Table.cm`, `Table.cp`
are `c_-` and `c_+ = c_- ∘ 𝓕_♭`, and `Table.SingS` is `𝔖_s = 𝔖_{-1} ∪ {c_- = 0}` (`CosLast.lean`).

* `Table.reg_balls`: Paper `lem:reg-balls`, through the property `Table.RegBalls`;
* `Table.infDist_tshift_singS`: the distance from `𝔖_s` is invariant under `ℤ³`.

`ℝ³ × ℝ³` carries the distance `max(‖q-q'‖, ‖p-p'‖)` of Mathlib, which is equivalent to the Euclidean
distance used in the paper; so the statement is that of the paper, with another constant.
-/

@[expose] public section

open Metric RealInnerProductSpace Filter Topology MeasureTheory
open scoped Classical

noncomputable section

namespace Billiard3D

namespace Table

variable (T : Table)

/-- The statement of **Paper `lem:reg-balls`**, for the constant `c_r = cr`: for
`x ∈ Σ_♭` with `d = dist(x,𝔖_s) > 0` and `y, y' ∈ Σ_♭ ∩ B(x, c_r d)`:
* (i) `y` has the last obstacle of `x`, and `c_-(y) ≥ c_r d`;
* (ii) `y` has the next obstacle of `x`, `c_+(y)² ≥ c_r d`, `𝓕_♭` is `C¹` near `y` (it is the restriction
  to `Σ_♭` of a `C¹` map on an open set of `ℝ⁶` containing `y`) and, with `c = (c_r d)^{1/2}` and `τ` the
  time of the next collision, `|τ(y) - τ(y')| + ‖𝓕_♭ y - 𝓕_♭ y'‖ ≤ ‖y - y'‖ / (c_r c)`. -/
def RegBalls (s : ℝ) (cr : ℝ) : Prop :=
  ∀ x ∈ T.Sigma s, 0 < infDist x (T.SingS s) → ∀ y ∈ T.Sigma s, ∀ y' ∈ T.Sigma s,
    dist y x < cr * infDist x (T.SingS s) → dist y' x < cr * infDist x (T.SingS s) →
    ((∃ i w, T.LastObs s x i w ∧ T.LastObs s y i w) ∧
      cr * infDist x (T.SingS s) ≤ T.cm s y) ∧
    ((∃ i v, T.IsCol x i v (T.tau1 x) ∧ T.IsCol y i v (T.tau1 y)) ∧
      cr * infDist x (T.SingS s) ≤ T.cp s y ^ 2 ∧
      (∃ U, IsOpen U ∧ y ∈ U ∧ ∃ G : E3 × E3 → E3 × E3, ContDiffOn ℝ 1 G U ∧
        Set.EqOn (T.Fb s) G (U ∩ T.Sigma s)) ∧
      |T.tau1 y - T.tau1 y'| + dist (T.Fb s y) (T.Fb s y') ≤
        dist y y' / (cr * √(cr * infDist x (T.SingS s))))

variable {T}

/-! ## `c_-` -/

section Basic

variable (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)

/-! ## Regular balls -/

set_option maxHeartbeats 1000000 in
include hT hg h0 hs in
/-- **Paper `lem:reg-balls`** There is `c_r ∈ (0,1]`, depending only on the table (and on `s`), such that,
if `x ∈ Σ_♭`, `d = dist(x,𝔖_s) > 0` and `y, y' ∈ Σ_♭ ∩ B(x, c_r d)`, then
* (i) `y` has the last obstacle of `x`, and `c_-(y) ≥ c_r d`;
* (ii) `y` has the next obstacle of `x`, `c_+(y)² ≥ c_r d`, `𝓕_♭` is `C¹` near `y` and, with
  `c = (c_r d)^{1/2}` and `τ` the time of the next collision,
  `|τ(y) - τ(y')| + ‖𝓕_♭ y - 𝓕_♭ y'‖ ≤ ‖y - y'‖ / (c_r c)`.

See `Table.RegBalls` for the precise form. -/
theorem reg_balls : ∃ cr : ℝ, 0 < cr ∧ cr ≤ 1 ∧ T.RegBalls s cr := by
  have hτ0 : 0 < τmin := h0.trans hs
  obtain ⟨ρ, hρ0, hρ'⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hρ : ∀ i, ρ ≤ T.radius i := fun i => hρ' i (Finset.mem_univ i)
  obtain ⟨Ch, hCh, hnear⟩ := near_tangency hT hg h0 hs
  obtain ⟨τmax, hτmax⟩ := exists_tau1_le hT
  obtain ⟨τM, hτM⟩ : ∃ τM, τM = max τmax 0 := ⟨_, rfl⟩
  have hτM0 : 0 ≤ τM := hτM ▸ le_max_right _ _
  have hτle : ∀ x ∈ T.Omega, T.tau1 x ≤ τM := fun x hx =>
    hτM ▸ ((hτmax x hx).2.trans (le_max_left _ _))
  have hgap := fun i : Fin T.k => reg_gap (E := E3) (T.radius_pos i) hτM0
  choose G hG0 hG using hgap
  obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = ∑ i, G i := ⟨_, rfl⟩
  have hGi : ∀ i, G i ≤ Gm := fun i =>
    hGm ▸ Finset.single_le_sum (fun j _ => hG0 j) (Finset.mem_univ i)
  have hGm0 : 0 ≤ Gm := hGm ▸ Finset.sum_nonneg fun j _ => hG0 j
  obtain ⟨Lc, hLc⟩ : ∃ Lc, Lc = 1 + (1 + s) / ρ := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Gm + 1 + τM + s * Gm := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨cr, hcr0, e1, e2, e3, e4, e5, e6, e7⟩ : ∃ cr : ℝ, 0 < cr ∧ cr ≤ 1 / 8 ∧
      cr ≤ τmin / (8 * (1 + s)) ∧ cr ≤ ρ / (16 * (1 + s)) ∧ cr ≤ 1 / (20 * (1 + s)) ∧
      cr ≤ 1 / (8 * (1 + s) * (1 + Lc)) ∧ cr ≤ 1 / (2 * Ch) ∧ cr ≤ 1 / K := by
    refine ⟨min (1 / 8) (min (τmin / (8 * (1 + s))) (min (ρ / (16 * (1 + s)))
      (min (1 / (20 * (1 + s))) (min (1 / (8 * (1 + s) * (1 + Lc)))
        (min (1 / (2 * Ch)) (1 / K)))))), by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [min_le_iff, le_refl, true_or, or_true]
  rw [le_div_iff₀ (by positivity)] at e2 e3 e4 e5 e6 e7
  refine ⟨cr, hcr0, by linarith, fun x hx hd y hy y' hy' hyx hy'x => ?_⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = infDist x (T.SingS s) := ⟨_, rfl⟩
  rw [← hdd] at hd hyx hy'x ⊢
  have hd4 : d ≤ 4 := hdd ▸ infDist_singS_le_four hT hg h0 hs hx
  have hfar : ∀ z ∈ T.SingS s, d ≤ dist x z := fun z hz => hdd ▸ infDist_le_dist_of_mem hz
  have hcrd : cr * d ≤ 4 * cr := by nlinarith
  /- (i) -/
  obtain ⟨-, i, w, hxi, -⟩ := mem_sigma_lastObs hg hs hx
  obtain ⟨hpy, j, u, hyj, -⟩ := mem_sigma_lastObs hg hs hy
  have hyx' : dist y x < τmin / (1 + s) := by
    rw [lt_div_iff₀ (by linarith)]
    have := mul_lt_mul_of_pos_left (hyx.trans_le hcrd) (by linarith : 0 < 1 + s)
    nlinarith
  obtain ⟨hji, huw⟩ := Prod.mk.inj (lastObs_eq_of_dist hg h0 hyj hxi hyx')
  rw [hji, huw] at hyj
  have hcmx := cm_ge_infDist hT hg h0 hs hx
  rw [← hdd, div_le_iff₀ (by positivity)] at hcmx
  have hlip := abs_cm_sub_le h0 hρ0 hρ (z := x) (z' := y) hpy hxi hyj
  rw [← hLc, dist_comm] at hlip
  have hcmy : cr * d ≤ T.cm s y := by
    have k1 : T.cm s x - T.cm s y ≤ Lc * (cr * d) :=
      (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hyx.le hLc0))
    have k2 : cr * (1 + Lc) * d ≤ cr * (1 + Lc) * (T.cm s x * (8 * (1 + s))) :=
      mul_le_mul_of_nonneg_left hcmx (by positivity)
    have k3 : cr * (8 * (1 + s) * (1 + Lc)) * T.cm s x ≤ 1 * T.cm s x :=
      mul_le_mul_of_nonneg_right e5 (cm_nonneg hg hs hx)
    nlinarith
  /- (ii) -/
  have hc2 : √(cr * d) ^ 2 = cr * d := Real.sq_sqrt (by positivity)
  have hcpos : 0 < √(cr * d) := Real.sqrt_pos.2 (by positivity)
  have hc1 : √(cr * d) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨i', v, hcolx, hall⟩ := hnear (cr * d) (√(cr * d)) (by positivity) hcpos x hx
    (fun w hw => by
      have k1 := hfar w (Or.inl hw)
      have k2 := dist_le_add_norm x w
      have k3 : cr * (2 * Ch) * d ≤ 1 * d := mul_le_mul_of_nonneg_right e6 hd.le
      rw [hc2]; nlinarith)
  have hnorm : ∀ z : E3 × E3, dist z x < cr * d → ‖z.1 - x.1‖ ≤ cr * d ∧ ‖z.2 - x.2‖ ≤ cr * d :=
    fun z hz => by
      rw [dist_eq_norm] at hz
      exact ⟨(norm_fst_le (z - x)).trans hz.le, (norm_snd_le (z - x)).trans hz.le⟩
  have hball : ∀ z ∈ T.Sigma s, dist z x < cr * d → ∃ hc : T.IsCol z i' v (T.tau1 z),
      √(cr * d) ≤ -⟪z.2, (hit hc).normal⟫ := fun z hz hzx =>
    ⟨(hall z hz (hnorm z hzx).1 (hnorm z hzx).2).1, (hall z hz (hnorm z hzx).1 (hnorm z hzx).2).2⟩
  obtain ⟨hcoly, hcy⟩ := hball y hy hyx
  obtain ⟨hcoly', hcy'⟩ := hball y' hy' hy'x
  have hr := T.radius_pos i'
  refine ⟨⟨⟨i, w, hxi, hyj⟩, hcmy⟩, ⟨⟨i', v, hcolx, hcoly⟩, ?_, ?_, ?_⟩⟩
  · rw [cp_eq_hit hT hg h0 hs hy hcoly, ← hc2]
    exact pow_le_pow_left₀ hcpos.le hcy 2
  · have hdiff : Differentiable ℝ (colDisc (T.ctr i' v) (T.radius i')) := fun z =>
      differentiableAt_colDisc (c := T.ctr i' v) (r := T.radius i') z
    have hcont : Continuous (colDisc (T.ctr i' v) (T.radius i')) := hdiff.continuous
    refine ⟨ball x (cr * d) ∩ ({z | 0 < colDisc (T.ctr i' v) (T.radius i') z} ∩ {z | z.2 ≠ 0}),
      isOpen_ball.inter ((isOpen_lt continuous_const hcont).inter
        (isOpen_ne_fun continuous_snd continuous_const)), ?_, _,
      fun z hz => (contDiffAt_flatOne s hz.2.1 hz.2.2).contDiffWithinAt, ?_⟩
    · have hin : ⟪y.2, (hit hcoly).normal⟫ < 0 := by linarith
      obtain ⟨k1, k2⟩ := (hit hcoly).colDisc_pos hr hin
      exact ⟨mem_ball.2 hyx, k1, k2⟩
    · rintro z ⟨hz1, hz2⟩
      obtain ⟨hcz, -⟩ := hball z hz2 (mem_ball.1 hz1.1)
      have hp0 : z.2 ≠ 0 := hz1.2.2
      simp only
      rw [Fb_eq_hit hT hg h0 hs hz2 hcz, (hit hcz).point_eq hr hp0, (hit hcz).pout_eq hr hp0]
  · obtain ⟨D, hD⟩ : ∃ D, D = dist y y' := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := hD ▸ dist_nonneg
    have hq : ‖y.1 - y'.1‖ ≤ D := by rw [hD, dist_eq_norm]; exact norm_fst_le (y - y')
    have hp : ‖y.2 - y'.2‖ ≤ D := by rw [hD, dist_eq_norm]; exact norm_snd_le (y - y')
    have hpy' : ‖y'.2‖ = 1 := (mem_sigma_lastObs hg hs hy').1
    have hτy : (hit hcoly).τ ≤ τM := hτle y (sigma_subset_Omega h0.le hy)
    have hτy' : (hit hcoly').τ ≤ τM := hτle y' (sigma_subset_Omega h0.le hy')
    obtain ⟨g1, -, -, g4, -⟩ := hG i' (T.ctr i' v) y y' (hit hcoly) (hit hcoly') (√(cr * d)) D
      hpy hpy' hτy hτy' hcpos hcy hcy' hq hp
    obtain ⟨X, hX⟩ : ∃ X, X = D / √(cr * d) := ⟨_, rfl⟩
    rw [← hX] at g1 g4
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hDX : D ≤ X := by
      rw [hX, le_div_iff₀ hcpos]
      exact mul_le_of_le_one_right hD0 hc1
    have g1' : |T.tau1 y - T.tau1 y'| ≤ Gm * X := by
      simp only [hit_τ] at g1
      exact g1.trans (mul_le_mul_of_nonneg_right (hGi i') hX0)
    have g4' : ‖(hit hcoly).pout - (hit hcoly').pout‖ ≤ Gm * X :=
      g4.trans (mul_le_mul_of_nonneg_right (hGi i') hX0)
    have hτ' : T.tau1 y' ≤ τM := hτy'
    rw [← hD, Fb_eq_hit hT hg h0 hs hy hcoly, Fb_eq_hit hT hg h0 hs hy' hcoly', Prod.dist_eq,
      dist_eq_norm, dist_eq_norm]
    have epoint : (hit hcoly).point - (hit hcoly').point =
        (y.1 - y'.1) + (T.tau1 y - T.tau1 y') • y.2 + T.tau1 y' • (y.2 - y'.2) := by
      simp only [Hit.point, hit_τ]; module
    have hP : ‖((hit hcoly).point + s • (hit hcoly).pout) -
        ((hit hcoly').point + s • (hit hcoly').pout)‖ ≤ D + Gm * X + τM * D + s * (Gm * X) := by
      have e : ((hit hcoly).point + s • (hit hcoly).pout) -
          ((hit hcoly').point + s • (hit hcoly').pout) =
          ((hit hcoly).point - (hit hcoly').point) + s • ((hit hcoly).pout - (hit hcoly').pout) := by
        module
      rw [e, epoint]
      refine (norm_add_le _ _).trans (add_le_add (norm_add₃_le.trans ?_) ?_)
      · rw [norm_smul, norm_smul, hpy, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (tau1_nonneg _)]
        have := mul_le_mul hτ' hp (norm_nonneg _) hτM0
        linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
        exact mul_le_mul_of_nonneg_left g4' h0.le
    have hmax : max ‖((hit hcoly).point + s • (hit hcoly).pout) -
        ((hit hcoly').point + s • (hit hcoly').pout)‖ ‖(hit hcoly).pout - (hit hcoly').pout‖ ≤
        D + Gm * X + τM * D + s * (Gm * X) := by
      refine max_le hP ?_
      have : 0 ≤ s * (Gm * X) := by positivity
      have : 0 ≤ τM * D := mul_nonneg hτM0 hD0
      linarith
    have hKX : |T.tau1 y - T.tau1 y'| + max ‖((hit hcoly).point + s • (hit hcoly).pout) -
        ((hit hcoly').point + s • (hit hcoly').pout)‖ ‖(hit hcoly).pout - (hit hcoly').pout‖ ≤
        K * X := by
      have k1 : τM * D ≤ τM * X := mul_le_mul_of_nonneg_left hDX hτM0
      rw [hK]; linarith
    refine hKX.trans ?_
    rw [mul_comm cr, ← div_div, ← hX, le_div_iff₀ hcr0]
    have := mul_le_mul_of_nonneg_right e7 hX0
    linarith

end Basic

lemma infDist_tshift_singS (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) (v : Fin 3 → ℤ) (x : E3 × E3) :
    infDist (tshift v x) (T.SingS s) = infDist x (T.SingS s) := by
  have hinv := (singS_compact hT hg h0 hs).2.1
  have e : tshift v '' T.SingS s = T.SingS s := by
    ext z
    constructor
    · rintro ⟨z', hz', rfl⟩; exact hinv v z' hz'
    · intro hz; exact ⟨tshift (-v) z, hinv (-v) z hz, tshift_self_neg v z⟩
  rw [← e, infDist_image (isometry_tshift v), e]

end Table

end Billiard3D
