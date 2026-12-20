module

public import Billiard3D.CLT.PositiveVarianceRev
public import Billiard3D.CLT.RegularBalls

/-!
# The test function for the positive variance (proof of Paper `thm:CLT-var`)

* `Table.PosVar.orbit_lip`: `𝓕_♭` is Lipschitz near a nonsingular periodic orbit;
* `Table.PosVar.tent`: the periodic Lipschitz cut-off around the translates of a point;
* `Table.PosVar.testFn`: the function `h = ∏_{i≤L} ψ_i ∘ 𝓕_♭^i`, which is adapted Hölder.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

namespace PosVar

variable {T : Table} {τmin s : ℝ}

/-! ## Products of numbers in `[0,1]` -/

/-- The product of numbers in `[0,1]` is Lipschitz, with constant `1` in each factor. -/
lemma abs_prod_sub_le (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (n : ℕ) : |∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i| ≤
      ∑ i ∈ Finset.range n, |a i - b i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    obtain ⟨p, hp⟩ : ∃ p, p = ∏ i ∈ Finset.range n, a i := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = ∏ i ∈ Finset.range n, b i := ⟨_, rfl⟩
    have h0 : 0 ≤ p' := hp' ▸ Finset.prod_nonneg fun i _ => (hb i).1
    have h1 : p' ≤ 1 := hp' ▸ Finset.prod_le_one₀ (fun i _ => (hb i).1) fun i _ => (hb i).2
    rw [← hp, ← hp'] at ih ⊢
    have e : p * a n - p' * b n = (p - p') * a n + p' * (a n - b n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (ha n).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha n).2).trans ih
    · rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1

/-! ## The cut-off -/

/-- `1` within `ε/2` of the translates of `p`, `0` out of the balls of radius `ε`. -/
def tent (p : E3 × E3) (ε : ℝ) (x : E3 × E3) : ℝ :=
  max 0 (min 1 (2 - 2 / ε * infDist x (range fun v => tshift v p)))

lemma tent_nonneg (p : E3 × E3) (ε : ℝ) (x : E3 × E3) : 0 ≤ tent p ε x := le_max_left _ _

lemma tent_le_one (p : E3 × E3) (ε : ℝ) (x : E3 × E3) : tent p ε x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma measurable_tent (p : E3 × E3) (ε : ℝ) : Measurable (tent p ε) := by
  have : Continuous (tent p ε) := by
    unfold tent
    exact continuous_const.max (continuous_const.min (continuous_const.sub
      (continuous_const.mul (continuous_infDist_pt _))))
  exact this.measurable

/-- The cut-off is Lipschitz, with constant `2/ε`. -/
lemma tent_lip (p : E3 × E3) {ε : ℝ} (hε : 0 < ε) (x y : E3 × E3) :
    |tent p ε x - tent p ε y| ≤ 2 / ε * ‖x - y‖ := by
  have h1 := (lipschitz_infDist_pt (range fun v => tshift v p)).dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at h1
  obtain ⟨a, ha⟩ : ∃ a, a = infDist x (range fun v => tshift v p) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = infDist y (range fun v => tshift v p) := ⟨_, rfl⟩
  rw [tent, tent, ← ha, ← hb]
  rw [← ha, ← hb] at h1
  have h2 := abs_max_sub_max_le_max 0 (min 1 (2 - 2 / ε * a)) 0 (min 1 (2 - 2 / ε * b))
  have h3 := abs_min_sub_min_le_max 1 (2 - 2 / ε * a) 1 (2 - 2 / ε * b)
  refine (h2.trans (max_le (by simp) le_rfl)).trans ((h3.trans (max_le (by simp) le_rfl)).trans ?_)
  rw [show 2 - 2 / ε * a - (2 - 2 / ε * b) = 2 / ε * (b - a) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / ε), abs_sub_comm]
  gcongr

/-- The translates of `p + v` are those of `p`. -/
lemma tent_tshift_center (p : E3 × E3) (ε : ℝ) (v : Fin 3 → ℤ) :
    tent (tshift v p) ε = tent p ε := by
  have e : (range fun u => tshift u (tshift v p)) = range fun u => tshift u p := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨v + u, (tshift_tshift u v p).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨-v + u, by simp only [tshift_tshift]; congr 1; abel⟩
  funext x
  rw [tent, tent, e]

/-- The cut-off is periodic. -/
lemma tent_tshift (p : E3 × E3) (ε : ℝ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    tent p ε (tshift v x) = tent p ε x := by
  have e : tshift v '' (range fun u => tshift u p) = range fun u => tshift u p := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u + v, (tshift_tshift v u p).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u - v, rfl⟩, by simp only [tshift_tshift]; congr 1; abel⟩
  have e2 : infDist (tshift v x) (range fun u => tshift u p) =
      infDist x (range fun u => tshift u p) := by
    conv_lhs => rw [← e]
    exact infDist_image (isometry_tshift v)
  rw [tent, tent, e2]

lemma tent_supp {p : E3 × E3} {ε : ℝ} (hε : 0 < ε) {x : E3 × E3} (h : tent p ε x ≠ 0) :
    ∃ v, ‖x - tshift v p‖ < ε := by
  have h1 : infDist x (range fun v => tshift v p) < ε := by
    by_contra hn
    push Not at hn
    refine h (max_eq_left ((min_le_right _ _).trans ?_))
    have : 2 ≤ 2 / ε * infDist x (range fun v => tshift v p) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    linarith
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (infDist_lt_iff (range_nonempty _)).1 h1
  exact ⟨v, by rw [← dist_eq_norm]; exact hv⟩

lemma tent_eq_one {p : E3 × E3} {ε : ℝ} (hε : 0 < ε) {x : E3 × E3} {v : Fin 3 → ℤ}
    (h : ‖x - tshift v p‖ < ε / 2) : tent p ε x = 1 := by
  have h1 : infDist x (range fun v => tshift v p) ≤ ε / 2 := by
    refine (infDist_le_dist_of_mem (mem_range_self v)).trans ?_
    rw [dist_eq_norm]; exact h.le
  have h2 : 2 / ε * infDist x (range fun v => tshift v p) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε]; linarith
  rw [tent, min_eq_left (by linarith), max_eq_right zero_le_one]

/-! ## The map near the periodic orbit -/

section Orbit

variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hT hg h0 hs

/-- The orbit of `z` is at a positive distance from `𝔖_s`. -/
lemma isPer_infDist {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) :
    ∃ d > 0, ∀ i, d ≤ infDist ((T.Fb s)^[i] z) (T.SingS s) := by
  have hne : (T.SingS s).Nonempty := (sing_neg_one_nonempty hT hg h0 hs).mono subset_union_left
  obtain ⟨a, ha, rfl, hf, -⟩ := isPer_base hT hg h0 hs hz
  have haM := MPos_subset_M ha
  have hnot : ∀ i, (T.Fb s)^[i] (flow0 s a) ∉ T.SingS s := by
    intro i
    have hM := iterate_mem_M haM i
    rw [Fb_iterate hT hg h0 hs haM]
    rintro (h | h)
    · refine ((mem_sing_neg_one hT hg h0 hs).1 h).2 ?_
      rw [hg.noTang_flow0 h0 hs hM (hasCol_M hT hM)]
      exact hf (i + 1) i (Nat.lt_succ_self i)
    · have := (mem_MPos_iff.1 (iterate_mem_MPos hT ha i)).2
      have h' := h.2
      rw [cm, flow0_neg_flow0] at h'
      exact this.ne' h'
  obtain ⟨d, hd, h⟩ := exists_pos_le_of_finset (Finset.range q)
    (fun i => infDist ((T.Fb s)^[i] (flow0 s a)) (T.SingS s)) fun i _ =>
      ((singS_closed hT hg h0 hs).notMem_iff_infDist_pos hne).1 (hnot i)
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨w, hw⟩ := isPer_mul hz (i / q)
  have e : (T.Fb s)^[i] (flow0 s a) = tshift w ((T.Fb s)^[i % q] (flow0 s a)) := by
    conv_lhs => rw [← Nat.mod_add_div i q, Function.iterate_add_apply, hw, iterate_Fb_tshift]
  rw [e, infDist_tshift_singS hT hg h0 hs]
  exact h _ (Finset.mem_range.2 (Nat.mod_lt _ hz.one_le))

/-- Near the periodic orbit of `z`: the points have the next obstacle of the orbit, their last
contact is not tangent, and `𝓕_♭` is Lipschitz. -/
theorem orbit_lip {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) :
    ∃ c > 0, ∃ Λ ≥ 1, ∀ i v, ∀ y ∈ T.Sigma s, ‖y - tshift v ((T.Fb s)^[i] z)‖ < c →
      (y ∈ T.SigPos s ∧ tshift v ((T.Fb s)^[i] z) ∈ T.SigPos s ∧
        T.SameNext y (tshift v ((T.Fb s)^[i] z))) ∧
      ∀ y' ∈ T.Sigma s, ‖y' - tshift v ((T.Fb s)^[i] z)‖ < c →
        ‖T.Fb s y - T.Fb s y'‖ ≤ Λ * ‖y - y'‖ := by
  obtain ⟨d, hd, hdi⟩ := isPer_infDist hT hg h0 hs hz
  obtain ⟨cr, hcr0, -, hRB⟩ := reg_balls hT hg h0 hs
  have hzS := ((mem_regF_iff hT hg h0 hs).1 hz.mem).1
  have hc0 : 0 < cr * d := mul_pos hcr0 hd
  refine ⟨cr * d, hc0, max 1 (1 / (cr * √(cr * d))), le_max_left _ _, fun i v y hy hyi => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = tshift v ((T.Fb s)^[i] z) := ⟨_, rfl⟩
  have haS : a ∈ T.Sigma s := ha ▸ hg.sigma_tshift hs (Fb_iterate_mem hT hg h0 hs hzS i)
  have had : d ≤ infDist a (T.SingS s) := by
    rw [ha, infDist_tshift_singS hT hg h0 hs]; exact hdi i
  rw [← ha] at hyi ⊢
  have hle : cr * d ≤ cr * infDist a (T.SingS s) := by gcongr
  have hball : ∀ {y}, ‖y - a‖ < cr * d → dist y a < cr * infDist a (T.SingS s) := fun h => by
    rw [dist_eq_norm]; exact h.trans_le hle
  have haa : ‖a - a‖ < cr * d := by rw [sub_self, norm_zero]; exact hc0
  have hpos : ∀ y ∈ T.Sigma s, 0 < T.cm s y → y ∈ T.SigPos s := fun y hy hc =>
    ⟨flow0 (-s) y, mem_MPos_iff.2 ⟨(hg.mem_sigma_iff hs).1 hy, hc⟩, flow0_flow0_neg y⟩
  obtain ⟨⟨-, m1⟩, ⟨j, u, c1, c2⟩, -⟩ := hRB a haS (hd.trans_le had) y hy a haS (hball hyi)
    (hball haa)
  obtain ⟨⟨-, m2⟩, -⟩ := hRB a haS (hd.trans_le had) a haS a haS (hball haa) (hball haa)
  refine ⟨⟨hpos y hy (hc0.trans_le (hle.trans m1)), hpos a haS (hc0.trans_le (hle.trans m2)),
    j, u, c2, c1⟩, fun y' hy' hy'i => ?_⟩
  obtain ⟨-, -, -, -, hlip⟩ := hRB a haS (hd.trans_le had) y hy y' hy' (hball hyi) (hball hy'i)
  rw [dist_eq_norm, dist_eq_norm] at hlip
  have h1 : ‖T.Fb s y - T.Fb s y'‖ ≤ ‖y - y'‖ / (cr * √(cr * infDist a (T.SingS s))) := by
    linarith [abs_nonneg (T.tau1 y - T.tau1 y')]
  refine h1.trans ?_
  have h2 : 0 < cr * √(cr * d) := by positivity
  calc ‖y - y'‖ / (cr * √(cr * infDist a (T.SingS s))) ≤ ‖y - y'‖ / (cr * √(cr * d)) := by gcongr
    _ = 1 / (cr * √(cr * d)) * ‖y - y'‖ := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Orbit

/-! ## The test function -/

/-- `h = ∏_{i≤L} ψ_i ∘ 𝓕_♭^i`, with `ψ_i` the cut-off around the translates of `𝓕_♭^i z`. -/
def testFn (T : Table) (s : ℝ) (z : E3 × E3) (ε : ℝ) (L : ℕ) (x : E3 × E3) : ℝ :=
  ∏ i ∈ Finset.range (L + 1), tent ((T.Fb s)^[i] z) ε ((T.Fbs s)^[i] x)

lemma testFn_nonneg (z : E3 × E3) (ε : ℝ) (L : ℕ) (x : E3 × E3) : 0 ≤ testFn T s z ε L x :=
  Finset.prod_nonneg fun _ _ => tent_nonneg _ _ _

lemma testFn_le_one (z : E3 × E3) (ε : ℝ) (L : ℕ) (x : E3 × E3) : testFn T s z ε L x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => tent_nonneg _ _ _) fun _ _ => tent_le_one _ _ _

lemma measurable_testFn (z : E3 × E3) (ε : ℝ) (L : ℕ) : Measurable (testFn T s z ε L) :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_tent _ _).comp (measurable_Fbs.iterate i)

lemma testFn_tshift (z : E3 × E3) (ε : ℝ) (L : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    testFn T s z ε L (tshift v x) = testFn T s z ε L x := by
  simp only [testFn, iterate_Fbs_tshift, tent_tshift]

section Test

variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hT hg h0 hs

lemma testFn_eq {z x : E3 × E3} (hx : x ∈ T.Sigma s) (ε : ℝ) (L : ℕ) : testFn T s z ε L x =
    ∏ i ∈ Finset.range (L + 1), tent ((T.Fb s)^[i] z) ε ((T.Fb s)^[i] x) := by
  simp only [testFn, iterate_Fbs_eq hT hg h0 hs hx]

/-- On the support of `h` the orbit is close to that of `z`. -/
lemma testFn_supp {z x : E3 × E3} (hx : x ∈ T.Sigma s) {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (h : testFn T s z ε L x ≠ 0) {i : ℕ} (hi : i ≤ L) :
    ∃ v, ‖(T.Fb s)^[i] x - tshift v ((T.Fb s)^[i] z)‖ < ε := by
  rw [testFn_eq hT hg h0 hs hx] at h
  exact tent_supp hε (Finset.prod_ne_zero_iff.1 h i (Finset.mem_range.2 (by omega)))

/-- `h = 1` on the tube of radius `ε/2`. -/
lemma testFn_tube {z x : E3 × E3} {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (h : x ∈ T.tubeF s z L (ε / 2)) : testFn T s z ε L x = 1 := by
  obtain ⟨hx, v, hv⟩ := h
  rw [testFn_eq hT hg h0 hs hx]
  exact Finset.prod_eq_one fun i hi => tent_eq_one hε
    (hv i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- `h` is Lipschitz on `Σ_♭`, with a constant that depends on `L`. -/
lemma testFn_lip {z : E3 × E3} {c Λ : ℝ} (hΛ : 1 ≤ Λ) (hlip : ∀ i v, ∀ y ∈ T.Sigma s,
      ‖y - tshift v ((T.Fb s)^[i] z)‖ < c → ∀ y' ∈ T.Sigma s,
      ‖y' - tshift v ((T.Fb s)^[i] z)‖ < c → ‖T.Fb s y - T.Fb s y'‖ ≤ Λ * ‖y - y'‖)
    {ε : ℝ} (hε : 0 < ε) (hεc : 2 * ε ≤ c) (L : ℕ) :
    ∃ H ≥ 0, ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s,
      |testFn T s z ε L x - testFn T s z ε L y| ≤ H * ‖x - y‖ := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨H, hH⟩ : ∃ H, H = ∑ i ∈ Finset.range (L + 1), 2 / ε * Λ ^ i := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hfar0 : 0 ≤ Λ ^ L / ε := by positivity
  -- the case `h(x) ≠ 0`
  have key : ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s, testFn T s z ε L x ≠ 0 →
      |testFn T s z ε L x - testFn T s z ε L y| ≤ (Λ ^ L / ε + H) * ‖x - y‖ := by
    intro x hx y hy hne
    have hn := norm_nonneg (x - y)
    have hp1 := mul_nonneg hfar0 hn
    have hp2 := mul_nonneg hH0 hn
    rcases lt_or_ge (Λ ^ L * ‖x - y‖) ε with hlt | hge
    · have hi : ∀ i ≤ L, ‖(T.Fb s)^[i] x - (T.Fb s)^[i] y‖ ≤ Λ ^ i * ‖x - y‖ := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hiL
          have k1 := ih (by omega)
          have k2 : Λ ^ i * ‖x - y‖ ≤ Λ ^ L * ‖x - y‖ := by gcongr; omega
          obtain ⟨v, hv⟩ := testFn_supp hT hg h0 hs hx hε hne (i := i) (by omega)
          have k3 := hlip i v _ (Fb_iterate_mem hT hg h0 hs hx i) (by linarith) _
            (Fb_iterate_mem hT hg h0 hs hy i) (by
              have e : (T.Fb s)^[i] y - tshift v ((T.Fb s)^[i] z) =
                  ((T.Fb s)^[i] x - tshift v ((T.Fb s)^[i] z)) -
                    ((T.Fb s)^[i] x - (T.Fb s)^[i] y) := by abel
              rw [e]
              refine (norm_sub_le _ _).trans_lt ?_
              linarith)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          calc _ ≤ _ := k3
            _ ≤ Λ * (Λ ^ i * ‖x - y‖) := by gcongr
            _ = _ := by ring
      rw [testFn_eq hT hg h0 hs hx, testFn_eq hT hg h0 hs hy]
      refine (abs_prod_sub_le _ _ (fun i => ⟨tent_nonneg _ _ _, tent_le_one _ _ _⟩)
        (fun i => ⟨tent_nonneg _ _ _, tent_le_one _ _ _⟩) (L + 1)).trans ?_
      have : ∑ i ∈ Finset.range (L + 1), |tent ((T.Fb s)^[i] z) ε ((T.Fb s)^[i] x) -
          tent ((T.Fb s)^[i] z) ε ((T.Fb s)^[i] y)| ≤ H * ‖x - y‖ := by
        rw [hH, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hiL => ?_
        refine (tent_lip _ hε _ _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hi i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hiL)))
          (by positivity)
      linarith
    · have h1 : |testFn T s z ε L x - testFn T s z ε L y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [testFn_nonneg (T := T) (s := s) z ε L x,
          testFn_le_one (T := T) (s := s) z ε L x,
          testFn_nonneg (T := T) (s := s) z ε L y, testFn_le_one (T := T) (s := s) z ε L y]
      have h2 : 1 ≤ Λ ^ L / ε * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
      linarith
  refine ⟨Λ ^ L / ε + H, by positivity, fun x hx y hy => ?_⟩
  by_cases hx0 : testFn T s z ε L x = 0
  · by_cases hy0 : testFn T s z ε L y = 0
    · rw [hx0, hy0, sub_self, abs_zero]; positivity
    · rw [abs_sub_comm, norm_sub_rev]; exact key y hy x hx hy0
  · exact key x hx y hy hx0

/-- `h` is adapted Hölder. -/
theorem testFn_dyn {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) : ∃ c > 0, ∀ ε > 0, ε ≤ c →
    ∀ L : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ H, T.DynHolder s α H (testFn T s z ε L) := by
  obtain ⟨c, hc, Λ, hΛ, h⟩ := orbit_lip hT hg h0 hs hz
  refine ⟨c / 2, by positivity, fun ε hε hεc L α hα hα1 => ?_⟩
  obtain ⟨H, hH, hL⟩ := testFn_lip hT hg h0 hs hΛ (fun i v y hy h1 => (h i v y hy h1).2) hε
    (by linarith) L
  have hb : ∀ x, |testFn T s z ε L x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (testFn_nonneg _ _ _ _)]; exact testFn_le_one _ _ _ _
  have hSub : T.SigPos s ⊆ T.Sigma s := by
    rintro _ ⟨x, hx, rfl⟩; exact hg.flow0_mem_sigma hs (MPos_subset_M hx)
  refine ⟨2 + H, measurable_testFn z ε L, testFn_tshift z ε L,
    fun x _ => (hb x).trans (by linarith), fun x hx y hy _ => ?_⟩
  have hn : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total ‖x - y‖ 1 with h1 | h1
  · have h2 : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 hα.le hα1
    refine (hL x (hSub hx) y (hSub hy)).trans ?_
    nlinarith
  · have h2 : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow h1 hα.le
    refine (abs_sub _ _).trans ?_
    nlinarith [hb x, hb y]

end Test

end PosVar

end Table

end Billiard3D
