module

public import Billiard3D.Coupling.Coupling
public import Billiard3D.Setting.NearTangency
public import Billiard3D.Coupling.FlatPairs
public import Billiard3D.FirstEncounter.TangencyMassCore

/-!
# The mass lost in one collision: the steps of the proof (Paper `lem:loss`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

lemma Params.bet_pos (P : Params) : 0 < P.bet := by
  have := P.γ_pos
  unfold Params.bet; positivity

/-- A number in `[0,1]` which is at most `t` is at most `t^γ`. -/
lemma le_rpow_of_le_one {x t γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht : x ≤ t) (h0 : 0 < γ)
    (h1 : γ ≤ 1) : x ≤ t ^ γ := by
  rcases hx0.eq_or_lt with rfl | hx
  · exact Real.rpow_nonneg ht _
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_ge hx hx1 h1
      _ ≤ t ^ γ := Real.rpow_le_rpow hx0 ht h0.le

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {X : Set E2} {r : ℝ} {ξ ζ : E2}

lemma cutoff_nonneg (hr : 0 < r) : 0 ≤ T.cutoff P ℓ X r ξ := by
  unfold cutoff
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (mul_nonneg (inv_pos.2 hr).le Metric.infDist_nonneg)

lemma cutoff_le_one : T.cutoff P ℓ X r ξ ≤ 1 := by
  unfold cutoff
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- The cutoff is `1` at distance at least `r` from `𝓧`. -/
lemma cutoff_eq_one (hr : 0 < r)
    (h : ∀ ζ ∈ X, r ≤ ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖) :
    T.cutoff P ℓ X r ξ = 1 := by
  unfold cutoff
  split_ifs with hX
  · rfl
  · refine min_eq_left ?_
    have h1 : r ≤ Metric.infDist (T.xf P.sf ℓ.toStdGraph ξ) (T.xf P.sf ℓ.toStdGraph '' X) := by
      refine (Metric.le_infDist ((nonempty_iff_ne_empty.2 hX).image _)).2 ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [dist_eq_norm]; exact h ζ hζ
    rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact h1

/-- The cutoff is Lipschitz with constant `r⁻¹`. -/
lemma cutoff_lip (hr : 0 < r) : |T.cutoff P ℓ X r ξ - T.cutoff P ℓ X r ζ| ≤
    r⁻¹ * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ := by
  have hr' := inv_pos.2 hr
  unfold cutoff
  split_ifs
  · rw [sub_self, abs_zero]; positivity
  · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_pos hr']
    refine mul_le_mul_of_nonneg_left ?_ hr'.le
    rw [← dist_eq_norm, abs_le]
    constructor
    · have := Metric.infDist_le_infDist_add_dist (s := T.xf P.sf ℓ.toStdGraph '' X)
        (x := T.xf P.sf ℓ.toStdGraph ζ) (y := T.xf P.sf ℓ.toStdGraph ξ)
      rw [dist_comm] at this; linarith
    · have := Metric.infDist_le_infDist_add_dist (s := T.xf P.sf ℓ.toStdGraph '' X)
        (x := T.xf P.sf ℓ.toStdGraph ξ) (y := T.xf P.sf ℓ.toStdGraph ζ)
      linarith

/-- The cutoff is `γ`-Hölder with constant `r^{-γ}`. -/
lemma cutoff_holder (hr : 0 < r) : |T.cutoff P ℓ X r ξ - T.cutoff P ℓ X r ζ| ≤
    (r ^ P.γ)⁻¹ * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ^ P.γ := by
  have h1 : |T.cutoff P ℓ X r ξ - T.cutoff P ℓ X r ζ| ≤ 1 := by
    have a1 := cutoff_nonneg (T := T) (P := P) (ℓ := ℓ) (X := X) (ξ := ξ) hr
    have a2 := cutoff_nonneg (T := T) (P := P) (ℓ := ℓ) (X := X) (ξ := ζ) hr
    have a3 := cutoff_le_one (T := T) (P := P) (ℓ := ℓ) (X := X) (r := r) (ξ := ξ)
    have a4 := cutoff_le_one (T := T) (P := P) (ℓ := ℓ) (X := X) (r := r) (ξ := ζ)
    rw [abs_le]; constructor <;> linarith
  refine (le_rpow_of_le_one (abs_nonneg _) h1 (cutoff_lip hr) P.γ_pos
    (by linarith [P.γ_lt])).trans (le_of_eq ?_)
  rw [Real.mul_rpow (inv_pos.2 hr).le (norm_nonneg _), Real.inv_rpow hr.le]

lemma dbar_nonneg {C e h : ℝ} (hC : 0 ≤ C) (he : 0 < e) (hh : 0 ≤ h) : 0 ≤ dbar P C e h := by
  have := Real.rpow_pos_of_pos he (2 * P.bet)
  unfold dbar; positivity

lemma epsStar_nonneg {C e H : ℝ} (hC : 0 ≤ C) (he : 0 < e) (hH : 0 ≤ H) :
    0 ≤ epsStar P C e H := by
  have := Real.rpow_pos_of_pos he (1 - P.bet)
  unfold epsStar; positivity

/-- Paper `lem:loss` (the bounds on `𝔮₋`), for numbers: `t` is the cutoff, `x = 𝔮(ξ)`, `d = 𝔡̄`, `ε = ε_*`. -/
lemma loss_a_aux {d t x ε : ℝ} (hd : 0 ≤ d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    0 ≤ Real.exp (-d) * t * max (x - ε) 0 ∧ Real.exp (-d) * t * max (x - ε) 0 ≤ x ∧
      (t = 1 → x - Real.exp (-d) * t * max (x - ε) 0 ≤ d * x + ε) := by
  have e0 := Real.exp_pos (-d)
  have e1 : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have m0 : 0 ≤ max (x - ε) 0 := le_max_right _ _
  have m1 : max (x - ε) 0 ≤ x := max_le (by linarith) hx
  have k1 : Real.exp (-d) * t ≤ 1 := (mul_le_of_le_one_left ht0 e1).trans ht1
  refine ⟨by positivity, (mul_le_of_le_one_left m0 k1).trans m1, ?_⟩
  rintro rfl
  have e2 := Real.add_one_le_exp (-d)
  have m2 : Real.exp (-d) * (x - ε) ≤ Real.exp (-d) * max (x - ε) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) e0.le
  have m3 : (1 - d) * x ≤ Real.exp (-d) * x := mul_le_mul_of_nonneg_right (by linarith) hx
  have m4 : Real.exp (-d) * ε ≤ ε := mul_le_of_le_one_left hε e1
  rw [mul_one]
  linarith

/-- Paper `lem:loss` (the Hölder constants), for numbers. -/
lemma loss_b_aux {E s t m n M A B : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hn0 : 0 ≤ n) (hn : n ≤ M) (h1 : |s - t| ≤ A) (h2 : |m - n| ≤ B) :
    |E * s * m - E * t * n| ≤ B + A * M := by
  have e : E * s * m - E * t * n = E * (s * (m - n) + (s - t) * n) := by ring
  rw [e, abs_mul, abs_of_nonneg hE0]
  have k1 : |s * (m - n) + (s - t) * n| ≤ B + A * M := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hs0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans h2
    · rw [abs_mul, abs_of_nonneg hn0]
      exact mul_le_mul h1 hn hn0 ((abs_nonneg _).trans h1)
  exact (mul_le_of_le_one_left (abs_nonneg _) hE1).trans k1

/-- A function on `D` which is `γ`-Hölder for the distance of `Σ_♭` is continuous. -/
lemma continuousOn_of_flat_holder {Cf L : ℝ} {D : Set E2} {φ : E2 → E3 × E3} {f : E2 → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hCf : ∀ ξ ∈ D, ∀ ζ ∈ D, ‖φ ξ - φ ζ‖ ≤ Cf * ‖ξ - ζ‖)
    (hf : ∀ ξ ∈ D, ∀ ζ ∈ D, |f ξ - f ζ| ≤ L * ‖φ ξ - φ ζ‖ ^ γ) : ContinuousOn f D := by
  intro ζ hζ
  have hφ : Tendsto (fun ξ => ‖φ ξ - φ ζ‖) (𝓝[D] ζ) (𝓝 0) := by
    have h1 : Tendsto (fun ξ => Cf * ‖ξ - ζ‖) (𝓝[D] ζ) (𝓝 0) := by
      have : Tendsto (fun ξ => Cf * ‖ξ - ζ‖) (𝓝 ζ) (𝓝 (Cf * ‖ζ - ζ‖)) :=
        (by fun_prop : Continuous fun ξ => Cf * ‖ξ - ζ‖).tendsto ζ
      rw [sub_self, norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with ξ hξ using hCf ξ hξ ζ hζ
  have h2 : Tendsto (fun ξ => L * ‖φ ξ - φ ζ‖ ^ γ) (𝓝[D] ζ) (𝓝 0) := by
    have := (hφ.rpow_const (p := γ) (.inr hγ.le)).const_mul L
    rwa [Real.zero_rpow hγ.ne', mul_zero] at this
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  rw [Real.dist_eq]; exact hf ξ hξ ζ hζ

/-! ## The points without a good partner -/

/-- The next collision of `Φ_u(y)`, `y ∈ Σ_♭`, `|u| ≤ s_♭/2`, is that of `y`. -/
lemma IsConst.next_shift {c : TableConst} (hP : T.IsConst c) {y : E3 × E3} (hy : y ∈ T.Sigma c.sf)
    {u : ℝ} (hu : |u| ≤ c.sf / 2) : T.tau1 (flow0 u y) = T.tau1 y - u ∧
      ∀ i z, T.IsCol (flow0 u y) i z (T.tau1 (flow0 u y)) ↔ T.IsCol y i z (T.tau1 y) := by
  have hs := c.sf_pos
  have h4 : c.τmin = 4 * c.sf := by unfold TableConst.sf; ring
  have hu' := abs_le.1 hu
  have hlt : c.sf < c.τmin := by linarith
  obtain ⟨w, hw, rfl⟩ := hP.sep.exists_base hlt hy
  have hc := (hP.flight w (M_subset_Omega hw)).1
  have n1 : ¬ T.ColBy w c.sf := hP.sep.not_colBy hw hlt
  have n2 : ¬ T.ColBy w (c.sf + u) := hP.sep.not_colBy hw (by linarith)
  have hsu : 0 ≤ c.sf + u := by linarith
  have e1 := tau1_flow0 hs.le n1 hc
  rw [flow0_flow0, tau1_flow0 hsu n2 hc, e1]
  refine ⟨by ring, fun i z => ?_⟩
  rw [← e1, ← tau1_flow0 hsu n2 hc, isCol_tau1_flow0 hsu n2 hc, isCol_tau1_flow0 hs.le n1 hc]

/-- If a ball is not contained in `D`, its centre is near the complement of `D`. -/
lemma infDist_le_of_not_subset {D : Set E2} {ρ : ℝ} (h : ¬ Metric.ball ξ ρ ⊆ D) :
    Metric.infDist ξ Dᶜ ≤ ρ := by
  obtain ⟨η, hη, hηD⟩ := not_subset.1 h
  refine (Metric.infDist_le_dist_of_mem (mem_compl hηD)).trans ?_
  rw [dist_comm]; exact (Metric.mem_ball.1 hη).le

/-- The constant in `not_good_near`. -/
def nearK (Ch Cf C : ℝ) : ℝ := (Ch + 2) * (2 + Cf * C)

lemma nearK_pos {Ch Cf C : ℝ} (h1 : 0 < Ch) (h2 : 0 < Cf) (h3 : 0 < C) : 0 < nearK Ch Cf C := by
  unfold nearK; positivity

/-- The cases (i)-(iii) in the proof of Paper `lem:loss` (the set where the loss is large): a point without a good partner is near
the boundary of `ℓ`, or its partner is near the boundary of `ℓ'`, or the point is near `𝔖_{-1}`. -/
lemma not_good_near (hT : T.Adm P) (h : T.IsPair P ℓ) (h' : T.IsPair P ℓ') {Ch Cf C c e u : ℝ}
    (hCh : 0 < Ch) (hnear : ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma P.sf,
      (∀ w ∈ T.Sing P.sf (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
      ∃ i v, T.IsCol z i v (T.tau1 z) ∧
        ∀ z' ∈ T.Sigma P.sf, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
          T.IsCol z' i v (T.tau1 z') ∧
          c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫)
    (hCf : 1 ≤ Cf) (hlip : ∀ ξ ∈ ℓ'.D, ∀ ζ ∈ ℓ'.D,
      ‖T.xf P.sf ℓ'.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph ζ‖ ≤ Cf * ‖ξ - ζ‖)
    (hC : 1 ≤ C) (hc : 0 < c) (hsm : C * e ≤ c ^ 3) {ξ' : E2} (hξ : ξ ∈ ℓ.D)
    (hp : T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u)
    (hgap : ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ e)
    (hd : ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph ξ'‖ ≤ c ^ 2)
    (hbad : ¬ T.GoodPartner P C c e ℓ ℓ' ξ ξ' u) :
    Metric.infDist ξ ℓ.Dᶜ ≤ C * c ^ 2 ∨ Metric.infDist ξ' ℓ'.Dᶜ ≤ C * c ^ 2 ∨
      ∃ w ∈ T.Sing P.sf (-1), dist (T.xf P.sf ℓ.toStdGraph ξ) w < nearK Ch Cf C * c ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hsf : P.sf < P.τmin := by
    have := P.τmin_pos
    unfold TableConst.sf; linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hrad : C ^ 2 * (e / c) ≤ C * c ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hsm hC0.le]
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_lt, not_le] at hcon
  obtain ⟨k1, k2, k3⟩ := hcon
  have far : Metric.ball ξ (C ^ 2 * (e / c)) ⊆ ℓ.D := by
    by_contra hn
    linarith [infDist_le_of_not_subset hn]
  have far' : Metric.ball ξ' (C ^ 2 * (e / c)) ⊆ ℓ'.D := by
    by_contra hn
    linarith [infDist_le_of_not_subset hn]
  refine hbad ⟨hξ, hp, hgap, hsm, far, far', ?_⟩
  have hx := (h.flat_point hT hξ).2.2.1
  have hx' := (h'.flat_point hT hp.mem).2.2.1
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + Cf * C) * c ^ 2 := ⟨_, rfl⟩
  have hCfC : 0 < Cf * C := by positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hca : c ^ 2 ≤ a := by rw [ha]; nlinarith [mul_pos hCfC hc2]
  have hK1 : Ch * (a + c ^ 2) ≤ nearK Ch Cf C * c ^ 2 := by
    have : 0 ≤ (2 + Cf * C) * c ^ 2 := by positivity
    rw [ha, nearK]; nlinarith
  have hK2 : a < nearK Ch Cf C * c ^ 2 := by
    have : 0 < (2 + Cf * C) * c ^ 2 := by positivity
    rw [ha, nearK]; nlinarith [mul_pos hCh this]
  obtain ⟨i, v, hcol, hall⟩ := hnear a c ha0 hc _ hx fun w hw => by
    refine hK1.trans ((k3 w hw).trans ?_)
    rw [dist_eq_norm, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hall' : ∀ z' ∈ T.Sigma P.sf, ‖z' - T.xf P.sf ℓ.toStdGraph ξ‖ ≤ a →
      T.IsCol z' i v (T.tau1 z') ∧ c ≤ T.cosN z' i v := fun z' hz' hzz =>
    hall z' hz' ((norm_fst_le (z' - T.xf P.sf ℓ.toStdGraph ξ)).trans hzz)
      ((norm_snd_le (z' - T.xf P.sf ℓ.toStdGraph ξ)).trans hzz)
  have c0 := hall' _ hx (by rw [sub_self, norm_zero]; exact ha0.le)
  have c1 := hall' _ hx' (by rw [norm_sub_rev]; exact hd.trans hca)
  obtain ⟨s1, s2⟩ := hT.const.next_shift hx' hp.abs_le
  refine ⟨i, v, hcol, c0.2, (s2 i v).2 c1.1, ?_, fun ζ hζ => ?_⟩
  · have e1 : T.cosN (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) i v =
        T.cosN (T.xf P.sf ℓ'.toStdGraph ξ') i v := by
      unfold cosN
      rw [s1]
      simp only [flow0, sub_smul]
      congr 4
      abel
    rw [e1]; exact c1.2
  · have hζD := far' hζ
    have hz := (h'.flat_point hT hζD).2.2.1
    have hdz : ‖T.xf P.sf ℓ'.toStdGraph ζ - T.xf P.sf ℓ.toStdGraph ξ‖ ≤ a := by
      have b1 := hlip ζ hζD ξ' hp.mem
      have b2 : ‖ζ - ξ'‖ ≤ C * c ^ 2 := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hζ).le.trans hrad
      have b3 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ'.toStdGraph ζ)
        (T.xf P.sf ℓ'.toStdGraph ξ') (T.xf P.sf ℓ.toStdGraph ξ)
      rw [norm_sub_rev (T.xf P.sf ℓ'.toStdGraph ξ')] at b3
      have b4 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ Cf)
      rw [ha]; nlinarith
    refine ⟨?_, (hall' _ hz hdz).1⟩
    by_contra hnt
    have := k3 _ ((mem_sing_neg_one hT.const.finiteHorizon hT.const.sep P.sf_pos hsf).2 ⟨hz, hnt⟩)
    rw [dist_comm, dist_eq_norm] at this
    linarith

end Table

/-! ## The measure `ρ dξ` -/

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair}

lemma ae_chartMeas_mem (h : P.IsGenStdPair ℓ) : ∀ᵐ ξ ∂ℓ.chartMeas, ξ ∈ ℓ.D :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem h.graph.isOpen.measurableSet)

lemma chartMeas_eq (h : P.IsGenStdPair ℓ) {A : Set E2} (hA : MeasurableSet A) (hAD : A ⊆ ℓ.D) :
    ℓ.chartMeas A = ENNReal.ofReal (∫ ξ in A, ℓ.ρ ξ) := by
  rw [StdPair.chartMeas, withDensity_apply _ hA, Measure.restrict_restrict hA,
    inter_eq_left.2 hAD, ofReal_integral_eq_lintegral_ofReal (h.integrableOn_ρ.mono_set hAD)]
  filter_upwards [ae_restrict_mem hA] with ξ hξ using (h.ρ_pos ξ (hAD hξ)).le

lemma isProbabilityMeasure_chartMeas (h : P.IsGenStdPair ℓ) :
    IsProbabilityMeasure ℓ.chartMeas := by
  have hD := h.graph.isOpen.measurableSet
  refine ⟨?_⟩
  have h1 : ℓ.chartMeas univ = ℓ.chartMeas ℓ.D := measure_congr (by
    filter_upwards [ae_chartMeas_mem h] with ξ hξ
    exact ⟨fun _ => hξ, fun _ => trivial⟩)
  rw [h1, chartMeas_eq h hD subset_rfl, h.integral_one, ENNReal.ofReal_one]

/-- The mass of the layer along the boundary. -/
lemma chartMeas_layer_le (h : P.IsStdPair ℓ) (hδ : P.distE ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ℓ.chartMeas (ℓ.layer ε) ≤ ENNReal.ofReal (16 * Real.pi * ε * ℓ.bdry) := by
  have hg := h.toIsGenStdPair
  rw [chartMeas_eq hg (hg.measurableSet_layer ε) fun ξ hξ => hξ.1]
  refine ENNReal.ofReal_le_ofReal ((h.layerMass_le hε).trans ?_)
  have h1 := hg.bdry_nonneg
  have h2 : Real.exp (P.c * (2 * P.δ) ^ P.γ) ≤ 2 := hδ
  calc _ ≤ 8 * Real.pi * 2 * ε * ℓ.bdry := by gcongr
    _ = _ := by ring

/-- A function which is continuous and bounded on `D` is integrable. -/
lemma integrable_chartMeas (h : P.IsGenStdPair ℓ) {f : E2 → ℝ} (hf : ContinuousOn f ℓ.D) {K : ℝ}
    (hK : ∀ ξ ∈ ℓ.D, |f ξ| ≤ K) : Integrable f ℓ.chartMeas := by
  have := isProbabilityMeasure_chartMeas h
  refine Integrable.of_bound ((hf.aestronglyMeasurable h.graph.isOpen.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)) K ?_
  filter_upwards [ae_chartMeas_mem h] with ξ hξ using hK ξ hξ

/-- The estimate of the mass in Paper `lem:loss` (the set where the loss is large): `f = 𝔮₋ ≤ d 𝔮 + ε` outside `N₁ ∪ N₂`. The sets do
not need to be measurable. -/
lemma integral_loss_le (h : P.IsGenStdPair ℓ) {f q : E2 → ℝ} (hf : ContinuousOn f ℓ.D)
    (hq : ContinuousOn q ℓ.D) (hq0 : ∀ ξ ∈ ℓ.D, 0 ≤ q ξ) (hq1 : ∀ ξ ∈ ℓ.D, q ξ ≤ 1)
    (hf0 : ∀ ξ ∈ ℓ.D, 0 ≤ f ξ) (hfq : ∀ ξ ∈ ℓ.D, f ξ ≤ q ξ) {d ε M A B : ℝ} (hd : 0 ≤ d)
    (hε : 0 ≤ ε)
    (hM : ∀ ξ ∈ ℓ.D, q ξ ≤ M) (hM0 : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) {N₁ N₂ : Set E2}
    (hN : ∀ ξ ∈ ℓ.D, d * q ξ + ε < f ξ → ξ ∈ N₁ ∪ N₂) (h1 : ℓ.chartMeas N₁ ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ ξ in N₂, ENNReal.ofReal (q ξ) ∂ℓ.chartMeas ≤ ENNReal.ofReal B) :
    ∫ ξ, f ξ ∂ℓ.chartMeas ≤ d * ∫ ξ, q ξ ∂ℓ.chartMeas + ε + (M * A + B) := by
  have hprob := isProbabilityMeasure_chartMeas h
  have hae := ae_chartMeas_mem h
  have iq : Integrable q ℓ.chartMeas := integrable_chartMeas h hq (K := 1) fun ξ hξ => by
    rw [abs_of_nonneg (hq0 ξ hξ)]; exact hq1 ξ hξ
  have if' : Integrable f ℓ.chartMeas := integrable_chartMeas h hf (K := 1) fun ξ hξ => by
    rw [abs_of_nonneg (hf0 ξ hξ)]; exact (hfq ξ hξ).trans (hq1 ξ hξ)
  obtain ⟨S, hS⟩ : ∃ S, S = {ξ | ξ ∈ ℓ.D ∧ d * q ξ + ε < f ξ} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have hg : ContinuousOn (fun ξ => f ξ - (d * q ξ + ε)) ℓ.D :=
      hf.sub ((continuousOn_const.mul hq).add continuousOn_const)
    have e : S = ℓ.D ∩ (fun ξ => f ξ - (d * q ξ + ε)) ⁻¹' Ioi 0 := by
      rw [hS]; ext ξ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
    rw [e]
    exact (hg.isOpen_inter_preimage h.graph.isOpen isOpen_Ioi).measurableSet
  have hSN : S ⊆ N₁ ∪ N₂ := fun ξ hξ => by rw [hS] at hξ; exact hN ξ hξ.1 hξ.2
  have hg0 : ∀ᵐ ξ ∂ℓ.chartMeas, 0 ≤ d * q ξ + ε := by
    filter_upwards [hae] with ξ hξ
    have := hq0 ξ hξ
    positivity
  have ig : Integrable (fun ξ => d * q ξ + ε) ℓ.chartMeas :=
    (iq.const_mul d).add (integrable_const ε)
  have p1 : ∫ ξ in Sᶜ, f ξ ∂ℓ.chartMeas ≤ d * ∫ ξ, q ξ ∂ℓ.chartMeas + ε := by
    calc ∫ ξ in Sᶜ, f ξ ∂ℓ.chartMeas ≤ ∫ ξ in Sᶜ, (d * q ξ + ε) ∂ℓ.chartMeas := by
          refine setIntegral_mono_on_ae if'.integrableOn ig.integrableOn hSm.compl ?_
          filter_upwards [hae] with ξ hξ hξS
          by_contra hlt
          exact hξS (by rw [hS]; exact ⟨hξ, not_le.1 hlt⟩)
      _ ≤ ∫ ξ, (d * q ξ + ε) ∂ℓ.chartMeas := setIntegral_le_integral ig hg0
      _ = _ := by
          rw [integral_add (iq.const_mul d) (integrable_const ε), integral_const_mul]
          simp
  have p2 : ∫ ξ in S, f ξ ∂ℓ.chartMeas ≤ M * A + B := by
    have hAB : 0 ≤ M * A + B := by positivity
    refine (setIntegral_mono_on_ae if'.integrableOn iq.integrableOn hSm
      (by filter_upwards [hae] with ξ hξ _ using hfq ξ hξ)).trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hAB, ofReal_integral_eq_lintegral_ofReal iq.integrableOn
      (ae_restrict_of_ae (by filter_upwards [hae] with ξ hξ using hq0 ξ hξ)),
      ENNReal.ofReal_add (by positivity) hB]
    refine (lintegral_mono_set hSN).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ h2))
    calc ∫⁻ ξ in N₁, ENNReal.ofReal (q ξ) ∂ℓ.chartMeas
        ≤ ∫⁻ _ in N₁, ENNReal.ofReal M ∂ℓ.chartMeas := lintegral_mono_ae (ae_restrict_of_ae (by
          filter_upwards [hae] with ξ hξ using ENNReal.ofReal_le_ofReal (hM ξ hξ)))
      _ = ENNReal.ofReal M * ℓ.chartMeas N₁ := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal A := by gcongr
      _ = ENNReal.ofReal (M * A) := (ENNReal.ofReal_mul hM0).symm
  rw [← integral_add_compl hSm if']
  linarith

end Table

end Billiard3D
