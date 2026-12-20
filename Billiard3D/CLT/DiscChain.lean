module

public import Billiard3D.CLT.DiscChainSource
public import Billiard3D.CLT.DiscChainEqui
public import Billiard3D.Decay.Sources

/-! # One disc for each source (Paper `lem:CLT-tube`) -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- The cut-off functions of Paper `lem:CLT-tube`, followed forward: `χ_i` is periodic, with values
in `[0,1]`, has Lipschitz constant at most `Cχ/ε` on `Σ_♭`, and vanishes out of the `ε`-ball centred
at (the translates of) `𝓕_♭^i z`. -/
structure IsCut (T : Table) (s : ℝ) (z : E3 × E3) (Cχ ε : ℝ) (χ : ℕ → E3 × E3 → ℝ) : Prop where
  meas : ∀ i, Measurable (χ i)
  periodic : ∀ i v x, χ i (tshift v x) = χ i x
  mem : ∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1
  lip : ∀ i, ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s, |χ i x - χ i y| ≤ Cχ / ε * ‖x - y‖
  supp : ∀ i, ∀ x ∈ T.Sigma s, χ i x ≠ 0 → ∃ v, ‖x - tshift v ((T.Fb s)^[i] z)‖ < ε

/-- The product of numbers in `[0,1]` is Lipschitz, with constant `1` in each factor. -/
private lemma abs_prod_sub_le' (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (n : ℕ) :
    |∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i| ≤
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

/-- The product of the cut-off functions along the orbit. -/
private def cutProd (T : Table) (s : ℝ) (χ : ℕ → E3 × E3 → ℝ) (L : ℕ) (x : E3 × E3) : ℝ :=
  ∏ i ∈ Finset.range (L + 1), χ i ((T.Fbs s)^[i] x)

/-- The integrand of the sum of the correlations, as a measurable function. -/
private def cutSum (T : Table) (s : ℝ) (χ : ℕ → E3 × E3 → ℝ) (g : E3 × E3 → ℝ) (L K : ℕ)
    (x : E3 × E3) : ℝ :=
  cutProd T s χ L x * ∑ k ∈ Finset.range K, g ((T.Fbs s)^[L + k] x)

section Cut

variable {s Cχ ε : ℝ} {z : E3 × E3} {χ : ℕ → E3 × E3 → ℝ} {g : E3 × E3 → ℝ}

private lemma IsCut.cutProd_mem (hχ : IsCut T s z Cχ ε χ) (L : ℕ) (x : E3 × E3) :
    0 ≤ cutProd T s χ L x ∧ cutProd T s χ L x ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (hχ.mem i _).1,
    Finset.prod_le_one₀ (fun i _ => (hχ.mem i _).1) fun i _ => (hχ.mem i _).2⟩

private lemma IsCut.measurable_cutProd (hχ : IsCut T s z Cχ ε χ) (L : ℕ) :
    Measurable (cutProd T s χ L) :=
  Finset.measurable_fun_prod _ fun i _ => (hχ.meas i).comp (measurable_Fbs.iterate i)

private lemma IsCut.measurable_cutSum (hχ : IsCut T s z Cχ ε χ) (hg : Measurable g) (L K : ℕ) :
    Measurable (cutSum T s χ g L K) :=
  (hχ.measurable_cutProd L).mul
    (Finset.measurable_fun_sum _ fun k _ => hg.comp (measurable_Fbs.iterate (L + k)))

private lemma iterate_Fbs_tshift' (n : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    (T.Fbs s)^[n] (tshift v x) = tshift v ((T.Fbs s)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Fbs_tshift, Function.iterate_succ_apply']

end Cut

/-- The estimate on the last disc of the chain. -/
private theorem Setup.disc_sum_bound (h : T.Setup P w k₀ C₀ B Nc) {α G : ℝ} {g : E3 × E3 → ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hg : T.DynHolder P.sf α G g)
    (hmean : ∫ x, g x ∂(T.muFlat P.sf) = 0) {Ch : ℝ} (hCh1 : 1 ≤ Ch)
    (hCh : ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖ξ - ξ'‖ ≤ Ch * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ∧
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ Ch * ‖ξ - ξ'‖)
    {z : E3 × E3} {Cχ ε r : ℝ} (hCχ : 1 ≤ Cχ) (hε : 0 < ε) (hr : 0 < r) :
    ∃ C > 0, ∀ χ, IsCut T P.sf z Cχ ε χ → ∀ (L K : ℕ) (ℓ₀ ℓ : StdPair) (Y : E2 → E2) (m : ℝ)
      (A : Set E2), T.Chain P Ch A ℓ₀ ℓ Y m (L + 2) r →
      (∀ ζ ∈ ℓ.D, T.xf P.sf ℓ₀.toStdGraph (Y ζ) ∈ T.Sigma P.sf) →
      ContinuousOn (fun ζ => T.xf P.sf ℓ₀.toStdGraph (Y ζ)) ℓ.D →
      Integrable (fun ζ => cutSum T P.sf χ g L K
        (T.Fbs P.sf (T.xf P.sf ℓ₀.toStdGraph (Y ζ)))) ℓ.chartMeas ∧
      |∫ ζ, cutSum T P.sf χ g L K (T.Fbs P.sf (T.xf P.sf ℓ₀.toStdGraph (Y ζ))) ∂ℓ.chartMeas| ≤
        C := by
  have hT := h.adm
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  have hγ := P.γ_pos
  have hγ1 := P.γ_lt
  have h1ν : 0 < 1 - P.νe P.a := by linarith
  obtain ⟨x₀, hx₀⟩ : (T.Sigma P.sf).Nonempty := by
    have := isProbabilityMeasure_muFlat (T := T) hT.const.sep P.sf_lt_τmin hT.const.finiteHorizon
    exact (ae_muFlat_sigma (T := T) hT.const.sep P.sf_lt_τmin).exists
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hg.bdd x₀ hx₀)
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, H₀ = Cχ / ε * (Ch * (1 - P.νe P.a)⁻¹) * Ch * (1 + Ch * (2 * r)) :=
    ⟨_, rfl⟩
  have hH₀0 : 0 ≤ H₀ := by rw [hH₀]; positivity
  obtain ⟨C, hC, hequi⟩ := h.disc_equi hα hα1 hg hmean hr (le_max_left 1 H₀)
  refine ⟨G + 3 * C + 1, by positivity, fun χ hχ L K ℓ₀ ℓ Y m A H hS hxc => ?_⟩
  have hgen := H.pair.std.isGen.toIsGenStdPair
  have hprob := isProbabilityMeasure_chartMeas hgen
  have hae := hgen.ae_chartMeas
  have hDm := hgen.graph.measurableSet
  obtain ⟨F, hF⟩ : ∃ F : E2 → E3 × E3, F = fun ζ => T.xf P.sf ℓ₀.toStdGraph (Y ζ) := ⟨_, rfl⟩
  have hFe : ∀ ζ, T.xf P.sf ℓ₀.toStdGraph (Y ζ) = F ζ := fun ζ => by rw [hF]
  simp only [hFe] at hS hxc ⊢
  have hFm : AEMeasurable F ℓ.chartMeas :=
    (hxc.aemeasurable hDm).mono_ac (withDensity_absolutelyContinuous _ _)
  have hit : ∀ ζ ∈ ℓ.D, ∀ j, (T.Fbs P.sf)^[j] (F ζ) = (T.Fb P.sf)^[j] (F ζ) := fun ζ hζ j =>
    iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin (hS ζ hζ) j
  have hmemS : ∀ ζ ∈ ℓ.D, ∀ j, (T.Fb P.sf)^[j] (F ζ) ∈ T.Sigma P.sf := fun ζ hζ j =>
    Fb_iterate_mem hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin (hS ζ hζ) j
  -- the functions on the disc
  obtain ⟨q, hq⟩ : ∃ q : E2 → ℝ, q = fun ζ => cutProd T P.sf χ L (T.Fbs P.sf (F ζ)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → E2 → ℝ, u = fun j ζ => g ((T.Fbs P.sf)^[j] (F ζ)) := ⟨_, rfl⟩
  have hq01 : ∀ ζ, 0 ≤ q ζ ∧ q ζ ≤ 1 := fun ζ => by rw [hq]; exact hχ.cutProd_mem L _
  have hqm : AEStronglyMeasurable q ℓ.chartMeas := by
    rw [hq]
    exact (((hχ.measurable_cutProd L).comp measurable_Fbs).comp_aemeasurable
      hFm).aestronglyMeasurable
  have hum : ∀ j, AEStronglyMeasurable (u j) ℓ.chartMeas := fun j => by
    rw [hu]
    exact ((hg.meas.comp (measurable_Fbs.iterate j)).comp_aemeasurable hFm).aestronglyMeasurable
  have hub : ∀ j, ∀ᵐ ζ ∂ℓ.chartMeas, ‖u j ζ‖ ≤ G := fun j => by
    filter_upwards [hae] with ζ hζ
    rw [hu, Real.norm_eq_abs]
    simp only
    rw [hit ζ hζ]
    exact hg.bdd _ (hmemS ζ hζ j)
  have hui : ∀ j, Integrable (u j) ℓ.chartMeas := fun j => Integrable.of_bound (hum j) G (hub j)
  have hqi : ∀ j, Integrable (fun ζ => q ζ * u j ζ) ℓ.chartMeas := fun j =>
    (hui j).bdd_mul (c := 1) hqm (Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq01 ζ).1]; exact (hq01 ζ).2)
  have esum : (fun ζ => cutSum T P.sf χ g L K (T.Fbs P.sf (F ζ))) =
      fun ζ => ∑ k ∈ Finset.range K, q ζ * u (L + k + 1) ζ := by
    funext ζ
    rw [cutSum, Finset.mul_sum, hq, hu]
    rfl
  rw [esum]
  refine ⟨integrable_finsetSum _ fun k _ => hqi _, ?_⟩
  rw [integral_finsetSum _ fun k _ => hqi _]
  rcases K with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  rw [Finset.sum_range_succ']
  -- the weight
  obtain ⟨d, hd⟩ : ∃ d : E2 → ℝ, d = fun ζ => (1 + q ζ) / 2 := ⟨_, rfl⟩
  have hd1 : ∀ ζ ∈ ℓ.D, 1 / 2 ≤ d ζ ∧ d ζ ≤ 1 := fun ζ _ => by
    obtain ⟨k1, k2⟩ := hq01 ζ
    rw [hd]; constructor <;> simp only <;> linarith
  have hqL : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |q ζ - q ζ'| ≤
      Cχ / ε * (Ch * (1 - P.νe P.a)⁻¹) * ‖ζ - ζ'‖ := fun ζ hζ ζ' hζ' => by
    rw [hq]
    refine (abs_prod_sub_le' _ _ (fun i => hχ.mem i _) (fun i => hχ.mem i _) (L + 1)).trans ?_
    have k1 : ∀ i ∈ Finset.range (L + 1), |χ i ((T.Fbs P.sf)^[i] (T.Fbs P.sf (F ζ))) -
        χ i ((T.Fbs P.sf)^[i] (T.Fbs P.sf (F ζ')))| ≤
        Cχ / ε * (Ch * ‖ζ - ζ'‖) * P.νe P.a ^ (L + 1 - 1 - i) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, hit ζ hζ, hit ζ' hζ']
      refine (hχ.lip i _ (hmemS ζ hζ _) _ (hmemS ζ' hζ' _)).trans ?_
      have k2 := H.hist ζ hζ ζ' hζ' (i + 1) (by omega) (by omega)
      simp only [hFe] at k2
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (k2.trans ?_) (by positivity)
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one hν.le hν1.le (by omega)
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_range_reflect (fun i => Cχ / ε * (Ch * ‖ζ - ζ'‖) * P.νe P.a ^ i) (L + 1),
      ← Finset.mul_sum]
    have k3 : ∑ i ∈ Finset.range (L + 1), P.νe P.a ^ i ≤ (1 - P.νe P.a)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hν.le hν1]
      exact (summable_geometric_of_lt_one hν.le hν1).sum_le_tsum _ fun _ _ => by positivity
    calc _ ≤ Cχ / ε * (Ch * ‖ζ - ζ'‖) * (1 - P.νe P.a)⁻¹ :=
          mul_le_mul_of_nonneg_left k3 (by positivity)
      _ = _ := by ring
  have hdL : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |d ζ - d ζ'| ≤ max 1 H₀ *
      ‖T.xf P.sf ℓ.toStdGraph ζ - T.xf P.sf ℓ.toStdGraph ζ'‖ ^ P.γ := fun ζ hζ ζ' hζ' => by
    obtain ⟨a, ha⟩ : ∃ a, a = ‖T.xf P.sf ℓ.toStdGraph ζ - T.xf P.sf ℓ.toStdGraph ζ'‖ := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
    obtain ⟨k1, k2⟩ := hCh ℓ H.pair ζ hζ ζ' hζ'
    rw [← ha] at k1 k2 ⊢
    have k3 : ‖ζ - ζ'‖ ≤ 2 * r := by
      rw [H.dom, mem_ball_zero_iff] at hζ hζ'
      linarith [norm_sub_le ζ ζ']
    have k4 : a ≤ Ch * (2 * r) := k2.trans (mul_le_mul_of_nonneg_left k3 (by linarith))
    have k5 : a ^ (1 - P.γ) ≤ 1 + Ch * (2 * r) := by
      rcases le_total a 1 with h' | h'
      · have : 0 ≤ Ch * (2 * r) := by positivity
        linarith [Real.rpow_le_one ha0 h' (by linarith : 0 ≤ 1 - P.γ)]
      · have := Real.rpow_le_rpow_of_exponent_le h' (by linarith : 1 - P.γ ≤ 1)
        rw [Real.rpow_one] at this
        linarith
    have k6 : a = a ^ (1 - P.γ) * a ^ P.γ := by
      rw [← Real.rpow_add_of_nonneg ha0 (by linarith) hγ.le, sub_add_cancel, Real.rpow_one]
    have haγ : 0 ≤ a ^ P.γ := Real.rpow_nonneg ha0 _
    have e1 : |d ζ - d ζ'| = |q ζ - q ζ'| / 2 := by
      rw [hd]; simp only
      rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
    rw [e1]
    have k7 : a ≤ (1 + Ch * (2 * r)) * a ^ P.γ := by
      conv_lhs => rw [k6]
      exact mul_le_mul_of_nonneg_right k5 haγ
    calc |q ζ - q ζ'| / 2 ≤ |q ζ - q ζ'| := half_le_self (abs_nonneg _)
      _ ≤ Cχ / ε * (Ch * (1 - P.νe P.a)⁻¹) * (Ch * ((1 + Ch * (2 * r)) * a ^ P.γ)) := by
          refine (hqL ζ hζ ζ' hζ').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact k1.trans (mul_le_mul_of_nonneg_left k7 (by linarith))
      _ = H₀ * a ^ P.γ := by rw [hH₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) haγ
  have hC1 := hequi ℓ H.pair H.dom d hd1 hdL K
  have hC2 := hequi ℓ H.pair H.dom (fun _ => 1) (fun _ _ => ⟨by norm_num, le_rfl⟩)
    (fun ζ _ ζ' _ => by rw [sub_self, abs_zero]; positivity) K
  have hdi : ∀ j, Integrable (fun ζ => d ζ * u j ζ) ℓ.chartMeas := fun j => by
    have e : (fun ζ => d ζ * u j ζ) = fun ζ => 1 / 2 * u j ζ + 1 / 2 * (q ζ * u j ζ) := by
      funext ζ; rw [hd]; ring
    rw [e]
    exact ((hui j).const_mul _).add ((hqi j).const_mul _)
  have hk : ∀ k, |∫ ζ, q ζ * u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas| ≤
      2 * |∫ ζ, d ζ * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ζ)) ∂ℓ.chartMeas| +
        |∫ ζ, 1 * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ζ)) ∂ℓ.chartMeas| := fun k => by
    have e0 : ∀ᵐ ζ ∂ℓ.chartMeas, u (L + (k + 1) + 1) ζ =
        g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ζ)) := by
      filter_upwards [hae] with ζ hζ
      rw [hu]
      simp only
      rw [hit ζ hζ, H.map ζ hζ, hFe, ← Function.iterate_add_apply,
        show L + (k + 1) + 1 = k + (L + 2) by omega]
    have e1 : ∫ ζ, d ζ * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ζ)) ∂ℓ.chartMeas =
        ∫ ζ, d ζ * u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas :=
      integral_congr_ae (e0.mono fun ζ hζ => by simp only [hζ])
    have e2 : ∫ ζ, 1 * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ζ)) ∂ℓ.chartMeas =
        ∫ ζ, u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas :=
      integral_congr_ae (e0.mono fun ζ hζ => by simp only [hζ, one_mul])
    have e3 : ∫ ζ, q ζ * u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas =
        2 * ∫ ζ, d ζ * u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas -
          ∫ ζ, u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas := by
      rw [← integral_const_mul, ← integral_sub ((hdi _).const_mul 2) (hui _)]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      rw [hd]; simp only; ring
    rw [e1, e2, e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
  have hlast : |∫ ζ, q ζ * u (L + 0 + 1) ζ ∂ℓ.chartMeas| ≤ G := by
    have := norm_integral_le_of_norm_le_const (μ := ℓ.chartMeas) (C := G)
      (f := fun ζ => q ζ * u (L + 0 + 1) ζ) ((hub (L + 0 + 1)).mono fun ζ hζ => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hq01 ζ).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hq01 ζ).2).trans hζ)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  refine (abs_add_le _ _).trans ?_
  have hs : |∑ k ∈ Finset.range K, ∫ ζ, q ζ * u (L + (k + 1) + 1) ζ ∂ℓ.chartMeas| ≤ 3 * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  linarith

/-- If the points of an orbit are near translates of the points of a track, the translations are the
same. -/
private lemma IsTrack.align {O : ℕ → E3 × E3} {ρ c Λ ε : ℝ} (hT : T.Adm P)
    (h : T.IsTrack P.sf O ρ c Λ) (hερ : ε ≤ ρ) (hε : Λ * ε + ε < 1) {x : E3 × E3}
    (hx : x ∈ T.Sigma P.sf) {L : ℕ}
    (hv : ∀ i ≤ L, ∃ v, ‖(T.Fb P.sf)^[i + 1] x - tshift v (O (i + 1))‖ < ε) :
    ∃ v, ∀ j, 1 ≤ j → j ≤ L + 1 → ‖(T.Fb P.sf)^[j] x - tshift v (O j)‖ < ε := by
  obtain ⟨v, hv0⟩ := hv 0 (Nat.zero_le _)
  refine ⟨v, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => hv0
  | succ j hj ih =>
    intro hjL
    have k1 := ih (by omega)
    obtain ⟨v', hv'⟩ := hv j (by omega)
    have hmem := Fb_iterate_mem hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx j
    have : v' = v := h.shift_eq hmem k1.le hερ
      (by rw [← Function.iterate_succ_apply' (T.Fb P.sf)]; exact hv'.le) hε
      (hT.const.sep.sigma_tshift P.sf_lt_τmin (h.mem j))
    exact this ▸ hv'

/-- `∫ f ≤ C` in terms of the positive and of the negative part. -/
private lemma integral_le_iff_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C) : ∫ x, f x ∂μ ≤ C ↔
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (-f x) ∂μ + ENNReal.ofReal C := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := hf.lintegral_lt_top.ne
  have h2 : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    ← ENNReal.toReal_le_toReal h1 (ENNReal.add_ne_top.2 ⟨h2, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add h2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC, sub_le_iff_le_add']

/-- The tube `𝒯_L(ρ)`, as a measurable periodic set. -/
private def tubeS (T : Table) (s : ℝ) (z : E3 × E3) (L : ℕ) (ρ : ℝ) : Set (E3 × E3) :=
  {y | ∃ v, ∀ i ≤ L, ‖(T.Fbs s)^[i] y - tshift v ((T.Fb s)^[i] z)‖ < ρ}

private lemma measurableSet_tubeS (s : ℝ) (z : E3 × E3) (L : ℕ) (ρ : ℝ) :
    MeasurableSet (tubeS T s z L ρ) := by
  have e : tubeS T s z L ρ = ⋃ v : Fin 3 → ℤ, ⋂ i, ⋂ (_ : i ≤ L),
      {y | ‖(T.Fbs s)^[i] y - tshift v ((T.Fb s)^[i] z)‖ < ρ} := by
    ext y; simp only [tubeS, mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_Fbs.iterate i).sub_const _).norm measurable_const

private lemma tubeS_tshift (s : ℝ) (z : E3 × E3) (L : ℕ) (ρ : ℝ) (v : Fin 3 → ℤ)
    (y : E3 × E3) : tshift v y ∈ tubeS T s z L ρ ↔ y ∈ tubeS T s z L ρ := by
  have key : ∀ (v : Fin 3 → ℤ) (y : E3 × E3), y ∈ tubeS T s z L ρ →
      tshift v y ∈ tubeS T s z L ρ := by
    rintro v y ⟨u, hu⟩
    refine ⟨u + v, fun i hi => ?_⟩
    rw [iterate_Fbs_tshift', ← tshift_tshift, norm_tshift_sub]
    exact hu i hi
  refine ⟨fun h => ?_, key v y⟩
  have := key (-v) _ h
  rwa [tshift_tshift, add_neg_cancel, tshift_zero] at this

/-- **Paper `lem:CLT-tube`**, followed forward. With the paper's periodic point `a = 𝓕_♭^L z` and its
cut-offs numbered backward, `χ_i` here being the paper's `χ_{L-i}`, the product `∏_{i≤L} χ_i∘𝓕_♭^i` is
`Ĥ∘𝓕_♭^L`, and the measure of `𝒯_L(C₃ε)` is that of `𝒪_L(C₃ε)`. The bound is for the partial sums,
uniformly in `K`; `g` can have any exponent `α ∈ (0,1]`; the tube `tubeF` has one translation for all
the times. The condition `C₃ε₁ ≤ 4ε_a` of the paper is not stated: where it is needed, `ε` is taken
smaller. -/
theorem Setup.disc_tube (h : T.Setup P w k₀ C₀ B Nc) {z : E3 × E3} {q : ℕ} (hz : T.IsPer P.sf q z) :
    ∃ ε₁ > 0, ∃ C₃ ≥ 1, ∀ (Cχ α G : ℝ) (g : E3 × E3 → ℝ), 1 ≤ Cχ → 0 < α → α ≤ 1 →
      T.DynHolder P.sf α G g → ∫ x, g x ∂(T.muFlat P.sf) = 0 → ∀ ε > 0, ε ≤ ε₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ χ, IsCut T P.sf z Cχ ε χ → ∀ L K : ℕ,
        |∑ k ∈ Finset.range K, ∫ x, (∏ i ∈ Finset.range (L + 1), χ i ((T.Fb P.sf)^[i] x)) *
            g ((T.Fb P.sf)^[L + k] x) ∂(T.muFlat P.sf)| ≤
          C * (T.muFlat P.sf (T.tubeF P.sf z L (C₃ * ε))).toReal := by
  have hT := h.adm
  have hF := hT.const.finiteHorizon
  have hsep := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hF
  obtain ⟨d, hd, hds⟩ := T.exists_srcDist P
  obtain ⟨O, ρ, c, Λ, hO, hO1, hback⟩ := IsPer.exists_track hF hsep h0 hs hz
  obtain ⟨Ch, hCh1, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hCh : ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖ξ - ξ'‖ ≤ Ch * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ∧
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ Ch * ‖ξ - ξ'‖ :=
    fun ℓ hℓ ξ hξ ξ' hξ' => by
      obtain ⟨-, k1, k2⟩ := hchart P ℓ rfl rfl rfl hT hℓ ξ hξ ξ' hξ'
      exact ⟨(inv_mul_le_iff₀ (by linarith)).1 k1, k2⟩
  obtain ⟨ε₂, hε₂, hsrc⟩ := source_chain hT h.c_ge h.Z_ge hd hds hO hback hCh1 hCh
  have hΛ := hO.one_le
  have hρ := hO.ρ_pos
  refine ⟨min ε₂ (min ρ (1 / (2 * (Λ + 1)))), by positivity, Ch * (8 * Ch ^ 3 * Λ) + 1,
    by have : 0 ≤ Ch * (8 * Ch ^ 3 * Λ) := by positivity
       linarith, ?_⟩
  intro Cχ α G g hCχ hα hα1 hg hmean ε hε hε1
  have hε2 := hε1.trans (min_le_left _ _)
  have hερ := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεΛ : Λ * ε + ε < 1 := by
    have := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨C, hC, hdisc⟩ := h.disc_sum_bound hα hα1 hg hmean hCh1 hCh (z := z) hCχ hε
    (by positivity : 0 < 8 * Ch ^ 3 * Λ * ε)
  refine ⟨C, hC, fun χ hχ L K => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = tubeS T P.sf z L ((Ch * (8 * Ch ^ 3 * Λ) + 1) * ε) := ⟨_, rfl⟩
  have hEm : MeasurableSet E := hE ▸ measurableSet_tubeS _ _ _ _
  have hEp : IsPeriodic E := fun v x => by rw [hE]; exact tubeS_tshift _ _ _ _ v x
  obtain ⟨W, hW⟩ : ∃ W, W = cutSum T P.sf χ g L K := ⟨_, rfl⟩
  have hWm : Measurable W := hW ▸ hχ.measurable_cutSum hg.meas L K
  have hWp : ∀ v x, W (tshift v x) = W x := fun v x => by
    rw [hW]
    simp only [cutSum, cutProd, iterate_Fbs_tshift', hχ.periodic, hg.periodic]
  have hit : ∀ x ∈ T.Sigma P.sf, ∀ j, (T.Fbs P.sf)^[j] x = (T.Fb P.sf)^[j] x := fun x hx j =>
    iterate_Fbs_eq hF hsep h0 hs hx j
  have hmemS : ∀ x ∈ T.Sigma P.sf, ∀ j, (T.Fb P.sf)^[j] x ∈ T.Sigma P.sf := fun x hx j =>
    Fb_iterate_mem hF hsep h0 hs hx j
  -- the function to integrate
  obtain ⟨U, hU⟩ : ∃ U, U = fun x => W (T.Fbs P.sf x) := ⟨_, rfl⟩
  have hUm : Measurable U := hU ▸ hWm.comp measurable_Fbs
  have hterm : ∀ k, Integrable (fun x => cutProd T P.sf χ L x * g ((T.Fbs P.sf)^[L + k] x))
      (T.muFlat P.sf) := fun k => by
    refine Integrable.of_bound ((hχ.measurable_cutProd L).mul
      (hg.meas.comp (measurable_Fbs.iterate (L + k)))).aestronglyMeasurable G ?_
    filter_upwards [hae] with x hx
    obtain ⟨k1, k2⟩ := hχ.cutProd_mem L x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg k1, hit x hx]
    exact (mul_le_of_le_one_left (norm_nonneg _) k2).trans (hg.bdd _ (hmemS x hx _))
  have hWs : W = fun x => ∑ k ∈ Finset.range K,
      cutProd T P.sf χ L x * g ((T.Fbs P.sf)^[L + k] x) := by
    funext x; rw [hW, cutSum, Finset.mul_sum]
  have e1 : ∑ k ∈ Finset.range K, ∫ x, (∏ i ∈ Finset.range (L + 1),
      χ i ((T.Fb P.sf)^[i] x)) * g ((T.Fb P.sf)^[L + k] x) ∂(T.muFlat P.sf) =
      ∫ x, W x ∂(T.muFlat P.sf) := by
    rw [hWs, integral_finsetSum _ fun k _ => hterm k]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae (hae.mono fun x hx => ?_)
    simp only [cutProd, hit x hx]
  have e2 : ∫ x, W x ∂(T.muFlat P.sf) = ∫ x, U x ∂(T.muFlat P.sf) := by
    rw [← integral_iterate_Fb hT hWm hWp 1]
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    have := hit x hx 1
    simp only [Function.iterate_one] at this ⊢
    rw [hU]; simp only
    rw [this]
  have hWb : ∀ x ∈ T.Sigma P.sf, |W x| ≤ K * G := fun x hx => by
    rw [hWs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => G)
      fun k _ => ?_).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    obtain ⟨k1, k2⟩ := hχ.cutProd_mem L x
    rw [abs_mul, abs_of_nonneg k1, hit x hx]
    exact (mul_le_of_le_one_left (abs_nonneg _) k2).trans (hg.bdd _ (hmemS x hx _))
  have hFbsS : ∀ x ∈ T.Sigma P.sf, T.Fbs P.sf x ∈ T.Sigma P.sf := fun x hx => by
    have k1 := hit x hx 1
    have k2 := hmemS x hx 1
    rw [← k1] at k2
    exact k2
  have hUi : Integrable U (T.muFlat P.sf) := by
    refine Integrable.of_bound hUm.aestronglyMeasurable (K * G) ?_
    filter_upwards [hae] with x hx
    rw [hU]
    exact hWb _ (hFbsS x hx)
  -- the measure of the tube
  have eE : T.muFlat P.sf (T.Fbs P.sf ⁻¹' E) =
      T.muFlat P.sf (T.tubeF P.sf z L ((Ch * (8 * Ch ^ 3 * Λ) + 1) * ε)) := by
    have k1 : T.muFlat P.sf (T.Fbs P.sf ⁻¹' E) = T.muFlat P.sf (T.Fb P.sf ⁻¹' E) := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      have := hit x hx 1
      simp only [Function.iterate_one] at this
      change T.Fbs P.sf x ∈ E ↔ T.Fb P.sf x ∈ E
      rw [this]
    rw [k1, muFlat_preimage_Fb hsep hs hF h0.le hEm hEp]
    refine measure_congr ?_
    filter_upwards [hae] with x hx
    rw [hE]
    change (∃ v, _) ↔ (_ ∧ ∃ v, _)
    simp only [hit x hx]
    exact ⟨fun k => ⟨hx, k⟩, fun k => k.2⟩
  -- the support
  have hsupp : ∀ x ∈ T.Sigma P.sf, U x ≠ 0 →
      ∃ v, ∀ j, 1 ≤ j → j ≤ L + 1 → ‖(T.Fb P.sf)^[j] x - tshift v (O j)‖ < ε := fun x hx hne => by
    refine hO.align hT hερ hεΛ hx fun i hi => ?_
    rw [hU, hW] at hne
    have k1 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) i
      (Finset.mem_range.2 (by omega))
    rw [← Function.iterate_succ_apply, hit x hx] at k1
    rw [hO1]
    exact hχ.supp i _ (hmemS x hx _) k1
  -- one source
  have key : ∀ σ : ℝ, |σ| = 1 → ∫ x, σ * U x ∂(T.muFlat P.sf) ≤
      C * (T.muFlat P.sf (T.Fbs P.sf ⁻¹' E)).toReal := fun σ hσ => by
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have hf₁ : Measurable fun x => ENNReal.ofReal (σ * U x) :=
      (hUm.const_mul σ).ennreal_ofReal
    have hE' : MeasurableSet (T.Fbs P.sf ⁻¹' E) := measurable_Fbs hEm
    have hf₂ : Measurable fun x => ENNReal.ofReal (-(σ * U x)) +
        ENNReal.ofReal C * (T.Fbs P.sf ⁻¹' E).indicator (1 : E3 × E3 → ℝ≥0∞) x :=
      (hUm.const_mul σ).neg.ennreal_ofReal.add
        ((measurable_one.indicator hE').const_mul _)
    rw [integral_le_iff_lintegral (hUi.const_mul σ) (by positivity),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e3 : ∫⁻ x, ENNReal.ofReal (-(σ * U x)) +
        ENNReal.ofReal C * (T.Fbs P.sf ⁻¹' E).indicator (1 : E3 × E3 → ℝ≥0∞) x
        ∂(T.muFlat P.sf) = ∫⁻ x, ENNReal.ofReal (-(σ * U x)) ∂(T.muFlat P.sf) +
          ENNReal.ofReal C * T.muFlat P.sf (T.Fbs P.sf ⁻¹' E) := by
      have hm : Measurable fun x => ENNReal.ofReal (-(σ * U x)) :=
        (hUm.const_mul σ).neg.ennreal_ofReal
      rw [lintegral_add_left hm,
        lintegral_const_mul _ (measurable_one.indicator hE'), lintegral_indicator_one hE']
    rw [← e3]
    have i1 := lintegral_muFlat_srcMeas hT hd (g := fun _ => 1) measurable_const hf₁
    have i2 := lintegral_muFlat_srcMeas hT hd (g := fun _ => 1) measurable_const hf₂
    simp only [ENNReal.ofReal_one, mul_one, one_mul] at i1 i2
    rw [i1, i2]
    refine lintegral_mono fun y => ?_
    obtain ⟨i, n, hn⟩ := y
    have hn1 : ‖n‖ = 1 := mem_sphere_zero_iff_norm.1 hn
    have hpt := T.measurable_srcPt_snd P.sf d i n
    have hfol : ∀ p, ‖p‖ = 1 → p ∈ T.srcDir d i n →
        ENNReal.ofReal (σ * U (T.srcPt P.sf d i n p)) ≠ 0 → p ∈ T.follow P.sf d O i n ε L :=
      fun p hp hpd hne => by
        refine ⟨hp, hpd, hsupp _ (srcPt_mem_sigma hT hd hds hn1 hp hpd) fun h' => hne ?_⟩
        rw [h', mul_zero, ENNReal.ofReal_zero]
    rcases (T.follow P.sf d O i n ε L).eq_empty_or_nonempty with hemp | hne
    · refine le_trans (le_of_eq ?_) zero_le
      rw [← lintegral_zero (μ := area.restrict (T.srcDir d i n))]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae ae_area, ae_restrict_mem (T.measurableSet_srcDir d i n)]
        with p hp hpd
      have : ENNReal.ofReal (σ * U (T.srcPt P.sf d i n p)) = 0 := by
        by_contra hne
        have := hfol p hp hpd hne
        rw [hemp] at this
        exact this
      simp only [this, zero_mul]
    obtain ⟨ℓ₀, ℓ, Y, m, X, A, M, H, hM, hxc, hX, hle, heq⟩ := hsrc ε hε hε2 i n L hn1 hne
    have hgen := H.pair.std.isGen.toIsGenStdPair
    have hpr := isProbabilityMeasure_chartMeas hgen
    have hSX : ∀ ζ ∈ ℓ.D, T.srcPt P.sf d i n (X ζ) ∈ T.Sigma P.sf := fun ζ hζ =>
      srcPt_mem_sigma hT hd hds hn1 (hX ζ hζ).1 (hX ζ hζ).2.1
    obtain ⟨j1, j2⟩ := hdisc χ hχ L K ℓ₀ ℓ Y m A H
      (fun ζ hζ => by rw [(hX ζ hζ).2.2.1]; exact hSX ζ hζ) hxc
    refine ((heq _ (hf₁.comp hpt) hfol).le.trans (mul_le_mul_right ?_ _)).trans
      (hle _ (hf₂.comp hpt))
    obtain ⟨J, hJ⟩ : ∃ J : E2 → ℝ, J = fun ζ => cutSum T P.sf χ g L K
      (T.Fbs P.sf (T.xf P.sf ℓ₀.toStdGraph (Y ζ))) := ⟨_, rfl⟩
    rw [← hJ] at j1
    have j3 : ∫ ζ, σ * J ζ ∂ℓ.chartMeas ≤ C := by
      rw [integral_const_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul, hJ]
      exact j2
    have j4 := (integral_le_iff_lintegral (j1.const_mul σ) hC.le).1 j3
    have hUJ : ∀ ζ ∈ ℓ.D, U (T.srcPt P.sf d i n (X ζ)) = J ζ := fun ζ hζ => by
      rw [hJ, hU, hW]; simp only
      rw [(hX ζ hζ).2.2.1]
    have j5 : ∫⁻ ζ, ENNReal.ofReal (σ * U (T.srcPt P.sf d i n (X ζ))) ∂ℓ.chartMeas =
        ∫⁻ ζ, ENNReal.ofReal (σ * J ζ) ∂ℓ.chartMeas := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgen.ae_chartMeas] with ζ hζ
      rw [hUJ ζ hζ]
    have j6 : ∫⁻ ζ, (ENNReal.ofReal (-(σ * U (T.srcPt P.sf d i n (X ζ)))) + ENNReal.ofReal C *
        (T.Fbs P.sf ⁻¹' E).indicator (1 : E3 × E3 → ℝ≥0∞) (T.srcPt P.sf d i n (X ζ)))
          ∂ℓ.chartMeas = ∫⁻ ζ, ENNReal.ofReal (-(σ * J ζ)) ∂ℓ.chartMeas + ENNReal.ofReal C := by
      have : ∫⁻ ζ, (ENNReal.ofReal (-(σ * J ζ)) + ENNReal.ofReal C) ∂ℓ.chartMeas =
          ∫⁻ ζ, ENNReal.ofReal (-(σ * J ζ)) ∂ℓ.chartMeas + ENNReal.ofReal C := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [← this]
      refine lintegral_congr_ae ?_
      filter_upwards [hgen.ae_chartMeas] with ζ hζ
      have hmE : T.srcPt P.sf d i n (X ζ) ∈ T.Fbs P.sf ⁻¹' E := by
        obtain ⟨v, hv⟩ := (hX ζ hζ).2.2.2
        rw [mem_preimage, hE]
        refine ⟨v, fun l hl => ?_⟩
        rw [← Function.iterate_succ_apply, hit _ (hSX ζ hζ), ← hO1]
        refine (hv (l + 1) (by omega) (by omega)).trans_eq ?_
        ring
      rw [hUJ ζ hζ, indicator_of_mem hmE, Pi.one_apply, mul_one]
    exact (j5.trans_le j4).trans_eq j6.symm
  rw [e1, e2, ← eE]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by rw [abs_neg, abs_one])
  rw [integral_const_mul] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Table

end Billiard3D
