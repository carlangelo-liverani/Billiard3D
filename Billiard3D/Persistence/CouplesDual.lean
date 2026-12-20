module

public import Billiard3D.Persistence.CouplesPartner
public import Billiard3D.Persistence.CouplesIter
public import Billiard3D.Persistence.PartnerBack
public import Billiard3D.Persistence.PartnerJac

/-!
# The Hölder constant of `𝔮'` (for Paper `prop:persistence`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `x - x₂ ≤ x (ln x - ln x₂)`. -/
lemma sub_le_mul_log {x x₂ G d : ℝ} (hx : 0 < x) (hx₂ : 0 < x₂) (hG : x ≤ G)
    (hd : |Real.log x - Real.log x₂| ≤ d) : x - x₂ ≤ G * d := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx₂ hx)
  rw [Real.log_div hx₂.ne' hx.ne'] at h1
  have h2 := (abs_le.1 hd).2
  have h3 : 1 - x₂ / x ≤ d := by linarith
  have h4 : x - x₂ = x * (1 - x₂ / x) := by field_simp
  rw [h4]
  exact (mul_le_mul_of_nonneg_left h3 hx.le).trans
    (mul_le_mul_of_nonneg_right hG ((abs_nonneg _).trans hd))

namespace Table

variable {T : Table}

/-- The logarithm of the density `fac` is Hölder. -/
theorem fac_holder (T : Table) (P₀ : Params) : ∃ C r₀ e₀ δ₀, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < e₀ ∧
    0 < δ₀ ∧ ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (𝒢 𝒢' : Coll),
    (∀ i, T.IsPair P (𝒢.pair i)) → (∀ j, T.IsPair P (𝒢'.pair j)) → ∀ (e h H Hp M M' : ℝ)
    (K : T.Couples P 𝒢 𝒢' e h H Hp M M'), 0 < e → e ≤ e₀ → e ^ (2 * P.bet) ≤ P.sf / 4 →
    K.Cos e → ∀ i j, ∀ ξ ∈ K.supp i j, (HasFDerivAt (K.V i j) (fderiv ℝ (K.V i j) ξ) ξ ∧
      (fderiv ℝ (K.V i j) ξ).det ≠ 0) ∧ ∀ ζ ∈ K.supp i j, ∀ r, 0 < r → r ≤ r₀ → ‖ξ - ζ‖ ≤ r →
      ‖K.V i j ξ - K.V i j ζ‖ ≤ r →
      |Real.log (K.fac i j ξ) - Real.log (K.fac i j ζ)| ≤ C * r ^ P.γ := by
  obtain ⟨C, r₀, e₀, hC, hr₀, hr₀1, he₀, hjac⟩ := T.partner_jac_holder_aux P₀.toTableConst P₀.a_pos
    P₀.b_pos P₀.Z_pos P₀.γ_pos
  obtain ⟨δ₀, hδ₀, huniq⟩ := partner_unique T P₀
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P₀.c * StdGraph.Cab P₀.a P₀.b := ⟨_, rfl⟩
  refine ⟨C + 2 * |Q|, r₀, e₀, δ₀, by linarith [abs_nonneg Q], hr₀, hr₀1, he₀, hδ₀, ?_⟩
  intro P hP hδ hT 𝒢 𝒢' hg hg' e h H Hp M M' K he hee hβ hcos i j ξ hξ
  have hun := huniq P hP hδ hT _ (hg' j)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hP
  have hso : IsOpen (K.supp i j) := ((K.part i j).continuousOn
    ((hg i).continuousOn_xf hT)).isOpen_inter_preimage (t := Ioi 0) (hg i).std.isGen.graph.isOpen
    isOpen_Ioi
  have hev : ∀ ζ ∈ K.supp i j, ∀ᶠ x in 𝓝 ζ, T.IsPartner P.sf (𝒢'.pair j).toStdGraph
      (T.xf P.sf (𝒢.pair i).toStdGraph x) (K.V i j x) (K.u i j x) := fun ζ hζ => by
    filter_upwards [hso.mem_nhds hζ] with x hx using (K.part i j).partner x hx.1 hx.2
  have hj : ∀ ζ ∈ K.supp i j, ∀ r, 0 < r → r ≤ r₀ → ‖ξ - ζ‖ ≤ r → ‖K.V i j ξ - K.V i j ζ‖ ≤ r →
      ∃ L L' : E2 →L[ℝ] E2, HasFDerivAt (K.V i j) L ξ ∧ L.det ≠ 0 ∧ HasFDerivAt (K.V i j) L' ζ ∧
        L'.det ≠ 0 ∧ |Real.log (|L.det|) - Real.log (|L'.det|)| ≤ C * r ^ P.γ :=
    fun ζ hζ r hr hrr h1 h2 => by
    rw [c5]
    exact hjac P _ _ c1 c2 c3 c4 c5 hT (hg i) (hg' j) hun (K.V i j) (K.u i j) e r he hee hr hrr
      ξ hξ.1 ζ hζ.1 ((K.near i j ξ hξ.1 hξ.2).trans hβ) ((K.near i j ζ hζ.1 hζ.2).trans hβ)
      (hev ξ hξ) (hev ζ hζ) ((K.part i j).gap_le ξ hξ.1 hξ.2) ((K.part i j).gap_le ζ hζ.1 hζ.2)
      (hcos i j ξ hξ.1 hξ.2) h1 h2
  refine ⟨?_, fun ζ hζ r hr hrr h1 h2 => ?_⟩
  · obtain ⟨L, -, h1, h2, -⟩ := hj ξ hξ r₀ hr₀ le_rfl (by simp [hr₀.le]) (by simp [hr₀.le])
    rw [h1.fderiv]; exact ⟨h1, h2⟩
  obtain ⟨L, L', l1, l2, l3, l4, l5⟩ := hj ζ hζ r hr hrr h1 h2
  have key : ∀ x ∈ K.supp i j, ∀ L : E2 →L[ℝ] E2, HasFDerivAt (K.V i j) L x → L.det ≠ 0 →
      Real.log (K.fac i j x) = Real.log (𝒢.p i) + Real.log ((𝒢.pair i).ρ x) -
        (Real.log (𝒢'.p j) + Real.log ((𝒢'.pair j).ρ (K.V i j x)) + Real.log |L.det|) :=
    fun x hx L h1 h2 => by
    have k1 := ((hg i).std.isGen.ρ_pos x hx.1).ne'
    have k2 := ((hg' j).std.isGen.ρ_pos _ ((K.part i j).partner x hx.1 hx.2).mem).ne'
    have k3 := (abs_pos.2 h2).ne'
    have k4 := (𝒢.p_pos i).ne'
    have k5 := (𝒢'.p_pos j).ne'
    rw [Couples.fac, h1.fderiv, Real.log_div (mul_ne_zero k4 k1)
      (mul_ne_zero (mul_ne_zero k5 k2) k3), Real.log_mul k4 k1, Real.log_mul (mul_ne_zero k5 k2) k3,
      Real.log_mul k5 k2]
  rw [key ξ hξ L l1 l2, key ζ hζ L' l3 l4]
  have hrγ : 0 ≤ r ^ P.γ := Real.rpow_nonneg hr.le _
  have d1 := (hg i).log_ρ_sub_le hξ.1 hζ.1 h1
  have d2 := (hg' j).log_ρ_sub_le ((K.part i j).partner ξ hξ.1 hξ.2).mem
    ((K.part i j).partner ζ hζ.1 hζ.2).mem h2
  have eQ : P.c * StdGraph.Cab P.a P.b = Q := by rw [hQ, c2, c3, c6]
  rw [eQ] at d1 d2
  have hQr := mul_le_mul_of_nonneg_right (le_abs_self Q) hrγ
  have d1' := abs_le.1 d1
  have d2' := abs_le.1 d2
  have d3' := abs_le.1 l5
  rw [abs_le]
  constructor <;> linarith [d1'.1, d1'.2, d2'.1, d2'.2, d3'.1, d3'.2]

/-- **The functions `𝔮'`.** -/
theorem couples_dual (T : Table) (P₀ : Params) : ∃ C r₀ δ₀, 1 ≤ C ∧ 0 < r₀ ∧ 0 < δ₀ ∧
    ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (𝒢 𝒢' : Coll),
    (∀ i, T.IsPair P (𝒢.pair i)) → (∀ j, T.IsPair P (𝒢'.pair j)) → ∀ (e h H Hp M M' : ℝ)
    (K : T.Couples P 𝒢 𝒢' e h H Hp M M'), 0 < e → e ≤ 1 → C * e ^ (1 - 3 * P.bet) ≤ 1 →
    e ^ (2 * P.bet) ≤ P.sf / 4 → K.Cos e → ∀ G r, 0 ≤ G → 0 ≤ M → 0 ≤ Hp → 0 < r → r ≤ r₀ →
    K.Dens G → K.Edge r → K.Smooth ∧ ∀ j,
      (∀ y, 0 ≤ K.q' j y ∧ K.q' j y ≤ G * M) ∧
      (∀ y ∈ (𝒢'.pair j).D, ∀ y₂ ∈ (𝒢'.pair j).D, |K.q' j y - K.q' j y₂| ≤
        C * G * (Hp + M * (r ^ P.γ)⁻¹) * ‖(𝒢'.pair j).pos y - (𝒢'.pair j).pos y₂‖ ^ P.γ) := by
  obtain ⟨C₁, r₁, e₁, δ₁, hC₁, hr₁, hr₁1, he₁, hδ₁, hfac⟩ := fac_holder T P₀
  obtain ⟨C₂, r₂, e₂, hC₂, hr₂, he₂, hback⟩ := T.partner_back P₀.toTableConst P₀.a_pos
    P₀.b_pos P₀.Z_pos P₀.γ_pos
  obtain ⟨δ₂, hδ₂, huniq⟩ := partner_unique T P₀
  obtain ⟨C₃, hC₃, hhat⟩ := Couples.exists_hat T P₀
  obtain ⟨δ₃, hδ₃, hhat⟩ := hhat C₃ le_rfl
  obtain ⟨C, hC⟩ : ∃ C, C = C₂ * (3 + C₁) + C₃ + e₁⁻¹ + e₂⁻¹ := ⟨_, rfl⟩
  have i1 := inv_pos.2 he₁
  have i2 := inv_pos.2 he₂
  have i3 : 0 < C₂ * (3 + C₁) := by positivity
  refine ⟨C, min r₁ r₂, min δ₁ (min δ₂ δ₃), by linarith, by positivity, by positivity, ?_⟩
  intro P hP hδ hT 𝒢 𝒢' hg hg' e h H Hp M M' K he he1 hCe hβ hcos G r hG hM hHp hr hrr hd hedge
  have hd1 := hδ.trans (min_le_left _ _)
  have hd2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 := hrr.trans (min_le_left _ _)
  have hr2 := hrr.trans (min_le_right _ _)
  have hβ0 := P.bet_pos
  have hγ0 := P.γ_pos
  have hγ1 : P.γ ≤ 1 := by linarith [P.γ_lt]
  have hee : e ≤ e ^ (1 - 3 * P.bet) := by
    conv_lhs => rw [← Real.rpow_one e]
    exact Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  have hE0 := Real.rpow_pos_of_pos he (1 - 3 * P.bet)
  have small : ∀ x, 0 < x → x⁻¹ ≤ C → e ≤ x := fun x hx h1 => by
    have k := (mul_le_mul_of_nonneg_right h1 hE0.le).trans hCe
    rw [inv_mul_le_iff₀ hx, mul_one] at k
    exact hee.trans k
  have he1' := small e₁ he₁ (by linarith)
  have he2' := small e₂ he₂ (by linarith)
  have hF := hfac P hP hd1 hT 𝒢 𝒢' hg hg' e h H Hp M M' K he he1' hβ hcos
  obtain ⟨V₁, u₁, hH⟩ := hhat P hP hd3 hT 𝒢 𝒢' hg hg' e h H Hp M M' K he he1
    ((mul_le_mul_of_nonneg_right (by linarith) hE0.le).trans hCe)
  have hS : K.Smooth := ⟨fun i => (hg i).std.isGen.toIsGenStdPair,
    fun j => (hg' j).std.isGen.toIsGenStdPair, fun i j => ((K.part i j).continuousOn
      ((hg i).continuousOn_xf hT)).isOpen_inter_preimage (t := Ioi 0)
        (hg i).std.isGen.graph.isOpen isOpen_Ioi, hH.injV, fun i j ξ hξ => (hF i j ξ hξ).1⟩
  -- the bound of the densities
  have hcont : ∀ i j, ∀ ξ ∈ K.supp i j, ContinuousAt (K.fac i j) ξ := fun i j ξ hξ => by
    have k1 : ContinuousAt (fun x => Real.log (K.fac i j x)) ξ := by
      rw [Metric.continuousAt_iff']
      intro ε hε
      have k2 : Tendsto (fun s : ℝ => C₁ * s ^ P.γ) (𝓝 0) (𝓝 0) := by
        have := ((Real.continuousAt_rpow_const 0 P.γ (Or.inr hγ0.le)).tendsto).const_mul C₁
        rwa [Real.zero_rpow hγ0.ne', mul_zero] at this
      obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s, 0 < s ∧ s ≤ r₁ ∧ C₁ * s ^ P.γ < ε := by
        have k3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), C₁ * s ^ P.γ < ε :=
          (k2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
        obtain ⟨s, h1, h2, h3⟩ := (k3.and (Ioc_mem_nhdsGT hr₁)).exists
        exact ⟨s, h2, h3, h1⟩
      have hV := (hF i j ξ hξ).1.1.continuousAt
      filter_upwards [(hS.isOpen i j).mem_nhds hξ, Metric.ball_mem_nhds ξ hs1,
        hV.eventually (Metric.ball_mem_nhds _ hs1)] with x h1 h2 h3
      rw [dist_comm, Real.dist_eq]
      refine ((hF i j ξ hξ).2 x h1 s hs1 hs2 ?_ ?_).trans_lt hs3
      · rw [norm_sub_rev]; exact (mem_ball_iff_norm.1 h2).le
      · rw [norm_sub_rev]; exact (mem_ball_iff_norm.1 h3).le
    refine (Real.continuous_exp.continuousAt.comp k1).congr ?_
    filter_upwards [(hS.isOpen i j).mem_nhds hξ] with x hx
    exact Real.exp_log (hS.fac_pos hx)
  have hGle : ∀ {i j ξ}, ξ ∈ K.supp i j → K.fac i j ξ ≤ G := fun hξ => hS.fac_le hG hd hcont hξ
  refine ⟨hS, fun j => ⟨fun y => ⟨hS.q'_nonneg y, ?_⟩, ?_⟩⟩
  · by_cases hy : ∃ x : 𝒢.ι × E2, x.2 ∈ K.supp x.1 j ∧ K.V x.1 j x.2 = y
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hS.q'_eq hx, mul_comm]
      exact mul_le_mul (hGle hx) (K.le _ _ _ hx.1) hx.2.le hG
    · rw [Couples.Smooth.q'_zero hy]; positivity
  have hrγ : 0 < (r ^ P.γ)⁻¹ := by positivity
  have hrγ1 : 1 ≤ (r ^ P.γ)⁻¹ :=
    (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one hr.le (hr1.trans hr₁1) hγ0.le)
  have hN : 0 ≤ Hp + M * (r ^ P.γ)⁻¹ := by positivity
  have side : ∀ y ∈ (𝒢'.pair j).D, ∀ y₂ ∈ (𝒢'.pair j).D, K.q' j y - K.q' j y₂ ≤
      C * G * (Hp + M * (r ^ P.γ)⁻¹) * ‖(𝒢'.pair j).pos y - (𝒢'.pair j).pos y₂‖ ^ P.γ := by
    intro y hy y₂ hy₂
    have hy0 := hS.q'_nonneg (j := j) y₂
    have hrhs : 0 ≤ C * G * (Hp + M * (r ^ P.γ)⁻¹) *
        ‖(𝒢'.pair j).pos y - (𝒢'.pair j).pos y₂‖ ^ P.γ := by
      have : 0 ≤ C := by linarith
      positivity
    by_cases hex : ∃ x : 𝒢.ι × E2, x.2 ∈ K.supp x.1 j ∧ K.V x.1 j x.2 = y
    swap
    · rw [Couples.Smooth.q'_zero hex]; linarith
    obtain ⟨⟨i, ξ⟩, hξ, rfl⟩ := hex
    simp only at hξ hy ⊢ hrhs
    obtain ⟨d, hdd⟩ : ∃ d, d = ‖K.V i j ξ - y₂‖ := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := hdd ▸ norm_nonneg _
    rcases hd0.eq_or_lt with h0 | h0
    · have : K.V i j ξ = y₂ := sub_eq_zero.1 (norm_le_zero_iff.1 (by rw [← hdd, ← h0]))
      rw [this, sub_self]; rwa [this] at hrhs
    have hdpos : d ≤ ‖(𝒢'.pair j).pos (K.V i j ξ) - (𝒢'.pair j).pos y₂‖ := by
      rw [hdd]; exact (𝒢'.pair j).norm_sub_le_norm_pos_sub _ _
    obtain ⟨t, ht⟩ : ∃ t, t = C₂ * d := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have hdt : d ≤ t := by rw [ht]; exact le_mul_of_one_le_left h0.le hC₂
    have htγ : 0 ≤ t ^ P.γ := Real.rpow_nonneg ht0.le _
    have g0 := hS.fac_pos hξ
    have g1 := hGle hξ
    have q0 : 0 < K.q i j ξ := hξ.2
    have q1 : K.q i j ξ ≤ M := K.le i j ξ hξ.1
    have hM0 : 0 < M := q0.trans_le q1
    -- it is enough to have the bound with `t`
    suffices hmain : K.q' j (K.V i j ξ) - K.q' j y₂ ≤
        G * ((3 + C₁) * (Hp + M * (r ^ P.γ)⁻¹)) * t ^ P.γ by
      refine hmain.trans ?_
      have k1 : t ^ P.γ ≤ C₂ * d ^ P.γ := by rw [ht]; exact rpow_mul_le hC₂ h0.le hγ1
      have k2 := Real.rpow_le_rpow h0.le hdpos hγ0.le
      have k3 : C₂ * (3 + C₁) ≤ C := by linarith
      calc _ ≤ G * ((3 + C₁) * (Hp + M * (r ^ P.γ)⁻¹)) * (C₂ *
            ‖(𝒢'.pair j).pos (K.V i j ξ) - (𝒢'.pair j).pos y₂‖ ^ P.γ) :=
            mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left k2 (by linarith)))
              (by positivity)
        _ = C₂ * (3 + C₁) * (G * (Hp + M * (r ^ P.γ)⁻¹) *
            ‖(𝒢'.pair j).pos (K.V i j ξ) - (𝒢'.pair j).pos y₂‖ ^ P.γ) := by ring
        _ ≤ C * (G * (Hp + M * (r ^ P.γ)⁻¹) *
            ‖(𝒢'.pair j).pos (K.V i j ξ) - (𝒢'.pair j).pos y₂‖ ^ P.γ) :=
            mul_le_mul_of_nonneg_right k3 (by positivity)
        _ = _ := by ring
    -- the case in which `q` is small at `ξ`
    have easy : K.q i j ξ ≤ M * (r⁻¹ * t) → K.q' j (K.V i j ξ) - K.q' j y₂ ≤
        G * ((3 + C₁) * (Hp + M * (r ^ P.γ)⁻¹)) * t ^ P.γ := fun hq => by
      have k1 : K.q i j ξ / M ≤ (r ^ P.γ)⁻¹ * t ^ P.γ :=
        le_inv_rpow (div_nonneg q0.le hM) ((div_le_one hM0).2 q1) hr ht0.le
          ((div_le_iff₀ hM0).2 (by linarith)) hγ0 hγ1
      rw [div_le_iff₀ hM0] at k1
      rw [hS.q'_eq hξ]
      have k2 : K.q i j ξ * K.fac i j ξ ≤ (r ^ P.γ)⁻¹ * t ^ P.γ * M * G :=
        mul_le_mul k1 g1 g0.le (by positivity)
      have k3 : 0 ≤ G * ((3 + C₁) * Hp + (2 + C₁) * (M * (r ^ P.γ)⁻¹)) * t ^ P.γ := by positivity
      linarith
    by_cases htr : t ≤ r
    swap
    · refine easy (q1.trans (le_mul_of_one_le_right hM ?_))
      rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact (not_le.1 htr).le
    by_cases hball : Metric.ball ξ t ⊆ (𝒢.pair i).D
    swap
    · refine easy ((hedge i j ξ hξ.1).trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (infDist_le_of_not_subset hball)
        (inv_pos.2 hr).le) hM
    -- the point with partner `y₂`
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := id hP
    obtain ⟨ξ₂, hξ₂, v, hp₂, hξξ⟩ := hback P _ _ c1 c2 c3 c4 c5 hT (hg i) (hg' j) ξ (K.V i j ξ) y₂
      (K.u i j ξ) d hξ.1 ((K.part i j).partner ξ hξ.1 hξ.2) ((K.near i j ξ hξ.1 hξ.2).trans hβ) hy₂
      h0 (by rw [← ht]; exact htr.trans hr2) hdd.ge (by rw [← ht]; exact hball)
      (((K.part i j).gap_le ξ hξ.1 hξ.2).trans he2')
    rw [← ht] at hξξ
    have hqq : |K.q i j ξ - K.q i j ξ₂| ≤ 2 * Hp * t ^ P.γ := by
      refine (K.hol i j ξ hξ.1 ξ₂ hξ₂).trans ?_
      have k1 := ((hg i).std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hξ₂ hξ.1
      have k2 := (Real.rpow_le_rpow (norm_nonneg _)
        (k1.trans (mul_le_mul_of_nonneg_left hξξ zero_le_two)) hγ0.le).trans
        (rpow_mul_le one_le_two ht0.le hγ1)
      exact (mul_le_mul_of_nonneg_left k2 hHp).trans (le_of_eq (by ring))
    have hqq' := (le_abs_self _).trans hqq
    have r1 : 0 ≤ G * ((1 + C₁) * Hp) * t ^ P.γ := by positivity
    have r2 : 0 ≤ G * (3 * (M * (r ^ P.γ)⁻¹)) * t ^ P.γ := by positivity
    have r3 : 0 ≤ G * (C₁ * (M * (r ^ P.γ)⁻¹)) * t ^ P.γ := by positivity
    by_cases hq₂ : 0 < K.q i j ξ₂
    swap
    · have k1 : K.q i j ξ ≤ 2 * Hp * t ^ P.γ := by linarith [not_lt.1 hq₂]
      rw [hS.q'_eq hξ]
      have k2 : K.q i j ξ * K.fac i j ξ ≤ 2 * Hp * t ^ P.γ * G :=
        mul_le_mul k1 g1 g0.le (by positivity)
      linarith
    have hs₂ : ξ₂ ∈ K.supp i j := ⟨hξ₂, hq₂⟩
    obtain rfl : K.V i j ξ₂ = y₂ := (huniq P hP hd2 hT _ (hg' j) _ _ _ _ _
      ((K.part i j).partner ξ₂ hξ₂ hq₂) hp₂).1
    rw [hS.q'_eq hξ, hS.q'_eq hs₂]
    have k1 := (hF i j ξ hξ).2 ξ₂ hs₂ t ht0 (htr.trans hr1) hξξ (by rw [← hdd]; exact hdt)
    have k2 := sub_le_mul_log g0 (hS.fac_pos hs₂) g1 k1
    have q2 := K.le i j ξ₂ hξ₂
    have e1 : K.q i j ξ * K.fac i j ξ - K.q i j ξ₂ * K.fac i j ξ₂ =
        (K.q i j ξ - K.q i j ξ₂) * K.fac i j ξ +
          K.q i j ξ₂ * (K.fac i j ξ - K.fac i j ξ₂) := by ring
    have k3 : (K.q i j ξ - K.q i j ξ₂) * K.fac i j ξ ≤ 2 * Hp * t ^ P.γ * G :=
      (mul_le_mul_of_nonneg_right hqq' g0.le).trans
        (mul_le_mul_of_nonneg_left g1 (by positivity))
    have k4 : K.q i j ξ₂ * (K.fac i j ξ - K.fac i j ξ₂) ≤ M * (G * (C₁ * t ^ P.γ)) :=
      (mul_le_mul_of_nonneg_left k2 hq₂.le).trans
        (mul_le_mul_of_nonneg_right q2 (by positivity))
    have k5 : M * (G * (C₁ * t ^ P.γ)) ≤ G * (C₁ * (M * (r ^ P.γ)⁻¹)) * t ^ P.γ := by
      have : 0 ≤ M * G * C₁ * t ^ P.γ := by positivity
      have := mul_le_mul_of_nonneg_left hrγ1 this
      linarith
    rw [e1]
    linarith
  intro y hy y₂ hy₂
  refine abs_le.2 ⟨?_, side y hy y₂ hy₂⟩
  have := side y₂ hy₂ y hy
  rw [norm_sub_rev] at this
  linarith

end Table

end Billiard3D
