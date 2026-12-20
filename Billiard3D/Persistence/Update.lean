module

public import Billiard3D.Persistence.Mismatch
public import Billiard3D.Persistence.UpdateMeasure
public import Billiard3D.Persistence.UpdatePairs
public import Billiard3D.Coupling.Partners

/-!
# One collision of a coupling (Paper `lem:update`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The numbers of Paper `def:update`: `c = e^β`, `β = γ/(2+2γ)`. -/
lemma update_powers (P : Params) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    0 < e ^ P.bet ∧ e ^ P.bet ≤ 1 ∧ e / e ^ P.bet = e ^ (1 - P.bet) ∧
      e ^ (1 - P.bet) = e ^ (1 - 3 * P.bet) * (e ^ P.bet) ^ 2 ∧ e ≤ e ^ (1 - 3 * P.bet) ∧
      e / (e ^ P.bet) ^ 2 ≤ e ^ (2 * P.bet) ∧ (e / e ^ P.bet) ^ P.γ ≤ e ^ (2 * P.bet) := by
  have hγ := P.γ_pos
  have hγ1 := P.γ_lt
  have hβ0 : 0 < P.bet := div_pos hγ (by linarith)
  have hβ : P.bet * (2 + 2 * P.γ) = P.γ := div_mul_cancel₀ _ (by linarith)
  have hβ1 : P.bet < 1 / 6 := by nlinarith
  have e2 : (e ^ P.bet) ^ 2 = e ^ (2 * P.bet) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, mul_comm]; norm_num
  have e1 : e / e ^ P.bet = e ^ (1 - P.bet) := by rw [Real.rpow_sub he, Real.rpow_one]
  refine ⟨Real.rpow_pos_of_pos he _, Real.rpow_le_one he.le he1 hβ0.le, e1, ?_, ?_, ?_, ?_⟩
  · rw [e2, ← Real.rpow_add he]; congr 1; ring
  · exact (Real.rpow_one e).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith))
  · rw [e2]
    calc e / e ^ (2 * P.bet) = e ^ (1 - 2 * P.bet) := by rw [Real.rpow_sub he, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  · rw [e1, ← Real.rpow_mul he.le]
    exact Real.rpow_le_rpow_of_exponent_ge he he1 (by nlinarith)

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {q : E2 → ℝ} {V : E2 → E2} {u : E2 → ℝ}
  {C e h H : ℝ}

lemma continuousOn_xf {K : ℝ} (hK : ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
    ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ K * ‖ξ - ξ'‖) :
    ContinuousOn (T.xf P.sf ℓ.toStdGraph) ℓ.D := by
  refine LipschitzOnWith.continuousOn (K := Real.toNNReal K)
    (LipschitzOnWith.of_dist_le_mul fun ξ hξ ζ hζ => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  exact (hK ξ hξ ζ hζ).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _))

lemma Part.continuousOn (hp : T.Part P ℓ ℓ' q V u e h H)
    (hx : ContinuousOn (T.xf P.sf ℓ.toStdGraph) ℓ.D) : ContinuousOn q ℓ.D := by
  intro ξ hξ
  have h1 : Tendsto (fun ζ => H * ‖T.xf P.sf ℓ.toStdGraph ζ - T.xf P.sf ℓ.toStdGraph ξ‖ ^ P.γ)
      (𝓝[ℓ.D] ξ) (𝓝 0) := by
    have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 (hx ξ hξ)).rpow_const
      (p := P.γ) (.inr P.γ_pos.le)).const_mul H
    rwa [Real.zero_rpow P.γ_pos.ne', mul_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h1)
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact hp.holder ζ hζ ξ hξ

lemma continuousOn_update (hp : T.Part P ℓ ℓ' q V u e h H)
    (hx : ContinuousOn (T.xf P.sf ℓ.toStdGraph) ℓ.D) :
    ContinuousOn (T.update P C e h H ℓ ℓ' q V u) ℓ.D := by
  have hcut : ContinuousOn (T.cutoff P ℓ (T.badSet P C e ℓ ℓ' q V u) (e ^ (2 * P.bet))) ℓ.D := by
    unfold cutoff
    split_ifs
    · exact continuousOn_const
    · exact continuousOn_const.inf
        (continuousOn_const.mul ((Metric.continuous_infDist_pt _).comp_continuousOn hx))
  exact (continuousOn_const.mul hcut).mul
    (((hp.continuousOn hx).sub continuousOn_const).sup continuousOn_const)

/-- Where the update is positive there is a good partner and `q > ε_*`. -/
lemma Part.of_update_pos (hp : T.Part P ℓ ℓ' q V u e h H) (hC : 0 ≤ C) (he : 0 < e) {ξ : E2}
    (hξ : ξ ∈ ℓ.D) (h0 : 0 < T.update P C e h H ℓ ℓ' q V u ξ) :
    T.GoodPartner P C (e ^ P.bet) e ℓ ℓ' ξ (V ξ) (u ξ) ∧ 0 < q ξ ∧ 0 < q ξ - epsStar P C e H ∧
      T.update P C e h H ℓ ℓ' q V u ξ ≤ Real.exp (-dbar P C e h) * (q ξ - epsStar P C e H) := by
  have hε : 0 ≤ epsStar P C e H := mul_nonneg hp.holder_nonneg
    (Real.rpow_nonneg (mul_nonneg hC (Real.rpow_nonneg he.le _)) _)
  have hexp := Real.exp_pos (-dbar P C e h)
  have hq : 0 < q ξ - epsStar P C e H := by
    by_contra hn
    unfold update at h0
    rw [max_eq_right (not_lt.1 hn), mul_zero] at h0
    exact lt_irrefl _ h0
  have hq0 : 0 < q ξ := by linarith
  have hcut : 0 < T.cutoff P ℓ (T.badSet P C e ℓ ℓ' q V u) (e ^ (2 * P.bet)) ξ := by
    unfold update at h0
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h0 (le_max_right _ _)) hexp.le
  have hcut1 : T.cutoff P ℓ (T.badSet P C e ℓ ℓ' q V u) (e ^ (2 * P.bet)) ξ ≤ 1 := by
    unfold cutoff
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  refine ⟨?_, hq0, hq, ?_⟩
  · by_contra hn
    have hmem : ξ ∈ T.badSet P C e ℓ ℓ' q V u := ⟨hξ, hq0, hn⟩
    unfold cutoff at hcut
    rw [ite_eq_right (nonempty_of_mem hmem).ne_empty,
      Metric.infDist_zero_of_mem (mem_image_of_mem _ hmem), mul_zero] at hcut
    exact absurd hcut (by simp)
  · unfold update
    rw [max_eq_left hq.le]
    refine mul_le_mul_of_nonneg_right ?_ hq.le
    exact mul_le_of_le_one_right hexp.le hcut1

end Table

/-- The comparison of the densities, from the bound of Paper `lem:mismatch`. -/
lemma mul_le_of_log_le {f q A B d : ℝ} (hA : 0 < A) (hB : 0 < B) (hq : 0 ≤ q)
    (hf : f ≤ Real.exp (-d) * q) (hl : |Real.log A - Real.log B| ≤ d) : f * A ≤ q * B := by
  have h1 : A ≤ Real.exp d * B := by
    rw [← Real.log_le_log_iff hA (by positivity), Real.log_mul (Real.exp_pos _).ne' hB.ne',
      Real.log_exp]
    linarith [(abs_le.1 hl).2]
  calc f * A ≤ Real.exp (-d) * q * A := mul_le_mul_of_nonneg_right hf hA.le
    _ ≤ Real.exp (-d) * q * (Real.exp d * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = q * B * (Real.exp (-d) * Real.exp d) := by ring
    _ = q * B := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Paper `lem:update`, without the gaps after the collision (see `update_coupling`), with the facts used
in its proof: a partner `V₁ ξ` after the collision is, before it, the partner `V ξ̂` of a point `ξ̂`
of the support of `q`; the densities of the two images at this point; the two partner maps are
injective. `V₁` is a partner map after the collision, read in `ℓ'`. -/
theorem update_hat (T : Table) (P₀ : Params) : ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (ℓ ℓ' : StdPair), T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (q : E2 → ℝ) (V : E2 → E2) (u : E2 → ℝ) (e h H : ℝ), 0 < e → e ≤ 1 →
      C * e ^ (1 - 3 * P.bet) ≤ 1 → T.Part P ℓ ℓ' q V u e h H →
      (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ → ∃ w u₁, T.IsPartner₁ P.sf ℓ'.toStdGraph
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) w u₁ ∧ |u₁| ≤ C * e ^ (1 - P.bet)) ∧
      ∀ (V₁ : E2 → E2) (u₁ : E2 → ℝ), (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ →
        T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) (V₁ ξ) (u₁ ξ) ∧
          |u₁ ξ| ≤ C * e ^ (1 - P.bet)) →
      (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ → ∃ ξh ∈ ℓ.D, 0 < q ξh ∧ V₁ ξ = V ξh ∧
        ∃ L₁ L₂ : E2 →L[ℝ] E2,
          HasFDerivWithinAt V₁ L₁ {ξ ∈ ℓ.D | 0 < T.update P C e h H ℓ ℓ' q V u ξ} ξ ∧ L₁.det ≠ 0 ∧
          HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
          T.update P C e h H ℓ ℓ' q V u ξ * (ℓ.ρ ξ / |L₁.det|) ≤ q ξh * (ℓ.ρ ξh / |L₂.det|)) ∧
      (∀ A : Set E2, MeasurableSet A →
        ℓ.chartMeas {ξ ∈ ℓ.D | 0 < T.update P C e h H ℓ ℓ' q V u ξ ∧ V₁ ξ ∈ A} ≤
          ENNReal.ofReal (Real.exp (Table.dbar P C e h)) *
            ℓ.chartMeas {ξ ∈ ℓ.D | 0 < q ξ ∧ V ξ ∈ A}) ∧
      InjOn V₁ {ξ ∈ ℓ.D | 0 < T.update P C e h H ℓ ℓ' q V u ξ} ∧
      InjOn V {ξ ∈ ℓ.D | 0 < q ξ} ∧
      ∀ A : Set E2, MeasurableSet A →
        ∫⁻ ξ in {ξ ∈ ℓ.D | V₁ ξ ∈ A},
            ENNReal.ofReal (T.update P C e h H ℓ ℓ' q V u ξ) ∂ℓ.chartMeas ≤
          ∫⁻ ξ in {ξ ∈ ℓ.D | V ξ ∈ A}, ENNReal.ofReal (q ξ) ∂ℓ.chartMeas := by
  obtain ⟨Cm, hCm, hmis⟩ := mismatch T P₀
  obtain ⟨Kc, hKc, hchart⟩ := T.flat_chart P₀.toTableConst P₀.a_pos P₀.b_pos
  obtain ⟨Ki, hKi, hinj⟩ := Table.partner₁_injective T P₀.toTableConst
  obtain ⟨η, Kl, hη, hKl, hlip⟩ := partner_lipschitz T P₀.toTableConst P₀.a_pos P₀.b_pos
  obtain ⟨δu, hδu, huniq⟩ := partner_unique T P₀
  obtain ⟨N, hN⟩ : ∃ N, N = Kc * Cm + Cm := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hCmN : Cm ≤ N := by rw [hN]; nlinarith
  have hKN := mul_pos (zero_lt_one.trans_le hKi) hN0
  have hηi := inv_pos.2 hη
  refine ⟨N + Ki * N + η⁻¹ + 1, by linarith, fun C hC => ?_⟩
  have hC0 : 0 < C := by linarith
  have hCN : N ≤ C := by linarith
  obtain ⟨δm, hδm, hmis⟩ := hmis C (by linarith)
  refine ⟨min (min δm δu) (η / (2 * Kc)), by positivity, ?_⟩
  intro P hP hδ hT ℓ ℓ' hℓ hℓ' q V u e h H he he1 hCe hp
  obtain ⟨c1, c2, c3, -⟩ := id hP
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := update_powers P he he1
  have hchℓ := hchart P ℓ c1 c2 c3 hT hℓ
  have hx := Table.continuousOn_xf (T := T) (P := P) (ℓ := ℓ) fun ξ hξ ζ hζ =>
    (hchℓ ξ hξ ζ hζ).2.2
  have hqc := hp.continuousOn hx
  have hgr := hℓ.std.isGen.graph
  have hgen := hℓ.std.isGen.toIsGenStdPair
  have hδη : 2 * Kc * P.δ ≤ η := by
    have := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have heη : e ≤ η := by
    have h1 : η⁻¹ * e ≤ 1 := by
      have k1 := mul_le_mul (by linarith : η⁻¹ ≤ C) b4 he.le hC0.le
      linarith
    rwa [inv_mul_le_iff₀ hη, mul_one] at h1
  have hu := huniq P hP (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) hT ℓ' hℓ'
  have hmis' := hmis P hP (hδ.trans ((min_le_left _ _).trans (min_le_left _ _))) hT ℓ ℓ' hℓ hℓ'
    (e ^ P.bet) e
  have hr0 : 0 < e ^ (1 - P.bet) := Real.rpow_pos_of_pos he _
  refine ⟨fun ξ hξ h0 => ?_, fun V₁ u₁ hV₁ => ?_⟩
  · obtain ⟨V₁, -, u₁, -, -, -, -, -, -, -, k1, -, -, k2, -⟩ :=
      hmis' ξ (V ξ) (u ξ) b0 b1 he (hp.of_update_pos hC0.le he hξ h0).1
    rw [b2] at k2
    exact ⟨V₁ ξ, u₁ ξ, k1.self_of_nhds,
      k2.trans (mul_le_mul_of_nonneg_right (hCmN.trans hCN) hr0.le)⟩
  obtain ⟨f, hf⟩ : ∃ f, f = T.update P C e h H ℓ ℓ' q V u := ⟨_, rfl⟩
  have hfc : ContinuousOn f ℓ.D := hf ▸ Table.continuousOn_update hp hx
  -- the point `ξ̂`
  have key : ∀ ξ ∈ ℓ.D, 0 < f ξ → ∃ ξh ∈ ℓ.D, 0 < q ξh ∧ V₁ ξ = V ξh ∧
      (∃ L₁ L₂ : E2 →L[ℝ] E2, HasFDerivWithinAt V₁ L₁ {ξ ∈ ℓ.D | 0 < f ξ} ξ ∧ L₁.det ≠ 0 ∧
        HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
        f ξ * (ℓ.ρ ξ / |L₁.det|) ≤ q ξh * (ℓ.ρ ξh / |L₂.det|) ∧
        ℓ.ρ ξ / |L₁.det| ≤ Real.exp (Table.dbar P C e h) * (ℓ.ρ ξh / |L₂.det|)) ∧
      ∃ v, |v| ≤ P.sf ∧ ‖T.xf P.sf ℓ.toStdGraph ξ - flow0 v (T.xf P.sf ℓ'.toStdGraph (V₁ ξ))‖ ≤
        N * e ^ (1 - P.bet) := by
    intro ξ hξ h0
    rw [hf] at h0
    obtain ⟨hg, hq0, hq1, hfle⟩ := hp.of_update_pos hC0.le he hξ h0
    obtain ⟨W₁, W, t₁, t₂, L₁, L₂, ξh, k1, k2, k3, k4, k5, k6, -, k8, k9, k10, k11, k12⟩ :=
      hmis' ξ (V ξ) (u ξ) b0 b1 he hg
    rw [b2] at k2 k6
    have d1 : ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξh‖ ≤
        Kc * Cm * e ^ (1 - P.bet) := by
      refine (hchℓ ξ hξ ξh k1).2.2.trans ?_
      rw [norm_sub_rev, mul_assoc]
      exact mul_le_mul_of_nonneg_left k2 (by linarith)
    have hqh : q ξ - Table.epsStar P C e H ≤ q ξh := by
      have a1 := (abs_le.1 (hp.holder ξ hξ ξh k1)).2
      have a2 : H * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξh‖ ^ P.γ ≤
          Table.epsStar P C e H := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (d1.trans ?_)
          P.γ_pos.le) hp.holder_nonneg
        exact mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith
    have hqh0 : 0 < q ξh := hq1.trans_le hqh
    have m1 : ∀ᶠ ζ in 𝓝[{ξ ∈ ℓ.D | 0 < f ξ}] ξ, V₁ ζ = W₁ ζ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds k4] with ζ hζ hζ'
      exact Table.partner₁_unique hT hℓ' (hV₁ ζ hζ.1 (hf ▸ hζ.2)).1 hζ'
    have m1' : V₁ ξ = W₁ ξ := Table.partner₁_unique hT hℓ' (hV₁ ξ hξ h0).1 k4.self_of_nhds
    have m2 : ∀ᶠ ζ in 𝓝 ξh, V ζ = W ζ := by
      have ho : IsOpen (ℓ.D ∩ q ⁻¹' Ioi 0) := hqc.isOpen_inter_preimage hgr.isOpen isOpen_Ioi
      filter_upwards [ho.mem_nhds ⟨k1, hqh0⟩, k5] with ζ hζ hζ'
      exact (hu _ _ _ _ _ (hp.partner ζ hζ.1 hζ.2) hζ').1
    have m3 : V₁ ξ = V ξh := by rw [m1', k3, m2.self_of_nhds]
    refine ⟨ξh, k1, hqh0, m3, ⟨L₁, L₂, k8.hasFDerivWithinAt.congr_of_eventuallyEq m1 m1', k9,
      k10.congr_of_eventuallyEq m2, k11, ?_⟩, u ξh, ?_, ?_⟩
    · have a1 : 0 < ℓ.ρ ξ / |L₁.det| := div_pos (hgen.ρ_pos ξ hξ) (abs_pos.2 k9)
      have a2 : 0 < ℓ.ρ ξh / |L₂.det| := div_pos (hgen.ρ_pos ξh k1) (abs_pos.2 k11)
      suffices hlog : |Real.log (ℓ.ρ ξ / |L₁.det|) - Real.log (ℓ.ρ ξh / |L₂.det|)| ≤
          Table.dbar P C e h by
        refine ⟨(mul_le_of_log_le a1 a2 hq1.le (hf ▸ hfle) hlog).trans
          (mul_le_mul_of_nonneg_right hqh a2.le), ?_⟩
        have k := mul_le_of_log_le a1 a2 (f := Real.exp (-Table.dbar P C e h)) zero_le_one
          (by rw [mul_one]) hlog
        rwa [one_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at k
      refine k12.trans ?_
      have g1 := hp.gapB_le ξ hξ hq0
      have g0 : 0 ≤ T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ (V ξ) (u ξ) := opN_nonneg _
      have g2 : 0 ≤ e ^ (2 * P.bet) := Real.rpow_nonneg he.le _
      calc _ ≤ Cm * (2 * (h + e ^ (2 * P.bet))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ C * (2 * (h + e ^ (2 * P.bet))) :=
            mul_le_mul_of_nonneg_right (hCmN.trans hCN) (by linarith)
        _ = _ := by unfold Table.dbar; ring
    · exact (hp.partner ξh k1 hqh0).abs_le.trans (by linarith [P.sf_pos])
    · rw [m3]
      have a1 := norm_fst_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξh)
      have a2 := norm_snd_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξh)
      have a3 : 0 ≤ Cm * e ^ (1 - P.bet) := by positivity
      refine max_le ?_ ?_
      · change ‖(T.xf P.sf ℓ.toStdGraph ξ).1 -
          (flow0 (u ξh) (T.xf P.sf ℓ'.toStdGraph (V ξh))).1‖ ≤ _
        rw [(hp.partner ξh k1 hqh0).pos, hN, add_mul]
        exact (a1.trans d1).trans (by linarith)
      · change ‖ℓ.vel ξ - ℓ'.vel (V ξh)‖ ≤ _
        rw [m2.self_of_nhds]
        have a4 := norm_sub_le_norm_sub_add_norm_sub (ℓ.vel ξ) (ℓ.vel ξh) (ℓ'.vel (W ξh))
        have a5 : ‖ℓ.vel ξ - ℓ.vel ξh‖ ≤ _ := a2.trans d1
        rw [hN, add_mul]
        linarith
  rw [← hf]
  have key' : ∀ ξ ∈ ℓ.D, 0 < f ξ → ∃ ξh ∈ ℓ.D, 0 < q ξh ∧ V₁ ξ = V ξh ∧ ∃ L₁ L₂ : E2 →L[ℝ] E2,
      HasFDerivWithinAt V₁ L₁ {ξ ∈ ℓ.D | 0 < f ξ} ξ ∧ L₁.det ≠ 0 ∧ HasFDerivAt V L₂ ξh ∧
      L₂.det ≠ 0 ∧ f ξ * (ℓ.ρ ξ / |L₁.det|) ≤ q ξh * (ℓ.ρ ξh / |L₂.det|) := fun ξ hξ h0 => by
    obtain ⟨ξh, k1, k2, k3, ⟨L₁, L₂, k4, k5, k6, k7, k8, -⟩, -⟩ := key ξ hξ h0
    exact ⟨ξh, k1, k2, k3, L₁, L₂, k4, k5, k6, k7, k8⟩
  have i1 : InjOn V₁ {ξ ∈ ℓ.D | 0 < f ξ} := by
    -- the partner map after the collision is injective
    rintro ξ ⟨hξ, h0⟩ ζ ⟨hζ, h0'⟩ heq
    obtain ⟨-, -, -, -, -, v, hv, hd⟩ := key ξ hξ h0
    obtain ⟨-, -, -, -, -, v', hv', hd'⟩ := key ζ hζ h0'
    rw [hf] at h0 h0'
    obtain ⟨i, z, i1, i2, -⟩ := (hp.of_update_pos hC0.le he hξ h0).1.col
    obtain ⟨j, w, j1, j2, -⟩ := (hp.of_update_pos hC0.le he hζ h0').1.col
    have p1 := (hV₁ ξ hξ h0).1
    have p2 := (hV₁ ζ hζ h0').1
    rw [← heq] at p2 hd'
    refine hinj P ℓ ℓ' c1 hT hℓ hℓ' ξ hξ ζ hζ (V₁ ξ) _ _ v v' (e ^ P.bet) _ p1 p2 b0
      ⟨i, z, i1, i2⟩ ⟨j, w, j1, j2⟩ hv hv' hd hd' ?_
    have s0 : 0 < e ^ (1 - 3 * P.bet) := Real.rpow_pos_of_pos he _
    have s1 : Ki * N * e ^ (1 - 3 * P.bet) < 1 :=
      (mul_lt_mul_of_pos_right (by linarith : Ki * N < C) s0).trans_le hCe
    calc Ki * (N * e ^ (1 - P.bet)) = Ki * N * e ^ (1 - 3 * P.bet) * (e ^ P.bet) ^ 2 := by
          rw [b3]; ring
      _ < 1 * (e ^ P.bet) ^ 2 := mul_lt_mul_of_pos_right s1 (by positivity)
      _ = _ := one_mul _
  have i2 : InjOn V {ξ ∈ ℓ.D | 0 < q ξ} := by
    -- the partner map before the collision is injective
    rintro ξ ⟨hξ, h0⟩ ζ ⟨hζ, h0'⟩ heq
    have hd : ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ η := by
      refine (hchℓ ξ hξ ζ hζ).2.2.trans (le_trans ?_ hδη)
      have := norm_sub_le ξ ζ
      have := hgr.norm_lt hξ
      have := hgr.norm_lt hζ
      nlinarith
    have k := hlip P ℓ ℓ' c1 c2 c3 hT hℓ hℓ' ξ hξ ζ hζ _ _ _ _ (hp.partner ξ hξ h0)
      (hp.partner ζ hζ h0') ((hp.gap_le ξ hξ h0).trans heη) ((hp.gap_le ζ hζ h0').trans heη) hd
    rw [heq, sub_self, norm_zero, mul_zero] at k
    exact sub_eq_zero.1 (norm_le_zero_iff.1 k)
  have i3 : ∀ A : Set E2, MeasurableSet A → ℓ.chartMeas {ξ ∈ ℓ.D | 0 < f ξ ∧ V₁ ξ ∈ A} ≤
      ENNReal.ofReal (Real.exp (Table.dbar P C e h)) *
        ℓ.chartMeas {ξ ∈ ℓ.D | 0 < q ξ ∧ V ξ ∈ A} := fun A hA => by
    have hS : IsOpen {ξ ∈ ℓ.D | 0 < f ξ} :=
      hfc.isOpen_inter_preimage (t := Ioi 0) hgr.isOpen isOpen_Ioi
    have hQ : IsOpen {ξ ∈ ℓ.D | 0 < q ξ} :=
      hqc.isOpen_inter_preimage (t := Ioi 0) hgr.isOpen isOpen_Ioi
    have k := image_le_image_on hgr.isOpen hS hQ (fun _ hξ => hξ.1) (fun _ hξ => hξ.1)
      hgen.continuousOn_ρ (fun ξ hξ => (hgen.ρ_pos ξ hξ).le) (f := fun _ => 1)
      (q := fun _ => Real.exp (Table.dbar P C e h)) continuousOn_const continuousOn_const i1 i2
      (A := A) (fun ξ hξ => by
        obtain ⟨ξh, k1, k2, k3, ⟨L₁, L₂, k4, k5, k6, k7, -, k8⟩, -⟩ := key ξ hξ.1 hξ.2
        exact ⟨ξh, ⟨k1, k2⟩, k3, L₁, L₂, k4, k5, k6, k7, by rw [one_mul]; exact k8⟩) hA
    rw [setLIntegral_const, setLIntegral_const, ENNReal.ofReal_one, one_mul] at k
    have e1 : {ξ ∈ ℓ.D | 0 < f ξ ∧ V₁ ξ ∈ A} = {ξ ∈ ℓ.D | 0 < f ξ} ∩ V₁ ⁻¹' A := by
      ext ξ; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    have e2 : {ξ ∈ ℓ.D | 0 < q ξ ∧ V ξ ∈ A} = {ξ ∈ {ξ ∈ ℓ.D | 0 < q ξ} | V ξ ∈ A} := by
      ext ξ; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e1, e2]
    exact k
  exact ⟨key', i3, i1, i2, fun A hA => image_le_image hgr.isOpen hgen.continuousOn_ρ
    (fun ξ hξ => (hgen.ρ_pos ξ hξ).le) hfc hqc i1 i2 key' hA⟩

/-- Paper `lem:update`, without the gaps after the collision (see `update_coupling`). Let `q` be a
fraction on `ℓ^♭` as in `def:update`, with gaps at most `e`, `h`. Every point `𝓕_♭x` with `q₁(𝓕_♭x) > 0` has a partner in `𝓕_♭(ℓ'^♭)`, and
`(𝔳₁)_*(q₁ (𝓕_♭)_*μ^♭_ℓ) ≤ (𝓕_♭)_* 𝔳_*(q μ^♭_ℓ)`. The inequality is written in the chart of `ℓ'`,
before the collision: `V₁` is a partner map after the collision, read in `ℓ'`. -/
theorem update_le (T : Table) (P₀ : Params) : ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (ℓ ℓ' : StdPair), T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (q : E2 → ℝ) (V : E2 → E2) (u : E2 → ℝ) (e h H : ℝ), 0 < e → e ≤ 1 →
      C * e ^ (1 - 3 * P.bet) ≤ 1 → T.Part P ℓ ℓ' q V u e h H →
      (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ → ∃ w u₁, T.IsPartner₁ P.sf ℓ'.toStdGraph
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) w u₁ ∧ |u₁| ≤ C * e ^ (1 - P.bet)) ∧
      ∀ (V₁ : E2 → E2) (u₁ : E2 → ℝ), (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ →
        T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) (V₁ ξ) (u₁ ξ) ∧
          |u₁ ξ| ≤ C * e ^ (1 - P.bet)) →
      ∀ A : Set E2, MeasurableSet A →
        ∫⁻ ξ in {ξ ∈ ℓ.D | V₁ ξ ∈ A},
            ENNReal.ofReal (T.update P C e h H ℓ ℓ' q V u ξ) ∂ℓ.chartMeas ≤
          ∫⁻ ξ in {ξ ∈ ℓ.D | V ξ ∈ A}, ENNReal.ofReal (q ξ) ∂ℓ.chartMeas := by
  obtain ⟨C₀, hC₀, h⟩ := update_hat T P₀
  refine ⟨C₀, hC₀, fun C hC => ?_⟩
  obtain ⟨δ₀, hδ₀, h⟩ := h C hC
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ ℓ' hℓ hℓ' q V u e h' H he he1 hCe hp => ?_⟩
  obtain ⟨k1, k2⟩ := h P hP hδ hT ℓ ℓ' hℓ hℓ' q V u e h' H he he1 hCe hp
  exact ⟨k1, fun V₁ u₁ hV₁ => (k2 V₁ u₁ hV₁).2.2.2.2⟩

end Billiard3D
