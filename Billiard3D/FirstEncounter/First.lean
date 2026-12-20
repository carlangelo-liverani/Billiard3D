module

public import Billiard3D.FirstEncounter.FirstClose
public import Billiard3D.Coupling.InitialCoupling
public import Billiard3D.FirstEncounter.FirstTent

/-!
# First encounter (Paper `def:E`, `prop:first`)

`Table.Evolution` and `Table.Equi` (Paper `def:E`) are in `FirstDefs.lean`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The fractions `α φ_ℓ` are `γ`-Hölder on `Σ_♭` (proof of (ii) in Paper `prop:first`); `D` is the
distance on `Σ_♭`, `C` the constant of `flat_chart`. -/
lemma tent_holder {ξ₀ ξ ζ : E2} {r C D α γ b e : ℝ} (hr : 0 < r) (hC : 0 < C) (hD : 0 ≤ D)
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (he : 0 < e) (heb : e ^ b ≤ r / C)
    (hd : ‖ξ - ζ‖ ≤ C * D) :
    |α * tent ξ₀ r ξ - α * tent ξ₀ r ζ| ≤ e ^ (-(b * γ)) * α * D ^ γ := by
  have h1 := abs_tent_sub_le (ξ₀ := ξ₀) hr ξ ζ
  have h2 : |tent ξ₀ r ξ - tent ξ₀ r ζ| ≤ 1 := abs_sub_le_of_nonneg_of_le (tent_nonneg ξ)
    (tent_le_one hr ξ) (tent_nonneg ζ) (tent_le_one hr ζ)
  have ht : 0 ≤ ‖ξ - ζ‖ / r := by positivity
  have h3 : |tent ξ₀ r ξ - tent ξ₀ r ζ| ≤ (‖ξ - ζ‖ / r) ^ γ := by
    rcases le_total (‖ξ - ζ‖ / r) 1 with h | h
    · have := Real.rpow_le_rpow_of_exponent_ge' ht h hγ.le hγ1
      rw [Real.rpow_one] at this
      exact h1.trans this
    · exact h2.trans (Real.one_le_rpow h hγ.le)
  have hb : 0 < e ^ b := Real.rpow_pos_of_pos he b
  have h4 : ‖ξ - ζ‖ / r ≤ e ^ (-b) * D := by
    rw [Real.rpow_neg he.le, div_le_iff₀ hr]
    have k : C ≤ (e ^ b)⁻¹ * r := by
      rw [le_div_iff₀ hC] at heb
      rw [inv_mul_eq_div, le_div_iff₀ hb]
      linarith
    calc ‖ξ - ζ‖ ≤ C * D := hd
      _ ≤ (e ^ b)⁻¹ * r * D := by gcongr
      _ = _ := by ring
  have h5 : (‖ξ - ζ‖ / r) ^ γ ≤ e ^ (-(b * γ)) * D ^ γ := by
    refine (Real.rpow_le_rpow ht h4 hγ.le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg he.le _) hD, ← Real.rpow_mul he.le, neg_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg hα]
  calc α * _ ≤ α * (e ^ (-(b * γ)) * D ^ γ) := by gcongr; exact h3.trans h5
    _ = _ := by ring

/-- The integral of the fraction `α φ_ℓ`. -/
lemma Params.IsStdPair.integral_tent_ge {P : Params} {ℓ : StdPair} (h : P.IsStdPair ℓ)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {ξ₀ : E2} {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball ξ₀ r ⊆ ℓ.D) {α : ℝ} (hα : 0 ≤ α) :
    α * (r ^ 2 / (16 * P.δ ^ 2)) ≤ ∫ ξ, α * tent ξ₀ r ξ ∂ℓ.chartMeas := by
  have : IsFiniteMeasure ℓ.chartMeas := ⟨by
    rw [h.chartMeas_univ]; exact ENNReal.one_lt_top⟩
  have h0 : ∀ ξ, 0 ≤ α * tent ξ₀ r ξ := fun ξ => mul_nonneg hα (tent_nonneg ξ)
  have hi : Integrable (fun ξ => α * tent ξ₀ r ξ) ℓ.chartMeas := by
    refine Integrable.of_bound (continuous_tent.const_mul α).aestronglyMeasurable α ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ξ)]
    exact mul_le_of_le_one_right hα (tent_le_one hr ξ)
  have k := h.lintegral_tent_ge hδ hr hb hα
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)] at k
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0)).1 k

/-- The weight of the pairs with a regular point in a good cell. -/
lemma weight_ge {μ ν f S : ℝ≥0∞} {c m : ℝ} (hc : 0 < c) (hμ : μ ≠ ∞) (hm : ENNReal.ofReal m ≤ μ)
    (h1 : ENNReal.ofReal c * μ ≤ f) (h2 : f ≤ ν + S) (h3 : ν ≤ ENNReal.ofReal (c / 4) * μ) :
    ENNReal.ofReal (c / 2 * m) ≤ S := by
  have h4 : ENNReal.ofReal (c / 4) * μ + ENNReal.ofReal (c / 2) * μ ≤
      ENNReal.ofReal (c / 4) * μ + S := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans ?_ (h1.trans (h2.trans (add_le_add h3 le_rfl)))
    gcongr
    linarith
  have h5 := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)).1 h4
  refine le_trans ?_ h5
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- The partner map on a disc (Paper `lem:partner-map`, as it is used in Paper `prop:first`). -/
lemma chartMeas_partner_le {T : Table} {P : Params} {ηv Cv : ℝ} (hCv : 1 ≤ Cv)
    (hpm : ∀ ℓ ℓ' : StdPair, T.IsPair P ℓ → T.IsPair P ℓ' →
      ∀ (S : Set E2) (V : E2 → E2) (u : E2 → ℝ) (M m : ℝ), S ⊆ ℓ.D →
      (∀ ξ ∈ S, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) (V ξ) (u ξ)) →
      (∀ ξ ∈ S, ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ ηv) →
      (∀ ξ ∈ S, ∀ ζ ∈ S, ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ ηv) →
      (∀ ξ ∈ S, ℓ.ρ ξ ≤ M) → 0 < m → (∀ ξ ∈ ℓ'.D, m ≤ ℓ'.ρ ξ) → ∀ A : Set E2,
      ℓ.chartMeas {ξ ∈ S | V ξ ∈ A} ≤ ENNReal.ofReal (Cv * (M / m)) * ℓ'.chartMeas A)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {Cf : ℝ}
    (hCf : ∀ ℓ : StdPair, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ Cf * ‖ξ - ξ'‖) (hCf0 : 0 < Cf)
    {ℓ ℓ' : StdPair} (h : T.IsPair P ℓ) (h' : T.IsPair P ℓ') {ξ₀ : E2} {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (hρv : Cf * (2 * ρ₀) ≤ ηv) (hb : Metric.ball ξ₀ ρ₀ ⊆ ℓ.D) {v : Fin 3 → ℤ} {V : E2 → E2}
    {u : E2 → ℝ} (hpart : ∀ ξ ∈ ℓ.D, ‖ξ - ξ₀‖ < ρ₀ →
      T.IsPartner P.sf ℓ'.toStdGraph (tshift v (T.xf P.sf ℓ.toStdGraph ξ)) (V ξ) (u ξ) ∧
        ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ ηv) (A : Set E2) :
    ℓ.chartMeas {ξ | ‖ξ - ξ₀‖ < ρ₀ ∧ V ξ ∈ A} ≤
      ENNReal.ofReal (Cv * (4 * P.δ ^ 2 / ρ₀ ^ 2)) * ℓ'.chartMeas A := by
  have hδ0 := P.δ_pos
  have hπ := Real.pi_pos
  have hsub : ∀ ξ, ‖ξ - ξ₀‖ < ρ₀ → ξ ∈ ℓ.D := fun ξ hξ => hb (by
    rwa [Metric.mem_ball, dist_eq_norm])
  have k := hpm (ℓ.shift v) ℓ' h.shift h' {ξ | ‖ξ - ξ₀‖ < ρ₀} V u (2 / (Real.pi * ρ₀ ^ 2))
    (2 * Real.pi * P.δ ^ 2)⁻¹ (fun ξ hξ => hsub ξ hξ)
    (fun ξ hξ => by
      rw [show T.xf P.sf (ℓ.shift v).toStdGraph ξ = _ from Table.xf_shift _ ℓ.toStdGraph ξ]
      exact (hpart ξ (hsub ξ hξ) hξ).1)
    (fun ξ hξ => (hpart ξ (hsub ξ hξ) hξ).2)
    (fun ξ hξ ζ hζ => by
      refine (hCf _ h.shift ξ (hsub ξ hξ) ζ (hsub ζ hζ)).trans (le_trans ?_ hρv)
      have h1 : ‖ξ - ξ₀‖ < ρ₀ := hξ
      have h2 : ‖ζ - ξ₀‖ < ρ₀ := hζ
      rw [norm_sub_rev] at h2
      gcongr
      linarith [norm_sub_le_norm_sub_add_norm_sub ξ ξ₀ ζ])
    (fun ξ hξ => (h.std.density_bounds hδ).2 ξ₀ ρ₀ hρ hb ξ (hsub ξ hξ)) (by positivity)
    (h'.std.density_bounds hδ).1 A
  have e : Cv * (2 / (Real.pi * ρ₀ ^ 2) / (2 * Real.pi * P.δ ^ 2)⁻¹) =
      Cv * (4 * P.δ ^ 2 / ρ₀ ^ 2) := by
    field_simp
    ring
  rw [e] at k
  exact k

/-- `𝔠(2δ)^γ ≤ ln 2` for `δ` small. -/
lemma exists_delta_log (P : Params) : ∃ δ₀ > 0, ∀ d, 0 < d → d ≤ δ₀ →
    P.c * (2 * d) ^ P.γ ≤ Real.log 2 := by
  have hc := P.c_pos
  have hγ := P.γ_pos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2 / P.c) ^ P.γ⁻¹ / 2, by positivity, fun d hd h => ?_⟩
  have k : (2 * d) ^ P.γ ≤ Real.log 2 / P.c := by
    refine (Real.rpow_le_rpow (by positivity) (by linarith :
      2 * d ≤ (Real.log 2 / P.c) ^ P.γ⁻¹) hγ.le).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  rw [le_div_iff₀ hc] at k
  linarith

/-- The partners of the points of a disc about a regular point of a good cell, up to a translation
(proof of Paper `prop:first`). The hypothesis `hgr` is the conclusion of `grow`. -/
lemma partners_of_good {T : Table} {P : Params} (hT : T.Adm P) {Ch : ℝ} (hCh : 1 ≤ Ch)
    (hnt : ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma P.sf,
      (∀ w ∈ T.Sing P.sf (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
      ∃ i v, T.IsCol z i v (T.tau1 z) ∧
        ∀ z' ∈ T.Sigma P.sf, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
          T.IsCol z' i v (T.tau1 z') ∧
          c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫)
    {CG ρ₀ : ℝ} (hCG : 1 ≤ CG) (hρ : 0 < ρ₀) {N : ℕ} {σ H r₂ Cg η : ℝ} {τ : ℕ → ℝ}
    (hgr : ∀ (ℓh₁ ℓ₁ ℓh₂ ℓ₂ : StdPair) (ζ₁ ξ₁ ζ₂ ξ₂ : E2), T.IsPair P ℓh₁ → T.IsPair P ℓ₁ →
      T.IsPair P ℓh₂ → T.IsPair P ℓ₂ → T.StayClose P CG ρ₀ N ℓh₁ ℓ₁ ℓh₂ ℓ₂ ζ₁ ξ₁ ζ₂ ξ₂ →
      ∀ ξ ∈ ℓ₁.D, ‖ξ - ξ₁‖ ≤ ρ₀ → ∃ ξ' u,
        T.IsPartner P.sf ℓ₂.toStdGraph (T.xf P.sf ℓ₁.toStdGraph ξ) ξ' u ∧
        ‖ℓ₁.vel ξ - ℓ₂.vel ξ'‖ ≤ η ∧
        opN (T.Bf P.sf ℓ₁.toStdGraph ξ - Uop u (T.Bf P.sf ℓ₂.toStdGraph ξ')) ≤ η ∧
        ‖ℓ₁.vel ξ - ℓ₂.vel ξ'‖ ≤ Cg * P.rN CG ρ₀ N ∧
        ‖T.xf P.sf ℓ₁.toStdGraph ξ - T.xf P.sf ℓ₂.toStdGraph ξ'‖ ≤
          Cg * P.rN CG ρ₀ N ^ (1 - P.bet))
    (hτ : ∀ j, τ j = Ch * (2 * (CG * (ρ₀ * P.νe P.a ^ j + P.rN CG ρ₀ N ^ (1 - P.bet))) +
      P.rN CG ρ₀ N ^ (2 * P.bet)))
    (hr₂ : r₂ = CG * P.rN CG ρ₀ N ^ (1 - P.bet)) {z : E3 × E3} (hz : z ∈ T.goodSet P.sf N σ τ)
    {ℓh ℓ ℓh' ℓ' : StdPair} {ζ₁ ξ₁ ζ₂ ξ₂ : E2} {v v' : Fin 3 → ℤ}
    (hℓ : T.IsPair P ℓ) (hℓ' : T.IsPair P ℓ')
    (h₁ : T.RegPt P N (CG * ρ₀) r₂ H ℓh ℓ ζ₁ ξ₁) (h₂ : T.RegPt P N (CG * ρ₀) r₂ H ℓh' ℓ' ζ₂ ξ₂)
    (c₁ : tshift v (T.xf P.sf ℓ.toStdGraph ξ₁) ∈ T.RegB P.sf N ∧ ∀ j ≤ N,
      ‖T.Fbinv P.sf j (tshift v (T.xf P.sf ℓ.toStdGraph ξ₁)) - T.Fbinv P.sf j z‖ ≤
        P.rN CG ρ₀ N / 2)
    (c₂ : tshift v' (T.xf P.sf ℓ'.toStdGraph ξ₂) ∈ T.RegB P.sf N ∧ ∀ j ≤ N,
      ‖T.Fbinv P.sf j (tshift v' (T.xf P.sf ℓ'.toStdGraph ξ₂)) - T.Fbinv P.sf j z‖ ≤
        P.rN CG ρ₀ N / 2) {ξ : E2} (hξ : ξ ∈ ℓ.D) (hξρ : ‖ξ - ξ₁‖ ≤ ρ₀) :
    ∃ ξ' u, T.IsPartner P.sf ℓ'.toStdGraph (tshift (v - v') (T.xf P.sf ℓ.toStdGraph ξ)) ξ' u ∧
      ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ η ∧ T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ ξ' u ≤ η ∧
      ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ Cg * P.rN CG ρ₀ N ∧
      ‖tshift (v - v') (T.xf P.sf ℓ.toStdGraph ξ) - T.xf P.sf ℓ'.toStdGraph ξ'‖ ≤
        Cg * P.rN CG ρ₀ N ^ (1 - P.bet) := by
  have ex : ∀ ξ, T.xf P.sf (ℓ.shift v).toStdGraph ξ = tshift v (T.xf P.sf ℓ.toStdGraph ξ) :=
    fun ξ => Table.xf_shift _ ℓ.toStdGraph ξ
  have ex' : ∀ ξ, T.xf P.sf (ℓ'.shift v').toStdGraph ξ =
      tshift v' (T.xf P.sf ℓ'.toStdGraph ξ) := fun ξ => Table.xf_shift _ ℓ'.toStdGraph ξ
  rw [← ex] at c₁
  rw [← ex'] at c₂
  have hclose := Table.stayClose_of_good hT hCh hnt hCG hρ hτ hr₂ hz h₁.shift h₂.shift c₁ c₂
  obtain ⟨ξ', u, k1, k2, k3, k4, k5⟩ := hgr _ _ _ _ _ _ _ _ h₁.pair.shift hℓ.shift
    h₂.pair.shift hℓ'.shift hclose ξ hξ hξρ
  refine ⟨ξ', u, Table.IsPartner.of_shift (W := ℓ.toStdGraph) (W' := ℓ'.toStdGraph) k1, k2, ?_,
    k4, ?_⟩
  · rw [show T.Bf P.sf (ℓ.shift v).toStdGraph ξ = _ from Table.Bf_shift _ ℓ.toStdGraph ξ,
      show T.Bf P.sf (ℓ'.shift v').toStdGraph ξ' = _ from
        Table.Bf_shift _ ℓ'.toStdGraph ξ'] at k3
    exact k3
  · rw [ex, ex'] at k5
    refine le_trans (le_of_eq ?_) k5
    rw [← norm_tshift_sub v', tshift_tshift, sub_add_cancel]

/-- `first_encounter`, with two more properties of the functions `𝔮_j`: the Hölder bound for the
distance of the positions, and `𝔮_j ≤ M_j e^{-2β} dist(ξ,∂D)`. The last property is that each couple
is an initial coupling (Paper `def:initial`); the pairs of the first family are translated by `v_j`. -/
theorem first_encounter_pos (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ B cE : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B → 0 < cE → cE ≤ 1 →
    ∃ K₀ ≥ 1, ∀ η > 0, ∃ e₀ > 0, ∀ e, 0 < e → e ≤ e₀ → ∃ ε' > 0, ∀ ε, 0 < ε → ε ≤ ε' →
    T.Equi P w B cE ε → ∃ (nη : ℕ) (mη : ℝ), 0 < mη ∧ ∀ 𝒜 𝒜' : ℕ → Coll,
      T.Evolution P w k₀ C₀ 𝒜 → T.Evolution P w k₀ C₀ 𝒜' →
      P.IsStdFamily w B (𝒜 0) → P.IsStdFamily w B (𝒜' 0) → ∀ n ≥ nη,
      ∃ K : Coupling T P η (1 / 2) (𝒜 n) (𝒜' n), ENNReal.ofReal mη ≤ K.mass ∧
        (∀ j ξ, K.q j ξ ≤ 1 / 2) ∧ ∀ j, (∃ ξ, 0 < K.q j ξ) →
        (((𝒜 n).pair (K.i j)).bdry ≤ K₀ * P.δ⁻¹ ∧ ((𝒜' n).pair (K.i' j)).bdry ≤ K₀ * P.δ⁻¹) ∧
        (∃ M, (∀ ξ, K.q j ξ ≤ M) ∧ M ≤ K₀ * ∫ ξ, K.q j ξ ∂((𝒜 n).pair (K.i j)).chartMeas ∧
          ∀ ξ ∈ ((𝒜 n).pair (K.i j)).D, ∀ ζ ∈ ((𝒜 n).pair (K.i j)).D, |K.q j ξ - K.q j ζ| ≤
            e ^ (-(2 * P.bet * P.γ)) * M * ‖T.xf P.sf ((𝒜 n).pair (K.i j)).toStdGraph ξ -
              T.xf P.sf ((𝒜 n).pair (K.i j)).toStdGraph ζ‖ ^ P.γ ∧
            |K.q j ξ - K.q j ζ| ≤ e ^ (-(2 * P.bet * P.γ)) * M *
              ‖((𝒜 n).pair (K.i j)).pos ξ - ((𝒜 n).pair (K.i j)).pos ζ‖ ^ P.γ) ∧
        (∃ M, (∀ ξ, K.q j ξ ≤ M) ∧ M ≤ K₀ * ∫ ξ, K.q j ξ ∂((𝒜 n).pair (K.i j)).chartMeas ∧
          ∀ ξ ∈ ((𝒜 n).pair (K.i j)).D, K.q j ξ ≤
            M * ((e ^ (2 * P.bet))⁻¹ * Metric.infDist ξ ((𝒜 n).pair (K.i j)).Dᶜ)) ∧
        (∀ ξ ∈ ((𝒜 n).pair (K.i j)).D, 0 < K.q j ξ →
          ‖((𝒜 n).pair (K.i j)).vel ξ - ((𝒜' n).pair (K.i' j)).vel (K.V j ξ)‖ ≤ e ∧
          ‖tshift (K.v j) (T.xf P.sf ((𝒜 n).pair (K.i j)).toStdGraph ξ) -
            T.xf P.sf ((𝒜' n).pair (K.i' j)).toStdGraph (K.V j ξ)‖ ≤ e ^ (2 * P.bet)) ∧
        (∀ A : Set E2, MeasurableSet A →
          ((𝒜 n).pair (K.i j)).chartMeas {ξ | 0 < K.q j ξ ∧ K.V j ξ ∈ A} ≤
            ENNReal.ofReal K₀ * ((𝒜' n).pair (K.i' j)).chartMeas A) ∧
        T.IsInitialCoupling P K₀ η e (((𝒜 n).pair (K.i j)).shift (K.v j)) ((𝒜' n).pair (K.i' j))
          (K.q j) (K.V j) (K.u j) := by
  obtain ⟨δ₁, hδ₁, hgrow⟩ := grow T P₀
  obtain ⟨δ₂, hδ₂, hδlog⟩ := exists_delta_log P₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT w k₀ C₀ B cE hk₀ hC₀ hB hcE hcE1 => ?_⟩
  have hlog : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2 := by
    rw [hP.2.2.2.2.1, hP.2.2.2.2.2]
    exact hδlog _ P.δ_pos (hδ.trans (min_le_right _ _))
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have hδ0 := P.δ_pos
  have hB0 : 0 < B := by linarith
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  have hβ := P.bet_pos
  have hγ := P.γ_pos
  -- the constants
  obtain ⟨CG, Cg, ρ₁, hCG, hCg, hρ₁, hgr⟩ := hgrow P hP (hδ.trans (min_le_left _ _)) hT
  obtain ⟨ηv, eηv⟩ : ∃ ηv, ηv = T.etaV P := ⟨_, rfl⟩
  have hηv : 0 < ηv := eηv ▸ T.etaV_pos P
  obtain ⟨Cv, hCv, hpm⟩ := T.partner_map_etaV P
  rw [← eηv] at hpm
  obtain ⟨Cf, hCf, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  obtain ⟨Cs, hCs, hgood⟩ := Table.exists_goodSet hF
  obtain ⟨Ch, hCh, hnt⟩ : ∃ Ch, 1 ≤ Ch ∧ ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma P.sf,
      (∀ w ∈ T.Sing P.sf (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
      ∃ i v, T.IsCol z i v (T.tau1 z) ∧
        ∀ z' ∈ T.Sigma P.sf, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
          T.IsCol z' i v (T.tau1 z') ∧
          c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫ := by
    obtain ⟨Ch, -, h⟩ := Table.near_tangency hF hg P.sf_pos P.sf_lt_τmin
    refine ⟨max Ch 1, le_max_right _ _, fun a c ha hc z hz hw => h a c ha hc z hz fun w hwS => ?_⟩
    refine le_trans ?_ (hw w hwS)
    gcongr
    exact le_max_left _ _
  have hCh0 : 0 < Ch := by linarith
  have hCG0 : 0 < CG := by linarith
  have hCf0 : 0 < Cf := by linarith
  have h1ν : 0 < (1 - P.νe P.a)⁻¹ := inv_pos.2 (sub_pos.2 hν1)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * P.δ⁻¹ * B :=
    ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; have := Real.pi_pos; positivity
  -- the choice of `ρ₀`
  obtain ⟨ρ₀, hρ0, hρ1, hρ2, hρ3, hρ4⟩ : ∃ ρ₀ > 0, ρ₀ ≤ ρ₁ ∧ 2 * Cf * ρ₀ ≤ ηv ∧
      K₁ * CG * ρ₀ ≤ cE / 64 ∧ Cs * Ch * 2 * CG * (1 - P.νe P.a)⁻¹ * ρ₀ ≤ 1 / 8 := by
    have key : ∀ a b : ℝ, 0 < b → ∀ᶠ x in 𝓝[>] (0 : ℝ), a * x ≤ b := fun a b hb => by
      have : Tendsto (fun x => a * x) (𝓝[>] 0) (𝓝 (a * 0)) :=
        ((continuous_const_mul a).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at this
      exact this.eventually_le_const hb
    obtain ⟨x, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ((((key 1 ρ₁ hρ₁).and (key (2 * Cf) ηv hηv)).and
      (key (K₁ * CG) (cE / 64) (by positivity))).and
      (key (Cs * Ch * 2 * CG * (1 - P.νe P.a)⁻¹) (1 / 8) (by norm_num))).and
      self_mem_nhdsWithin |>.exists
    exact ⟨x, h5, by linarith, h2, h3, h4⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max 1 (Cv * (4 * P.δ ^ 2 / ρ₀ ^ 2)) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := hκ ▸ le_max_left _ _
  obtain ⟨H, hH⟩ : ∃ H, H = 32 * B / cE * P.δ⁻¹ := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 32 * B / cE + κ + 16 * P.δ ^ 2 / ρ₀ ^ 2 := ⟨_, rfl⟩
  have hK₀a : 0 < 32 * B / cE := by positivity
  have hK₀b : 0 < 16 * P.δ ^ 2 / ρ₀ ^ 2 := by positivity
  refine ⟨K₀, by linarith, fun η hη => ?_⟩
  have hρC : 0 < ρ₀ / Cf := by positivity
  refine ⟨(ρ₀ / Cf) ^ (2 * P.bet)⁻¹, Real.rpow_pos_of_pos hρC _, fun e he hee => ?_⟩
  have heb : e ^ (2 * P.bet) ≤ ρ₀ / Cf := by
    refine (Real.rpow_le_rpow he.le hee (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hρC.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  -- the choice of `N`
  obtain ⟨Nη, hNη⟩ := hgr ρ₀ hρ0 hρ1 (min η ηv) (lt_min hη hηv)
  obtain ⟨N, hN, hN1, hN2, hN3, hN4⟩ := ((eventually_ge_atTop Nη).and
    (P.eventually_rN hCG0 hρ0 Cg (2 * CG * (Cs * Ch)) (Cs * Ch) he
      (Real.rpow_pos_of_pos he (2 * P.bet)) (by norm_num : (0 : ℝ) < 1 / 8))).exists
  have hr := P.rN_pos hCG0 hρ0 N
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = CG * P.rN CG ρ₀ N ^ (1 - P.bet) := ⟨_, rfl⟩
  have hr₂0 : 0 < r₂ := by rw [hr₂]; have := Real.rpow_pos_of_pos hr (1 - P.bet); positivity
  have hr₂1 : r₂ ≤ CG * ρ₀ := by rw [hr₂]; gcongr
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ j, τ j =
      Ch * (2 * (CG * (ρ₀ * P.νe P.a ^ j + P.rN CG ρ₀ N ^ (1 - P.bet))) +
        P.rN CG ρ₀ N ^ (2 * P.bet)) := ⟨_, fun _ => rfl⟩
  have hτsum : Cs * ∑ j ∈ Finset.Icc 1 N, τ j ≤ 1 / 4 := by
    have e1 : Cs * ∑ j ∈ Finset.Icc 1 N, τ j =
        Cs * Ch * 2 * CG * ρ₀ * ∑ j ∈ Finset.Icc 1 N, P.νe P.a ^ j +
        N * (2 * CG * (Cs * Ch) * P.rN CG ρ₀ N ^ (1 - P.bet) +
          Cs * Ch * P.rN CG ρ₀ N ^ (2 * P.bet)) := by
      have e2 : ∀ j ∈ Finset.Icc 1 N, τ j = Ch * 2 * CG * ρ₀ * P.νe P.a ^ j +
          (2 * CG * Ch * P.rN CG ρ₀ N ^ (1 - P.bet) + Ch * P.rN CG ρ₀ N ^ (2 * P.bet)) :=
        fun j _ => by rw [hτ]; ring
      rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have e3 : Cs * Ch * 2 * CG * ρ₀ * ∑ j ∈ Finset.Icc 1 N, P.νe P.a ^ j ≤
        Cs * Ch * 2 * CG * ρ₀ * (1 - P.νe P.a)⁻¹ := by gcongr; exact sum_pow_le hν hν1 N
    rw [e1]
    linarith [mul_right_comm (Cs * Ch * 2 * CG) ρ₀ (1 - P.νe P.a)⁻¹]
  have hτ0 : ∀ j ∈ Finset.Icc 1 N, 0 < τ j := fun j _ => by
    rw [hτ]
    have := Real.rpow_pos_of_pos hr (1 - P.bet)
    have := Real.rpow_pos_of_pos hr (2 * P.bet)
    positivity
  obtain ⟨σ, hσ, hG⟩ := hgood _ _ hg P.sf_pos P.sf_lt_τmin N τ hτ0 hτsum
  obtain ⟨ε', hε', hcont⟩ := Table.exists_eps_Fbinv hF hg P.sf_pos P.sf_lt_τmin N hσ (half_pos hr)
  refine ⟨ε', hε', fun ε _ hεε' hEqui => ?_⟩
  obtain ⟨𝒬, nE, -, hQcov, hQdisj, hQ, hQE⟩ := hEqui
  have hprob := Table.isProbabilityMeasure_muFlat (s := P.sf) hg P.sf_lt_τmin hF
  classical
  obtain ⟨mQ, hmQ, hmQle⟩ := exists_pos_le_of_finset
    (𝒬.filter fun Q => T.muFlat P.sf Q ≠ 0) (fun Q => (T.muFlat P.sf Q).toReal)
    fun Q hQ' => ENNReal.toReal_pos (Finset.mem_filter.1 hQ').2 (measure_ne_top _ _)
  refine ⟨nE + N + k₀, cE / 2 * mQ * ρ₀ ^ 2 / (32 * κ * P.δ ^ 2), by positivity, ?_⟩
  intro 𝒜 𝒜' hE hE' hS hS' n hn
  -- the two families
  have hstd : ∀ {𝒜 : ℕ → Coll}, T.Evolution P w k₀ C₀ 𝒜 → P.IsStdFamily w B (𝒜 0) →
      ∀ m, k₀ ≤ m → P.IsStdFamily w B (𝒜 m) := fun hE hS _ hm =>
    hE.isStdFamily hk₀ hC₀ hB hS hm
  have hcell : ∀ {𝒜 : ℕ → Coll}, T.Evolution P w k₀ C₀ 𝒜 → P.IsStdFamily w B (𝒜 0) →
      ∀ Q ∈ 𝒬, ENNReal.ofReal cE * T.muFlat P.sf Q ≤ T.flatMeasColl P.sf (𝒜 n) Q :=
    fun {𝒜} hE hS Q hQ' => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + nE := ⟨n - nE, by omega⟩
      rw [hE.meas_add hT m nE]
      exact hQE _ (hstd hE hS m (by omega)) (hE.pairs m) Q hQ'
  have hirr : ∀ {𝒜 : ℕ → Coll}, T.Evolution P w k₀ C₀ 𝒜 → P.IsStdFamily w B (𝒜 0) →
      ∃ ν : Measure (E3 × E3), ν univ ≤ ENNReal.ofReal (cE / 16) ∧
        ∀ Q, MeasurableSet Q → Q ⊆ T.RegB P.sf N → T.flatMeasColl P.sf (𝒜 n) Q ≤
          ν Q + ∑' j : T.regIdx P N (CG * ρ₀) r₂ H (𝒜 n) Q, ENNReal.ofReal ((𝒜 n).p j) :=
    fun {𝒜} hE hS => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      obtain ⟨π, hπ, hsplit, -⟩ := hE.split m N
      obtain ⟨ν, h1, h2⟩ := Table.exists_irregular hT (hE.pairs m) (hE.pairs (m + N)) hπ hsplit
        (hstd hE hS m (by omega)) (hstd hE hS (m + N) (by omega)) (mul_pos hCG0 hρ0) hr₂0 hH0 hK₁
      refine ⟨ν, h1.trans ?_, h2⟩
      have e1 : P.δ⁻¹ * B / H = cE / 32 := by rw [hH]; field_simp
      have e2 : K₁ * r₂ ≤ K₁ * (CG * ρ₀) := by gcongr
      rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [mul_assoc K₁ CG ρ₀]
  obtain ⟨ν, hν₁, hνQ⟩ := hirr hE hS
  obtain ⟨ν', hν₁', hνQ'⟩ := hirr hE' hS'
  -- the good cell
  obtain ⟨Q, hQ𝒬, ⟨z, hzQ, hzG⟩, hQ0, hνle⟩ := exists_cell (μ := T.muFlat P.sf) (ν := ν + ν')
    (fun Q h => (hQ Q h).1) hQdisj (G := T.goodSet P.sf N σ τ)
    (fun x hx => hQcov ▸ hx.1) hG hcE (by
      rw [add_apply]
      refine (add_le_add hν₁ hν₁').trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring)
  rw [add_apply] at hνle
  obtain ⟨hQm, hQp, hQd⟩ := hQ Q hQ𝒬
  have hQS : Q ⊆ T.Sigma P.sf := fun x hx => hQcov ▸ mem_iUnion₂.2 ⟨Q, hQ𝒬, hx⟩
  have hnear : ∀ x ∈ Q, ∃ v, tshift v x ∈ T.RegB P.sf N ∧ ∀ j ≤ N,
      ‖T.Fbinv P.sf j (tshift v x) - T.Fbinv P.sf j z‖ ≤ P.rN CG ρ₀ N / 2 := fun x hx => by
    obtain ⟨v, hv⟩ := hQd x hx z hzQ
    exact ⟨v, hcont z hzG.1 hzG.2.1 _ (hg.sigma_tshift P.sf_lt_τmin (hQS hx)) (hv.trans hεε')⟩
  have hQR : Q ⊆ T.RegB P.sf N := fun x hx => by
    obtain ⟨v, hv, -⟩ := hnear x hx
    exact (Table.reg_tshift hF hg P.sf_pos P.sf_lt_τmin (n := (N : ℤ)) (hQS hx)).1 hv
  have hmμ : ENNReal.ofReal mQ ≤ T.muFlat P.sf Q :=
    ENNReal.ofReal_le_of_le_toReal (hmQle Q (Finset.mem_filter.2 ⟨hQ𝒬, hQ0⟩))
  have hL := weight_ge hcE (measure_ne_top _ _) hmμ (hcell hE hS Q hQ𝒬) (hνQ Q hQm hQR)
    ((le_add_of_nonneg_right zero_le).trans hνle)
  have hL' := weight_ge hcE (measure_ne_top _ _) hmμ (hcell hE' hS' Q hQ𝒬) (hνQ' Q hQm hQR)
    ((le_add_of_nonneg_left zero_le).trans hνle)
  -- the points `x_ℓ`
  have hpt : ∀ (𝒢 : Coll) (i : 𝒢.ι), ∃ d : StdPair × E2 × E2 × (Fin 3 → ℤ),
      i ∈ T.regIdx P N (CG * ρ₀) r₂ H 𝒢 Q →
      T.RegPt P N (CG * ρ₀) r₂ H d.1 (𝒢.pair i) d.2.1 d.2.2.1 ∧
      tshift d.2.2.2 (T.xf P.sf (𝒢.pair i).toStdGraph d.2.2.1) ∈ T.RegB P.sf N ∧ ∀ j ≤ N,
        ‖T.Fbinv P.sf j (tshift d.2.2.2 (T.xf P.sf (𝒢.pair i).toStdGraph d.2.2.1)) -
          T.Fbinv P.sf j z‖ ≤ P.rN CG ρ₀ N / 2 := fun 𝒢 i => by
    by_cases hi : i ∈ T.regIdx P N (CG * ρ₀) r₂ H 𝒢 Q
    · obtain ⟨ℓh, ζ, ξ, h1, h2⟩ := hi
      obtain ⟨v, h3⟩ := hnear _ h2
      exact ⟨(ℓh, ζ, ξ, v), fun _ => ⟨h1, h3⟩⟩
    · exact ⟨(𝒢.pair i, 0, 0, 0), fun h => absurd h hi⟩
  choose d hd using hpt
  -- the partners
  have hpart : ∀ (i : (𝒜 n).ι) (i' : (𝒜' n).ι) (ξ : E2), ∃ y : E2 × ℝ,
      i ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜 n) Q → i' ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜' n) Q →
      ξ ∈ ((𝒜 n).pair i).D → ‖ξ - (d _ i).2.2.1‖ < ρ₀ →
      T.IsPartner P.sf ((𝒜' n).pair i').toStdGraph
        (tshift ((d _ i).2.2.2 - (d _ i').2.2.2) (T.xf P.sf ((𝒜 n).pair i).toStdGraph ξ)) y.1 y.2 ∧
      ‖((𝒜 n).pair i).vel ξ - ((𝒜' n).pair i').vel y.1‖ ≤ min η ηv ∧
      T.gapB P ((𝒜 n).pair i).toStdGraph ((𝒜' n).pair i').toStdGraph ξ y.1 y.2 ≤ min η ηv ∧
      ‖((𝒜 n).pair i).vel ξ - ((𝒜' n).pair i').vel y.1‖ ≤ e ∧
      ‖tshift ((d _ i).2.2.2 - (d _ i').2.2.2) (T.xf P.sf ((𝒜 n).pair i).toStdGraph ξ) -
        T.xf P.sf ((𝒜' n).pair i').toStdGraph y.1‖ ≤ e ^ (2 * P.bet) := fun i i' ξ => by
    by_cases hi : i ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜 n) Q ∧
        i' ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜' n) Q ∧ ξ ∈ ((𝒜 n).pair i).D ∧
        ‖ξ - (d _ i).2.2.1‖ < ρ₀
    · obtain ⟨hi1, hi2, hξ, hξρ⟩ := hi
      obtain ⟨a1, a2⟩ := hd _ i hi1
      obtain ⟨b1, b2⟩ := hd _ i' hi2
      obtain ⟨ξ', u, c1, c2, c3, c4, c5⟩ := partners_of_good hT hCh hnt hCG hρ0 (hNη N hN) hτ hr₂
        hzG (hE.pairs n i) (hE'.pairs n i') a1 b1 a2 b2 hξ hξρ.le
      exact ⟨(ξ', u), fun _ _ _ _ => ⟨c1, c2, c3, c4.trans hN1, c5.trans hN2⟩⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hi⟩
  choose y hy using hpart
  have hballD : ∀ i ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜 n) Q,
      Metric.ball (d _ i).2.2.1 ρ₀ ⊆ ((𝒜 n).pair i).D := fun i hi =>
    (Metric.ball_subset_ball (le_mul_of_one_le_left hρ0.le hCG)).trans (hd _ i hi).1.ball
  have hmap : ∀ i ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜 n) Q,
      ∀ i' ∈ T.regIdx P N (CG * ρ₀) r₂ H (𝒜' n) Q, ∀ A : Set E2, ((𝒜 n).pair i).chartMeas
      {ξ | ‖ξ - (d _ i).2.2.1‖ < ρ₀ ∧ (y i i' ξ).1 ∈ A} ≤
        ENNReal.ofReal κ * ((𝒜' n).pair i').chartMeas A := fun i hi i' hi' A => by
    refine (chartMeas_partner_le (u := fun ξ => (y i i' ξ).2) hCv
      (fun ℓ ℓ' h h' => hpm ℓ ℓ' hT h h') hlog
      (fun ℓ h ξ hξ ξ' hξ' => (hchart P ℓ rfl rfl rfl hT h ξ hξ ξ' hξ').2.2) hCf0
      (hE.pairs n i) (hE'.pairs n i') hρ0 (by linarith) (hballD i hi) (fun ξ hξ hξρ =>
        ⟨(hy i i' ξ hi hi' hξ hξρ).1,
          (hy i i' ξ hi hi' hξ hξρ).2.1.trans (min_le_right _ _)⟩) A).trans ?_
    gcongr
    rw [hκ]; exact le_max_right _ _
  -- the coupling
  obtain ⟨K, hKm, hKq, hKj⟩ := exists_coupling (η := η) hlog (hE.family n) (hE'.family n)
    (hE.pairs n) (fun i => (d _ i).2.2.1) (fun i i' => (d _ i).2.2.2 - (d _ i').2.2.2)
    (fun i i' ξ => (y i i' ξ).1) (fun i i' ξ => (y i i' ξ).2) hρ0 hκ1 (by positivity) hballD
    (fun i hi i' hi' ξ hξ hξρ => by
      obtain ⟨h1, h2, h3, -⟩ := hy i i' ξ hi hi' hξ hξρ
      exact ⟨h1, h2.trans (min_le_left _ _), h3.trans (min_le_left _ _)⟩) hmap hL hL'
  refine ⟨K, hKm, hKq, fun j hj => ?_⟩
  obtain ⟨hi, hi', eV, ev, α, hα, hq⟩ := hKj j hj
  have hHK : H ≤ K₀ * P.δ⁻¹ := by
    rw [hH, hK₀]
    have := inv_pos.2 hδ0
    gcongr
    linarith
  have hqpos : ∀ ξ, 0 < K.q j ξ → ‖ξ - (d _ (K.i j)).2.2.1‖ < ρ₀ := fun ξ h => by
    rw [hq] at h
    exact tent_pos hρ0 ((mul_pos_iff_of_pos_left hα).1 h)
  have hqα : ∀ ξ, K.q j ξ ≤ α := fun ξ => by
    rw [hq]; exact mul_le_of_le_one_right hα.le (tent_le_one hρ0 ξ)
  have hαm : α ≤ K₀ * ∫ ξ, K.q j ξ ∂((𝒜 n).pair (K.i j)).chartMeas := by
    rw [hq]
    have h1 := (hE.pairs n (K.i j)).std.integral_tent_ge hlog hρ0 (hballD _ hi) hα.le
    have h2 : 0 ≤ α * (ρ₀ ^ 2 / (16 * P.δ ^ 2)) := by positivity
    have h3 : 16 * P.δ ^ 2 / ρ₀ ^ 2 ≤ K₀ := by linarith
    calc α = 16 * P.δ ^ 2 / ρ₀ ^ 2 * (α * (ρ₀ ^ 2 / (16 * P.δ ^ 2))) := by field_simp
      _ ≤ _ := mul_le_mul h3 h1 h2 (by linarith)
  -- the center of the disc, where `𝔮_j` has its maximum
  have hctr : (d _ (K.i j)).2.2.1 ∈ ((𝒜 n).pair (K.i j)).D :=
    hballD _ hi (Metric.mem_ball_self hρ0)
  have hqctr : K.q j (d _ (K.i j)).2.2.1 = α := by rw [hq]; simp [tent]
  have hsup : sSup (K.q j '' ((𝒜 n).pair (K.i j)).D) = α :=
    IsGreatest.csSup_eq ⟨⟨_, hctr, hqctr⟩, by rintro _ ⟨ξ, -, rfl⟩; exact hqα ξ⟩
  suffices hmain : _ ∧ _ ∧ _ ∧ _ ∧ _ by
    obtain ⟨m1, m2, m3, m4, m5⟩ := hmain
    have ex := fun ξ => Table.xf_shift (v := K.v j) P.sf ((𝒜 n).pair (K.i j)).toStdGraph (T := T) ξ
    refine ⟨m1, ⟨α, hqα, hαm, m2⟩, m3, m4, m5, ⟨fun ξ _ => ⟨K.q_nonneg j ξ, K.q_le j ξ⟩,
      ⟨_, hctr, hqctr ▸ hα⟩, fun ξ hξ h => ?_, m1, hsup.trans_le hαm, fun ξ hξ ζ hζ => ?_,
      fun ξ hξ h => ?_, fun A hA => ?_, fun ξ hξ ζ hζ h h' => ?_⟩⟩
    · obtain ⟨p1, -, p3⟩ := K.partner j ξ hξ h
      refine ⟨(ex ξ).symm ▸ p1, le_trans (le_of_eq ?_) p3⟩
      unfold Table.gapB
      rw [show T.Bf P.sf (((𝒜 n).pair (K.i j)).shift (K.v j)).toStdGraph ξ = _ from
        Table.Bf_shift P.sf ((𝒜 n).pair (K.i j)).toStdGraph ξ]
    · have k := (m2 ξ hξ ζ hζ).1
      rw [← norm_tshift_sub (K.v j)] at k
      refine (k.trans (le_of_eq ?_))
      rw [← hsup]
      exact congrArg₂ (fun x y => _ * _ * ‖x - y‖ ^ P.γ) (ex ξ).symm (ex ζ).symm
    · obtain ⟨p1, p2⟩ := m4 ξ hξ h
      exact ⟨p1, (congrArg (fun x => ‖x - _‖) (ex ξ)).trans_le p2⟩
    · have hsub : {ξ ∈ ((𝒜 n).pair (K.i j)).D | 0 < K.q j ξ ∧ K.V j ξ ∈ A} ⊆
          {ξ | 0 < K.q j ξ ∧ K.V j ξ ∈ A} := fun ξ hξ => hξ.2
      exact (measure_mono hsub).trans (m5 A hA)
    · refine (congrArg₂ (fun x y => ‖x - y‖) (ex ξ) (ex ζ)).trans_le ?_
      rw [norm_tshift_sub]
      refine (hchart P _ rfl rfl rfl hT (hE.pairs n (K.i j)) ξ hξ ζ hζ).2.2.trans ?_
      have k1 := hqpos ξ h
      have k2 := hqpos ζ h'
      rw [norm_sub_rev] at k2
      have k3 : ‖ξ - ζ‖ ≤ 2 * ρ₀ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub ξ (d _ (K.i j)).2.2.1 ζ]
      rw [← eηv]
      refine (mul_le_mul_of_nonneg_left k3 hCf0.le).trans ?_
      linarith
  refine ⟨⟨(hd _ _ hi).1.bdry_le.trans hHK, (hd _ _ hi').1.bdry_le.trans hHK⟩,
    fun ξ hξ ζ hζ => ⟨?_, ?_⟩, ⟨α, hqα, hαm, fun ξ _ => ?_⟩, fun ξ hξ h => ?_,
    fun A _ => ?_⟩
  · rw [hq]
    refine tent_holder hρ0 hCf0 (norm_nonneg _) hα.le hγ (by linarith [P.γ_lt]) he heb ?_
    have h1 := (hchart P _ rfl rfl rfl hT (hE.pairs n (K.i j)) ξ hξ ζ hζ).2.1
    rwa [inv_mul_le_iff₀ hCf0] at h1
  · rw [hq]
    refine tent_holder hρ0 hCf0 (norm_nonneg _) hα.le hγ (by linarith [P.γ_lt]) he heb ?_
    exact (((𝒜 n).pair (K.i j)).norm_sub_le_norm_pos_sub ζ ξ).trans
      (le_mul_of_one_le_left (norm_nonneg _) hCf)
  · rw [hq]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    have hb0 := Real.rpow_pos_of_pos he (2 * P.bet)
    have hne : (((𝒜 n).pair (K.i j)).Dᶜ).Nonempty := by
      rw [nonempty_compl]
      intro h
      have := (hE.pairs n (K.i j)).std.isGen.graph.admissible.isBounded
      rw [h] at this
      exact NormedSpace.unbounded_univ ℝ E2 this
    have h1 : ρ₀ - ‖ξ - (d _ (K.i j)).2.2.1‖ ≤
        Metric.infDist ξ ((𝒜 n).pair (K.i j)).Dᶜ := by
      refine (Metric.le_infDist hne).2 fun y hy => ?_
      have h2 : ρ₀ ≤ ‖y - (d _ (K.i j)).2.2.1‖ := by
        by_contra hlt
        exact hy (hballD _ hi (mem_ball_iff_norm.2 (not_le.1 hlt)))
      have h3 := norm_sub_le_norm_sub_add_norm_sub y ξ (d _ (K.i j)).2.2.1
      rw [dist_comm, dist_eq_norm]
      linarith
    refine max_le (mul_nonneg (inv_pos.2 hb0).le Metric.infDist_nonneg) ?_
    have h4 : (ρ₀)⁻¹ ≤ (e ^ (2 * P.bet))⁻¹ :=
      inv_anti₀ hb0 (heb.trans (div_le_self hρ0.le hCf))
    calc 1 - ‖ξ - (d _ (K.i j)).2.2.1‖ / ρ₀ = ρ₀⁻¹ * (ρ₀ - ‖ξ - (d _ (K.i j)).2.2.1‖) := by
          field_simp
      _ ≤ ρ₀⁻¹ * Metric.infDist ξ ((𝒜 n).pair (K.i j)).Dᶜ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 Metric.infDist_nonneg
  · rw [eV, ev]
    exact (hy _ _ ξ hi hi' hξ (hqpos ξ h)).2.2.2
  · rw [eV]
    have hsub : {ξ | 0 < K.q j ξ ∧ (y (K.i j) (K.i' j) ξ).1 ∈ A} ⊆
        {ξ | ‖ξ - (d _ (K.i j)).2.2.1‖ < ρ₀ ∧ (y (K.i j) (K.i' j) ξ).1 ∈ A} :=
      fun ξ hξ => ⟨hqpos ξ hξ.1, hξ.2⟩
    refine (measure_mono hsub).trans ((hmap _ hi _ hi' A).trans ?_)
    gcongr
    linarith

/-- **Paper `prop:first`** Under `(c_E,ε)`-equidistribution, with `ε` small, two standard families
have, after `n ≥ n_η` collisions, an `η`-coupling of mass at least `m_η`. Each couple with `𝔮_j ≢ 0` is
an initial coupling (Paper `def:initial`) with constants `K₀`, `η`, `e` (Paper: `ē`), where `K₀` depends on
`c_E` but not on `η`, `e`, `ε`, nor on the partition and the time of `def:E`. The pairs of the first family
are translated by `v_j ∈ ℤ³`, since we work on the lift of the torus. -/
theorem first_encounter (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ B cE : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B → 0 < cE → cE ≤ 1 →
    ∃ K₀ ≥ 1, ∀ η > 0, ∃ e₀ > 0, ∀ e, 0 < e → e ≤ e₀ → ∃ ε' > 0, ∀ ε, 0 < ε → ε ≤ ε' →
    T.Equi P w B cE ε → ∃ (nη : ℕ) (mη : ℝ), 0 < mη ∧ ∀ 𝒜 𝒜' : ℕ → Coll,
      T.Evolution P w k₀ C₀ 𝒜 → T.Evolution P w k₀ C₀ 𝒜' →
      P.IsStdFamily w B (𝒜 0) → P.IsStdFamily w B (𝒜' 0) → ∀ n ≥ nη,
      ∃ K : Coupling T P η (1 / 2) (𝒜 n) (𝒜' n), ENNReal.ofReal mη ≤ K.mass ∧
        (∀ j ξ, K.q j ξ ≤ 1 / 2) ∧ ∀ j, (∃ ξ, 0 < K.q j ξ) →
        T.IsInitialCoupling P K₀ η e (((𝒜 n).pair (K.i j)).shift (K.v j)) ((𝒜' n).pair (K.i' j))
          (K.q j) (K.V j) (K.u j) := by
  obtain ⟨δ₀, hδ₀, h⟩ := first_encounter_pos T P₀
  refine ⟨δ₀, hδ₀, fun P hP hδ hT w k₀ C₀ B cE hk₀ hC₀ hB hcE hcE1 => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h P hP hδ hT w k₀ C₀ B cE hk₀ hC₀ hB hcE hcE1
  refine ⟨K₀, hK₀, fun η hη => ?_⟩
  obtain ⟨e₀, he₀, h⟩ := h η hη
  refine ⟨e₀, he₀, fun e he hee => ?_⟩
  obtain ⟨ε', hε', h⟩ := h e he hee
  refine ⟨ε', hε', fun ε hε hεε' hEqui => ?_⟩
  obtain ⟨nη, mη, hmη, h⟩ := h ε hε hεε' hEqui
  refine ⟨nη, mη, hmη, fun 𝒜 𝒜' hE hE' hS hS' n hn => ?_⟩
  obtain ⟨K, hKm, hKq, hK⟩ := h 𝒜 𝒜' hE hE' hS hS' n hn
  exact ⟨K, hKm, hKq, fun j hj => (hK j hj).2.2.2.2.2⟩

end Billiard3D
