module

public import Billiard3D.Persistence.Update
public import Billiard3D.Persistence.MismatchBack

/-!
# One collision of a coupling, with the gaps (Paper `lem:update`)

`update_hat` (`Update.lean`) together with the bounds of `lem:one-collision` for the gaps at
the points `𝓕_♭x` where the update is positive.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- After one collision the point `x = π_♭(𝔾(ξ))` of `ℓ` has the partner `𝓕_♭(π_♭(𝔾'(w)))`, which
is the point `ζ` of a descendant `ℓ''` of `ℓ'`, with the gaps of Paper `lem:one-collision`; `ξ'` is the
partner of `ξ` and `c` the lower bound of `cos φ`. The curvature at `𝓕_♭x` is `Bnext`. -/
def GapsAfter (T : Table) (P : Params) (C c : ℝ) (ℓ ℓ' : StdPair) (ξ ξ' : E2) (u : ℝ) (w : E2)
    (u₁ : ℝ) : Prop :=
  ∃ (ℓ'' : StdPair) (ζ : E2) (i : Fin T.k) (v : Fin 3 → ℤ)
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ))),
    T.IsPair P ℓ'' ∧ T.IsAncestor P 1 ℓ' ℓ'' ∧
    T.IsPartner P.sf ℓ''.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) ζ u₁ ∧
    T.xf P.sf ℓ''.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph w) ∧
    let e := ‖ℓ.vel ξ - ℓ'.vel ξ'‖
    let g := T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ ξ' u
    ‖T.xf P.sf ℓ''.toStdGraph ζ - T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph ξ')‖ ≤ C * (e / c) ∧
    ‖(T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)).2 - ℓ''.vel ζ‖ ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e +
      C * (g * e + (e / c) ^ (1 + P.γ) + e ^ 2 / c ^ 3) ∧
    opN (Bnext P.sf hk (T.Bf P.sf ℓ.toStdGraph ξ) - Uop u₁ (T.Bf P.sf ℓ''.toStdGraph ζ)) ≤
      (1 + 1 / 2 * P.τmin * P.a)⁻¹ * g + C * (e / c + (e / c) ^ P.γ)

/-- A good partner survives the collision, with the gaps of Paper `lem:one-collision`. -/
theorem exists_gapsAfter (T : Table) (c₀ : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ K, 1 ≤ K ∧ ∀ᶠ C : ℝ in atTop, ∀ P : Params,
    P.toTableConst = c₀ → P.a = a → P.b = b → P.Z = Z → P.γ = γ → T.Adm P → ∀ (ℓ ℓ' : StdPair), T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (c d : ℝ) (ξ ξ' : E2) (u : ℝ), 0 < c → c ≤ 1 → 0 < d → T.GoodPartner P C c d ℓ ℓ' ξ ξ' u →
    ∃ w u₁, T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) w u₁ ∧
      |u₁| ≤ K * (d / c) ∧ T.GapsAfter P K c ℓ ℓ' ξ ξ' u w u₁ := by
  obtain ⟨C₁, R₀, hC₁, hR₀, H1⟩ :=
    one_collision_pairs T c₀ ha hb hZ hγ
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop (8 * C₁), eventually_ge_atTop 1,
    eventually_ge_atTop (2 * C₁ / R₀)] with C g1 g2 g3 g4
  rintro P rfl rfl rfl rfl rfl hT ℓ ℓ' h h' c d ξ ξ' u hc hc1 hd hg
  obtain ⟨i, v, hk, hcx, hz, hcz, hdisc⟩ := hg.col
  have hgap := hg.gap_le
  have hCd := hg.small
  obtain ⟨hε, hdε, -, hsm⟩ := small_of_large hc hc1 hd hCd
  have hfar := hg.far'
  obtain ⟨ε, he⟩ : ∃ ε, ε = d / c := ⟨_, rfl⟩
  simp only [← he] at hε hdε hsm hfar hdisc ⊢
  have hR : 2 * C₁ * ε ≤ C ^ 2 * ε :=
    mul_le_mul_of_nonneg_right (by nlinarith [le_self_pow₀ g3 two_ne_zero]) hε.le
  have hCε : 0 < C₁ * ε := by positivity
  have hsub := Metric.ball_subset_ball (x := ξ') hR
  have hrad : C ^ 2 * ε ≤ P.δ := radius_le_of_ball_subset P.δ_pos.le fun ζ hζ =>
    mem_ball_zero_iff.2 (h'.std.isGen.graph.norm_lt (hfar hζ))
  have hRδ : 8 * C₁ * ε ≤ C ^ 2 * ε :=
    mul_le_mul_of_nonneg_right (by nlinarith [le_self_pow₀ g3 two_ne_zero]) hε.le
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hg.mem
  obtain ⟨hx, -, -⟩ := h.point_data hT hg.mem
  have hec : C₁ * (‖(T.xf P.sf ℓ.toStdGraph ξ).2 - ℓ'.vel ξ'‖ / c) ≤ C₁ * ε := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgap hc.le) hC₁0.le
  obtain ⟨ℓ'', ζ, u₁, hp'', hanc, -, hpart₁, hu₁, hdist, hgp, hgB⟩ := H1 P ℓ' rfl rfl
    rfl rfl rfl hT h' _ _ ξ' u c (2 * C₁ * ε) i v hk hz hx b1 b2 b3 b4
    hg.partner hc hcx hcz
    (((mul_le_mul_of_nonneg_left hgap hC₁0.le).trans
      (mul_le_mul_of_nonneg_right g1 hd.le)).trans hCd)
    (hec.trans_lt (by linarith)) (hsm hR₀ g4).2 (by linarith) (hsub.trans hfar)
    fun ζ hζ => hdisc ζ (hsub hζ)
  obtain ⟨s₁, -, hd'⟩ := id hanc
  obtain ⟨w, hw, -, hwx⟩ := hd' ζ hpart₁.mem
  change _ = T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph w) at hwx
  refine ⟨w, u₁, ⟨hw, hpart₁.abs_le, by rw [← hwx]; exact hpart₁.pos⟩, hu₁.trans hec,
    ℓ'', ζ, i, v, hk, hp'', hanc, hpart₁, hwx, hdist, hgp, hgB⟩

lemma GapsAfter.mono {T : Table} {P : Params} {C C' c : ℝ} {ℓ ℓ' : StdPair} {ξ ξ' : E2} {u : ℝ}
    {w : E2} {u₁ : ℝ} (h : T.GapsAfter P C c ℓ ℓ' ξ ξ' u w u₁) (hC : C ≤ C') (hc : 0 < c) :
    T.GapsAfter P C' c ℓ ℓ' ξ ξ' u w u₁ := by
  obtain ⟨ℓ'', ζ, i, v, hk, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have he : 0 ≤ ‖ℓ.vel ξ - ℓ'.vel ξ'‖ := norm_nonneg _
  have hg : 0 ≤ T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ ξ' u := opN_nonneg _
  refine ⟨ℓ'', ζ, i, v, hk, h1, h2, h3, h4, h5.trans ?_, h6.trans ?_, h7.trans ?_⟩
  all_goals try refine add_le_add le_rfl ?_
  all_goals exact mul_le_mul_of_nonneg_right hC (by positivity)

end Table

/-- **Paper `lem:update`** Let `q` be a fraction on `ℓ^♭` as in `def:update`, with gaps at most `e`,
`h`. Every point `𝓕_♭x` with `q₁(𝓕_♭x) > 0` has a partner in `𝓕_♭(ℓ'^♭)`, with the gaps of
`lem:one-collision` (`c = e^β`), the partner map `𝔳₁` is injective on these points, and `(𝔳₁)_*(q₁ (𝓕_♭)_*μ^♭_ℓ) ≤ (𝓕_♭)_* 𝔳_*(q μ^♭_ℓ)`. The inequality
is written in the chart of `ℓ'`, before the collision: `V₁` is a partner map after the collision,
read in `ℓ'`. -/
theorem update_coupling (T : Table) (P₀ : Params) : ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (ℓ ℓ' : StdPair), T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (q : E2 → ℝ) (V : E2 → E2) (u : E2 → ℝ) (e h H : ℝ), 0 < e → e ≤ 1 →
      C * e ^ (1 - 3 * P.bet) ≤ 1 → T.Part P ℓ ℓ' q V u e h H →
      (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ → ∃ w u₁, T.IsPartner₁ P.sf ℓ'.toStdGraph
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) w u₁ ∧ |u₁| ≤ C * e ^ (1 - P.bet) ∧
        T.GapsAfter P C₀ (e ^ P.bet) ℓ ℓ' ξ (V ξ) (u ξ) w u₁) ∧
      ∀ (V₁ : E2 → E2) (u₁ : E2 → ℝ), (∀ ξ ∈ ℓ.D, 0 < T.update P C e h H ℓ ℓ' q V u ξ →
        T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) (V₁ ξ) (u₁ ξ) ∧
          |u₁ ξ| ≤ C * e ^ (1 - P.bet)) →
      InjOn V₁ {ξ ∈ ℓ.D | 0 < T.update P C e h H ℓ ℓ' q V u ξ} ∧ ∀ A : Set E2, MeasurableSet A →
        ∫⁻ ξ in {ξ ∈ ℓ.D | V₁ ξ ∈ A},
            ENNReal.ofReal (T.update P C e h H ℓ ℓ' q V u ξ) ∂ℓ.chartMeas ≤
          ∫⁻ ξ in {ξ ∈ ℓ.D | V ξ ∈ A}, ENNReal.ofReal (q ξ) ∂ℓ.chartMeas := by
  obtain ⟨C₁, hC₁, h1⟩ := update_hat T P₀
  obtain ⟨K, hK, h2⟩ :=
    T.exists_gapsAfter P₀.toTableConst P₀.a_pos P₀.b_pos P₀.Z_pos P₀.γ_pos
  obtain ⟨C₂, h2⟩ := eventually_atTop.1 h2
  refine ⟨max C₁ (max K C₂), hC₁.trans (le_max_left _ _), fun C hC => ?_⟩
  have hKC : K ≤ max C₁ (max K C₂) := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨δ₀, hδ₀, h1⟩ := h1 C ((le_max_left _ _).trans hC)
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ ℓ' hℓ hℓ' q V u e h H he he1 hCe hp => ⟨fun ξ hξ h0 => ?_,
    fun V₁ u₁ hV₁ => ?_⟩⟩
  swap
  · have k := (h1 P hP hδ hT ℓ ℓ' hℓ hℓ' q V u e h H he he1 hCe hp).2 V₁ u₁ hV₁
    exact ⟨k.2.2.1, k.2.2.2.2⟩
  obtain ⟨b0, b1, b2, -⟩ := update_powers P he he1
  have hC0 : 0 ≤ C := (zero_le_one.trans (hK.trans hKC)).trans hC
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hP
  obtain ⟨w, u₁, k1, k2, k3⟩ := h2 C (((le_max_right _ _).trans (le_max_right _ _)).trans hC) P
    c1 c2 c3 c4 c5 hT ℓ ℓ' hℓ hℓ' (e ^ P.bet) e ξ (V ξ) (u ξ) b0 b1 he
    (hp.of_update_pos hC0 he hξ h0).1
  rw [b2] at k2
  exact ⟨w, u₁, k1, k2.trans (mul_le_mul_of_nonneg_right (hKC.trans hC)
    (Real.rpow_nonneg he.le _)), k3.mono hKC b0⟩

end Billiard3D
