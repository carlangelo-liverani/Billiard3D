module

public import Billiard3D.Coupling.BallChild

/-!
# A disc in one step, with the transported density (for Paper `lem:rotated` and `lem:CLT-tube`)

* `StdPair.Link`: `ℓ'` is the image of a piece of `ℓ`, with its density, normalised: `Y` is the
  inverse map;
* `Table.disc_dens_step`: if `cos φ` is bounded away from zero on a small disc of a standard pair,
  then the disc is carried to a standard pair, linked to the given one. This is `Table.ball_child`
  with the transported density in place of a constant one.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- `ℓ'` is the image of the piece `Y(D')` of `ℓ`, with the transported density, and `m` is the mass
of the piece: `m ρ' dζ = Y^*(ρ dξ)`. -/
structure StdPair.Link (ℓ ℓ' : StdPair) (Y : E2 → E2) (m : ℝ) : Prop where
  pos : 0 < m
  maps : MapsTo Y ℓ'.D ℓ.D
  inj : InjOn Y ℓ'.D
  cont : ContinuousOn Y ℓ'.D
  opn : ∀ U ⊆ ℓ'.D, IsOpen U → IsOpen (Y '' U)
  int : ∀ Φ : E2 → ℝ≥0∞, ENNReal.ofReal m * ∫⁻ ζ in ℓ'.D, Φ (Y ζ) * ENNReal.ofReal (ℓ'.ρ ζ) =
    ∫⁻ ξ in Y '' ℓ'.D, Φ ξ * ENNReal.ofReal (ℓ.ρ ξ)

/-- `∫_B 1_A f = ∫_A f` if `A ⊂ B`. -/
lemma setLIntegral_indicator_sub {A B : Set E2} (hAB : A ⊆ B) (hA : MeasurableSet A)
    (f : E2 → ℝ≥0∞) : ∫⁻ ξ in B, A.indicator f ξ = ∫⁻ ξ in A, f ξ := by
  rw [setLIntegral_indicator hA, inter_eq_left.2 hAB]

/-- The links compose. -/
lemma StdPair.Link.trans {ℓ₀ ℓ₁ ℓ₂ : StdPair} {Y₁ Y₂ : E2 → E2} {m₁ m₂ : ℝ}
    (h₁ : ℓ₀.Link ℓ₁ Y₁ m₁) (h₂ : ℓ₁.Link ℓ₂ Y₂ m₂) (ho : IsOpen ℓ₂.D) (ho₁ : IsOpen ℓ₁.D) :
    ℓ₀.Link ℓ₂ (Y₁ ∘ Y₂) (m₁ * m₂) where
  pos := mul_pos h₁.pos h₂.pos
  maps := h₁.maps.comp h₂.maps
  inj := h₁.inj.comp h₂.inj h₂.maps
  cont := h₁.cont.comp h₂.cont h₂.maps
  opn U hU hUo := by
    rw [image_comp]
    exact h₁.opn _ ((image_mono hU).trans h₂.maps.image_subset) (h₂.opn U hU hUo)
  int Φ := by
    have o1 := h₂.opn _ subset_rfl ho
    have o2 := h₁.opn _ h₂.maps.image_subset o1
    have hsub : Y₂ '' ℓ₂.D ⊆ ℓ₁.D := h₂.maps.image_subset
    have e1 := h₂.int fun ξ => Φ (Y₁ ξ)
    have e2 := h₁.int ((Y₁ '' (Y₂ '' ℓ₂.D)).indicator Φ)
    have e3 : ∫⁻ ζ in ℓ₁.D, (Y₁ '' (Y₂ '' ℓ₂.D)).indicator Φ (Y₁ ζ) * ENNReal.ofReal (ℓ₁.ρ ζ) =
        ∫⁻ ξ in Y₂ '' ℓ₂.D, Φ (Y₁ ξ) * ENNReal.ofReal (ℓ₁.ρ ξ) := by
      rw [← setLIntegral_indicator_sub hsub o1.measurableSet]
      refine setLIntegral_congr_fun ho₁.measurableSet fun ζ hζ => ?_
      by_cases hm : ζ ∈ Y₂ '' ℓ₂.D
      · rw [indicator_of_mem (mem_image_of_mem _ hm), indicator_of_mem hm]
      · rw [indicator_of_notMem hm, indicator_of_notMem, zero_mul]
        rintro ⟨η, hη, e⟩
        exact hm (h₁.inj (hsub hη) hζ e ▸ hη)
    have e4 : ∫⁻ ξ in Y₁ '' ℓ₁.D, (Y₁ '' (Y₂ '' ℓ₂.D)).indicator Φ ξ * ENNReal.ofReal (ℓ₀.ρ ξ) =
        ∫⁻ ξ in Y₁ '' (Y₂ '' ℓ₂.D), Φ ξ * ENNReal.ofReal (ℓ₀.ρ ξ) := by
      rw [← setLIntegral_indicator_sub (image_mono (f := Y₁) hsub) o2.measurableSet]
      refine lintegral_congr fun ξ => ?_
      by_cases hm : ξ ∈ Y₁ '' (Y₂ '' ℓ₂.D)
      · rw [indicator_of_mem hm, indicator_of_mem hm]
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
    rw [ENNReal.ofReal_mul h₁.pos.le, mul_assoc, image_comp]
    simp only [Function.comp_apply]
    rw [e1, ← e3, e2, e4]

/-- `K d^β ≤ C` for `d` small. -/
lemma exists_small_rpow {K C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∃ D > 0, D ≤ 1 ∧ ∀ d, 0 ≤ d → d ≤ D → K * d ^ β ≤ C := by
  have h : Tendsto (fun d : ℝ => K * d ^ β) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto).const_mul K
    simpa [Real.zero_rpow hβ.ne'] using this
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds hC))
  refine ⟨min (η / 2) 1, by positivity, min_le_right _ _, fun d h0 hd => (hb ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith [hd.trans (min_le_left _ _)]

namespace Table

variable {T : Table} {P : Params}

/-- `|ln a - ln b| ≤ |a - b| / c` if `a, b ≥ c`. -/
lemma abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have key : ∀ {a b : ℝ}, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := by
    intro a b ha hb
    have h1 := hc.trans_le ha
    have h2 := hc.trans_le hb
    rw [← Real.log_div h1.ne' h2.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
    rw [div_sub_one h2.ne']
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hc hb
  refine abs_le.2 ⟨?_, key ha hb⟩
  have := key hb ha
  rw [abs_sub_comm] at this
  linarith

/-- The estimate of the density after one step, with room in the constant `𝔠`. -/
lemma two_cflat_spec (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c) {l : ℝ}
    (hl : l ≤ P.c) :
    P.νs P.a ^ P.γ * l + (T.Cjac P.toTableConst P.b + T.Cjac P.toTableConst P.b) * (1 + P.Z) ≤
      P.c := by
  have h1 := cflat_spec (T := T) (c := P.toTableConst) (b := P.b) (Z := P.Z) P.a_pos P.γ_pos
    (A := P.c / 2) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hl
    (Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ)
  have h3 := mul_nonneg (Clog_nonneg (c := P.toTableConst) P.b_pos) (by linarith [P.Z_pos] :
    (0 : ℝ) ≤ 1 + P.Z)
  linarith

/-- As `Table.ball_child`, with the transported density: if `cos φ ≥ c₀` on the disc, when its
points collide in the step, and the disc is small, then the child is a standard pair. -/
theorem disc_dens_step (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ r₁ > 0, r₁ ≤ P.δ / 4 ∧
    ∀ {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2} {ξ₀ : E2} {r : ℝ},
      P.IsInitialPairOf T ℓ₀ → T.IsReady P.toTableConst ℓ₀.toStdGraph → T.Descends P ℓ₀ s ℓ →
      T.StarStep P ℓ t i z Ds → P.IsStdPair ℓ → 0 < r → r ≤ r₁ → Metric.ball ξ₀ r ⊆ Ds →
      ((∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) →
        ∀ ξ ∈ Metric.ball ξ₀ r, c₀ ≤ T.cosAt ℓ.toStdGraph i z ξ) →
    ∃ (ℓ' : StdPair) (Y : E2 → E2) (m : ℝ), ℓ'.D = Metric.ball 0 r ∧ P.IsStdPairOf T ℓ' ∧
      T.IsChild P ℓ t ℓ' ∧ Y 0 = ξ₀ ∧ ℓ.Link ℓ' Y m ∧
      (∀ ζ ∈ ℓ'.D, Y ζ ∈ Metric.ball ξ₀ r ∧ ℓ'.phase ζ = T.flow t (ℓ.phase (Y ζ))) ∧
      ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  have hYc := (P.toTableConst.Y_nonneg P.b_pos).1
  have hJ := T.Cjac_pos (c := P.toTableConst) P.b_pos
  obtain ⟨D, hD, hD1, hDs⟩ := exists_small_rpow (K := P.Yc P.b / c₀) hJ
    (β := 1 - P.γ) (by linarith [P.γ_lt])
  refine ⟨min (P.δ / 4) (D * (3 / 8)), by have := P.δ_pos; positivity, min_le_left _ _, ?_⟩
  intro ℓ₀ ℓ s t i z Ds ξ₀ r h₀ hr₀ hd h hℓ hr hr1 hball hcos
  have hrδ := hr1.trans (min_le_left _ _)
  have hrD := hr1.trans (min_le_right _ _)
  have hδ1 : P.δ ≤ T.δsq P.toTableConst P.a P.b := hT.δ_le.trans (min_le_left _ _)
  have hξ₀ : ξ₀ ∈ Ds := hball (Metric.mem_ball_self hr)
  obtain ⟨R, hRS⟩ := h.exists_refStep (hδ1.trans T.δsq_le_ref) (h.subset hξ₀)
  have hR := hRS.rot
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  -- the closed disc is in the image
  have hcov : Metric.closedBall (0 : E2) r ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds := by
    have k := ball_subset_image hr (inv_pos.2 hν) (fun x hx => h.contDiffAt_Fu (hball hx))
      fun x hx y hy => h.expansion_bound hξ₀ hR (hball hx) (hball hy)
    rw [Fu_base] at k
    exact (Metric.closedBall_subset_ball (lt_mul_of_one_lt_left hr ((one_lt_inv₀ hν).2 hν1))).trans
      (k.trans (image_mono hball))
  have hsub : Metric.ball (0 : E2) r ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds :=
    Metric.ball_subset_closedBall.trans hcov
  have h0 : (0 : E2) ∈ Metric.ball (0 : E2) r := Metric.mem_ball_self hr
  obtain ⟨-, -, hlip, ⟨-, -, hG0, hG1⟩, hph, -⟩ := image_graph h hξ₀ hR rfl rfl rfl
  have hY0 : T.Ups ℓ.toStdGraph t R ξ₀ Ds 0 = ξ₀ := by
    have := h.Ups_Fu hξ₀ hR hξ₀
    rwa [Fu_base] at this
  have hYball : ∀ ζ ∈ Metric.ball (0 : E2) r,
      T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ Metric.ball ξ₀ r := fun ζ hζ => by
    have k := hlip ζ (hsub hζ) 0 (hsub h0)
    rw [hY0, sub_zero] at k
    rw [mem_ball_iff_norm]
    have k2 := mem_ball_zero_iff.1 hζ
    nlinarith [norm_nonneg ζ]
  have hYinj : InjOn (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (Metric.ball (0 : E2) r) :=
    fun ζ hζ ζ' hζ' e => by
      rw [← StarStep.Fu_Ups (hsub hζ), e, StarStep.Fu_Ups (hsub hζ')]
  have hYc' : ContinuousOn (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (Metric.ball (0 : E2) r) := fun ζ hζ =>
    ((h.diffeo hξ₀ hR).2.2 ζ (hsub hζ)).continuousAt.continuousWithinAt
  have hopn : ∀ U ⊆ Metric.ball (0 : E2) r, IsOpen U →
      IsOpen (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) := fun U hU hUo => by
    have e : T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U = Ds ∩ T.Fu ℓ.toStdGraph t R ξ₀ ⁻¹' U := by
      ext ξ
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨StarStep.Ups_mem (hsub (hU hζ)), by
          rw [mem_preimage, StarStep.Fu_Ups (hsub (hU hζ))]; exact hζ⟩
      · rintro ⟨h1, h2⟩
        exact ⟨_, h2, h.Ups_Fu hξ₀ hR h1⟩
    rw [e]
    exact ContinuousOn.isOpen_inter_preimage
      (fun ξ hξ => (h.contDiffAt_Fu hξ).continuousAt.continuousWithinAt) h.isOpen hUo
  -- the piece
  obtain ⟨V, hV⟩ : ∃ V, V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' Metric.ball (0 : E2) r := ⟨_, rfl⟩
  have hVo : IsOpen V := hV ▸ hopn _ subset_rfl Metric.isOpen_ball
  have hVD : V ⊆ Ds := by rw [hV]; rintro _ ⟨ζ, hζ, rfl⟩; exact StarStep.Ups_mem (hsub hζ)
  have hξV : ξ₀ ∈ V := hV ▸ ⟨0, h0, hY0⟩
  have hVball : V ⊆ Metric.ball ξ₀ r := by rw [hV]; rintro _ ⟨ζ, hζ, rfl⟩; exact hYball ζ hζ
  have hFV : T.Fu ℓ.toStdGraph t R ξ₀ '' V = Metric.ball 0 r := by
    rw [hV, image_image]
    exact (image_congr fun ζ hζ => StarStep.Fu_Ups (hsub hζ)).trans (image_id' _)
  have hm := h.massOn_pos hVo hVD hξV
  -- the graph over the disc
  obtain ⟨W, hW⟩ : ∃ W : StdGraph,
      W = { T.imGraph ℓ.toStdGraph t R ξ₀ Ds with D := Metric.ball 0 r } := ⟨_, rfl⟩
  have eD : W.D = Metric.ball 0 r := by rw [hW]
  have hphW : ∀ ζ ∈ W.D, W.phase ζ =
      T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) := fun ζ hζ => by
    rw [eD] at hζ; rw [hW]; exact hph ζ (hsub hζ)
  have hposW : ∀ ζ ∈ W.D, W.pos ζ =
      T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := fun ζ hζ =>
    congrArg Prod.fst (hphW ζ hζ)
  have hdist : ∀ ζ ∈ W.D, ‖W.pos ζ - W.center‖ ≤ P.δ / 2 := fun ζ hζ => by
    have e2 : W.center = T.imPos ℓ.toStdGraph t ξ₀ := by rw [hW]; rfl
    have e1 := hposW ζ hζ
    rw [eD] at hζ
    have k := hRS.norm_imPos_sub_le hδ1 hξ₀ (StarStep.Ups_mem (hsub hζ))
    rw [StarStep.Fu_Ups (hsub hζ), Fu_base, sub_zero] at k
    rw [e1, e2]
    linarith [mem_ball_zero_iff.1 hζ, P.δ_pos]
  -- the density
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : E2 → ℝ,
      ρ' = fun ζ => (massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ Ds ℓ).ρ ζ := ⟨_, rfl⟩
  have hρc : ∀ ζ ∈ Metric.ball (0 : E2) r, ρ' ζ = (T.childOn t R ξ₀ V ℓ).ρ ζ := fun ζ hζ => by
    rw [hρ']
    show _ = (massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ V ℓ).ρ ζ
    rw [h.ρ_eq hVo hVD hξV hR (hFV ▸ hζ)]
  obtain ⟨⟨pD, -⟩, -, -, -, ppos, pint, -⟩ := h.childOn_props hVo hVD hξV hR rfl
  rw [hFV] at pD
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : StdPair, ℓ' = { toStdGraph := W, ρ := ρ' } := ⟨_, rfl⟩
  have eW : ℓ'.toStdGraph = W := by rw [hℓ']
  have eρ : ℓ'.ρ = ρ' := by rw [hℓ']
  have eD' : ℓ'.D = Metric.ball 0 r := by rw [eW, eD]
  have hC2 : ∀ ζ ∈ Metric.closedBall (0 : E2) r, ContDiffAt ℝ 2 W.G ζ := fun ζ hζ => by
    rw [hW]; exact h.contDiffAt_imGraph hξ₀ hR (hcov hζ)
  have hchild : T.IsChild P ℓ t ℓ' := by
    refine ⟨h.gen, ?_, i, z, Ds, h.step, h.star, ?_⟩
    · rw [eW, eD]
      exact fun ζ hζ => hC2 ζ (Metric.ball_subset_closedBall hζ)
    · rw [eW]
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [hphW ζ hζ]
      rw [eD] at hζ
      exact ⟨_, ⟨_, StarStep.Ups_mem (hsub hζ), rfl⟩, rfl⟩
  have hgraph : P.IsGraph P.a W :=
    { admissible := eD ▸ admissible_ball hr
      simplyConnected := by
        rw [eD]
        have := (convex_ball (0 : E2) r).contractibleSpace ⟨0, h0⟩
        exact (inferInstance : SimplyConnectedSpace (Metric.ball (0 : E2) r))
      noSlits := eD ▸ noSlits_ball hr
      zero_mem := eD ▸ h0
      contDiff := fun ζ hζ => hC2 ζ (Metric.closure_ball_subset_closedBall (eD ▸ hζ))
      G_zero := by rw [hW]; exact hG0
      grad_zero := by rw [hW]; exact hG1
      dist_lt' := ⟨P.δ / 2, half_lt_self P.δ_pos, hdist⟩
      holder_B := ((h.chartStep hξ₀ hR).graph_regularity hT.Z_ge hsub hW fun ζ hζ =>
        (hdist ζ (eD ▸ hζ)).trans_lt (half_lt_self P.δ_pos)).2
      cone := eW ▸ (history h.const h.small₀ h₀ hr₀ (hd.child hchild)).2 }
  have hlog : P.logHolder ℓ' ≤ ENNReal.ofReal P.c := by
    refine (StdGraph.holderSemi_le_iff P.c_pos.le).2 fun ζ hζ ζ' hζ' => ?_
    rw [eD'] at hζ hζ'
    have a1 : T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ V := hV ▸ mem_image_of_mem _ hζ
    have a2 : T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ' ∈ V := hV ▸ mem_image_of_mem _ hζ'
    have e1 : ‖ℓ'.pos ζ - ℓ'.pos ζ'‖ = ‖T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) -
        T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ')‖ := by
      rw [eW, hposW ζ (eD ▸ hζ), hposW ζ' (eD ▸ hζ')]
    obtain ⟨d, hdd⟩ : ∃ d, d = ‖T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) -
        T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ')‖ := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := hdd ▸ norm_nonneg _
    have hdD : d ≤ D := by
      have k := hRS.norm_imPos_sub_le hδ1 (hVD a2) (hVD a1)
      rw [← hdd, StarStep.Fu_Ups (hsub hζ), StarStep.Fu_Ups (hsub hζ')] at k
      have k2 := norm_sub_le ζ ζ'
      linarith [mem_ball_zero_iff.1 hζ, mem_ball_zero_iff.1 hζ']
    have k := h.log_density_child hVo hVD hξV hR a1 a2 hdd (hdD.trans hD1) (C₂ :=
      T.Cjac P.toTableConst P.b) hJ.le fun hcb => by
        have c1 := hcos hcb _ (hVball a1)
        have c2 := hcos hcb _ (hVball a2)
        have q1 := h.colPt_all hcb _ (hVD a1)
        have q2 := h.colPt_all hcb _ (hVD a2)
        have q3 := (ColPt.lip h.const P.a_pos.le h.gen.graph q1 q2
          (h.sep (hVD a1) (hVD a2))).2.2.1
        rw [← hdd] at q3
        refine (abs_log_sub_log_le hc₀ c1 c2).trans ?_
        have e : d = d ^ (1 - P.γ) * d ^ P.γ := by
          rw [← Real.rpow_add_of_nonneg hd0 (by linarith [P.γ_lt]) P.γ_pos.le, sub_add_cancel,
            Real.rpow_one]
        calc _ ≤ P.Yc P.b * d / c₀ := div_le_div_of_nonneg_right q3 hc₀.le
          _ = P.Yc P.b / c₀ * d ^ (1 - P.γ) * d ^ P.γ := by
            rw [mul_assoc, ← e]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hDs d hd0 hdD) (Real.rpow_nonneg hd0 _)
    rw [StarStep.Fu_Ups (hsub hζ), StarStep.Fu_Ups (hsub hζ')] at k
    rw [e1, ← hdd, Real.norm_eq_abs, eρ, hρc ζ hζ, hρc ζ' hζ']
    exact k.trans (mul_le_mul_of_nonneg_right (two_cflat_spec hc hℓ.lc_le)
      (Real.rpow_nonneg hd0 _))
  refine ⟨ℓ', T.Ups ℓ.toStdGraph t R ξ₀ Ds, massOn ℓ V, eD', ?_, hchild, hY0, ?_,
    fun ζ hζ => ⟨hYball ζ (eD' ▸ hζ), ?_⟩,
    fun ζ hζ ζ' hζ' => hlip ζ (hsub (eD' ▸ hζ)) ζ' (hsub (eD' ▸ hζ'))⟩
  · exact
      { graph := eW ▸ hgraph
        ρ_pos := fun ζ hζ => by
          rw [eD'] at hζ
          rw [eρ, hρc ζ hζ]; exact ppos ζ (pD ▸ hζ)
        integral_one := by
          rw [eρ, eD', ← pint, pD]
          exact setIntegral_congr_fun measurableSet_ball hρc
        logHolder_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlog
        logHolder_le := hlog
        inConfig := fun ζ hζ => by
          rw [eD'] at hζ
          rw [eW, hW]
          exact h.imGraph_inConfig ζ (hsub hζ) }
  · refine ⟨hm, fun ζ hζ => h.subset (StarStep.Ups_mem (hsub (eD' ▸ hζ))), eD' ▸ hYinj,
      eD' ▸ hYc', eD' ▸ hopn, fun Φ => ?_⟩
    rw [eD', lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
      (fun ζ hζ => (h.hasFDerivWithinAt_Ups hξ₀ hR ζ (hsub hζ)).mono hsub) hYinj,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
    rw [eρ, hρ', mul_left_comm, ← ENNReal.ofReal_mul hm.le, mul_inv_cancel_left₀ hm.ne']
    simp only [imPair]
    rw [ENNReal.ofReal_mul (h.gen.ρ_pos _ (h.subset (StarStep.Ups_mem (hsub hζ)))).le]
    ring
  · rw [eW] at hζ ⊢
    exact hphW ζ hζ

end Table

end Billiard3D
