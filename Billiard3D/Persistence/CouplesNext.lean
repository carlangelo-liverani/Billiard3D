module

public import Billiard3D.FirstEncounter.FirstClose
public import Billiard3D.Persistence.CouplesHolder
public import Billiard3D.Persistence.CouplesPush

/-!
# The couples of the next level (for Paper `prop:persistence`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

/-- The distance of the positions on the leaf, in terms of that on `Σ_♭`. -/
theorem exists_pos_le_xf (T : Table) (c : TableConst) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ Kp, 1 ≤ Kp ∧ ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c → P.a = a → P.b = b → T.Adm P →
      T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ‖ℓ.pos ξ - ℓ.pos ζ‖ ≤
        Kp * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ := by
  obtain ⟨Cf, hCf, hchart⟩ := T.flat_chart c ha hb
  refine ⟨2 * Cf, by linarith, fun P ℓ h1 h2 h3 hT h ξ hξ ζ hζ => ?_⟩
  have k1 := (h.std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hζ hξ
  have k2 := (hchart P ℓ h1 h2 h3 hT h ξ hξ ζ hζ).2.1
  rw [inv_mul_le_iff₀ (by linarith)] at k2
  linarith

namespace Step

variable (S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h H Hp M M' C C₀)

/-- The functions of the next level form couples, with new constants. -/
theorem exists_next {e₁ h₁ Hp₁ C₃ r₃ Kp : ℝ} (hHp : 0 ≤ Hp) (hM' : 0 ≤ M') (hC₀ : 0 ≤ C₀)
    (hC₃ : 1 ≤ C₃) (hKp : 1 ≤ Kp)
    (hnear : ∀ (ℓ' : StdPair), T.IsPair P ℓ' → ∀ (x y : E3 × E3) (ξ' : E2) (u d : ℝ),
      T.IsPartner P.sf ℓ'.toStdGraph x ξ' u → |u| ≤ P.sf / 4 → 0 < d → C₃ * d ≤ r₃ →
      ‖x.1 - y.1‖ ≤ d → Metric.ball ξ' (C₃ * d) ⊆ ℓ'.D →
      ∃ ζ' v, T.IsPartner P.sf ℓ'.toStdGraph y ζ' v ∧ ‖ζ' - ξ'‖ ≤ C₃ * d)
    (hpos : ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ‖ℓ.pos ξ - ℓ.pos ζ‖ ≤
      Kp * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖)
    (he₁ : 0 < e₁) (hee : e₁ ≤ e) (hr₃ : e₁ ^ (2 * P.bet) ≤ r₃)
    (n1 : (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e + C₀ * (h * e + (e / e ^ P.bet) ^ (1 + P.γ) +
      e ^ 2 / (e ^ P.bet) ^ 3) ≤ e₁)
    (n2 : (1 + 1 / 2 * P.τmin * P.a)⁻¹ * h + C₀ * (e / e ^ P.bet + (e / e ^ P.bet) ^ P.γ) ≤ h₁)
    (n3 : C * e ^ (1 - P.bet) ≤ e₁ ^ (2 * P.bet)) (n4 : C * e ^ (1 - P.bet) ≤ P.sf / 4)
    (n5 : P.νs P.a ^ P.γ * Hp + 4 * C₃ * P.Kf * M * ((e₁ ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ Hp₁) :
    ∃ K₁ : T.Couples P 𝒢₁ 𝒢₁' e₁ h₁ (Kp * Hp₁) Hp₁ M M',
      K₁.q = S.q (e₁ ^ (2 * P.bet)) ∧ K₁.V = S.V ∧ K₁.u = S.u := by
  have hr : 0 < e₁ ^ (2 * P.bet) := Real.rpow_pos_of_pos he₁ _
  have hβ := P.bet_pos
  have hγ := P.γ_pos
  have hc : 0 < e ^ P.bet := Real.rpow_pos_of_pos S.e_pos _
  have hν : 0 ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ := by
    have := P.τmin_pos
    have := P.a_pos
    positivity
  have hre : e₁ ^ (2 * P.bet) ≤ e ^ (2 * P.bet) := Real.rpow_le_rpow he₁.le hee (by linarith)
  -- the Hölder constant for the positions
  have hhol : ∀ U U', ∀ w ∈ (𝒢₁.pair U).D, ∀ ζ ∈ (𝒢₁.pair U).D,
      |S.q (e₁ ^ (2 * P.bet)) U U' w - S.q (e₁ ^ (2 * P.bet)) U U' ζ| ≤
        Hp₁ * ‖(𝒢₁.pair U).pos w - (𝒢₁.pair U).pos ζ‖ ^ P.γ := fun U U' w hw ζ hζ => by
    have k : ∀ w ∈ (𝒢₁.pair U).D, ∀ ζ ∈ (𝒢₁.pair U).D,
        S.q (e₁ ^ (2 * P.bet)) U U' w - S.q (e₁ ^ (2 * P.bet)) U U' ζ ≤
        Hp₁ * ‖(𝒢₁.pair U).pos w - (𝒢₁.pair U).pos ζ‖ ^ P.γ := fun w hw ζ hζ =>
      (S.q_sub_le hHp hC₃ hr hr₃ hnear n4 hre hw hζ).trans
        (mul_le_mul_of_nonneg_right n5 (Real.rpow_nonneg (norm_nonneg _) _))
    refine abs_le.2 ⟨?_, k w hw ζ hζ⟩
    have := k ζ hζ w hw
    rw [norm_sub_rev] at this
    linarith
  have hHp₁ : ∀ i : 𝒢.ι, ∀ j : 𝒢'.ι, 0 ≤ Hp₁ := fun i j => by
    have hM := S.M_nonneg i j
    have hK := P.one_le_Kf
    have hνs := P.νs_pos P.a_pos
    exact le_trans (by positivity) n5
  have hgood : ∀ {U U' w}, 0 < S.q (e₁ ^ (2 * P.bet)) U U' w → S.Good U U' w :=
    fun h0 => S.good_of_pos h0
  refine ⟨⟨S.q (e₁ ^ (2 * P.bet)), S.V, S.u, fun U U' => ?_, fun U U' w hw => ?_, hhol,
    fun U U' w hw h0 => ?_, fun U U' U'' w hw h1 h2 => (hgood h1).disj hw (hgood h2),
    fun U₁ U₂ U' w hw ζ hζ h1 h2 he => ((hgood h1).inj hw hζ (hgood h2) he).1,
    S.push_next hr hM'⟩, rfl, rfl, rfl⟩
  · have hH := hHp₁ (S.π U) (S.π' U')
    refine ⟨fun w hw => S.q_nonneg hr hw, fun w hw => ?_, by positivity, fun w hw ζ hζ => ?_,
      fun w hw h0 => (hgood h0).partner hw, fun w hw h0 => ?_, fun w hw h0 => ?_⟩
    · exact (S.q_le hr hw).trans ((S.f_le hw).trans ((S.K.part _ _).le_one _ (S.gen.mem hw)))
    · refine (hhol U U' w hw ζ hζ).trans ?_
      have k := (Real.rpow_le_rpow (norm_nonneg _) (hpos _ (S.gen.pairs₁ U) w hw ζ hζ) hγ.le).trans
        (rpow_mul_le hKp (norm_nonneg _) (by linarith [P.γ_lt]))
      exact (mul_le_mul_of_nonneg_left k hH).trans (le_of_eq (by ring))
    · obtain ⟨e', h', b1, b2, b3, b4, b5, -⟩ := (hgood h0).gaps hw
      refine b5.trans (le_trans ?_ n1)
      have : 0 ≤ e := S.e_pos.le
      have := b3.trans b4
      gcongr
    · obtain ⟨e', h', b1, b2, b3, b4, -, b6⟩ := (hgood h0).gaps hw
      refine b6.trans (le_trans ?_ n2)
      gcongr
  · exact (S.q_le hr hw).trans ((S.f_le hw).trans (S.K.le _ _ _ (S.gen.mem hw)))
  · exact (S.hat.u_le _ _ _ (S.gen.mem hw) (hgood h0).1).trans n3

end Step

end Table

end Billiard3D
