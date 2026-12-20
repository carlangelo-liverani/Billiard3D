module

public import Billiard3D.Persistence.CouplesDual
public import Billiard3D.Persistence.CouplesSeq

/-!
# Persistence of the couplings, for families (for Paper `prop:persistence`)

`persistence` is Paper `prop:persistence` for two evolutions of families of pairs and for any initial
couples: the functions `𝔮_k`, the partner maps `𝔳_k` and the functions `𝔮'_k`, with the properties `eq:pers-close`–`eq:pers-mass`.
In the paper the two evolutions start from one pair each.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Params

variable (P : Params) {e : ℝ} {k : ℕ}

/-- `ē_k^{-2βγ} ≤ ē^{-β} ϑ^{-k}`. -/
lemma ek_inv_le (he : 0 < e) (he1 : e ≤ 1) :
    ((P.ek e k ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ (P.th ^ k * e ^ P.bet)⁻¹ := by
  have h1 := P.ek_pos (k := k) he
  have h2 := P.bet_pos
  have h3 := P.γ_pos
  have h4 := P.γ_lt
  have h5 := P.bet_mul
  have hth := P.th_pos
  have heβ := Real.rpow_pos_of_pos he P.bet
  refine inv_anti₀ (by positivity) ?_
  rw [← Real.rpow_mul h1.le, P.ek_rpow he]
  have k1 : 2 * P.bet * P.γ ≤ P.bet := by nlinarith
  have k2 : 2 * P.bet * P.γ ≤ P.al := k1.trans P.al_bounds.1
  refine mul_le_mul (pow_le_pow_left₀ hth.le ?_ _) (Real.rpow_le_rpow_of_exponent_ge he he1 k1)
    heβ.le (pow_nonneg (Real.rpow_nonneg P.lm'_pos.le _) _)
  exact Real.rpow_le_rpow_of_exponent_ge P.lm'_pos P.lm'_lt_one.le k2

end Params

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' e₁ h₁ H₁ Hp₁ : ℝ}

/-- The partners are close. -/
lemma Couples.dist_le (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (he : 0 < e) (he1 : e ≤ 1) {i : 𝒢.ι}
    {j : 𝒢'.ι} {ξ : E2} (hξ : ξ ∈ (𝒢.pair i).D) (h0 : 0 < K.q i j ξ) :
    ‖T.xf P.sf (𝒢.pair i).toStdGraph ξ - T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)‖ ≤
      e ^ (2 * P.bet) := by
  have he2 : e ≤ e ^ (2 * P.bet) := by
    conv_lhs => rw [← Real.rpow_one e]
    exact Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith [P.bet_lt])
  refine max_le ?_ (((K.part i j).gap_le ξ hξ h0).trans he2)
  have k := ((K.part i j).partner ξ hξ h0).pos
  change ‖(T.xf P.sf (𝒢.pair i).toStdGraph ξ).1 -
    (T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)).1‖ ≤ _
  rw [← k]
  refine le_trans (le_of_eq ?_) (K.near i j ξ hξ h0)
  change ‖(T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)).1 + K.u i j ξ •
    (𝒢'.pair j).vel (K.V i j ξ) - (T.xf P.sf (𝒢'.pair j).toStdGraph (K.V i j ξ)).1‖ = _
  rw [add_sub_cancel_left, norm_smul, StdGraph.norm_vel, mul_one, Real.norm_eq_abs]

/-- The functions `𝔮'` of a level are at most those of the level before: a consequence of the
inequality between the measures, since the functions are continuous. -/
theorem Couples.Follows.q'_le {K : T.Couples P 𝒢 𝒢' e h H Hp M M'}
    {K₁ : T.Couples P 𝒢₁ 𝒢₁' e₁ h₁ H₁ Hp₁ M M'} {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2}
    {π' : 𝒢₁'.ι → 𝒢'.ι} {Y' : 𝒢₁'.ι → E2 → E2} (hF : K.Follows K₁ π Y π' Y') (hT : T.Adm P)
    (hG' : T.Gen P 𝒢' 𝒢₁' π' Y') (hS : K.Smooth) (hS₁ : K₁.Smooth) {U' : 𝒢₁'.ι}
    (hc : ContinuousOn (K.q' (π' U')) (𝒢'.pair (π' U')).D)
    (hc₁ : ContinuousOn (K₁.q' U') (𝒢₁'.pair U').D) {w : E2} (hw : w ∈ (𝒢₁'.pair U').D) :
    K₁.q' U' w ≤ K.q' (π' U') (Y' U' w) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, h1, h2⟩ := exists_between hlt
  obtain ⟨s, h3, h4⟩ := exists_between h1
  have hs0 : 0 ≤ s := (hS.q'_nonneg _).trans h3.le
  have ht0 : 0 < t := hs0.trans_lt h4
  have hgen := (hG'.pairs₁ U').std.isGen.toIsGenStdPair
  have hDo := hgen.graph.isOpen
  have hcY : ContinuousOn (fun w => K.q' (π' U') (Y' U' w)) (𝒢₁'.pair U').D :=
    hc.comp (hG'.continuousOn U') fun w hw => hG'.mem hw
  have hD := hDo.mem_nhds hw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hD (Filter.inter_mem
    ((hcY.continuousAt hD).eventually (gt_mem_nhds h3))
    ((hc₁.continuousAt hD).eventually (lt_mem_nhds h2))))
  obtain ⟨B, hB⟩ : ∃ B, B = Metric.ball w ε := ⟨_, rfl⟩
  rw [← hB] at hball
  have hBD : B ⊆ (𝒢₁'.pair U').D := fun x hx => (hball hx).1
  have hBm : MeasurableSet B := hB ▸ measurableSet_ball
  have hBpos := hgen.chartMeas_ball_pos (hB ▸ Metric.isOpen_ball)
    (hB ▸ ⟨w, Metric.mem_ball_self hε⟩) hBD
  have hBfin : (𝒢₁'.pair U').chartMeas B ≠ ∞ := by
    refine ((measure_mono (subset_univ B)).trans_lt ?_).ne
    rw [hgen.chartMeas_univ]; exact ENNReal.one_lt_top
  obtain ⟨hm, himg⟩ := hG'.chartMeas_image hT U' hBm hBD
  have k := hF.push U' B hBm
  rw [hS₁.push_eq U' hBm, inter_eq_left.2 hBD, hS.push_eq (π' U') hm] at k
  obtain ⟨p, hp⟩ : ∃ p, p = ENNReal.ofReal (𝒢₁'.p U') * (𝒢₁'.pair U').chartMeas B := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    rw [hp]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (𝒢₁'.p_pos U')).ne' hBpos.ne'
  have hpt : p ≠ ∞ := by rw [hp]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
  have k1 : ENNReal.ofReal t * p ≤ ENNReal.ofReal (𝒢₁'.p U') *
      ∫⁻ y in B, ENNReal.ofReal (K₁.q' U' y) ∂(𝒢₁'.pair U').chartMeas := by
    rw [hp, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal (hball hx).2.2.le
  have k2 : ENNReal.ofReal (𝒢'.p (π' U')) * ∫⁻ y in Y' U' '' B,
      ENNReal.ofReal (K.q' (π' U') y) ∂(𝒢'.pair (π' U')).chartMeas ≤ ENNReal.ofReal s * p := by
    rw [hp, ← himg, mul_left_comm (ENNReal.ofReal s)]
    refine mul_le_mul_right ?_ _
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hball hx).2.1.le
  have k3 := k1.trans (k.trans k2)
  have k4 : ENNReal.ofReal s < ENNReal.ofReal t := (ENNReal.ofReal_lt_ofReal_iff ht0).2 h4
  exact absurd k3 (not_le.2 (ENNReal.mul_lt_mul_left hp0 hpt k4))

/-- **Persistence** (Paper `prop:persistence` in a more general form, for two families in couples; the
statement of the paper, for an initial coupling, is `persistence_initial` in `InitialPersistence.lean`.)
The numbers `M`, `G`, `W` bound `𝔮_0`, the densities of the partner maps and the boundaries; in the paper
they are `K₀ m₀`, `K₀` and a multiple of `δ⁻¹`. The functions `𝔮'_k` are given for `k ≥ 1`; they are also given
for `k = 0` if, at the points with `𝔮_0 > 0`, the cosine of the angle at the last collision is at least `e`, and if `𝔮_0` is
small near the boundary (`Couples.Edge`). The constant `D` can be taken larger than any given `D₀`. -/
theorem persistence (T : Table) (P₀ : Params) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) : ∃ C ≥ 1, ∃ D ≥ D₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∃ CP ≥ 1, ∃ η₀ > 0, ∃ e₀ > 0, ∀ η e, 0 ≤ η → η ≤ η₀ →
    0 < e → e ≤ e₀ → ∀ (w : WParams) (k₀ : ℕ) (C₁ : ℝ) (𝒜 𝒜' : ℕ → Coll),
    T.Evolution P w k₀ C₁ 𝒜 → T.Evolution P w k₀ C₁ 𝒜' →
    ∀ (M M' G W : ℝ), 0 ≤ M → 0 ≤ M' → 0 ≤ G → 0 ≤ W →
    (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    (𝒜' 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    ∀ K₀ : T.Couples P (𝒜 0) (𝒜' 0) (P.ek e 0) (P.hk C e η 0) (D * P.Hk D M e 0) (P.Hk D M e 0) M M',
    K₀.Dens G →
    ∃ (π : ∀ k, (𝒜 (k + 1)).ι → (𝒜 k).ι) (Y : ∀ k, (𝒜 (k + 1)).ι → E2 → E2)
      (π' : ∀ k, (𝒜' (k + 1)).ι → (𝒜' k).ι) (Y' : ∀ k, (𝒜' (k + 1)).ι → E2 → E2)
      (K : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k) (D * P.Hk D M e k)
        (P.Hk D M e k) M M'), K 0 = K₀ ∧
      (∀ k, T.Gen P (𝒜 k) (𝒜 (k + 1)) (π k) (Y k)) ∧
      (∀ k, T.Gen P (𝒜' k) (𝒜' (k + 1)) (π' k) (Y' k)) ∧
      -- `eq:pers-close` and the bounds of `𝔮_k` in `eq:pers-reg`
      (∀ k i j, ∀ ξ ∈ ((𝒜 k).pair i).D, (0 < (K k).q i j ξ →
          ‖T.xf P.sf ((𝒜 k).pair i).toStdGraph ξ -
            T.xf P.sf ((𝒜' k).pair j).toStdGraph ((K k).V i j ξ)‖ ≤ P.th ^ k) ∧
        (K k).q i j ξ ≤ M ∧ ∀ ζ ∈ ((𝒜 k).pair i).D, |(K k).q i j ξ - (K k).q i j ζ| ≤
          CP * M * (P.th ^ k * e ^ P.bet)⁻¹ *
            ‖((𝒜 k).pair i).pos ξ - ((𝒜 k).pair i).pos ζ‖ ^ P.γ) ∧
      -- `eq:pers-monotone` for `𝔮_k`, and `eq:pers-mass`
      (∀ k, (K k).Follows (K (k + 1)) (π k) (Y k) (π' k) (Y' k) ∧
        massOf (𝒜 k) (𝒜' k) (K k).q ≤ massOf (𝒜 (k + 1)) (𝒜' (k + 1)) (K (k + 1)).q +
          ENNReal.ofReal (CP * (P.th ^ k * (η + e ^ P.bet)) * (M + (M + M') * W))) ∧
      -- the functions `𝔮'_k`: the image of the measure, the bounds in `eq:pers-reg`, and `eq:pers-monotone`
      ∀ k, (0 < k ∨ (K₀.Cos (P.ek e 0) ∧ K₀.Edge (P.ek e 0 ^ (2 * P.bet)))) → (K k).Smooth ∧ ∀ j,
        (∀ A : Set E2, MeasurableSet A → ∑' i, ENNReal.ofReal ((𝒜 k).p i) *
            ∫⁻ ξ in {ξ ∈ ((𝒜 k).pair i).D | (K k).V i j ξ ∈ A},
              ENNReal.ofReal ((K k).q i j ξ) ∂((𝒜 k).pair i).chartMeas =
          ENNReal.ofReal ((𝒜' k).p j) *
            ∫⁻ y in A, ENNReal.ofReal ((K k).q' j y) ∂((𝒜' k).pair j).chartMeas) ∧
        (∀ y, 0 ≤ (K k).q' j y ∧ (K k).q' j y ≤ 2 * G * M) ∧
        (∀ y ∈ ((𝒜' k).pair j).D, ∀ y₂ ∈ ((𝒜' k).pair j).D, |(K k).q' j y - (K k).q' j y₂| ≤
          CP * G * M * (P.th ^ k * e ^ P.bet)⁻¹ *
            ‖((𝒜' k).pair j).pos y - ((𝒜' k).pair j).pos y₂‖ ^ P.γ) ∧
        ∀ U', π' k U' = j → ∀ w ∈ ((𝒜' (k + 1)).pair U').D,
          (K (k + 1)).q' U' w ≤ (K k).q' j (Y' k U' w) := by
  obtain ⟨C, hC, D, hD, δ₁, hδ₁, hseq⟩ := couples_seq T P₀ hD₀
  obtain ⟨Cd, r₀, δ₂, hCd, hr₀, hδ₂, hdual⟩ := couples_dual T P₀
  refine ⟨C, hC, D, hD, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT => ?_⟩
  obtain ⟨CP, hCP, η₁, hη₁, e₁, he₁, hseq⟩ := hseq P hP (hδ.trans (min_le_left _ _)) hT
  obtain ⟨η₂, hη₂, e₂, he₂, hsmall⟩ := P.exists_small Cd hCd P.sf_pos hr₀
  have hdual := hdual P hP (hδ.trans (min_le_right _ _)) hT
  have hD0 : 0 ≤ D := by linarith
  have hcA := hD0.trans (P.le_cA hD0)
  have hCd0 : 0 ≤ Cd := by linarith
  have x1 : 0 ≤ Cd * 2 * (P.cA D + 1) := by positivity
  refine ⟨CP + P.cA D + Cd * 2 * (P.cA D + 1), by linarith, min η₁ η₂, lt_min hη₁ hη₂, min e₁ e₂,
    lt_min he₁ he₂, ?_⟩
  intro η e hη hη' he he' w k₀ C₁ 𝒜 𝒜' hE hE' M M' G W hM hM' hG hW hW1 hW2 K₀ d0
  have hS := hsmall 0 e le_rfl hη₂.le he (he'.trans (min_le_right _ _))
  obtain ⟨π, Y, π', Y', K, hK0, g1, g2, hcos, hk⟩ := hseq η e hη (hη'.trans (min_le_left _ _)) he
    (he'.trans (min_le_left _ _)) w k₀ C₁ 𝒜 𝒜' hE hE' M M' G W hM hM' hG hW hW1 hW2 K₀ d0
  have he1 := hS.e_le
  have hth := P.th_pos
  have heβ := Real.rpow_pos_of_pos he P.bet
  have hinv := fun k => P.ek_inv_le (k := k) he he1
  have hHk : ∀ k, P.Hk D M e k ≤ P.cA D * M * (P.th ^ k * e ^ P.bet)⁻¹ := fun k =>
    mul_le_mul_of_nonneg_left (hinv k) (by positivity)
  have hcosk : ∀ k, (0 < k ∨ (K₀.Cos (P.ek e 0) ∧ K₀.Edge (P.ek e 0 ^ (2 * P.bet)))) →
      (K k).Cos (P.ek e k) ∧ (K k).Edge (P.ek e k ^ (2 * P.bet)) := fun k hk' => by
    cases k with
    | zero =>
      rcases hk' with h0 | h0
      · exact absurd h0 (lt_irrefl _)
      · rw [hK0]; exact h0
    | succ k => exact hcos k
  have hd : ∀ k, (0 < k ∨ (K₀.Cos (P.ek e 0) ∧ K₀.Edge (P.ek e 0 ^ (2 * P.bet)))) → _ := fun k hk' =>
    hdual (𝒜 k) (𝒜' k) (hE.pairs k) (hE'.pairs k) _ _ _ _ _ _ (K k) (P.ek_pos he)
      (hS.ek_small (k := k) hCd0).e_le (hS.c0 hCd0) (hS.ek_small (k := k) hCd0).s3 (hcosk k hk').1
      (2 * G) (P.ek e k ^ (2 * P.bet)) (by positivity) hM (P.Hk_nonneg hD0 hM he)
      (Real.rpow_pos_of_pos (P.ek_pos he) _) (hS.ek_small (k := k) hCd0).s2 (hk k).1 (hcosk k hk').2
  -- the Hölder constants of the functions `𝔮'_k`
  have hhol : ∀ k, (0 < k ∨ (K₀.Cos (P.ek e 0) ∧ K₀.Edge (P.ek e 0 ^ (2 * P.bet)))) → ∀ j, ∀ y ∈ ((𝒜' k).pair j).D,
      ∀ y₂ ∈ ((𝒜' k).pair j).D, |(K k).q' j y - (K k).q' j y₂| ≤
        Cd * 2 * (P.cA D + 1) * G * M * (P.th ^ k * e ^ P.bet)⁻¹ *
          ‖((𝒜' k).pair j).pos y - ((𝒜' k).pair j).pos y₂‖ ^ P.γ := fun k hk' j y hy y₂ hy₂ => by
    refine (((hd k hk').2 j).2 y hy y₂ hy₂).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    have k1 := mul_le_mul_of_nonneg_left (hinv k) hM
    calc _ ≤ Cd * (2 * G) * (P.cA D * M * (P.th ^ k * e ^ P.bet)⁻¹ +
          M * (P.th ^ k * e ^ P.bet)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add (hHk k) k1) (by positivity)
      _ = _ := by ring
  have hcont : ∀ k, (0 < k ∨ (K₀.Cos (P.ek e 0) ∧ K₀.Edge (P.ek e 0 ^ (2 * P.bet)))) → ∀ j,
      ContinuousOn ((K k).q' j) ((𝒜' k).pair j).D := fun k hk' j y hy => by
    have hs := (hE'.pairs k j).std.isGen.graph.smallLeaf P.a_pos.le
    obtain ⟨N, hN⟩ : ∃ N, N = Cd * 2 * (P.cA D + 1) * G * M * (P.th ^ k * e ^ P.bet)⁻¹ := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by rw [hN]; positivity
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun x => N * (2 * ‖x - y‖) ^ P.γ) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine (hhol k hk' j x hx y hy).trans ?_
      rw [← hN]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (hs.norm_pos_sub_le hy hx) P.γ_pos.le) hN0
    · have h1 : Continuous fun x : E2 => N * (2 * ‖x - y‖) ^ P.γ :=
        continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const).norm).rpow_const
          fun _ => Or.inr P.γ_pos.le)
      have h2 := (h1.tendsto y).mono_left (nhdsWithin_le_nhds (s := ((𝒜' k).pair j).D))
      simpa [Real.zero_rpow P.γ_pos.ne'] using h2
  refine ⟨π, Y, π', Y', K, hK0, g1, g2, fun k i j ξ hξ => ⟨fun h0 => ?_, (K k).le i j ξ hξ,
    fun ζ hζ => ?_⟩, fun k => ⟨(hk k).2.1, (hk k).2.2.trans (add_le_add le_rfl ?_)⟩,
    fun k hk' => ⟨(hd k hk').1, fun j => ⟨fun A hA => (hd k hk').1.push_eq j hA,
      ((hd k hk').2 j).1, fun y hy y₂ hy₂ => ?_, ?_⟩⟩⟩
  · refine ((K k).dist_le (P.ek_pos he) (hS.ek_small (k := k) hCd0).e_le hξ h0).trans ?_
    refine (P.ek_rpow_le he P.al_bounds.2.1).trans (mul_le_of_le_one_right (pow_nonneg hth.le k) ?_)
    exact Real.rpow_le_one he.le he1 (by linarith [P.bet_pos])
  · refine ((K k).hol i j ξ hξ ζ hζ).trans
      (mul_le_mul_of_nonneg_right ((hHk k).trans ?_) (Real.rpow_nonneg (norm_nonneg _) _))
    have : 0 ≤ M * (P.th ^ k * e ^ P.bet)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right
      (by linarith : P.cA D ≤ CP + P.cA D + Cd * 2 * (P.cA D + 1)) this
    linarith
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) ?_) (by positivity))
    have := pow_nonneg hth.le k
    positivity
  · refine (hhol k hk' j y hy y₂ hy₂).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (norm_nonneg _) _))
    have : 0 ≤ G * M * (P.th ^ k * e ^ P.bet)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right
      (by linarith : Cd * 2 * (P.cA D + 1) ≤ CP + P.cA D + Cd * 2 * (P.cA D + 1)) this
    linarith
  · rintro U' rfl w hw
    have hk1 : 0 < k + 1 ∨ (K₀.Cos (P.ek e 0) ∧ K₀.Edge (P.ek e 0 ^ (2 * P.bet))) := Or.inl (Nat.succ_pos k)
    exact (hk k).2.1.q'_le hT (g2 k) (hd k hk').1 (hd (k + 1) hk1).1 (hcont k hk' _)
      (hcont (k + 1) hk1 _) hw

end Table

end Billiard3D
