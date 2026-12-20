module

public import Billiard3D.Decay.PairedSeq
public import Billiard3D.Decay.Scheme
public import Billiard3D.Persistence.Persistence

/-!
# Paper `prop:persistence` as two tracks

`Persists` collects the conclusions of `persistence`, `sidesOf` is the data of the two sides: the
levels `k + 1` of the couples, multiplied by `L`, if the initial mass is `1/L`. `Persists.paired`: they
are two tracks as in `Table.Paired`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' e₁ h₁ H₁ Hp₁ : ℝ}

/-- The mass does not increase from one level to the next. -/
lemma Couples.Follows.mass_le {K : T.Couples P 𝒢 𝒢' e h H Hp M M'}
    {K₁ : T.Couples P 𝒢₁ 𝒢₁' e₁ h₁ H₁ Hp₁ M M'} {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2}
    {π' : 𝒢₁'.ι → 𝒢'.ι} {Y' : 𝒢₁'.ι → E2 → E2} (hF : K.Follows K₁ π Y π' Y') (hT : T.Adm P)
    (hG : T.Gen P 𝒢 𝒢₁ π Y) (hM : 0 ≤ M) (hHp : 0 ≤ Hp) (hHp₁ : 0 ≤ Hp₁) :
    (∀ U, ∀ z ∈ (𝒢₁.pair U).D, K₁.tot U z ≤ K.tot (π U) (Y U z)) ∧
      massOf 𝒢₁ 𝒢₁' K₁.q ≤ massOf 𝒢 𝒢' K.q := by
  have hle : ∀ U, ∀ z ∈ (𝒢₁.pair U).D, K₁.tot U z ≤ K.tot (π U) (Y U z) := fun U z hz => by
    by_cases h0 : ∃ j, 0 < K₁.q U j z
    · obtain ⟨j, hj⟩ := h0
      rw [Couples.tot_eq hz hj]
      exact (hF.le U j z hz).trans (Couples.q_le_tot hM _ (hG.mem hz))
    · rw [Couples.tot_zero hz h0]
      exact (Couples.tot_mem (K := K) hM (hG.mem hz)).1
  refine ⟨hle, ?_⟩
  have hc := Couples.continuousOn_tot (K := K) hG.pairs hM hHp
  have hc₁ := Couples.continuousOn_tot (K := K₁) hG.pairs₁ hM hHp₁
  have k1 := Couples.tot_univ (K := K) hT hG.pairs hM hHp zero_le_one
  have k2 := Couples.tot_univ (K := K₁) hT hG.pairs₁ hM hHp₁ zero_le_one
  simp only [one_mul, ENNReal.ofReal_one] at k1 k2
  have hm := hG.push hT hc
  have hae := (hT.iterate_Fb_ae (ae_sigma_wMeas hT hG.pairs (K.tot)) 1).1
  rw [Function.iterate_one] at hae
  have k3 := congrArg (fun μ : Measure (E3 × E3) => μ univ) hm
  rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ, k1] at k3
  have hcY : ∀ U, ContinuousOn (fun z => K.tot (π U) (Y U z)) (𝒢₁.pair U).D := fun U =>
    (hc (π U)).comp (hG.continuousOn U) fun z hz => hG.mem hz
  rw [← k2, k3, wMeas_univ hT hG.pairs₁ hc₁, wMeas_univ hT hG.pairs₁ hcY]
  refine tsum_le_tsum fun U => mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [(hG.pairs₁ U).std.isGen.ae_chartMeas] with z hz
  exact ENNReal.ofReal_le_ofReal (hle U z hz)

lemma Evolution.W_le' {w : WParams} {k₀ : ℕ} {C₁ W : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₁ 𝒜)
    (hW : (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W) (k : ℕ) :
    (𝒜 k).W w ≤ ENNReal.ofReal W := by
  have h1 := hE.W_le 0 k
  rw [zero_add] at h1
  refine h1.trans (le_trans (add_le_add ?_ le_rfl) hW)
  refine mul_le_of_le_one_left' ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))

/-- The conclusions of Paper `prop:persistence` for two evolutions, with `𝔮 ≤ 1`: `G` and `W` bound the
densities of the partner maps and the boundaries. -/
structure Persists (T : Table) (P : Params) (C D CP η e G W : ℝ) (𝒜 𝒜' : ℕ → Coll)
    (π : ∀ k, (𝒜 (k + 1)).ι → (𝒜 k).ι) (Y : ∀ k, (𝒜 (k + 1)).ι → E2 → E2)
    (π' : ∀ k, (𝒜' (k + 1)).ι → (𝒜' k).ι) (Y' : ∀ k, (𝒜' (k + 1)).ι → E2 → E2)
    (K : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k) (D * P.Hk D 1 e k)
      (P.Hk D 1 e k) 1 G) : Prop where
  gen : ∀ k, T.Gen P (𝒜 k) (𝒜 (k + 1)) (π k) (Y k)
  gen' : ∀ k, T.Gen P (𝒜' k) (𝒜' (k + 1)) (π' k) (Y' k)
  bound : ∀ k i j, ∀ ξ ∈ ((𝒜 k).pair i).D, (0 < (K k).q i j ξ →
      ‖T.xf P.sf ((𝒜 k).pair i).toStdGraph ξ -
        T.xf P.sf ((𝒜' k).pair j).toStdGraph ((K k).V i j ξ)‖ ≤ P.th ^ k) ∧
    (K k).q i j ξ ≤ 1 ∧ ∀ ζ ∈ ((𝒜 k).pair i).D, |(K k).q i j ξ - (K k).q i j ζ| ≤
      CP * 1 * (P.th ^ k * e ^ P.bet)⁻¹ *
        ‖((𝒜 k).pair i).pos ξ - ((𝒜 k).pair i).pos ζ‖ ^ P.γ
  follows : ∀ k, (K k).Follows (K (k + 1)) (π k) (Y k) (π' k) (Y' k) ∧
    massOf (𝒜 k) (𝒜' k) (K k).q ≤ massOf (𝒜 (k + 1)) (𝒜' (k + 1)) (K (k + 1)).q +
      ENNReal.ofReal (CP * (P.th ^ k * (η + e ^ P.bet)) * (1 + (1 + G) * W))
  dual : ∀ k, (K (k + 1)).Smooth ∧ ∀ j,
    (∀ A : Set E2, MeasurableSet A → ∑' i, ENNReal.ofReal ((𝒜 (k + 1)).p i) *
        ∫⁻ ξ in {ξ ∈ ((𝒜 (k + 1)).pair i).D | (K (k + 1)).V i j ξ ∈ A},
          ENNReal.ofReal ((K (k + 1)).q i j ξ) ∂((𝒜 (k + 1)).pair i).chartMeas =
      ENNReal.ofReal ((𝒜' (k + 1)).p j) *
        ∫⁻ y in A, ENNReal.ofReal ((K (k + 1)).q' j y) ∂((𝒜' (k + 1)).pair j).chartMeas) ∧
    (∀ y, 0 ≤ (K (k + 1)).q' j y ∧ (K (k + 1)).q' j y ≤ 2 * G * 1) ∧
    (∀ y ∈ ((𝒜' (k + 1)).pair j).D, ∀ y₂ ∈ ((𝒜' (k + 1)).pair j).D,
      |(K (k + 1)).q' j y - (K (k + 1)).q' j y₂| ≤
        CP * G * 1 * (P.th ^ (k + 1) * e ^ P.bet)⁻¹ *
          ‖((𝒜' (k + 1)).pair j).pos y - ((𝒜' (k + 1)).pair j).pos y₂‖ ^ P.γ) ∧
    ∀ U', π' (k + 1) U' = j → ∀ w ∈ ((𝒜' (k + 1 + 1)).pair U').D,
      (K (k + 1 + 1)).q' U' w ≤ (K (k + 1)).q' j (Y' (k + 1) U' w)

/-- Paper `prop:persistence` in the form `Persists`. -/
theorem exists_persists (T : Table) (P₀ : Params) : ∃ C ≥ 1, ∃ D ≥ 1, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∃ CP ≥ 1, ∃ η₀ > 0, ∃ e₀ > 0, ∀ η e, 0 ≤ η → η ≤ η₀ →
    0 < e → e ≤ e₀ → ∀ (w : WParams) (k₀ : ℕ) (C₁ : ℝ) (𝒜 𝒜' : ℕ → Coll),
    T.Evolution P w k₀ C₁ 𝒜 → T.Evolution P w k₀ C₁ 𝒜' → ∀ (G W : ℝ), 0 ≤ G → 0 ≤ W →
    (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    (𝒜' 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal W →
    ∀ 𝒢 𝒢' : Coll, 𝒜 0 = 𝒢 → 𝒜' 0 = 𝒢' →
    ∀ K₁ : T.Couples P 𝒢 𝒢' (P.ek e 0) (P.hk C e η 0) (D * P.Hk D 1 e 0) (P.Hk D 1 e 0) 1 G,
    K₁.Dens G →
    ∃ (π : ∀ k, (𝒜 (k + 1)).ι → (𝒜 k).ι) (Y : ∀ k, (𝒜 (k + 1)).ι → E2 → E2)
      (π' : ∀ k, (𝒜' (k + 1)).ι → (𝒜' k).ι) (Y' : ∀ k, (𝒜' (k + 1)).ι → E2 → E2)
      (K : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k) (D * P.Hk D 1 e k)
        (P.Hk D 1 e k) 1 G), HEq (K 0) K₁ ∧ T.Persists P C D CP η e G W 𝒜 𝒜' π Y π' Y' K := by
  obtain ⟨C, hC, D, hD, δ₀, hδ₀, hper⟩ := persistence T P₀ le_rfl
  refine ⟨C, hC, D, hD, δ₀, hδ₀, fun P hP hδ hT => ?_⟩
  obtain ⟨CP, hCP, η₀, hη₀, e₀, he₀, hper⟩ := hper P hP hδ hT
  refine ⟨CP, hCP, η₀, hη₀, e₀, he₀, ?_⟩
  intro η e hη hη' he he' w k₀ C₁ 𝒜 𝒜' hE hE' G W hG hW h1 h2 𝒢 𝒢' h0 h0' K₁ hd
  subst h0 h0'
  obtain ⟨π, Y, π', Y', K, hK, g1, g2, ha, hb', hc⟩ := hper η e hη hη' he he' w k₀ C₁ 𝒜 𝒜' hE hE'
    1 G G W zero_le_one hG hG hW h1 h2 K₁ hd
  exact ⟨π, Y, π', Y', K, heq_of_eq hK, g1, g2, ha, hb',
    fun k => hc (k + 1) (Or.inl (Nat.succ_pos k))⟩

/-- The two sides of a coupling: the levels `k + 1` of the couples, multiplied by `L`, where `1/L` is
the initial mass. -/
def sidesOf {C D η e G : ℝ} (L : ℝ) (𝒜 𝒜' : ℕ → Coll)
    (K : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k) (D * P.Hk D 1 e k)
      (P.Hk D 1 e k) 1 G) : Sides where
  𝒜 := fun k => 𝒜 (k + 1)
  𝒜' := fun k => 𝒜' (k + 1)
  Q := fun k i ξ => L * (K (k + 1)).tot i ξ
  Q' := fun k j y => L * (K (k + 1)).q' j y
  M := fun k => L * (massOf (𝒜 (k + 1)) (𝒜' (k + 1)) (K (k + 1)).q).toReal

set_option maxHeartbeats 1000000 in
/-- **The two sides of Paper `prop:persistence` have the properties `Table.Paired`**, if the initial mass
is `1/L`, `𝔮 ≤ 1` and the densities are at most `G`. -/
theorem Persists.paired {C D CP η e G : ℝ} {𝒜 𝒜' : ℕ → Coll}
    {π : ∀ k, (𝒜 (k + 1)).ι → (𝒜 k).ι} {Y : ∀ k, (𝒜 (k + 1)).ι → E2 → E2}
    {π' : ∀ k, (𝒜' (k + 1)).ι → (𝒜' k).ι} {Y' : ∀ k, (𝒜' (k + 1)).ι → E2 → E2}
    {K : ∀ k, T.Couples P (𝒜 k) (𝒜' k) (P.ek e k) (P.hk C e η k) (D * P.Hk D 1 e k)
      (P.Hk D 1 e k) 1 G} {w : WParams} {k₀ : ℕ} {C₁ L A : ℝ}
    (hK : T.Persists P C D CP η e G (A * P.δ⁻¹) 𝒜 𝒜' π Y π' Y' K) (hT : T.Adm P)
    (hD : 1 ≤ D) (hCP : 1 ≤ CP) (hη : 0 ≤ η) (he : 0 < e) (he1 : e ≤ 1)
    (hE : T.Evolution P w k₀ C₁ 𝒜) (hE' : T.Evolution P w k₀ C₁ 𝒜')
    (hG : 1 ≤ G) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hsm : L * (CP * (η + e ^ P.bet) * (1 + (1 + G) * (A * P.δ⁻¹))) / (1 - P.th) ≤ 1 / 256)
    (hW : (𝒜 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal (A * P.δ⁻¹))
    (hW' : (𝒜' 0).W w + ENNReal.ofReal (C₁ * P.δ⁻¹) ≤ ENNReal.ofReal (A * P.δ⁻¹))
    (hm0 : massOf (𝒜 0) (𝒜' 0) (K 0).q = ENNReal.ofReal L⁻¹) :
    T.Paired P w A (2 * G * L) (L * (CP * G * (P.th * e ^ P.bet)⁻¹)) P.th (1 / 256)
      (sidesOf L 𝒜 𝒜' K).𝒜 (sidesOf L 𝒜 𝒜' K).𝒜' (sidesOf L 𝒜 𝒜' K).Q (sidesOf L 𝒜 𝒜' K).Q'
      (sidesOf L 𝒜 𝒜' K).M := by
  have hδi := inv_pos.2 P.δ_pos
  have hD0 : 0 ≤ D := by linarith
  have hL0 : 0 < L := by linarith
  have hG0 : 0 < G := by linarith
  have hCP0 : 0 < CP := by linarith
  have hth := P.th_pos
  have hth1 := P.th_lt_one
  have h1th : 0 < 1 - P.th := sub_pos.2 hth1
  have heβ := Real.rpow_pos_of_pos he P.bet
  have heβ1 := Real.rpow_le_one he.le he1 P.bet_pos.le
  obtain ⟨g1, g2, ha, hb', hc⟩ := hK
  have hp := hE.pairs
  have hp' := hE'.pairs
  have hHk : ∀ k, 0 ≤ P.Hk D 1 e k := fun k => P.Hk_nonneg hD0 zero_le_one he
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, ∀ k, N k = CP * G * 1 * (P.th ^ (k + 1) * e ^ P.bet)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hN0 : ∀ k, 0 ≤ N k := fun k => by rw [hN]; positivity
  have hNe : ∀ k, L * N k = L * (CP * G * (P.th * e ^ P.bet)⁻¹) * (P.th ^ k)⁻¹ := fun k => by
    rw [hN, pow_succ]; field_simp
  have hcq : ∀ k j, ContinuousOn ((K (k + 1)).q' j) ((𝒜' (k + 1)).pair j).D := fun k j =>
    (hp' (k + 1) j).continuousOn_of_holder (hN0 k) (by rw [hN]; exact ((hc k).2 j).2.2.1)
  -- the masses
  have hfin : ∀ k, massOf (𝒜 k) (𝒜' k) (K k).q ≠ ∞ := fun k =>
    (((K k).massOf_le hT (hE.family k) (hp k)).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ k, m k = L * (massOf (𝒜 k) (𝒜' k) (K k).q).toReal :=
    ⟨_, fun _ => rfl⟩
  have hm' : ∀ k, ENNReal.ofReal (m k) = ENNReal.ofReal L * massOf (𝒜 k) (𝒜' k) (K k).q := fun k => by
    rw [hm, ENNReal.ofReal_mul hL0.le, ENNReal.ofReal_toReal (hfin k)]
  have hmn : ∀ k, 0 ≤ m k := fun k => by rw [hm]; exact mul_nonneg hL0.le ENNReal.toReal_nonneg
  have hm1 : m 0 = 1 := by
    rw [hm, hm0, ENNReal.toReal_ofReal (by positivity), mul_inv_cancel₀ hL0.ne']
  have hF := fun k => (hb' k).1.mass_le hT (g1 k) zero_le_one (hHk k) (hHk (k + 1))
  have anti : ∀ k, m (k + 1) ≤ m k := fun k => by
    rw [hm, hm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin k) (hF k).2) hL0.le
  obtain ⟨c, hcd⟩ : ∃ c, c = L * (CP * (η + e ^ P.bet) * (1 + (1 + G) * (A * P.δ⁻¹))) := ⟨_, rfl⟩
  rw [← hcd] at hsm
  have hc0 : 0 ≤ c := by rw [hcd]; positivity
  have step : ∀ k, m k ≤ m (k + 1) + c * P.th ^ k := fun k => by
    have k1 := (hb' k).2
    have hx : 0 ≤ CP * (P.th ^ k * (η + e ^ P.bet)) * (1 + (1 + G) * (A * P.δ⁻¹)) := by positivity
    have k2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin (k + 1), ENNReal.ofReal_ne_top⟩) k1
    rw [ENNReal.toReal_add (hfin (k + 1)) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx] at k2
    rw [hm, hm, hcd]
    calc _ ≤ L * _ := mul_le_mul_of_nonneg_left k2 hL0.le
      _ = _ := by ring
  have loss : ∀ k n, m (k + n) ≤ m k ∧
      m k ≤ m (k + n) + c / (1 - P.th) * (P.th ^ k - P.th ^ (k + n)) := fun k n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨(anti (k + n)).trans ih.1, ih.2.trans ?_⟩
      have k1 := step (k + n)
      have k2 : c / (1 - P.th) * (P.th ^ k - P.th ^ (k + (n + 1))) =
          c / (1 - P.th) * (P.th ^ k - P.th ^ (k + n)) + c * P.th ^ (k + n) := by
        rw [← add_assoc, pow_succ]; field_simp; ring
      rw [k2]
      change m (k + n) ≤ m (k + (n + 1)) + _ at k1
      linarith
  have loss' : ∀ k n, m k ≤ m (k + n) + 1 / 256 * P.th ^ k := fun k n => by
    have k1 := (loss k n).2
    have k2 : 0 ≤ c / (1 - P.th) := by positivity
    have k3 := pow_pos hth (k + n)
    have k4 := pow_pos hth k
    have k5 := mul_le_mul_of_nonneg_right hsm k4.le
    have k6 := mul_nonneg k2 k3.le
    rw [mul_sub] at k1
    linarith
  have hMe : (sidesOf L 𝒜 𝒜' K).M = fun k => m (k + 1) := funext fun k => (hm (k + 1)).symm
  rw [hMe]
  dsimp only [sidesOf]
  refine ⟨⟨fun k => hE.family _, fun k => hp _, fun k => hE.W_le' hW _,
      fun k i ξ hξ => ?_, fun k i ξ hξ ζ hζ => ?_, fun k => ⟨π (k + 1), Y (k + 1), g1 _, fun U z hz =>
        mul_le_mul_of_nonneg_left ((hF (k + 1)).1 U z hz) hL0.le⟩, fun k => ?_⟩,
    ⟨fun k => hE'.family _, fun k => hp' _, fun k => hE'.W_le' hW' _,
      fun k j y hy => ?_, fun k j y hy y₂ hy₂ => ?_, fun k => ⟨π' (k + 1), Y' (k + 1), g2 _,
        fun U z hz => mul_le_mul_of_nonneg_left
          (((hc k).2 (π' (k + 1) U)).2.2.2 U rfl z hz) hL0.le⟩, fun k => ?_⟩,
    ⟨fun k => ?_, fun k => ?_, fun k n => ?_⟩, fun k g c hg _ hgc => ?_⟩
  · have k1 := Couples.tot_mem (K := K (k + 1)) zero_le_one hξ
    refine ⟨mul_nonneg hL0.le k1.1, ?_⟩
    have := mul_le_mul_of_nonneg_left k1.2 hL0.le
    nlinarith
  · have k1 := Couples.tot_holder (K := K (k + 1)) (i := i) zero_le_one (hN0 k)
      (fun j ξ hξ ζ hζ => ((ha (k + 1) i j ξ hξ).2.2 ζ hζ).trans (mul_le_mul_of_nonneg_right
        (by
          rw [hN]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))) hξ hζ
    rw [← mul_sub, abs_mul, abs_of_pos hL0, ← hNe, mul_assoc]
    exact mul_le_mul_of_nonneg_left k1 hL0.le
  · rw [hm' (k + 1)]
    exact Couples.tot_univ (K := K (k + 1)) hT (hp _) zero_le_one (hHk _) hL0.le
  · have k1 := ((hc k).2 j).2.1 y
    refine ⟨mul_nonneg hL0.le k1.1, ?_⟩
    have := mul_le_mul_of_nonneg_left k1.2 hL0.le
    linarith
  · have k1 := ((hc k).2 j).2.2.1 y hy y₂ hy₂
    rw [← hN] at k1
    rw [← mul_sub, abs_mul, abs_of_pos hL0, ← hNe, mul_assoc]
    exact mul_le_mul_of_nonneg_left k1 hL0.le
  · have k1 := (hc k).1.lintegral_q' hT (hp _) (hp' _) (hcq k) hL0.le (g := fun _ => 1)
      measurable_const
    have k2 := Couples.lintegral_tot (K := K (k + 1)) hT (hp _) zero_le_one (hHk _) hL0.le
      (g := fun _ => 1) measurable_const
    rw [lintegral_one] at k1 k2
    rw [k1, ← k2, hm' (k + 1)]
    exact Couples.tot_univ (K := K (k + 1)) hT (hp _) zero_le_one (hHk _) hL0.le
  · have k1 := loss' 0 (k + 1)
    rw [zero_add, hm1, pow_zero] at k1
    linarith
  · have k1 := (loss 0 (k + 1)).1
    rw [zero_add, hm1] at k1
    exact k1
  · have e : k + n + 1 = k + 1 + n := by ring
    rw [e]
    refine ⟨(loss (k + 1) n).1, (loss' (k + 1) n).trans ?_⟩
    have : P.th ^ (k + 1) ≤ P.th ^ k := pow_le_pow_of_le_one hth.le hth1.le (Nat.le_succ k)
    linarith
  · have hdist : ∀ i j, ∀ ξ ∈ ((𝒜 (k + 1)).pair i).D, 0 < (K (k + 1)).q i j ξ →
        T.xf P.sf ((𝒜 (k + 1)).pair i).toStdGraph ξ ∈ T.Sigma P.sf ∧
        T.xf P.sf ((𝒜' (k + 1)).pair j).toStdGraph ((K (k + 1)).V i j ξ) ∈ T.Sigma P.sf ∧
        ‖T.xf P.sf ((𝒜 (k + 1)).pair i).toStdGraph ξ -
          T.xf P.sf ((𝒜' (k + 1)).pair j).toStdGraph ((K (k + 1)).V i j ξ)‖ ≤ P.th ^ k :=
      fun i j ξ hξ h0 => ⟨((hp _ i).flat_point hT hξ).2.2.1,
        ((hp' _ j).flat_point hT (((K (k + 1)).part i j).partner ξ hξ h0).mem).2.2.1,
        ((ha (k + 1) i j ξ hξ).1 h0).trans (pow_le_pow_of_le_one hth.le hth1.le (Nat.le_succ k))⟩
    have r1 := Couples.lintegral_tot (K := K (k + 1)) hT (hp _) zero_le_one (hHk _) hL0.le hg
    have r2 := (hc k).1.lintegral_q' hT (hp _) (hp' _) (hcq k) hL0.le hg
    have s1 := (K (k + 1)).sum_le_of_close hT (hp _)
      (F := fun i _ ξ => g (T.xf P.sf ((𝒜 (k + 1)).pair i).toStdGraph ξ))
      (F' := fun i j ξ => g (T.xf P.sf ((𝒜' (k + 1)).pair j).toStdGraph ((K (k + 1)).V i j ξ)))
      fun i j ξ hξ h0 => by
        obtain ⟨a1, a2, a3⟩ := hdist i j ξ hξ h0
        exact hgc _ a1 _ a2 a3
    have s2 := (K (k + 1)).sum_le_of_close hT (hp _)
      (F' := fun i _ ξ => g (T.xf P.sf ((𝒜 (k + 1)).pair i).toStdGraph ξ))
      (F := fun i j ξ => g (T.xf P.sf ((𝒜' (k + 1)).pair j).toStdGraph ((K (k + 1)).V i j ξ)))
      fun i j ξ hξ h0 => by
        obtain ⟨a1, a2, a3⟩ := hdist i j ξ hξ h0
        rw [norm_sub_rev] at a3
        exact hgc _ a2 _ a1 a3
    have hmk : c * ENNReal.ofReal (m (k + 1)) =
        ENNReal.ofReal L * (c * massOf (𝒜 (k + 1)) (𝒜' (k + 1)) (K (k + 1)).q) := by
      rw [hm']; ring
    rw [r1, r2, hmk, ← mul_add, ← mul_add]
    exact ⟨mul_le_mul_right s1 _, mul_le_mul_right s2 _⟩

end Table

end Billiard3D
