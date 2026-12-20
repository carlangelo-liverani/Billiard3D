module

public import Billiard3D.Decay.WeightedFamily
public import Billiard3D.Persistence.CouplesIter
public import Billiard3D.Persistence.CouplesNumbers

/-!
# The starting couples of Paper `prop:persistence`, from Paper `prop:first`

The coupling given by `first_encounter_pos` is a countable set of couples `(ℓ_i, ℓ'_i')`, with functions
`𝔮_j`, `j = (i,i')`, of mass `m_j`. The two families with weights `p_i m_j / S`, `S = ∑ p_i m_j`, and pairs
`ℓ_i`, `ℓ'_i'`, the first ones translated by `v_j`, are in couples `j = j` with the functions
`𝔮_j / (K₀ m_j) ≤ 1`, whose mass is `1/K₀`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' : Coll} {J : Type} [Countable J]

/-- The pairs `ℓ_{i_j}`, translated by `v_j`, with weights `c_j`. -/
def mix (𝒢 : Coll) (i : J → 𝒢.ι) (v : J → Fin 3 → ℤ) (c : J → ℝ) (hc : ∀ j, 0 < c j) : Coll :=
  ⟨J, c, fun j => (𝒢.pair (i j)).shift (v j), hc⟩

/-- The family `mix` with the weights `a_j / S`, and the multiples `κ_i` of the pairs of `𝒢` that have
on the torus the measure of `S` times this family. -/
lemma exists_mix (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) (w : WParams) (i : J → 𝒢.ι)
    (v : J → Fin 3 → ℤ) {a : J → ℝ} (_ha : ∀ j, 0 < a j) {S : ℝ} (hS : HasSum a S) (hS0 : 0 < S)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hle : ∀ i₀, ∑' j : {j // i j = i₀}, ENNReal.ofReal (a j) ≤ ENNReal.ofReal (θ * 𝒢.p i₀))
    {b : ℝ} (hb : ∀ j, (𝒢.pair (i j)).bdry ≤ b) (hc : ∀ j, 0 < S⁻¹ * a j) :
    P.IsGenFamily (mix 𝒢 i v _ hc) ∧ (∀ j, T.IsPair P ((mix 𝒢 i v _ hc).pair j)) ∧
    (mix 𝒢 i v _ hc).W w ≤ ENNReal.ofReal ((1 + w.Λ) * b) ∧ ∃ κ : 𝒢.ι → ℝ, (∀ i, 0 ≤ κ i) ∧
      (∀ i, κ i ≤ θ) ∧ ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
        ∫⁻ x, f x ∂(T.wMeas P 𝒢 fun i _ => κ i) =
          ENNReal.ofReal S * ∫⁻ x, f x ∂(T.flatMeasColl P.sf (mix 𝒢 i v _ hc)) := by
  have hpm : ∀ j, T.IsPair P ((mix 𝒢 i v _ hc).pair j) := fun j => (hp (i j)).shift
  have hsum : HasSum (fun j => S⁻¹ * a j) 1 := by
    have := hS.mul_left S⁻¹
    rwa [inv_mul_cancel₀ hS0.ne'] at this
  have hg : P.IsGenFamily (mix 𝒢 i v _ hc) := ⟨fun j => (hpm j).std.isGen.toIsGenStdPair, hsum⟩
  refine ⟨hg, hpm, ?_, fun i₀ => (𝒢.p i₀)⁻¹ * (∑' j : {j // i j = i₀}, ENNReal.ofReal (a j)).toReal,
    fun i₀ => mul_nonneg (inv_pos.2 (𝒢.p_pos i₀)).le ENNReal.toReal_nonneg, fun i₀ => ?_,
    fun f hf hfp => ?_⟩
  · calc (mix 𝒢 i v _ hc).W w
        ≤ ∑' j, ENNReal.ofReal ((mix 𝒢 i v _ hc).p j) * ENNReal.ofReal ((1 + w.Λ) * b) := by
          refine tsum_le_tsum fun j => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          have h1 := hpm j
          exact (w.pairW_le h1.std.isGen.toIsGenStdPair).trans
            (mul_le_mul_of_nonneg_left (hb j) w.one_add_Λ_pos.le)
      _ = _ := by rw [ENNReal.tsum_mul_right, Coll.sum_p_eq hg, one_mul]
  · rw [inv_mul_le_iff₀ (𝒢.p_pos i₀), mul_comm]
    refine ENNReal.toReal_le_of_le_ofReal (by have := 𝒢.p_pos i₀; positivity) (hle i₀)
  · rw [lintegral_wMeas hT hp (d := fun i₀ _ => (𝒢.p i₀)⁻¹ *
      (∑' j : {j // i j = i₀}, ENNReal.ofReal (a j)).toReal) (fun _ => continuousOn_const) hf,
      ← wMeas_one hT hpm, lintegral_wMeas hT hpm (d := fun _ _ => 1)
        (fun _ => continuousOn_const) hf, ← ENNReal.tsum_mul_left]
    obtain ⟨I, hI⟩ : ∃ I : 𝒢.ι → ℝ≥0∞, ∀ i₀, I i₀ =
        ∫⁻ ξ, f (T.xf P.sf (𝒢.pair i₀).toStdGraph ξ) ∂(𝒢.pair i₀).chartMeas := ⟨_, fun _ => rfl⟩
    have e1 : ∀ j : J, ENNReal.ofReal S * (ENNReal.ofReal ((mix 𝒢 i v _ hc).p j) *
        ∫⁻ ξ, ENNReal.ofReal 1 * f (T.xf P.sf ((mix 𝒢 i v _ hc).pair j).toStdGraph ξ)
          ∂((mix 𝒢 i v _ hc).pair j).chartMeas) = ENNReal.ofReal (a j) * I (i j) := fun j => by
      have e2 : ENNReal.ofReal S * ENNReal.ofReal ((mix 𝒢 i v _ hc).p j) =
          ENNReal.ofReal (a j) := by
        rw [← ENNReal.ofReal_mul hS0.le]
        congr 1
        show S * (S⁻¹ * a j) = a j
        field_simp
      rw [← mul_assoc, e2, hI]
      congr 1
      refine lintegral_congr fun ξ => ?_
      rw [ENNReal.ofReal_one, one_mul]
      exact (congrArg f (xf_shift P.sf (𝒢.pair (i j)).toStdGraph ξ)).trans (hfp _ _)
    have e3 : ∑' j : J, ENNReal.ofReal (a j) * I (i j) =
        ∑' i₀, (∑' j : {j // i j = i₀}, ENNReal.ofReal (a j)) * I i₀ := by
      rw [← (Equiv.sigmaFiberEquiv i).tsum_eq, tsum_sigma']
      refine tsum_congr fun i₀ => ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun j => ?_
      obtain ⟨j, rfl⟩ := j
      rfl
    refine (Eq.trans ?_ e3.symm).trans (tsum_congr e1).symm
    refine tsum_congr fun i₀ => ?_
    have hfin : ∑' j : {j // i j = i₀}, ENNReal.ofReal (a j) ≠ ∞ :=
      ((hle i₀).trans_lt ENNReal.ofReal_lt_top).ne
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hI, ← mul_assoc,
      ← ENNReal.ofReal_mul (𝒢.p_pos i₀).le, mul_inv_cancel_left₀ (𝒢.p_pos i₀).ne',
      ENNReal.ofReal_toReal hfin]

/-- The properties of a couple of Paper `prop:first` used below. -/
structure FirstProps (P : Params) {η : ℝ} (K : Coupling T P η 𝒢 𝒢') (K₀ e : ℝ) (j : 𝒢.ι × 𝒢'.ι) :
    Prop where
  bdry : (𝒢.pair j.1).bdry ≤ K₀ * P.δ⁻¹ ∧ (𝒢'.pair j.2).bdry ≤ K₀ * P.δ⁻¹
  hol : ∃ M, (∀ ξ, K.q j.1 j.2 ξ ≤ M) ∧ M ≤ K₀ * ∫ ξ, K.q j.1 j.2 ξ ∂(𝒢.pair j.1).chartMeas ∧
    ∀ ξ ∈ (𝒢.pair j.1).D, ∀ ζ ∈ (𝒢.pair j.1).D,
      |K.q j.1 j.2 ξ - K.q j.1 j.2 ζ| ≤ e ^ (-(2 * P.bet * P.γ)) * M *
        ‖T.xf P.sf (𝒢.pair j.1).toStdGraph ξ - T.xf P.sf (𝒢.pair j.1).toStdGraph ζ‖ ^ P.γ ∧
      |K.q j.1 j.2 ξ - K.q j.1 j.2 ζ| ≤ e ^ (-(2 * P.bet * P.γ)) * M *
        ‖(𝒢.pair j.1).pos ξ - (𝒢.pair j.1).pos ζ‖ ^ P.γ
  edge : ∃ M, (∀ ξ, K.q j.1 j.2 ξ ≤ M) ∧ M ≤ K₀ * ∫ ξ, K.q j.1 j.2 ξ ∂(𝒢.pair j.1).chartMeas ∧
    ∀ ξ ∈ (𝒢.pair j.1).D, K.q j.1 j.2 ξ ≤
      M * ((e ^ (2 * P.bet))⁻¹ * Metric.infDist ξ (𝒢.pair j.1).Dᶜ)
  gap : ∀ ξ ∈ (𝒢.pair j.1).D, 0 < K.q j.1 j.2 ξ →
    ‖(𝒢.pair j.1).vel ξ - (𝒢'.pair j.2).vel (K.V j.1 j.2 ξ)‖ ≤ e ∧
    ‖tshift (K.v j.1 j.2) (T.xf P.sf (𝒢.pair j.1).toStdGraph ξ) -
      T.xf P.sf (𝒢'.pair j.2).toStdGraph (K.V j.1 j.2 ξ)‖ ≤ e ^ (2 * P.bet)
  dens : ∀ A : Set E2, MeasurableSet A →
    (𝒢.pair j.1).chartMeas {ξ | 0 < K.q j.1 j.2 ξ ∧ K.V j.1 j.2 ξ ∈ A} ≤
      ENNReal.ofReal K₀ * (𝒢'.pair j.2).chartMeas A

lemma norm_snd_sigma {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) : ‖x.2‖ = 1 :=
  (sigma_subset_Omega P.sf_pos.le hx).2.1

set_option maxHeartbeats 1000000 in
/-- The mass of the couples `𝔮_j / (K₀ m_j)`. -/
lemma massOf_start {η : ℝ} (K : Coupling T P η 𝒢 𝒢') {J : Type} [Countable J] (s : J → 𝒢.ι × 𝒢'.ι)
    (hp : ∀ i, T.IsPair P (𝒢.pair i)) {K₀ e h H Hp M M' : ℝ} (hK₀ : 0 < K₀)
    (hm : ∀ j, 0 < ∫ ξ, K.q (s j).1 (s j).2 ξ ∂(𝒢.pair (s j).1).chartMeas) {c : J → ℝ}
    (hc : ∀ j, 0 < c j) (hg : P.IsGenFamily (mix 𝒢 (fun j => (s j).1) (fun j => K.v (s j).1 (s j).2) c hc))
    (K₁ : T.Couples P (mix 𝒢 (fun j => (s j).1) (fun j => K.v (s j).1 (s j).2) c hc)
        (mix 𝒢' (fun j => (s j).2) (fun _ => 0) c hc) e h H Hp M M')
    (qd : ∀ (a : J) ξ, K₁.q a a ξ =
        (K₀ * ∫ ζ, K.q (s a).1 (s a).2 ζ ∂(𝒢.pair (s a).1).chartMeas)⁻¹ * K.q (s a).1 (s a).2 ξ)
    (qo : ∀ a b : J, a ≠ b → ∀ ξ, K₁.q a b ξ = 0) :
    massOf (mix 𝒢 (fun j => (s j).1) (fun j => K.v (s j).1 (s j).2) c hc)
      (mix 𝒢' (fun j => (s j).2) (fun _ => 0) c hc) K₁.q = ENNReal.ofReal K₀⁻¹ := by
  obtain ⟨m, hmd⟩ : ∃ m : J → ℝ, ∀ j, m j = ∫ ξ, K.q (s j).1 (s j).2 ξ ∂(𝒢.pair (s j).1).chartMeas :=
    ⟨_, fun _ => rfl⟩
  simp only [← hmd] at hm qd
  obtain ⟨q, hq⟩ : ∃ q : J → J → E2 → ℝ, ∀ a b ξ, q a b ξ = K₁.q a b ξ := ⟨_, fun _ _ _ => rfl⟩
  have qd' : ∀ a ξ, q a a ξ = (K₀ * m a)⁻¹ * K.q (s a).1 (s a).2 ξ := fun a ξ => (hq a a ξ).trans (qd a ξ)
  have qo' : ∀ a b, a ≠ b → ∀ ξ, q a b ξ = 0 := fun a b h ξ => (hq a b ξ).trans (qo a b h ξ)
  have hprob : ∀ a, IsProbabilityMeasure (𝒢.pair (s a).1).chartMeas := fun a =>
    ⟨(hp _).std.isGen.chartMeas_univ⟩
  have h1 : ∀ a, ∑' b, ∫⁻ ξ, ENNReal.ofReal (K₁.q a b ξ) ∂(𝒢.pair (s a).1).chartMeas =
      ENNReal.ofReal K₀⁻¹ := fun a => by
    have h0 : ∑' b, ∫⁻ ξ, ENNReal.ofReal (q a b ξ) ∂(𝒢.pair (s a).1).chartMeas =
        ENNReal.ofReal K₀⁻¹ := by
      rw [tsum_eq_single a fun b hb => by simp [qo' a b hb.symm]]
      have hint : Integrable (K.q (s a).1 (s a).2) (𝒢.pair (s a).1).chartMeas :=
        Integrable.of_bound (K.meas_q _ _).aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (K.q_nonneg _ _ _)]; exact K.q_le _ _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal ((hint.const_mul (K₀ * m a)⁻¹).congr
        (ae_of_all _ fun ξ => (qd' a ξ).symm)) (ae_of_all _ fun ξ => by
          rw [qd']
          exact mul_nonneg (inv_pos.2 (mul_pos hK₀ (hm a))).le (K.q_nonneg _ _ _))]
      congr 1
      rw [integral_congr_ae (ae_of_all _ fun ξ => qd' a ξ), integral_const_mul, ← hmd]
      have := (hm a).ne'
      field_simp
    exact (tsum_congr fun b => lintegral_congr fun ξ => congrArg ENNReal.ofReal (hq a b ξ)).symm.trans h0
  have h2 : ∑' a : J, ENNReal.ofReal (c a) = 1 := Coll.sum_p_eq hg
  have h3 : ∑' a : J, ENNReal.ofReal (c a) * ENNReal.ofReal K₀⁻¹ = ENNReal.ofReal K₀⁻¹ := by
    rw [ENNReal.tsum_mul_right, h2, one_mul]
  exact (tsum_congr fun a => congrArg (_ * ·) (h1 a)).trans h3

/-- **The starting couples**, on the diagonal of the two families `mix`. -/
theorem exists_start (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i))
    (hp' : ∀ i, T.IsPair P (𝒢'.pair i)) {η : ℝ} (_hη : 0 ≤ η)
    (K : Coupling T P η 𝒢 𝒢') {J : Type} [Countable J] (s : J → 𝒢.ι × 𝒢'.ι)
    {K₀ e C D : ℝ} (hK₀ : 1 ≤ K₀) (he : 0 < e) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hF : ∀ j, FirstProps P K K₀ e (s j))
    (hm : ∀ j, 0 < ∫ ξ, K.q (s j).1 (s j).2 ξ ∂(𝒢.pair (s j).1).chartMeas) {c : J → ℝ}
    (hc : ∀ j, 0 < c j) (hg : P.IsGenFamily (mix 𝒢 (fun j => (s j).1) (fun j => K.v (s j).1 (s j).2) c hc)) :
    ∃ K₁ : T.Couples P (mix 𝒢 (fun j => (s j).1) (fun j => K.v (s j).1 (s j).2) c hc)
        (mix 𝒢' (fun j => (s j).2) (fun _ => 0) c hc)
        (P.ek e 0) (P.hk C e η 0) (D * P.Hk D 1 e 0) (P.Hk D 1 e 0) 1 K₀,
      K₁.Dens K₀ ∧ K₁.Edge (P.ek e 0 ^ (2 * P.bet)) ∧
        massOf (mix 𝒢 (fun j => (s j).1) (fun j => K.v (s j).1 (s j).2) c hc)
          (mix 𝒢' (fun j => (s j).2) (fun _ => 0) c hc) K₁.q = ENNReal.ofReal K₀⁻¹ ∧
      (∀ (a : J) ξ, K₁.q a a ξ =
        (K₀ * ∫ ζ, K.q (s a).1 (s a).2 ζ ∂(𝒢.pair (s a).1).chartMeas)⁻¹ * K.q (s a).1 (s a).2 ξ) ∧
      (∀ a b : J, a ≠ b → ∀ ξ, K₁.q a b ξ = 0) ∧ ∀ (a b : J) ξ, K₁.V a b ξ = K.V (s a).1 (s a).2 ξ := by
  classical
  have hK0 : 0 < K₀ := by linarith
  have hD0 : 0 ≤ D := by linarith
  have eek : P.ek e 0 = e := by simp [Params.ek]
  have hhk : η ≤ P.hk C e η 0 := by
    have := P.cH_nonneg hC
    have := Real.rpow_pos_of_pos he P.al
    simp only [Params.hk, pow_zero, one_mul]
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = e ^ (-(2 * P.bet * P.γ)) := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Real.rpow_pos_of_pos he _
  have hNH : N ≤ P.Hk D 1 e 0 := by
    have h1 := P.le_cA hD0
    have h2 : ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ = N := by
      rw [hN, ← Real.rpow_mul he.le, Real.rpow_neg he.le]
    rw [Params.Hk, eek, h2, mul_one]
    nlinarith
  have hHk0 := P.Hk_nonneg (k := 0) hD0 zero_le_one he
  have hNH' : N ≤ D * P.Hk D 1 e 0 := hNH.trans (le_mul_of_one_le_left hHk0 hD)
  obtain ⟨m, hmd⟩ : ∃ m : J → ℝ, ∀ j, m j = ∫ ξ, K.q (s j).1 (s j).2 ξ ∂(𝒢.pair (s j).1).chartMeas :=
    ⟨_, fun _ => rfl⟩
  simp only [← hmd] at hm
  have hKm : ∀ j, 0 < K₀ * m j := fun j => mul_pos hK0 (hm j)
  obtain ⟨q, hq⟩ : ∃ q : J → J → E2 → ℝ, ∀ a b ξ, q a b ξ =
      if a = b then (K₀ * m a)⁻¹ * K.q (s a).1 (s a).2 ξ else 0 := ⟨_, fun _ _ _ => rfl⟩
  have qd : ∀ a ξ, q a a ξ = (K₀ * m a)⁻¹ * K.q (s a).1 (s a).2 ξ := fun a ξ => by rw [hq, ite_eq_left rfl]
  have qo : ∀ a b, a ≠ b → ∀ ξ, q a b ξ = 0 := fun a b h ξ => by rw [hq, ite_eq_right h]
  have qpos : ∀ a b ξ, 0 < q a b ξ → a = b ∧ 0 < K.q (s a).1 (s a).2 ξ := fun a b ξ h => by
    by_cases hab : a = b
    · subst hab
      rw [qd] at h
      exact ⟨rfl, (mul_pos_iff_of_pos_left (inv_pos.2 (hKm a))).1 h⟩
    · rw [qo a b hab] at h; exact absurd h (lt_irrefl _)
  have q0 : ∀ a b ξ, 0 ≤ q a b ξ := fun a b ξ => by
    by_cases hab : a = b
    · subst hab
      rw [qd]
      exact mul_nonneg (inv_pos.2 (hKm a)).le (K.q_nonneg _ _ _)
    · rw [qo a b hab]
  have q1 : ∀ a b ξ, q a b ξ ≤ 1 := fun a b ξ => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨M, h1, h2, -⟩ := (hF a).hol
      rw [← hmd] at h2
      rw [qd, inv_mul_le_iff₀ (hKm a), mul_one]
      exact (h1 ξ).trans h2
    · rw [qo a b hab]; exact zero_le_one
  have qmeas : ∀ a b, Measurable (q a b) := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [show q a a = fun ξ => (K₀ * m a)⁻¹ * K.q (s a).1 (s a).2 ξ from funext (qd a)]
      exact (K.meas_q _ _).const_mul _
    · rw [show q a b = fun _ => 0 from funext (qo a b hab)]; exact measurable_const
  -- the Hölder bounds
  have scale : ∀ a (x y X M : ℝ), M ≤ K₀ * m a → 0 ≤ X → |x - y| ≤ N * M * X →
      |(K₀ * m a)⁻¹ * x - (K₀ * m a)⁻¹ * y| ≤ N * X := fun a x y X M h1 h2 h3 => by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (hKm a)), inv_mul_le_iff₀ (hKm a)]
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hN0.le h2)
    linarith [this]
  have qhol : ∀ a b, ∀ ξ ∈ (𝒢.pair (s a).1).D, ∀ ζ ∈ (𝒢.pair (s a).1).D,
      |q a b ξ - q a b ζ| ≤ N * ‖T.xf P.sf (𝒢.pair (s a).1).toStdGraph ξ -
        T.xf P.sf (𝒢.pair (s a).1).toStdGraph ζ‖ ^ P.γ ∧
      |q a b ξ - q a b ζ| ≤ N * ‖(𝒢.pair (s a).1).pos ξ -
        (𝒢.pair (s a).1).pos ζ‖ ^ P.γ := fun a b ξ hξ ζ hζ => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨M, -, h2, h3⟩ := (hF a).hol
      rw [← hmd] at h2
      rw [← hN] at h3
      rw [qd, qd]
      exact ⟨scale a _ _ _ M h2 (Real.rpow_nonneg (norm_nonneg _) _) (h3 ξ hξ ζ hζ).1,
        scale a _ _ _ M h2 (Real.rpow_nonneg (norm_nonneg _) _) (h3 ξ hξ ζ hζ).2⟩
    · rw [qo a b hab, qo a b hab, sub_zero, abs_zero]
      exact ⟨by positivity, by positivity⟩
  -- the partners
  have hpar : ∀ a, ∀ ξ ∈ (𝒢.pair (s a).1).D, 0 < K.q (s a).1 (s a).2 ξ →
      T.IsPartner P.sf ((𝒢'.pair (s a).2).shift 0).toStdGraph
        (T.xf P.sf ((𝒢.pair (s a).1).shift (K.v (s a).1 (s a).2)).toStdGraph ξ) (K.V (s a).1 (s a).2 ξ)
          (K.u (s a).1 (s a).2 ξ) := fun a ξ hξ h => by
    have h1 := (K.partner (s a).1 (s a).2 ξ hξ h).1
    refine ⟨h1.mem, h1.abs_le, ?_⟩
    have e1 := xf_shift (T := T) (v := K.v (s a).1 (s a).2) P.sf (𝒢.pair (s a).1).toStdGraph ξ
    have e2 := xf_shift (T := T) (v := 0) P.sf (𝒢'.pair (s a).2).toStdGraph (K.V (s a).1 (s a).2 ξ)
    rw [tshift_zero] at e2
    exact (congrArg (fun x => (flow0 (K.u (s a).1 (s a).2 ξ) x).1) e2).trans
      (h1.pos.trans (congrArg Prod.fst e1).symm)
  have hu : ∀ a, ∀ ξ ∈ (𝒢.pair (s a).1).D, 0 < K.q (s a).1 (s a).2 ξ →
      |K.u (s a).1 (s a).2 ξ| ≤ e ^ (2 * P.bet) := fun a ξ hξ h => by
    have h1 := (K.partner (s a).1 (s a).2 ξ hξ h).1
    refine le_trans ?_ ((hF a).gap ξ hξ h).2
    have h2 := norm_snd_sigma ((hp' (s a).2).flat_point hT h1.mem).2.2.1
    refine le_trans (le_of_eq ?_) (norm_fst_le _)
    rw [Prod.fst_sub, ← h1.pos]
    show _ = ‖(T.xf P.sf (𝒢'.pair (s a).2).toStdGraph (K.V (s a).1 (s a).2 ξ)).1 +
      K.u (s a).1 (s a).2 ξ • (T.xf P.sf (𝒢'.pair (s a).2).toStdGraph (K.V (s a).1 (s a).2 ξ)).2 -
      (T.xf P.sf (𝒢'.pair (s a).2).toStdGraph (K.V (s a).1 (s a).2 ξ)).1‖
    rw [add_sub_cancel_left, norm_smul, h2, mul_one, Real.norm_eq_abs]
  have hdens : ∀ a b, ∀ A : Set E2, MeasurableSet A → ENNReal.ofReal (c a) *
      (𝒢.pair (s a).1).chartMeas {ξ ∈ (𝒢.pair (s a).1).D | 0 < q a b ξ ∧ K.V (s a).1 (s a).2 ξ ∈ A} ≤
        if a = b then ENNReal.ofReal (K₀ * c b) * (𝒢'.pair (s b).2).chartMeas A else 0 :=
    fun a b A hA => by
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, mul_comm K₀, ENNReal.ofReal_mul (hc a).le, mul_assoc]
        refine mul_le_mul_right ((measure_mono fun ξ hξ => ?_).trans ((hF a).dens A hA)) _
        exact ⟨(qpos _ _ _ hξ.2.1).2, hξ.2.2⟩
      · rw [ite_eq_right hab]
        have : {ξ ∈ (𝒢.pair (s a).1).D | 0 < q a b ξ ∧ K.V (s a).1 (s a).2 ξ ∈ A} = ∅ :=
          eq_empty_of_forall_notMem fun ξ hξ => hab (qpos _ _ _ hξ.2.1).1
        rw [this, measure_empty, mul_zero]
  have hdens' : ∀ b, ∀ A : Set E2, MeasurableSet A → ∑' a, ENNReal.ofReal (c a) *
      (𝒢.pair (s a).1).chartMeas {ξ ∈ (𝒢.pair (s a).1).D | 0 < q a b ξ ∧ K.V (s a).1 (s a).2 ξ ∈ A} ≤
        ENNReal.ofReal (K₀ * c b) * (𝒢'.pair (s b).2).chartMeas A := fun b A hA => by
    refine (tsum_le_tsum fun a => hdens a b A hA).trans_eq ?_
    rw [tsum_eq_single b fun a ha => ite_eq_right ha, ite_eq_left rfl]
  have hae : ∀ a, ∀ᵐ ξ ∂(𝒢.pair (s a).1).chartMeas, ξ ∈ (𝒢.pair (s a).1).D := fun a =>
    (hp _).std.isGen.ae_chartMeas
  have hpush : ∀ b, ∀ A : Set E2, MeasurableSet A → ∑' a, ENNReal.ofReal (c a) *
      ∫⁻ ξ in {ξ ∈ (𝒢.pair (s a).1).D | K.V (s a).1 (s a).2 ξ ∈ A}, ENNReal.ofReal (q a b ξ)
        ∂(𝒢.pair (s a).1).chartMeas ≤
        ENNReal.ofReal (K₀ * c b) * (𝒢'.pair (s b).2).chartMeas A := fun b A hA => by
    refine le_trans (tsum_le_tsum fun a => mul_le_mul_right ?_ _) (hdens' b A hA)
    have hms : MeasurableSet {ξ | 0 < q a b ξ} := measurableSet_lt measurable_const (qmeas a b)
    calc _ ≤ ∫⁻ ξ in {ξ ∈ (𝒢.pair (s a).1).D | K.V (s a).1 (s a).2 ξ ∈ A},
          {ξ | 0 < q a b ξ}.indicator 1 ξ ∂(𝒢.pair (s a).1).chartMeas := by
          refine lintegral_mono fun ξ => ?_
          by_cases h : 0 < q a b ξ
          · rw [indicator_of_mem (show ξ ∈ {ξ | 0 < q a b ξ} from h), Pi.one_apply]
            exact ENNReal.ofReal_le_one.2 (q1 a b ξ)
          · dsimp only
            rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)]; exact zero_le
      _ ≤ _ := by
          rw [lintegral_indicator_one hms, Measure.restrict_apply hms]
          exact measure_mono fun ξ hξ => ⟨hξ.2.1, hξ.1, hξ.2.2⟩
  have hprob : ∀ a, IsProbabilityMeasure (𝒢.pair (s a).1).chartMeas := fun a =>
    ⟨(hp _).std.isGen.chartMeas_univ⟩
  have hedge : ∀ a b : J, ∀ ξ ∈ (𝒢.pair (s a).1).D, q a b ξ ≤
      1 * ((P.ek e 0 ^ (2 * P.bet))⁻¹ * Metric.infDist ξ (𝒢.pair (s a).1).Dᶜ) :=
    fun a b ξ hξ => by
      have h4 : 0 ≤ (e ^ (2 * P.bet))⁻¹ * Metric.infDist ξ (𝒢.pair (s a).1).Dᶜ :=
        mul_nonneg (inv_pos.2 (Real.rpow_pos_of_pos he _)).le Metric.infDist_nonneg
      rw [eek, one_mul]
      by_cases hab : a = b
      · subst hab
        obtain ⟨M, -, h2, h3⟩ := (hF a).edge
        rw [← hmd] at h2
        rw [qd, inv_mul_le_iff₀ (hKm a)]
        exact (h3 ξ hξ).trans (mul_le_mul_of_nonneg_right h2 h4)
      · rw [qo a b hab]
        exact h4
  refine ⟨{
    q := q
    V := fun a _ => K.V (s a).1 (s a).2
    u := fun a _ => K.u (s a).1 (s a).2
    part := fun a b => {
      nonneg := fun ξ _ => q0 a b ξ
      le_one := fun ξ _ => q1 a b ξ
      holder_nonneg := mul_nonneg hD0 hHk0
      holder := fun ξ hξ ζ hζ => ?_
      partner := fun ξ hξ h => ?_
      gap_le := fun ξ hξ h => ?_
      gapB_le := fun ξ hξ h => ?_ }
    le := fun a b ξ _ => q1 a b ξ
    hol := fun a b ξ hξ ζ hζ => ?_
    near := fun a b ξ hξ h => ?_
    disj := fun a b b' ξ _ h h' => (qpos _ _ _ h).1.symm.trans (qpos _ _ _ h').1
    inj := fun a a' b ξ _ ζ _ h h' _ => (qpos _ _ _ h).1.trans (qpos _ _ _ h').1.symm
    push := hpush }, hdens', fun a b ξ hξ => ?_, ?_, fun a ξ => ?_, qo, fun _ _ _ => rfl⟩
  · have e1 := xf_shift (T := T) (v := K.v (s a).1 (s a).2) P.sf (𝒢.pair (s a).1).toStdGraph
    have h1 := (qhol a b ξ hξ ζ hζ).1
    rw [← norm_tshift_sub (K.v (s a).1 (s a).2), ← e1, ← e1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hNH' (Real.rpow_nonneg (norm_nonneg _) _))
  · obtain ⟨rfl, h1⟩ := qpos _ _ _ h
    exact hpar a ξ hξ h1
  · obtain ⟨rfl, h1⟩ := qpos _ _ _ h
    rw [eek]
    exact ((hF a).gap ξ hξ h1).1
  · obtain ⟨rfl, h1⟩ := qpos _ _ _ h
    have e1 := Bf_shift (T := T) (v := K.v (s a).1 (s a).2) P.sf (𝒢.pair (s a).1).toStdGraph ξ
    have e2 := Bf_shift (T := T) (v := 0) P.sf (𝒢'.pair (s a).2).toStdGraph (K.V (s a).1 (s a).2 ξ)
    have h2 := (K.partner (s a).1 (s a).2 ξ hξ h1).2.2
    refine le_trans (le_of_eq ?_) (h2.trans hhk)
    unfold gapB
    exact congrArg₂ (fun B B' => opN (B - Uop (K.u (s a).1 (s a).2 ξ) B')) e1 e2
  · have e1 := fun ξ => StdGraph.pos_shift (v := K.v (s a).1 (s a).2) (W := (𝒢.pair (s a).1).toStdGraph) ξ
    have h1 := (qhol a b ξ hξ ζ hζ).2
    rw [← add_sub_add_right_eq_sub _ _ (lattice (K.v (s a).1 (s a).2)), ← e1, ← e1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hNH (Real.rpow_nonneg (norm_nonneg _) _))
  · obtain ⟨rfl, h1⟩ := qpos _ _ _ h
    rw [eek]
    exact hu a ξ hξ h1
  · exact hedge a b ξ hξ
  · have h1 : ∀ a, ∑' b, ∫⁻ ξ, ENNReal.ofReal (q a b ξ) ∂(𝒢.pair (s a).1).chartMeas =
        ENNReal.ofReal K₀⁻¹ := fun a => by
      rw [tsum_eq_single a fun b hb => by simp [qo a b hb.symm]]
      have hint : Integrable (K.q (s a).1 (s a).2) (𝒢.pair (s a).1).chartMeas :=
        Integrable.of_bound (K.meas_q _ _).aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (K.q_nonneg _ _ _)]; exact K.q_le _ _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal ((hint.const_mul (K₀ * m a)⁻¹).congr
        (ae_of_all _ fun ξ => (qd a ξ).symm)) (ae_of_all _ fun ξ => q0 a a ξ)]
      congr 1
      rw [integral_congr_ae (ae_of_all _ fun ξ => qd a ξ), integral_const_mul, ← hmd]
      have := (hm a).ne'
      field_simp
    have h2 : ∑' a : J, ENNReal.ofReal (c a) = 1 := Coll.sum_p_eq hg
    have h3 : ∑' a : J, ENNReal.ofReal (c a) * ENNReal.ofReal K₀⁻¹ = ENNReal.ofReal K₀⁻¹ := by
      rw [ENNReal.tsum_mul_right, h2, one_mul]
    exact (tsum_congr fun a => congrArg (_ * ·) (h1 a)).trans h3
  · rw [← hmd]; exact qd a ξ

end Table

end Billiard3D
