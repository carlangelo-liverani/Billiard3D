module

public import Billiard3D.Decay.WeightedFamily

/-!
# One side of the coupled mass (for Paper `lem:scheme`)

A *track* is a family `𝒜 k` that evolves with the number `k` of collisions, with functions `Q k i`
on its pairs: one of the two sides of Paper `prop:persistence`, for all the pairs of the coupling
together. `Q k` is `∑ 𝔮_{i,k} / m_i`, and the weights of `𝒜 0` are proportional to `p_i m_i`. Then
the measure of Paper `def:coupled-mass` is, up to a factor, `Table.lev`, with density `Q k + 2^{-k} 𝔯`,
`𝔯 = 1/256`.

* `Track.push`: the coupled mass after `n` collisions;
* `Track.start`: the mass that enters the coupling, if constant multiples of the pairs of a standard
  family have the measure of `𝒜 0`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {w : WParams} {A C H θ : ℝ}

/-- `𝔯 2^{-k}`, `𝔯 = 1/256`. -/
def rk (k : ℕ) : ℝ := (1 / 2) ^ k / 256

lemma rk_pos (k : ℕ) : 0 < rk k := by unfold rk; positivity

lemma rk_le (k : ℕ) : rk k ≤ 1 / 256 := by
  unfold rk
  have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma rk_add (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : rk (k + n) + rk (k + 1) ≤ rk k := by
  have h1 : ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h2 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2.le
  unfold rk
  rw [pow_add, pow_add]
  linarith

/-- A family that evolves, with functions on its pairs. -/
structure Track (T : Table) (P : Params) (w : WParams) (A C H θ : ℝ) (𝒜 : ℕ → Coll)
    (Q : ∀ k, (𝒜 k).ι → E2 → ℝ) (M : ℕ → ℝ) : Prop where
  family : ∀ k, P.IsGenFamily (𝒜 k)
  pairs : ∀ k i, T.IsPair P ((𝒜 k).pair i)
  W_le : ∀ k, (𝒜 k).W w ≤ ENNReal.ofReal (A * P.δ⁻¹)
  mem : ∀ k i, ∀ ξ ∈ ((𝒜 k).pair i).D, 0 ≤ Q k i ξ ∧ Q k i ξ ≤ C
  hol : ∀ k i, ∀ ξ ∈ ((𝒜 k).pair i).D, ∀ ζ ∈ ((𝒜 k).pair i).D, |Q k i ξ - Q k i ζ| ≤
    H * (θ ^ k)⁻¹ * ‖((𝒜 k).pair i).pos ξ - ((𝒜 k).pair i).pos ζ‖ ^ P.γ
  step : ∀ k, ∃ π Y, T.Gen P (𝒜 k) (𝒜 (k + 1)) π Y ∧
    ∀ U, ∀ z ∈ ((𝒜 (k + 1)).pair U).D, Q (k + 1) U z ≤ Q k (π U) (Y U z)
  mass : ∀ k, T.wMeas P (𝒜 k) (Q k) univ = ENNReal.ofReal (M k)

/-- The numbers of a track: the mass is at least one half, and what is lost after the level `k` is at
most `ε₁ θ^k`. -/
structure Masses (ε₁ θ : ℝ) (M : ℕ → ℝ) : Prop where
  ge : ∀ k, 1 / 2 ≤ M k
  le : ∀ k, M k ≤ 1
  loss : ∀ k n, M (k + n) ≤ M k ∧ M k ≤ M (k + n) + ε₁ * θ ^ k

/-- The measure with density `Q k + 2^{-k} 𝔯`. -/
def lev (T : Table) (P : Params) (𝒜 : ℕ → Coll) (Q : ∀ k, (𝒜 k).ι → E2 → ℝ) (k : ℕ) :
    Measure (E3 × E3) := T.wMeas P (𝒜 k) fun i ξ => Q k i ξ + rk k

/-- The distance of the positions is bounded by that of `Σ_♭`. -/
def PosLe (T : Table) (P : Params) (K : ℝ) : Prop := ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D,
  ‖ℓ.pos ξ - ℓ.pos ζ‖ ≤ K * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖

lemma wMeas_const_univ (hT : T.Adm P) {𝒢 : Coll} (_h𝒢 : P.IsGenFamily 𝒢)
    (hp : ∀ i, T.IsPair P (𝒢.pair i)) (κ : 𝒢.ι → ℝ) : T.wMeas P 𝒢 (fun i _ => κ i) univ =
      ∑' i, ENNReal.ofReal (𝒢.p i) * ENNReal.ofReal (κ i) := by
  rw [wMeas_univ hT hp fun i => continuousOn_const]
  refine tsum_congr fun i => ?_
  rw [lintegral_const, (hp i).std.isGen.chartMeas_univ, mul_one]

namespace Track

variable {𝒜 : ℕ → Coll} {Q : ∀ k, (𝒜 k).ι → E2 → ℝ} {M : ℕ → ℝ} (h : T.Track P w A C H θ 𝒜 Q M)
include h

lemma continuousOn (hH : 0 ≤ H) (hθ : 0 < θ) (k : ℕ) (i : (𝒜 k).ι) :
    ContinuousOn (Q k i) ((𝒜 k).pair i).D :=
  (h.pairs k i).continuousOn_of_holder (by positivity) (h.hol k i)

lemma ae_sigma_lev (hT : T.Adm P) (k : ℕ) : ∀ᵐ x ∂(T.lev P 𝒜 Q k), x ∈ T.Sigma P.sf :=
  ae_sigma_wMeas hT (h.pairs k) _

lemma lev_univ (hT : T.Adm P) (hH : 0 ≤ H) (hθ : 0 < θ) {k : ℕ} (hM : 0 ≤ M k) :
    T.lev P 𝒜 Q k univ = ENNReal.ofReal (M k + rk k) := by
  have hs := rk_pos k
  rw [lev, wMeas_add hT (h.pairs k) (h.continuousOn hH hθ k) (fun _ => continuousOn_const)
    (fun i ξ hξ => (h.mem k i ξ hξ).1) fun _ _ _ => hs.le, add_apply, h.mass k,
    wMeas_const_univ hT (h.family k) (h.pairs k) fun _ => rk k, ENNReal.tsum_mul_right,
    Coll.sum_p_eq (h.family k), one_mul, ENNReal.ofReal_add hM hs.le]

/-- The image of the measure of the level `k` after `n` collisions. -/
lemma exists_push (hT : T.Adm P) (_hC : 0 ≤ C) (hH : 0 ≤ H) (hθ : 0 < θ) (k n : ℕ) :
    ∃ G : (𝒜 (k + n)).ι → E2 → ℝ,
      Measure.map (T.Fb P.sf)^[n] (T.lev P 𝒜 Q k) = T.wMeas P (𝒜 (k + n)) G ∧
      (∀ i, ∀ ξ ∈ ((𝒜 (k + n)).pair i).D, Q (k + n) i ξ + rk k ≤ G i ξ ∧ G i ξ ≤ C + rk k) ∧
      ∀ i, ∀ ξ ∈ ((𝒜 (k + n)).pair i).D, ∀ ζ ∈ ((𝒜 (k + n)).pair i).D, |G i ξ - G i ζ| ≤
        H * (θ ^ k)⁻¹ * ‖((𝒜 (k + n)).pair i).pos ξ - ((𝒜 (k + n)).pair i).pos ζ‖ ^ P.γ := by
  induction n with
  | zero =>
    refine ⟨fun i ξ => Q k i ξ + rk k, ?_, fun i ξ hξ => ⟨le_rfl, ?_⟩, fun i ξ hξ ζ hζ => ?_⟩
    · rw [Function.iterate_zero, Measure.map_id]; rfl
    · exact add_le_add (h.mem k i ξ hξ).2 le_rfl
    · rw [add_sub_add_right_eq_sub]; exact h.hol k i ξ hξ ζ hζ
  | succ n ih =>
    obtain ⟨G, g1, g2, g3⟩ := ih
    obtain ⟨π, Y, hG, hQ⟩ := h.step (k + n)
    have hHk : 0 ≤ H * (θ ^ k)⁻¹ := by positivity
    refine ⟨fun U z => G (π U) (Y U z), ?_, fun U z hz => ⟨?_, (g2 _ _ (hG.mem hz)).2⟩,
      fun U z hz z' hz' => ?_⟩
    · have k1 := hT.map_iterate_add (ae_sigma_wMeas hT (h.pairs k) fun i ξ => Q k i ξ + rk k) n 1
      rw [Function.iterate_one] at k1
      change Measure.map _ (T.wMeas P (𝒜 k) _) = _
      rw [k1]
      change Measure.map _ (Measure.map _ (T.lev P 𝒜 Q k)) = _
      rw [g1, hG.push hT fun i => (h.pairs (k + n) i).continuousOn_of_holder hHk (g3 i)]
      rfl
    · exact (add_le_add (hQ U z hz) le_rfl).trans (g2 _ _ (hG.mem hz)).1
    · refine (g3 _ _ (hG.mem hz) _ (hG.mem hz')).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) ((hG.contr U z hz z' hz').trans ?_) P.γ_pos.le) hHk)
      exact mul_le_of_le_one_left (norm_nonneg _) (P.νs_lt_one P.a_pos).le

/-- **The coupled mass after `n` collisions**: what leaves the coupling is in a class `𝒰_r`. -/
theorem push {B CR K ε₁ : ℝ} (hT : T.Adm P) (hreg : T.RegularB P w B CR) (hCR : 0 < CR)
    (hM : Masses ε₁ θ M) (hKp : T.PosLe P K) (hK : 1 ≤ K) (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {k n Nc r : ℕ} (hn : 1 ≤ n)
    (hr : CR * (1 + Real.log (A * (2 * H * (θ ^ (k + n))⁻¹ * K ^ P.γ) *
      ((C + 1) / rk (k + 1)) ^ 2)) ≤ ((r * Nc : ℕ) : ℝ)) :
    0 < M k + rk k - (M (k + n) + rk (k + n)) ∧ ∃ ω ∈ T.cls P w B Nc r,
      Measure.map (T.Fb P.sf)^[n] (T.lev P 𝒜 Q k) = T.lev P 𝒜 Q (k + n) +
        ENNReal.ofReal (M k + rk k - (M (k + n) + rk (k + n))) • ω := by
  have hH0 : 0 ≤ H := by linarith
  have hγ := P.γ_pos
  obtain ⟨G, g1, g2, g3⟩ := h.exists_push hT (by linarith) hH0 hθ k n
  obtain ⟨m, hm⟩ : ∃ m, m = M k + rk k - (M (k + n) + rk (k + n)) := ⟨_, rfl⟩
  rw [← hm]
  have hs := rk_pos k
  have hs1 := rk_pos (k + n)
  have hs2 := rk_pos (k + 1)
  have hsa := rk_add k hn
  have hsl := rk_le k
  have hM0 : ∀ j, 0 ≤ M j := fun j => by linarith [hM.ge j]
  have hmε : rk (k + 1) ≤ m := by rw [hm]; linarith [(hM.loss k n).1]
  have hm0 : 0 < m := hs2.trans_le hmε
  have hθk : 0 < θ ^ k := pow_pos hθ k
  have hθn : 0 < θ ^ (k + n) := pow_pos hθ _
  have hθ2 : (θ ^ k)⁻¹ ≤ (θ ^ (k + n))⁻¹ :=
    inv_anti₀ hθn (pow_le_pow_of_le_one hθ.le hθ1 (Nat.le_add_right k n))
  have hθ3 : 1 ≤ (θ ^ (k + n))⁻¹ := (one_le_inv₀ hθn).2 (pow_le_one₀ hθ.le hθ1)
  have hp := h.pairs (k + n)
  have hGc : ∀ i, ContinuousOn (G i) ((𝒜 (k + n)).pair i).D := fun i =>
    (hp i).continuousOn_of_holder (by positivity) (g3 i)
  have hQc := h.continuousOn hH0 hθ (k + n)
  obtain ⟨E, hE⟩ : ∃ E : (𝒜 (k + n)).ι → E2 → ℝ,
      E = fun i ξ => G i ξ - (Q (k + n) i ξ + rk (k + n)) := ⟨_, rfl⟩
  have hEb : ∀ i, ∀ ξ ∈ ((𝒜 (k + n)).pair i).D, rk (k + 1) ≤ E i ξ ∧ E i ξ ≤ C + 1 :=
    fun i ξ hξ => by
      have k1 := g2 i ξ hξ
      have k2 := h.mem (k + n) i ξ hξ
      rw [hE]
      constructor <;> dsimp only <;> linarith
  have hEc : ∀ i, ContinuousOn (E i) ((𝒜 (k + n)).pair i).D := fun i => by
    rw [hE]; exact (hGc i).sub ((hQc i).add continuousOn_const)
  have hsplit : T.wMeas P (𝒜 (k + n)) G = T.lev P 𝒜 Q (k + n) + T.wMeas P (𝒜 (k + n)) E := by
    rw [lev, ← wMeas_add hT hp (d := fun i ξ => Q (k + n) i ξ + rk (k + n))
      (fun i => (hQc i).add continuousOn_const) hEc
      (fun i ξ hξ => add_nonneg (h.mem (k + n) i ξ hξ).1 hs1.le)
      fun i ξ hξ => hs2.le.trans (hEb i ξ hξ).1]
    refine wMeas_congr hp fun i ξ _ => ?_
    rw [hE]; ring
  have hmass : T.wMeas P (𝒜 (k + n)) E univ = ENNReal.ofReal m := by
    have k1 : T.wMeas P (𝒜 (k + n)) G univ = ENNReal.ofReal (M k + rk k) := by
      rw [← g1, Measure.map_apply_of_aemeasurable
        (hT.iterate_Fb_ae (h.ae_sigma_lev hT k) n).1 MeasurableSet.univ, preimage_univ]
      exact h.lev_univ hT hH0 hθ (hM0 k)
    rw [hsplit, add_apply, h.lev_univ hT hH0 hθ (hM0 (k + n)),
      show M k + rk k = (M (k + n) + rk (k + n)) + m by rw [hm]; ring,
      ENNReal.ofReal_add (by linarith [hM0 (k + n)]) hm0.le] at k1
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 k1
  refine ⟨hm0, _, hreg.mem hT (h.family _) hp hA (by linarith : 1 ≤ C + 1)
    (?_ : 1 ≤ 2 * H * (θ ^ (k + n))⁻¹) hK hs2 (by linarith [rk_le (k + 1)]) hm0
    (fun i => hKp _ (hp i)) (h.W_le _) hEb (fun i ξ hξ ζ hζ => ?_) hmass (le_trans ?_ hr), ?_⟩
  · nlinarith
  · obtain ⟨N, hN⟩ : ∃ N, N = ‖((𝒜 (k + n)).pair i).pos ξ - ((𝒜 (k + n)).pair i).pos ζ‖ ^ P.γ :=
      ⟨_, rfl⟩
    have hN0 : 0 ≤ N := hN ▸ Real.rpow_nonneg (norm_nonneg _) _
    have k1 := g3 i ξ hξ ζ hζ
    have k2 := h.hol (k + n) i ξ hξ ζ hζ
    rw [← hN] at k1 k2 ⊢
    have k3 : H * (θ ^ k)⁻¹ * N ≤ H * (θ ^ (k + n))⁻¹ * N := by gcongr
    have e : E i ξ - E i ζ = (G i ξ - G i ζ) - (Q (k + n) i ξ - Q (k + n) i ζ) := by rw [hE]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  · have hKγ := Real.one_le_rpow hK hγ.le
    have hX : 0 < A * (2 * H * (θ ^ (k + n))⁻¹ * K ^ P.γ) := by positivity
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log (by positivity) ?_)) hCR.le
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hX.le
    have hC1 : 0 < C + 1 := by linarith
    calc ((C + 1)⁻¹ * rk (k + 1) * ((C + 1)⁻¹ * m))⁻¹
        ≤ ((C + 1)⁻¹ * rk (k + 1) * ((C + 1)⁻¹ * rk (k + 1)))⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          gcongr
      _ = _ := by field_simp
  · rw [g1, hsplit, smul_smul, ← ENNReal.ofReal_mul hm0.le, mul_inv_cancel₀ hm0.ne',
      ENNReal.ofReal_one, one_smul]

/-- **The mass that enters the coupling.** Let `𝒟` be a family of pairs and suppose that the
multiples `κ_i ≤ 1/2` of its pairs have, on the torus, the measure of `S` times `𝒜 0`. Then a
fraction `p` of `𝒟` is the measure of the level `0`, and the rest is in a class `𝒰_r`. -/
theorem start {B CR K ε₁ : ℝ} (hT : T.Adm P) (hreg : T.RegularB P w B CR) (hCR : 0 < CR)
    (hM : Masses ε₁ θ M) (hKp : T.PosLe P K) (hK : 1 ≤ K) (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hθ : 0 < θ) {Nc r : ℕ}
    (hconv : ∀ (c : Bool → ℝ) (ν : Bool → Measure (E3 × E3)), (∀ j, 0 ≤ c j) → HasSum c 1 →
      (∀ j, 0 < c j → ν j ∈ T.cls P w B Nc r) →
      Measure.sum (fun j => ENNReal.ofReal (c j) • ν j) ∈ T.cls P w B Nc r)
    (hr : CR * (1 + Real.log (A * (H * K ^ P.γ) * 16)) ≤ ((r * Nc : ℕ) : ℝ))
    {𝒟 : Coll} (h𝒟 : P.IsGenFamily 𝒟) (hp : ∀ i, T.IsPair P (𝒟.pair i))
    (hW : 𝒟.W w ≤ ENNReal.ofReal (A * P.δ⁻¹)) {κ : 𝒟.ι → ℝ} (hκ0 : ∀ i, 0 ≤ κ i)
    (hκ1 : ∀ i, κ i ≤ 1 / 2) {S p : ℝ} (hS : 0 < S)
    (hκ : ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
      ∫⁻ x, f x ∂(T.wMeas P 𝒟 fun i _ => κ i) =
        ENNReal.ofReal S * ∫⁻ x, f x ∂(T.flatMeasColl P.sf (𝒜 0)))
    (hp0 : 0 < p) (hpS : p ≤ S * (3 / (8 * (C + 1)))) :
    ∃ ω ∈ T.cls P w B Nc r, ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
      ∫⁻ x, f x ∂(T.flatMeasColl P.sf 𝒟) =
        ENNReal.ofReal p * (ENNReal.ofReal (M 0 + rk 0)⁻¹ * ∫⁻ x, f x ∂(T.lev P 𝒜 Q 0)) +
          ENNReal.ofReal (1 - p) * ∫⁻ x, f x ∂ω := by
  have hH0 : 0 ≤ H := by linarith
  have hKγ := Real.one_le_rpow hK P.γ_pos.le
  have hp' := h.pairs 0
  have hQc := h.continuousOn hH0 hθ 0
  have hs := rk_pos 0
  have hs1 := rk_le 0
  obtain ⟨a, ha⟩ : ∃ a, a = M 0 + rk 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 3 / (4 * (C + 1)) := ⟨_, rfl⟩
  have hC1 : 0 < C + 1 := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcC : c * (C + 1) = 3 / 4 := by rw [hc]; field_simp
  have hc1 : c ≤ 3 / 8 := by nlinarith
  have ha1 : 1 / 2 ≤ a := by rw [ha]; linarith [hM.ge 0]
  have ha2 : a ≤ 2 := by rw [ha]; linarith [hM.le 0]
  have huniv : ∀ {𝒢 : Coll}, P.IsGenFamily 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
      T.flatMeasColl P.sf 𝒢 univ = 1 := fun {𝒢} g1 g2 => by
    rw [← wMeas_one hT g2, wMeas_const_univ hT g1 g2 fun _ => 1, ENNReal.ofReal_one,
      ENNReal.tsum_mul_right, Coll.sum_p_eq g1, one_mul]
  -- the mass of the multiples
  have hκu : T.wMeas P 𝒟 (fun i _ => κ i) univ = ENNReal.ofReal S := by
    have := hκ (fun _ => 1) measurable_const fun _ _ => rfl
    rwa [lintegral_one, lintegral_one, huniv (h.family 0) hp', mul_one] at this
  have hS2 : S ≤ 1 / 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 ?_
    rw [← hκu, wMeas_const_univ hT h𝒟 hp]
    refine (tsum_le_tsum fun i => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hκ1 i)) _).trans
      (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, Coll.sum_p_eq h𝒟, one_mul]
  obtain ⟨b, hb⟩ : ∃ b, b = p / (S * c * a) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbp : b * S * c * a = p := by rw [hb]; field_simp
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one (by positivity)]
    have e : 3 / (8 * (C + 1)) = c / 2 := by rw [hc]; field_simp; norm_num
    rw [e] at hpS
    have : S * c * (1 / 2) ≤ S * c * a := by gcongr
    linarith
  have hbS : b * S ≤ 1 / 2 := (mul_le_of_le_one_left hS.le hb1).trans hS2
  have hbS0 : 0 < b * S := mul_pos hb0 hS
  have hca : c * a ≤ 3 / 4 := by nlinarith
  have hp1 : p ≤ 3 / 8 := by rw [← hbp]; nlinarith [mul_pos hc0 (by linarith : 0 < a)]
  -- the two parts of the rest
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : 𝒟.ι → E2 → ℝ, E₁ = fun i _ => 1 - b * κ i := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : (𝒜 0).ι → E2 → ℝ, E₂ = fun i ξ => 1 - c * (Q 0 i ξ + rk 0) := ⟨_, rfl⟩
  have b1 : ∀ i, ∀ ξ ∈ (𝒟.pair i).D, 1 / 4 ≤ E₁ i ξ ∧ E₁ i ξ ≤ 1 := fun i ξ _ => by
    have k1 := mul_nonneg hb0.le (hκ0 i)
    have k2 := (mul_le_of_le_one_left (hκ0 i) hb1).trans (hκ1 i)
    rw [hE₁]; constructor <;> dsimp only <;> linarith
  have b2 : ∀ i, ∀ ξ ∈ ((𝒜 0).pair i).D, 1 / 4 ≤ E₂ i ξ ∧ E₂ i ξ ≤ 1 := fun i ξ hξ => by
    have k1 := h.mem 0 i ξ hξ
    have k2 : c * (Q 0 i ξ + rk 0) ≤ c * (C + 1) := by gcongr <;> linarith
    have k3 : 0 ≤ c * (Q 0 i ξ + rk 0) := mul_nonneg hc0.le (by linarith)
    rw [hE₂]; constructor <;> dsimp only <;> linarith
  have c1 : ∀ i, ContinuousOn (E₁ i) (𝒟.pair i).D := fun i => by rw [hE₁]; exact continuousOn_const
  have c2 : ∀ i, ContinuousOn (E₂ i) ((𝒜 0).pair i).D := fun i => by
    rw [hE₂]; exact continuousOn_const.sub (continuousOn_const.mul ((hQc i).add continuousOn_const))
  have d1 : T.flatMeasColl P.sf 𝒟 =
      T.wMeas P 𝒟 E₁ + ENNReal.ofReal b • T.wMeas P 𝒟 fun i _ => κ i := by
    rw [← wMeas_one hT hp, ← wMeas_mul hT hp (fun i => continuousOn_const) hb0.le,
      ← wMeas_add hT hp c1 (d' := fun i _ => b * κ i) (fun i => continuousOn_const)
        (fun i ξ hξ => by linarith [(b1 i ξ hξ).1]) fun i _ _ => mul_nonneg hb0.le (hκ0 i)]
    refine wMeas_congr hp fun i ξ _ => ?_
    rw [hE₁]; ring
  have d2 : T.flatMeasColl P.sf (𝒜 0) =
      T.wMeas P (𝒜 0) E₂ + ENNReal.ofReal c • T.lev P 𝒜 Q 0 := by
    rw [← wMeas_one hT hp', lev, ← wMeas_mul hT hp' (d := fun i ξ => Q 0 i ξ + rk 0)
      (fun i => (hQc i).add continuousOn_const) hc0.le,
      ← wMeas_add hT hp' c2 (d' := fun i ξ => c * (Q 0 i ξ + rk 0))
        (fun i => continuousOn_const.mul ((hQc i).add continuousOn_const))
        (fun i ξ hξ => by linarith [(b2 i ξ hξ).1])
        fun i ξ hξ => mul_nonneg hc0.le (add_nonneg (h.mem 0 i ξ hξ).1 hs.le)]
    refine wMeas_congr hp' fun i ξ _ => ?_
    rw [hE₂]; ring
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = 1 - b * S := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, m₂ = 1 - c * a := ⟨_, rfl⟩
  have hm₁4 : 1 / 4 ≤ m₁ := by rw [hm₁]; linarith
  have hm₂4 : 1 / 4 ≤ m₂ := by rw [hm₂]; linarith
  have hm₁0 : 0 < m₁ := by linarith
  have hm₂0 : 0 < m₂ := by linarith
  have u1 : T.wMeas P 𝒟 E₁ univ = ENNReal.ofReal m₁ := by
    have k1 := huniv h𝒟 hp
    rw [d1, add_apply, smul_apply, hκu, smul_eq_mul, ← ENNReal.ofReal_mul hb0.le,
      ← ENNReal.ofReal_one, show (1 : ℝ) = m₁ + b * S by rw [hm₁]; ring,
      ENNReal.ofReal_add hm₁0.le hbS0.le] at k1
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 k1
  have u2 : T.wMeas P (𝒜 0) E₂ univ = ENNReal.ofReal m₂ := by
    have k1 := huniv (h.family 0) hp'
    rw [d2, add_apply, smul_apply, h.lev_univ hT hH0 hθ (by linarith [hM.ge 0]),
      ← ha, smul_eq_mul, ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_one,
      show (1 : ℝ) = m₂ + c * a by rw [hm₂]; ring,
      ENNReal.ofReal_add hm₂0.le (by positivity)] at k1
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 k1
  have hlog : ∀ m, 1 / 4 ≤ m → CR * (1 + Real.log (A * (H * K ^ P.γ) /
      ((1 : ℝ)⁻¹ * (1 / 4) * ((1 : ℝ)⁻¹ * m)))) ≤ ((r * Nc : ℕ) : ℝ) := fun m hm => by
    have hm0 : 0 < m := by linarith
    have hX : 0 < A * (H * K ^ P.γ) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log
      (by positivity) ?_)) hCR.le) hr
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hX.le
    calc _ ≤ ((1 : ℝ) / 16)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = _ := by norm_num
  have w1 := hreg.mem hT h𝒟 hp hA le_rfl hH hK (by norm_num) (by norm_num) hm₁0
    (fun i => hKp _ (hp i)) hW b1 (fun i ξ _ ζ _ => by
      rw [hE₁]; dsimp only; rw [sub_self, abs_zero]
      exact mul_nonneg hH0 (Real.rpow_nonneg (norm_nonneg _) _)) u1 (hlog m₁ hm₁4)
  have w2 := hreg.mem hT (h.family 0) hp' hA le_rfl hH hK (by norm_num) (by norm_num) hm₂0
    (fun i => hKp _ (hp' i)) (h.W_le 0) b2 (fun i ξ hξ ζ hζ => by
      have k1 := h.hol 0 i ξ hξ ζ hζ
      rw [pow_zero, inv_one, mul_one] at k1
      have e : E₂ i ξ - E₂ i ζ = -(c * (Q 0 i ξ - Q 0 i ζ)) := by rw [hE₂]; ring
      rw [e, abs_neg, abs_mul, abs_of_pos hc0]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans k1) u2 (hlog m₂ hm₂4)
  obtain ⟨ω₁, hω₁⟩ : ∃ ω₁, ω₁ = ENNReal.ofReal m₁⁻¹ • T.wMeas P 𝒟 E₁ := ⟨_, rfl⟩
  obtain ⟨ω₂, hω₂⟩ : ∃ ω₂, ω₂ = ENNReal.ofReal m₂⁻¹ • T.wMeas P (𝒜 0) E₂ := ⟨_, rfl⟩
  rw [← hω₁] at w1
  rw [← hω₂] at w2
  have h1p : 0 < 1 - p := by linarith
  have hsum : m₁ + b * S * m₂ = 1 - p := by rw [hm₁, hm₂, ← hbp]; ring
  obtain ⟨t, ht⟩ : ∃ t : Bool → ℝ,
      t = fun j => cond j (m₁ / (1 - p)) (b * S * m₂ / (1 - p)) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Bool → Measure (E3 × E3), ν = fun j => cond j ω₁ ω₂ := ⟨_, rfl⟩
  refine ⟨_, hconv t ν (fun j => ?_) ?_ (fun j _ => ?_), fun f hf hfp => ?_⟩
  · rw [ht]; cases j <;> dsimp only [Bool.cond_true, Bool.cond_false] <;> positivity
  · have k1 := hasSum_fintype t
    rw [Fintype.sum_bool, ht] at k1
    dsimp only [Bool.cond_true, Bool.cond_false] at k1
    rw [← add_div, hsum, div_self h1p.ne'] at k1
    rw [ht]; exact k1
  · rw [hν]; cases j
    · exact w2
    · exact w1
  · rw [lintegral_sum_measure, tsum_fintype, Fintype.sum_bool, ht, hν]
    dsimp only [Bool.cond_true, Bool.cond_false]
    obtain ⟨I₁, hI₁⟩ : ∃ I₁, I₁ = ∫⁻ x, f x ∂(T.wMeas P 𝒟 E₁) := ⟨_, rfl⟩
    obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = ∫⁻ x, f x ∂(T.wMeas P (𝒜 0) E₂) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = ∫⁻ x, f x ∂(T.lev P 𝒜 Q 0) := ⟨_, rfl⟩
    rw [lintegral_smul_measure, lintegral_smul_measure, hω₁, hω₂, lintegral_smul_measure,
      lintegral_smul_measure, d1, lintegral_add_measure, lintegral_smul_measure, hκ f hf hfp, d2,
      lintegral_add_measure, lintegral_smul_measure, ← hI₁, ← hI₂, ← hL, ← ha]
    simp only [smul_eq_mul]
    have o1 : ENNReal.ofReal (1 - p) * (ENNReal.ofReal (m₁ / (1 - p)) *
        (ENNReal.ofReal m₁⁻¹ * I₁)) = I₁ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1p.le, ← ENNReal.ofReal_mul (by positivity),
        show (1 - p) * (m₁ / (1 - p)) * m₁⁻¹ = 1 by field_simp, ENNReal.ofReal_one, one_mul]
    have o2 : ENNReal.ofReal (1 - p) * (ENNReal.ofReal (b * S * m₂ / (1 - p)) *
        (ENNReal.ofReal m₂⁻¹ * I₂)) = ENNReal.ofReal (b * S) * I₂ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1p.le, ← ENNReal.ofReal_mul (by positivity),
        show (1 - p) * (b * S * m₂ / (1 - p)) * m₂⁻¹ = b * S by field_simp]
    have o3 : ENNReal.ofReal p * (ENNReal.ofReal a⁻¹ * L) =
        ENNReal.ofReal (b * S) * (ENNReal.ofReal c * L) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hbS0.le]
      congr 2
      rw [← hbp]; field_simp
    rw [mul_add (ENNReal.ofReal (1 - p)), o1, o2, o3, ← mul_assoc (ENNReal.ofReal b),
      ← ENNReal.ofReal_mul hb0.le, mul_add]
    ring

end Track

end Table

end Billiard3D
