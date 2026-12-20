module

public import Billiard3D.Decay.FirstCouples
public import Billiard3D.Decay.PairedTracks
public import Billiard3D.FirstEncounter.First

/-!
# The mass that enters the coupling (proof of Paper `lem:scheme`, uncoupled mass of class `0`)

`exists_enters`: under Paper `def:E`, with `ε` small, Paper `prop:first` and `prop:persistence` give
`Table.Enters`: after `N_c` collisions, a fraction `p` of two standard families is the first level of
two tracks.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' : Coll} {η : ℝ}

/-- `m_j = ∫ 𝔮_j`. -/
def _root_.Billiard3D.Coupling.wt (K : Coupling T P η (1 / 2) 𝒢 𝒢') (j : K.J) : ℝ :=
  ∫ ξ, K.q j ξ ∂(𝒢.pair (K.i j)).chartMeas

/-- The indices with `p_j m_j > 0`. -/
def _root_.Billiard3D.Coupling.Act (K : Coupling T P η (1 / 2) 𝒢 𝒢') : Type := {j : K.J // 0 < K.p j ∧ 0 < K.wt j}

instance (K : Coupling T P η (1 / 2) 𝒢 𝒢') : Countable K.Act :=
  have := K.countable
  inferInstanceAs (Countable {j : K.J // 0 < K.p j ∧ 0 < K.wt j})

/-- The weights `p_j m_j`: their sum, and their sums over the couples of a pair. -/
lemma _root_.Billiard3D.Coupling.weights (hg : P.IsGenFamily 𝒢) (hg' : P.IsGenFamily 𝒢')
    (K : Coupling T P η (1 / 2) 𝒢 𝒢') (hq : ∀ j ξ, K.q j ξ ≤ 1 / 2) {mη : ℝ}
    (hm : ENNReal.ofReal mη ≤ K.mass) :
    ∃ S, mη ≤ S ∧ HasSum (fun j : K.Act => K.p j.1 * K.wt j.1) S ∧
      (∀ i₀, ∑' j : {j : K.Act // K.i j.1 = i₀}, ENNReal.ofReal (K.p j.1.1 * K.wt j.1.1) ≤
        ENNReal.ofReal (1 / 2 * 𝒢.p i₀)) ∧
      ∀ i₀, ∑' j : {j : K.Act // K.i' j.1 = i₀}, ENNReal.ofReal (K.p j.1.1 * K.wt j.1.1) ≤
        ENNReal.ofReal (1 / 2 * 𝒢'.p i₀) := by
  have := K.countable
  have hprob : ∀ i, IsProbabilityMeasure (𝒢.pair i).chartMeas := fun i => ⟨(hg.pair i).chartMeas_univ⟩
  have hint : ∀ j, Integrable (K.q j) (𝒢.pair (K.i j)).chartMeas := fun j =>
    Integrable.of_bound (K.meas_q _).aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (K.q_nonneg _ _)]; exact K.q_le _ _)
  have e1 : ∀ j, ENNReal.ofReal (K.p j * K.wt j) = ENNReal.ofReal (K.p j) *
      ∫⁻ ξ, ENNReal.ofReal (K.q j ξ) ∂(𝒢.pair (K.i j)).chartMeas := fun j => by
    rw [ENNReal.ofReal_mul (K.p_nonneg j), Coupling.wt,
      ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ fun ξ => K.q_nonneg j ξ)]
  have hw0 : ∀ j, 0 ≤ K.wt j := fun j => integral_nonneg fun ξ => K.q_nonneg j ξ
  have hw1 : ∀ j, ENNReal.ofReal (K.p j * K.wt j) ≤
      ENNReal.ofReal (K.p j) * ENNReal.ofReal (1 / 2) := fun j => by
    rw [e1]
    refine mul_le_mul_right ((lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hq j ξ)).trans ?_) _
    rw [lintegral_const, measure_univ, mul_one]
  have b1 : ∀ i₀, ∑' j : {j : K.J // K.i j = i₀}, ENNReal.ofReal (K.p j.1 * K.wt j.1) ≤
      ENNReal.ofReal (1 / 2 * 𝒢.p i₀) := fun i₀ => by
    have h1 : ∀ j : {j : K.J // K.i j = i₀}, ENNReal.ofReal (K.p j.1 * K.wt j.1) ≤
        ENNReal.ofReal (K.p j.1) * ENNReal.ofReal (1 / 2) := fun j => hw1 j.1
    have h2 := tsum_le_tsum h1
    rw [ENNReal.tsum_mul_right, K.split i₀, mul_comm (ENNReal.ofReal (𝒢.p i₀)),
      ← ENNReal.ofReal_mul (by norm_num)] at h2
    exact h2
  have b2 : ∀ i₀, ∑' j : {j : K.J // K.i' j = i₀}, ENNReal.ofReal (K.p j.1 * K.wt j.1) ≤
      ENNReal.ofReal (1 / 2 * 𝒢'.p i₀) := fun i₀ => by
    have h := K.le i₀ univ MeasurableSet.univ
    rw [(hg'.pair i₀).chartMeas_univ, mul_one] at h
    refine le_trans (le_of_eq (tsum_congr fun j => ?_)) h
    rw [e1, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- the sum
  have hsupp : ∑' j : K.Act, ENNReal.ofReal (K.p j.1 * K.wt j.1) = K.mass := by
    refine Eq.trans ?_ (tsum_congr e1)
    refine tsum_subtype_eq_of_support_subset (s := {j | 0 < K.p j ∧ 0 < K.wt j})
      (f := fun j => ENNReal.ofReal (K.p j * K.wt j)) fun j hj => ?_
    have h1 := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hj)
    have h2 : 0 < K.p j := (K.p_nonneg j).lt_of_ne fun h => by
      rw [← h, zero_mul] at h1; exact lt_irrefl _ h1
    exact ⟨h2, (mul_pos_iff_of_pos_left h2).1 h1⟩
  have hfin : K.mass ≠ ∞ := by
    have h1 : K.mass ≤ 1 := by
      calc K.mass = ∑' j, ENNReal.ofReal (K.p j * K.wt j) := (tsum_congr e1).symm
        _ = ∑' i₀, ∑' j : {j : K.J // K.i j = i₀}, ENNReal.ofReal (K.p j.1 * K.wt j.1) := by
            rw [← (Equiv.sigmaFiberEquiv K.i).tsum_eq, tsum_sigma']; rfl
        _ ≤ ∑' i₀, ENNReal.ofReal (𝒢.p i₀) := tsum_le_tsum fun i₀ => (b1 i₀).trans
            (ENNReal.ofReal_le_ofReal (by have := 𝒢.p_pos i₀; linarith))
        _ = 1 := Coll.sum_p_eq hg
    exact (h1.trans_lt ENNReal.one_lt_top).ne
  have hnn : ∀ j : K.Act, 0 ≤ K.p j.1 * K.wt j.1 := fun j => mul_nonneg j.2.1.le j.2.2.le
  have hsum : Summable fun j : K.Act => K.p j.1 * K.wt j.1 := by
    have h1 := ENNReal.summable_toReal (hsupp.trans_ne hfin)
    exact h1.congr fun j => ENNReal.toReal_ofReal (hnn j)
  have hinj : ∀ {I : Type} (g : K.J → I) (i₀ : I),
      ∑' j : {j : K.Act // g j.1 = i₀}, ENNReal.ofReal (K.p j.1.1 * K.wt j.1.1) ≤
        ∑' j : {j : K.J // g j = i₀}, ENNReal.ofReal (K.p j.1 * K.wt j.1) := fun g i₀ =>
    tsum_comp_le_tsum_of_injective
      (f := fun j : {j : K.Act // g j.1 = i₀} => (⟨j.1.1, j.2⟩ : {j : K.J // g j = i₀}))
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h)))
      fun j => ENNReal.ofReal (K.p j.1 * K.wt j.1)
  refine ⟨_, ?_, hsum.hasSum, fun i₀ => (hinj K.i i₀).trans (b1 i₀),
    fun i₀ => (hinj K.i' i₀).trans (b2 i₀)⟩
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).1 ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum, hsupp]
  exact hm

/-- One of the two families. -/
lemma exists_side {w : WParams} {B CR Kp A C H θ ε₁ C₀ : ℝ} {k₀ : ℕ} (hT : T.Adm P)
    (hreg : T.RegularB P w B CR) (hCR : 0 < CR) (hKp : T.PosLe P Kp) (hK : 1 ≤ Kp) (hA : 1 ≤ A)
    (hC : 1 ≤ C) (hH : 1 ≤ H) (hθ : 0 < θ) {Nc r : ℕ}
    (hr : CR * (1 + Real.log (A * (H * Kp ^ P.γ) * 16)) ≤ ((r * Nc : ℕ) : ℝ))
    {𝒜 ℬ : ℕ → Coll} (hE : T.Evolution P w k₀ C₀ 𝒜) (hE' : T.Evolution P w k₀ C₀ ℬ) {n : ℕ}
    (hW : (𝒜 (n + 1)).W w ≤ ENNReal.ofReal (A * P.δ⁻¹)) {κ : (𝒜 n).ι → ℝ} (hκ0 : ∀ i, 0 ≤ κ i)
    (hκ1 : ∀ i, κ i ≤ 1 / 2) {S p : ℝ} (hS : 0 < S)
    (hκ : ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
      ∫⁻ x, f x ∂(T.wMeas P (𝒜 n) fun i _ => κ i) =
        ENNReal.ofReal S * ∫⁻ x, f x ∂(T.flatMeasColl P.sf (ℬ 0)))
    (hp0 : 0 < p) (hpS : p ≤ S * (3 / (8 * (C + 1))))
    {Q : ∀ k, (ℬ (k + 1)).ι → E2 → ℝ} {M : ℕ → ℝ}
    (hQ : T.Track P w A C H θ (fun k => ℬ (k + 1)) Q M) (hM : Masses ε₁ θ M) :
    ∃ ω ∈ T.cls P w B Nc r, ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
      ∫⁻ x, f x ∂(Measure.map (T.Fb P.sf)^[n + 1] (T.flatMeasColl P.sf (𝒜 0))) =
        ENNReal.ofReal p * ∫⁻ x, f x ∂(T.plev P (fun k => ℬ (k + 1)) Q M 0) +
          ENNReal.ofReal (1 - p) * ∫⁻ x, f x ∂ω := by
  obtain ⟨π, Y, hG⟩ := hE.gen hT n
  have hpush := hG.push hT (d := fun i _ => κ i) fun _ => continuousOn_const
  obtain ⟨ω, h1, h2⟩ := hQ.start hT hreg hCR hM hKp hK hA hC hH hθ (Nc := Nc) (r := r)
    (fun c ν h1 h2 h3 => cls_convex hT h1 h2 h3) hr (hE.family (n + 1)) (hE.pairs (n + 1)) hW
    (κ := fun j => κ (π j)) (fun j => hκ0 _) (fun j => hκ1 _) hS (fun f hf hfp => by
      have e1 : T.flatMeasColl P.sf (ℬ (0 + 1)) =
          Measure.map (T.Fb P.sf)^[1] (T.flatMeasColl P.sf (ℬ 0)) := hE'.meas 1
      have e2 := lintegral_map_Fb hT (ae_sigma_wMeas hT (hE.pairs n) fun i _ => κ i) hf 1
      rw [Function.iterate_one, hpush] at e2
      rw [e1, lintegral_map_Fb hT (hT.ae_sigma_coll (hE'.pairs 0)) hf 1,
        ← hκ (fun x => f ((T.Fbs P.sf)^[1] x)) (hf.comp (measurable_Fbs.iterate 1))
          fun v x => by rw [iterate_Fbs_tshift, hfp]]
      exact e2) hp0 hpS
  refine ⟨ω, h1, fun f hf hfp => ?_⟩
  rw [← hE.meas (n + 1), h2 f hf hfp, plev, lintegral_smul_measure, smul_eq_mul]

/-- The constants in the construction of the coupled mass. -/
structure BuiltConst where
  k₀ : ℕ
  C₀ : ℝ
  B : ℝ
  K₀ : ℝ
  η : ℝ
  e : ℝ
  mη : ℝ
  C : ℝ
  D : ℝ
  CP : ℝ
  A : ℝ

/-- **Paper `def:coupled-mass` (part 1 of 2: the mass coupled at each level, by construction)** Let `𝒜`,
`𝒜'` be the evolutions of two standard families and let `K` be a coupling of their images after
`n = N_c - 1` collisions, as in Paper `prop:first`, with `m_j = ∫ 𝔮_j` and `S = ∑ p_j m_j`. The families
`ℬ`, `ℬ'` are the evolutions of the pairs `ℓ_j`, `ℓ'_j`, with the weights `p_j m_j / S`, and the couples
`Ks` are the functions and the partner maps of Paper `prop:persistence`, which start from the functions
`𝔮_j / (K₀ m_j)` and the partner maps of `K`. The sides are the levels `k ≥ 1` of `Ks`, multiplied by
`K₀`. -/
def Built (T : Table) (P : Params) (w : WParams) (c : BuiltConst) (n : ℕ) (X : Sides) : Prop :=
  ∃ 𝒜 𝒜' : ℕ → Coll, T.Evolution P w c.k₀ c.C₀ 𝒜 ∧ T.Evolution P w c.k₀ c.C₀ 𝒜' ∧
    P.IsStdFamily w c.B (𝒜 0) ∧ P.IsStdFamily w c.B (𝒜' 0) ∧
  ∃ K : Coupling T P c.η (1 / 2) (𝒜 n) (𝒜' n), ENNReal.ofReal c.mη ≤ K.mass ∧
    (∀ j ξ, K.q j ξ ≤ 1 / 2) ∧ (∀ j, (∃ ξ, 0 < K.q j ξ) → FirstProps P K c.K₀ c.e j) ∧
  ∃ (S : ℝ) (hc : ∀ j : K.Act, 0 < S⁻¹ * (K.p j.1 * K.wt j.1)),
    HasSum (fun j : K.Act => K.p j.1 * K.wt j.1) S ∧
  ∃ K₁ : T.Couples P
      (mix (𝒜 n) (fun j : K.Act => K.i j.1) (fun j => K.v j.1) (fun j => S⁻¹ * (K.p j.1 * K.wt j.1)) hc)
      (mix (𝒜' n) (fun j : K.Act => K.i' j.1) (fun _ => 0) (fun j => S⁻¹ * (K.p j.1 * K.wt j.1)) hc)
      (P.ek c.e 0) (P.hk c.C c.e c.η 0) (c.D * P.Hk c.D 1 c.e 0) (P.Hk c.D 1 c.e 0) 1 c.K₀,
    (∀ (j : K.Act) ξ, K₁.q j j ξ = (c.K₀ * K.wt j.1)⁻¹ * K.q j.1 ξ) ∧
    (∀ a b : K.Act, a ≠ b → ∀ ξ, K₁.q a b ξ = 0) ∧ (∀ (a b : K.Act) ξ, K₁.V a b ξ = K.V a.1 ξ) ∧
  ∃ ℬ ℬ' : ℕ → Coll, T.Evolution P w c.k₀ c.C₀ ℬ ∧ T.Evolution P w c.k₀ c.C₀ ℬ' ∧
    ℬ 0 = mix (𝒜 n) (fun j : K.Act => K.i j.1) (fun j => K.v j.1) _ hc ∧
    ℬ' 0 = mix (𝒜' n) (fun j : K.Act => K.i' j.1) (fun _ => 0) _ hc ∧
  ∃ (π : ∀ k, (ℬ (k + 1)).ι → (ℬ k).ι) (Y : ∀ k, (ℬ (k + 1)).ι → E2 → E2)
    (π' : ∀ k, (ℬ' (k + 1)).ι → (ℬ' k).ι) (Y' : ∀ k, (ℬ' (k + 1)).ι → E2 → E2)
    (Ks : ∀ k, T.Couples P (ℬ k) (ℬ' k) (P.ek c.e k) (P.hk c.C c.e c.η k) (c.D * P.Hk c.D 1 c.e k)
      (P.Hk c.D 1 c.e k) 1 c.K₀),
    HEq (Ks 0) K₁ ∧ T.Persists P c.C c.D c.CP c.η c.e c.K₀ (c.A * P.δ⁻¹) ℬ ℬ' π Y π' Y' Ks ∧
    X = sidesOf c.K₀ ℬ ℬ' Ks

/-- The conditions on the constants of `Built`. -/
structure BuiltConst.Ok (c : BuiltConst) (P : Params) (w : WParams) : Prop where
  one_le_K₀ : 1 ≤ c.K₀
  one_le_D : 1 ≤ c.D
  one_le_CP : 1 ≤ c.CP
  one_le_A : 1 ≤ c.A
  η_nonneg : 0 ≤ c.η
  e_pos : 0 < c.e
  e_le : c.e ≤ 1
  mη_pos : 0 < c.mη
  small : c.K₀ * (c.CP * (c.η + c.e ^ P.bet) * (1 + (1 + c.K₀) * (c.A * P.δ⁻¹))) / (1 - P.th) ≤
    1 / 256
  le_A : (1 + w.Λ) * (c.K₀ * P.δ⁻¹) + c.C₀ * P.δ⁻¹ ≤ c.A * P.δ⁻¹
  C₀_nonneg : 0 ≤ c.C₀

lemma _root_.Billiard3D.Coupling.exists_pos {K : Coupling T P η (1 / 2) 𝒢 𝒢'} (j : K.Act) :
    ∃ ξ, 0 < K.q j.1 ξ := by
  by_contra hn
  push Not at hn
  have := j.2.2
  rw [Coupling.wt, integral_congr_ae (ae_of_all _ fun ξ =>
    le_antisymm (hn ξ) (K.q_nonneg j.1 ξ)), integral_zero] at this
  exact lt_irrefl _ this

lemma massOf_heq {𝒢 𝒢' ℋ ℋ' : Coll} {e h H Hp M M' : ℝ} (h1 : 𝒢 = ℋ) (h2 : 𝒢' = ℋ')
    (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (K₁ : T.Couples P ℋ ℋ' e h H Hp M M') (hK : HEq K K₁) :
    massOf 𝒢 𝒢' K.q = massOf ℋ ℋ' K₁.q := by
  subst h1 h2
  rw [eq_of_heq hK]

/-- The boundaries of the families of `Built`. -/
lemma BuiltConst.Ok.W_le {w : WParams} {c : BuiltConst} (hc : c.Ok P w) {𝒦 : Coll}
    (h : 𝒦.W w ≤ ENNReal.ofReal ((1 + w.Λ) * (c.K₀ * P.δ⁻¹))) :
    𝒦.W w + ENNReal.ofReal (c.C₀ * P.δ⁻¹) ≤ ENNReal.ofReal (c.A * P.δ⁻¹) := by
  have hδi := (inv_pos.2 P.δ_pos).le
  have hγm := w.one_add_Λ_pos.le
  have hK := zero_le_one.trans hc.one_le_K₀
  have hC := hc.C₀_nonneg
  refine (add_le_add h le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hc.le_A

/-- The Hölder constant of the sides. -/
def BuiltConst.H (c : BuiltConst) (P : Params) : ℝ :=
  c.K₀ * (c.CP * c.K₀ * (P.th * c.e ^ P.bet)⁻¹)

lemma BuiltConst.Ok.one_le_H {w : WParams} {c : BuiltConst} (hc : c.Ok P w) : 1 ≤ c.H P := by
  have heβ := Real.rpow_pos_of_pos hc.e_pos P.bet
  have heβ1 := Real.rpow_le_one hc.e_pos.le hc.e_le P.bet_pos.le
  have hth := P.th_pos
  have h1 : P.th * c.e ^ P.bet ≤ 1 := (mul_le_of_le_one_left heβ.le P.th_lt_one.le).trans heβ1
  exact one_le_mul_of_one_le_of_one_le hc.one_le_K₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc.one_le_CP hc.one_le_K₀)
    ((one_le_inv₀ (by positivity)).2 h1))

/-- **The construction of Paper `def:coupled-mass` gives the properties used in the scheme.** -/
theorem Built.paired {w : WParams} {c : BuiltConst} {n : ℕ} {X : Sides} (hT : T.Adm P)
    (hc : c.Ok P w) (h : T.Built P w c n X) :
    T.Paired P w c.A (2 * c.K₀ * c.K₀) (c.H P) P.th (1 / 256) X.𝒜 X.𝒜' X.Q X.Q' X.M := by
  obtain ⟨𝒜, 𝒜', hE, hE', -, -, K, hKm, hKq, hF, S, hcj, hS, K₁, q1, q2, -, ℬ, ℬ', hEB, hEB', h0,
    h0', π, Y, π', Y', Ks, hH, hP, rfl⟩ := h
  obtain ⟨S', hmS, hS', hle, hle'⟩ := K.weights (hE.family n) (hE'.family n) hKq hKm
  obtain rfl := hS'.unique hS
  have hS0 : 0 < S' := hc.mη_pos.trans_le hmS
  have hF' : ∀ j : K.Act, FirstProps P K c.K₀ c.e j.1 := fun j => hF j.1 (Coupling.exists_pos j)
  have ha : ∀ j : K.Act, 0 < K.p j.1 * K.wt j.1 := fun j => mul_pos j.2.1 j.2.2
  obtain ⟨g1, -, g3, -⟩ := exists_mix hT (hE.pairs n) w (fun j : K.Act => K.i j.1)
    (fun j => K.v j.1) ha hS' hS0 hle (fun j => (hF' j).bdry.1) hcj
  obtain ⟨-, -, g3', -⟩ := exists_mix hT (hE'.pairs n) w
    (fun j : K.Act => K.i' j.1) (fun _ => 0) ha hS' hS0 hle' (fun j => (hF' j).bdry.2) hcj
  have hm := (massOf_heq h0 h0' (Ks 0) K₁ hH).trans (massOf_start K (fun j : K.Act => j.1)
    (hE.pairs n) (zero_lt_one.trans_le hc.one_le_K₀) (fun j => j.2.2) hcj g1 K₁ q1 q2)
  rw [← h0] at g3
  rw [← h0'] at g3'
  exact hP.paired hT hc.one_le_D hc.one_le_CP hc.η_nonneg hc.e_pos hc.e_le hEB hEB' hc.one_le_K₀
    hc.one_le_K₀ hc.one_le_A hc.small (hc.W_le g3) (hc.W_le g3') hm

set_option maxHeartbeats 1000000 in
/-- **Paper `lem:scheme` (part 2 of 2: the mass that enters the coupling, in class `0`)** It follows
from Paper `prop:first` and `prop:persistence`, under Paper `def:E` with `ε` small. -/
theorem exists_enters (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ →
    P.δ ≤ δ₀ → T.Adm P → ∀ (w : WParams) (k₀ : ℕ) (C₀ B cE : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B →
    0 < cE → cE ≤ 1 → T.Evolves P w k₀ C₀ →
    ∃ ε' > 0, ∀ ε, 0 < ε → ε ≤ ε' → T.Equi P w B cE ε → ∃ c : BuiltConst, c.Ok P w ∧
    ∃ p, 0 < p ∧ p ≤ 1 / 2 ∧ ∃ n₀ : ℕ, ∀ Nc ≥ n₀, ∀ (CR K : ℝ), T.RegularB P w B CR → 0 < CR →
      T.PosLe P K → 1 ≤ K → ∃ r₀ : ℕ, T.Enters P w B (T.Built P w c (Nc - 1)) Nc p r₀ := by
  obtain ⟨δ₁, hδ₁, hfirst⟩ := first_encounter_pos T P₀
  obtain ⟨C, hC, D, hD, δ₂, hδ₂, hpair⟩ := exists_persists T P₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT w k₀ C₀ B cE hk₀ hC₀ hB hcE hcE1 hev => ?_⟩
  obtain ⟨K₀, hK₀, hfirst⟩ := hfirst P hP (hδ.trans (min_le_left _ _)) hT w k₀ C₀ B cE hk₀ hC₀ hB
    hcE hcE1
  obtain ⟨CP, hCP, η₀, hη₀, e₀, he₀, hpair⟩ := hpair P hP (hδ.trans (min_le_right _ _)) hT
  have hδi := inv_pos.2 P.δ_pos
  have hth := P.th_pos
  have h1th : 0 < 1 - P.th := sub_pos.2 P.th_lt_one
  have hβ := P.bet_pos
  have hγm := w.one_add_Λ_pos
  have hB0 : 0 < B := by linarith
  have hK0 : 0 < K₀ := by linarith
  have hCP0 : 0 < CP := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + w.Λ) * K₀ + C₀ + B + 1 := ⟨_, rfl⟩
  have hgK : 0 < (1 + w.Λ) * K₀ := mul_pos hγm hK0
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  -- the choice of `η`, `ē`
  obtain ⟨X, hX⟩ : ∃ X, X = K₀ * (CP * (1 + (1 + K₀) * (A * P.δ⁻¹))) / (1 - P.th) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (512 * X) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min η₀ t := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hη₀ ht0
  obtain ⟨e₁, he₁, hfirst⟩ := hfirst η hη0
  obtain ⟨e, he⟩ : ∃ e, e = min (min e₀ e₁) (min 1 (t ^ P.bet⁻¹)) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ lt_min (lt_min he₀ he₁) (lt_min one_pos (Real.rpow_pos_of_pos ht0 _))
  have hee₀ : e ≤ e₀ := he ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hee₁ : e ≤ e₁ := he ▸ (min_le_left _ _).trans (min_le_right _ _)
  have he1 : e ≤ 1 := he ▸ (min_le_right _ _).trans (min_le_left _ _)
  have het : e ^ P.bet ≤ t := by
    have h1 : e ≤ t ^ P.bet⁻¹ := he ▸ (min_le_right _ _).trans (min_le_right _ _)
    refine (Real.rpow_le_rpow he0.le h1 hβ.le).trans_eq ?_
    rw [← Real.rpow_mul ht0.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have heβ := Real.rpow_pos_of_pos he0 P.bet
  have heβ1 := Real.rpow_le_one he0.le he1 hβ.le
  have hsmall : K₀ * (CP * (η + e ^ P.bet) * (1 + (1 + K₀) * (A * P.δ⁻¹))) / (1 - P.th) ≤
      1 / 256 := by
    have h1 : η + e ^ P.bet ≤ 2 * t := by linarith [hη ▸ min_le_right η₀ t]
    calc _ = X * (η + e ^ P.bet) := by rw [hX]; ring
      _ ≤ X * (2 * t) := by gcongr
      _ = _ := by rw [ht]; field_simp; norm_num
  obtain ⟨ε', hε', hfirst⟩ := hfirst e he0 hee₁
  have hCC : 1 ≤ 2 * K₀ * K₀ := by nlinarith
  refine ⟨ε', hε', fun ε hε hεε' hEqui => ?_⟩
  obtain ⟨nη, mη, hmη, hfirst⟩ := hfirst ε hε hεε' hEqui
  obtain ⟨p, hp⟩ : ∃ p, p = min (1 / 2) (mη * (3 / (8 * (2 * K₀ * K₀ + 1)))) := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ lt_min (by norm_num) (by positivity)
  have hok : BuiltConst.Ok ⟨k₀, C₀, B, K₀, η, e, mη, C, D, CP, A⟩ P w :=
    ⟨hK₀, hD, hCP, hA1, hη0.le, he0, he1, hmη, hsmall, by
      dsimp only; rw [hA]; nlinarith, hC₀.le⟩
  obtain ⟨bc, hbc⟩ : ∃ bc : BuiltConst, bc = ⟨k₀, C₀, B, K₀, η, e, mη, C, D, CP, A⟩ := ⟨_, rfl⟩
  refine ⟨bc, hbc ▸ hok, p, hp0, hp ▸ min_le_left _ _, nη + 1 + k₀,
    fun Nc hNc CR Kp hreg hCR hKp hK => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = bc.H P := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH, hbc]; exact hok.one_le_H
  obtain ⟨n, rfl⟩ : ∃ n, Nc = n + 1 := ⟨Nc - 1, by omega⟩
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (CR * (1 + Real.log (A * (H * Kp ^ P.γ) * 16)))
  have hr : CR * (1 + Real.log (A * (H * Kp ^ P.γ) * 16)) ≤ ((r₀ * (n + 1) : ℕ) : ℝ) :=
    hr₀.trans (by exact_mod_cast Nat.le_mul_of_pos_right r₀ (Nat.succ_pos n))
  refine ⟨r₀, fun ω₀ hω₀ ω₀' hω₀' => ?_⟩
  obtain ⟨-, -, 𝒢, hG, hGp, e1⟩ := hω₀
  obtain ⟨-, -, 𝒢', hG', hGp', e1'⟩ := hω₀'
  rw [zero_mul, Function.iterate_zero, Measure.map_id] at e1 e1'
  subst e1 e1'
  obtain ⟨𝒜, rfl, hE⟩ := hev 𝒢 hG.toIsGenFamily hGp
  obtain ⟨𝒜', rfl, hE'⟩ := hev 𝒢' hG'.toIsGenFamily hGp'
  obtain ⟨K, hKm, hKq, hKp'⟩ := hfirst 𝒜 𝒜' hE hE' hG hG' n (by omega)
  obtain ⟨S, hmS, hS, hle, hle'⟩ := K.weights (hE.family n) (hE'.family n) hKq hKm
  have hS0 : 0 < S := hmη.trans_le hmS
  have hF0 : ∀ j, (∃ ξ, 0 < K.q j ξ) → FirstProps P K K₀ e j := fun j h1 => by
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := hKp' j h1
    exact ⟨a1, a2, a3, a4, a5⟩
  have hF : ∀ j : K.Act, FirstProps P K K₀ e j.1 := fun j => hF0 j.1 (Coupling.exists_pos j)
  have ha : ∀ j : K.Act, 0 < K.p j.1 * K.wt j.1 := fun j => mul_pos j.2.1 j.2.2
  have hc : ∀ j : K.Act, 0 < S⁻¹ * (K.p j.1 * K.wt j.1) := fun j =>
    mul_pos (inv_pos.2 hS0) (ha j)
  obtain ⟨g1, g2, g3, κ, g4, g5, g6⟩ := exists_mix hT (hE.pairs n) w (fun j : K.Act => K.i j.1)
    (fun j => K.v j.1) ha hS hS0 hle (fun j => (hF j).bdry.1) hc
  obtain ⟨g1', g2', g3', κ', g4', g5', g6'⟩ := exists_mix hT (hE'.pairs n) w
    (fun j : K.Act => K.i' j.1) (fun _ => 0) ha hS hS0 hle' (fun j => (hF j).bdry.2) hc
  obtain ⟨K₁, hd, -, -, q1, q2, q3⟩ := exists_start hT (hE.pairs n) (hE'.pairs n) hη0.le K
    (fun j : K.Act => j.1) hK₀ he0 (by linarith : 0 ≤ C) hD hF (fun j => j.2.2) hc g1
  obtain ⟨ℬ, hℬ, hEB⟩ := hev _ g1 g2
  obtain ⟨ℬ', hℬ', hEB'⟩ := hev _ g1' g2'
  have hWA : ∀ {𝒦 : Coll}, 𝒦.W w ≤ ENNReal.ofReal ((1 + w.Λ) * (K₀ * P.δ⁻¹)) →
      𝒦.W w + ENNReal.ofReal (C₀ * P.δ⁻¹) ≤ ENNReal.ofReal (A * P.δ⁻¹) := fun h => hok.W_le h
  have hWD : ∀ {𝒜 : ℕ → Coll}, T.Evolution P w k₀ C₀ 𝒜 → P.IsStdFamily w B (𝒜 0) →
      (𝒜 (n + 1)).W w ≤ ENNReal.ofReal (A * P.δ⁻¹) := fun hE hG => by
    refine (hE.isStdFamily hk₀ hC₀ hB hG (by omega)).W_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm, hA]
    gcongr
    linarith
  have hpS : p ≤ S * (3 / (8 * (2 * K₀ * K₀ + 1))) :=
    (hp ▸ min_le_right _ _).trans (by gcongr)
  have k3 := hWA g3
  have k3' := hWA g3'
  rw [← hℬ] at g6 k3
  rw [← hℬ'] at g6' k3'
  obtain ⟨π, Y, π', Y', Ks, hH0, hPs⟩ := hpair η e hη0.le (hη ▸ min_le_left _ _) he0 hee₀ w k₀ C₀
    ℬ ℬ' hEB hEB' K₀ (A * P.δ⁻¹) hK0.le (by positivity) k3 k3' _ _ hℬ hℬ' K₁ hd
  have hBu : T.Built P w bc n (sidesOf K₀ ℬ ℬ' Ks) := by
    rw [hbc]
    exact ⟨𝒜, 𝒜', hE, hE', hG, hG', K, hKm, hKq, hF0, S, hc, hS, K₁, q1, q2, q3, ℬ, ℬ', hEB, hEB',
      hℬ, hℬ', π, Y, π', Y', Ks, hH0, hPs, rfl⟩
  have hQ := hBu.paired hT (hbc ▸ hok)
  rw [← hH] at hQ
  have eA : bc.A = A := by rw [hbc]
  have eK : bc.K₀ = K₀ := by rw [hbc]
  rw [eA, eK] at hQ
  obtain ⟨ω, h1, h2⟩ := exists_side hT hreg hCR hKp hK hA1 hCC hH1 hth hr hE hEB (hWD hE hG) g4 g5
    hS0 g6 hp0 hpS hQ.left hQ.masses
  obtain ⟨ω', h1', h2'⟩ := exists_side hT hreg hCR hKp hK hA1 hCC hH1 hth hr hE' hEB' (hWD hE' hG')
    g4' g5' hS0 g6' hp0 hpS hQ.right hQ.masses
  refine ⟨_, ⟨_, hBu, rfl⟩, ω, h1, ω', h1', fun f hf hfp => ?_⟩
  rw [zero_mul]
  exact ⟨h2 f hf hfp, h2' f hf hfp⟩

end Table

end Billiard3D
