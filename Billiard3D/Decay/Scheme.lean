module

public import Billiard3D.Decay.Tracks
public import Billiard3D.Decay.Contraction

/-!
# The scheme (Paper `def:coupled-mass`, `def:decomposition`, `lem:scheme`)

* `Table.Sides`: the two sides of Paper `prop:persistence`, for all the pairs of a coupling together;
* `Table.Paired`: the properties that are used: two tracks with the same masses, whose measures are
  close. The sides constructed in Paper `def:coupled-mass` have them: see `Table.Built.paired`;
* `Table.coupled`: the sets `𝒫_r`;
* `Table.Decomp`: the decomposition of two measures in coupled and uncoupled masses;
* `Table.scheme`: the recursion, from the masses that enter the coupling (`Table.Enters`).

The equalities between measures on the torus are tested on periodic functions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- The data of the two sides of a coupling, at all the levels: the families of pairs, the functions
on them and the masses. -/
structure Sides where
  𝒜 : ℕ → Coll
  𝒜' : ℕ → Coll
  Q : ∀ k, (𝒜 k).ι → E2 → ℝ
  Q' : ∀ k, (𝒜' k).ι → E2 → ℝ
  M : ℕ → ℝ

variable {T : Table} {P : Params} {w : WParams} {A C H θ ε₁ B CR K : ℝ} {Nc r : ℕ}
  {X : Sides → Prop}

/-- Two tracks with the same masses, and with measures close at each level `k`: one is the image of
the other under maps that move the points by at most `θ^k`. -/
structure Paired (T : Table) (P : Params) (w : WParams) (A C H θ ε₁ : ℝ) (𝒜 𝒜' : ℕ → Coll)
    (Q : ∀ k, (𝒜 k).ι → E2 → ℝ) (Q' : ∀ k, (𝒜' k).ι → E2 → ℝ) (M : ℕ → ℝ) : Prop where
  left : T.Track P w A C H θ 𝒜 Q M
  right : T.Track P w A C H θ 𝒜' Q' M
  masses : Masses ε₁ θ M
  close : ∀ k (g : E3 × E3 → ℝ≥0∞) (c : ℝ≥0∞), Measurable g → (∀ v x, g (tshift v x) = g x) →
    (∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, ‖x - y‖ ≤ θ ^ k → g x ≤ g y + c) →
    ∫⁻ x, g x ∂(T.wMeas P (𝒜 k) (Q k)) ≤
        ∫⁻ x, g x ∂(T.wMeas P (𝒜' k) (Q' k)) + c * ENNReal.ofReal (M k) ∧
      ∫⁻ x, g x ∂(T.wMeas P (𝒜' k) (Q' k)) ≤
        ∫⁻ x, g x ∂(T.wMeas P (𝒜 k) (Q k)) + c * ENNReal.ofReal (M k)

/-- The probability measure proportional to the measure of the level `k`. -/
def plev (T : Table) (P : Params) (𝒜 : ℕ → Coll) (Q : ∀ k, (𝒜 k).ι → E2 → ℝ) (M : ℕ → ℝ) (k : ℕ) :
    Measure (E3 × E3) := ENNReal.ofReal (M k + rk k)⁻¹ • T.lev P 𝒜 Q k

/-- **Paper `def:coupled-mass` (part 2 of 2: the sets `𝒫_r`)** The set `𝒫_r` of the pairs of
probability measures proportional to `∑ p_i (𝔮_{i,k} + 2^{-rN_c} 𝔯 m_i) μ_{i,k}` and
`∑ p_i (𝔮'_{i,k} + 2^{-rN_c} 𝔯 m_i) μ'_{i,k}`, `k = r N_c + 1`. With the weights `p_i m_i / ∑ p_j m_j`
these are the measures `Table.lev` of the two sides, where `Q = 𝔮_{i,k}/m_i` on the pairs that descend
from `ℓ_i`, and the level `0` of the sides is `k = 1`. The sides are those that satisfy `X`: in the paper they
are constructed from two standard families (`Table.Built`). -/
def coupled (T : Table) (P : Params) (X : Sides → Prop) (Nc r : ℕ) :
    Set (Measure (E3 × E3) × Measure (E3 × E3)) :=
  {x | ∃ S : Sides, X S ∧ x = (T.plev P S.𝒜 S.Q S.M (r * Nc), T.plev P S.𝒜' S.Q' S.M (r * Nc))}

/-- One side of Paper `def:decomposition`. -/
def Splits (c u : ℕ → ℝ) (ν : Measure (E3 × E3)) (π ω : ℕ → Measure (E3 × E3)) : Prop :=
  ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
    ∫⁻ x, f x ∂ν = ∑' r, ENNReal.ofReal (c r) * ∫⁻ x, f x ∂(π r) +
      ∑' r, ENNReal.ofReal (u r) * ∫⁻ x, f x ∂(ω r)

/-- **Paper `def:decomposition`** `(ν,ν') ∼ (c,u)`. The measures `π_r`, `ω_r` with coefficient zero do
not matter. -/
def Decomp (T : Table) (P : Params) (w : WParams) (B : ℝ) (X : Sides → Prop) (Nc : ℕ)
    (ν ν' : Measure (E3 × E3)) (c u : ℕ → ℝ) : Prop :=
  ∃ π π' ω ω' : ℕ → Measure (E3 × E3),
    (∀ r, 0 < c r → (π r, π' r) ∈ T.coupled P X Nc r) ∧
    (∀ r, 0 < u r → ω r ∈ T.cls P w B Nc r ∧ ω' r ∈ T.cls P w B Nc r) ∧
    Splits c u ν π ω ∧ Splits c u ν' π' ω'

/-- The mass that enters the coupling (proof of Paper `lem:scheme`, uncoupled mass of class `0`). -/
def Enters (T : Table) (P : Params) (w : WParams) (B : ℝ) (X : Sides → Prop) (Nc : ℕ) (p : ℝ) (r₀ : ℕ) :
    Prop :=
  ∀ ω₀ ∈ T.cls P w B Nc 0, ∀ ω₀' ∈ T.cls P w B Nc 0,
    ∃ x ∈ T.coupled P X Nc 0, ∃ ω ∈ T.cls P w B Nc r₀, ∃ ω' ∈ T.cls P w B Nc r₀,
      ∀ f : E3 × E3 → ℝ≥0∞, Measurable f → (∀ v x, f (tshift v x) = f x) →
        ∫⁻ y, f y ∂(Measure.map (T.Fb P.sf)^[Nc] ω₀) =
          ENNReal.ofReal p * ∫⁻ y, f y ∂x.1 + ENNReal.ofReal (1 - p) * ∫⁻ y, f y ∂ω ∧
        ∫⁻ y, f y ∂(Measure.map (T.Fb P.sf)^[Nc] ω₀') =
          ENNReal.ofReal p * ∫⁻ y, f y ∂x.2 + ENNReal.ofReal (1 - p) * ∫⁻ y, f y ∂ω'

/-- The assumptions on the constants of `sec:decay`, the conclusions of Paper `lem:regular`, and the
properties of the two sides. -/
structure SchemeHyp (T : Table) (P : Params) (w : WParams) (A C H θ ε₁ B CR K : ℝ) (Nc : ℕ)
    (X : Sides → Prop) : Prop where
  paired : ∀ S, X S → T.Paired P w A C H θ ε₁ S.𝒜 S.𝒜' S.Q S.Q' S.M
  adm : T.Adm P
  reg : T.RegularB P w B CR
  CR_pos : 0 < CR
  posLe : T.PosLe P K
  one_le_K : 1 ≤ K
  one_le_A : 1 ≤ A
  one_le_C : 1 ≤ C
  one_le_H : 1 ≤ H
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  ε₁_le : ε₁ ≤ 1 / 256
  ε₁_nonneg : 0 ≤ ε₁
  one_le_Nc : 1 ≤ Nc
  θ_pow : θ ^ Nc ≤ 1 / 2
  map_cls : ∀ r, ∀ ν ∈ T.cls P w B Nc (r + 1),
    Measure.map (T.Fb P.sf)^[Nc] ν ∈ T.cls P w B Nc r
  convex : ∀ (r : ℕ) (J : Type) [Countable J] (c : J → ℝ) (ν : J → Measure (E3 × E3)),
    (∀ j, 0 ≤ c j) → HasSum c 1 → (∀ j, 0 < c j → ν j ∈ T.cls P w B Nc r) →
      Measure.sum (fun j => ENNReal.ofReal (c j) • ν j) ∈ T.cls P w B Nc r

/-- The image of a measure on `Σ_♭`, tested with a function. -/
lemma lintegral_map_Fb (hT : T.Adm P) {μ : Measure (E3 × E3)} (hμ : ∀ᵐ x ∂μ, x ∈ T.Sigma P.sf)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    ∫⁻ x, f x ∂(Measure.map (T.Fb P.sf)^[n] μ) = ∫⁻ x, f ((T.Fbs P.sf)^[n] x) ∂μ := by
  rw [lintegral_map' hf.aemeasurable (hT.iterate_Fb_ae hμ n).1]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with x hx
  rw [iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx]

lemma iterate_Fbs_tshift {s : ℝ} (n : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    (T.Fbs s)^[n] (tshift v x) = tshift v ((T.Fbs s)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Fbs_tshift, ih, Function.iterate_succ_apply]

namespace SchemeHyp

variable (S : T.SchemeHyp P w A C H θ ε₁ B CR K Nc X)
include S

/-- A combination of measures of a class, also with total mass zero. -/
lemma cone {J : Type} [Countable J] {t : J → ℝ} {a : ℝ} {ν : J → Measure (E3 × E3)}
    (h0 : ∀ j, 0 ≤ t j) (ht : HasSum t a) (hν : ∀ j, 0 < t j → ν j ∈ T.cls P w B Nc r) :
    ∃ ω : Measure (E3 × E3), (0 < a → ω ∈ T.cls P w B Nc r) ∧ ∀ f : E3 × E3 → ℝ≥0∞,
      ENNReal.ofReal a * ∫⁻ x, f x ∂ω = ∑' j, ENNReal.ofReal (t j) * ∫⁻ x, f x ∂(ν j) := by
  have ha := ht.nonneg h0
  refine ⟨Measure.sum fun j => ENNReal.ofReal (a⁻¹ * t j) • ν j, fun ha => ?_, fun f => ?_⟩
  · refine S.convex r J _ ν (fun j => mul_nonneg (inv_nonneg.2 ha.le) (h0 j)) ?_ fun j hj =>
      hν j ((mul_pos_iff_of_pos_left (inv_pos.2 ha)).1 hj)
    have := ht.mul_left a⁻¹
    rwa [inv_mul_cancel₀ ha.ne'] at this
  · rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul ha]
    congr 2
    rcases ha.eq_or_lt with h | h
    · have : t j ≤ 0 := h ▸ le_hasSum ht j fun i _ => h0 i
      rw [← h, zero_mul, le_antisymm this (h0 j)]
    · field_simp

lemma cone₂ {a b : ℝ} {ω₁ ω₂ : Measure (E3 × E3)} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : 0 < a → ω₁ ∈ T.cls P w B Nc r) (h₂ : 0 < b → ω₂ ∈ T.cls P w B Nc r) :
    ∃ ω : Measure (E3 × E3), (0 < a + b → ω ∈ T.cls P w B Nc r) ∧ ∀ f : E3 × E3 → ℝ≥0∞,
      ENNReal.ofReal (a + b) * ∫⁻ x, f x ∂ω =
        ENNReal.ofReal a * ∫⁻ x, f x ∂ω₁ + ENNReal.ofReal b * ∫⁻ x, f x ∂ω₂ := by
  have k := hasSum_fintype fun j : Bool => cond j a b
  rw [Fintype.sum_bool] at k
  obtain ⟨ω, h1, h2⟩ := S.cone (r := r) (ν := fun j : Bool => cond j ω₁ ω₂)
    (fun j => by cases j; exacts [hb, ha]) k fun j hj => by cases j; exacts [h₂ hj, h₁ hj]
  refine ⟨ω, h1, fun f => (h2 f).trans ?_⟩
  rw [tsum_fintype, Fintype.sum_bool]
  rfl

/-- The classes of the mass that leaves the coupling. -/
lemma exists_levels : ∃ β₁ β₂ : ℕ, 1 ≤ β₁ ∧ 1 ≤ β₂ ∧ ∀ s : ℕ,
    CR * (1 + Real.log (A * (2 * H * (θ ^ (s * Nc + Nc))⁻¹ * K ^ P.γ) *
      ((C + 1) / rk (s * Nc + 1)) ^ 2)) ≤ (((β₁ * s + β₂) * Nc : ℕ) : ℝ) := by
  have hCR := S.CR_pos
  have hθ := S.θ_pos
  have hA : 0 < A := by linarith [S.one_le_A]
  have hC : 0 < C + 1 := by linarith [S.one_le_C]
  have hH : 0 < H := by linarith [S.one_le_H]
  have hK : 0 < K ^ P.γ := Real.rpow_pos_of_pos (by linarith [S.one_le_K]) _
  have hθN : 0 < θ ^ Nc := pow_pos hθ _
  obtain ⟨q, hq⟩ : ∃ q, q = (θ ^ Nc)⁻¹ * ((2 : ℝ) ^ Nc) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = A * (2 * H * (θ ^ Nc)⁻¹ * K ^ P.γ) * ((C + 1) * 512) ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have e : ∀ s : ℕ, A * (2 * H * (θ ^ (s * Nc + Nc))⁻¹ * K ^ P.γ) *
      ((C + 1) / rk (s * Nc + 1)) ^ 2 = X * q ^ s := fun s => by
    have e1 : (θ ^ (s * Nc + Nc))⁻¹ = (θ ^ Nc)⁻¹ * (θ ^ Nc)⁻¹ ^ s := by
      rw [pow_add, mul_comm s, pow_mul, mul_inv, inv_pow, mul_comm]
    have e2 : (C + 1) / rk (s * Nc + 1) = (C + 1) * 512 * ((2 : ℝ) ^ Nc) ^ s := by
      unfold rk
      rw [pow_add, mul_comm s, pow_mul, pow_one, one_div, inv_pow, inv_pow]
      field_simp
      norm_num
    rw [e1, e2, hX, hq]
    ring
  obtain ⟨b₁, h₁⟩ := exists_nat_ge (CR * Real.log q)
  obtain ⟨b₂, h₂⟩ := exists_nat_ge (CR * (1 + Real.log X))
  refine ⟨b₁ + 1, b₂ + 1, by omega, by omega, fun s => ?_⟩
  rw [e, Real.log_mul hX0.ne' (by positivity), Real.log_pow]
  have hN : (1 : ℝ) ≤ Nc := by exact_mod_cast S.one_le_Nc
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  push_cast
  have k1 := mul_le_mul_of_nonneg_left h₁ hs
  have k0 : (0 : ℝ) ≤ (b₁ + 1) * s + (b₂ + 1) := by positivity
  have k2 := mul_le_mul_of_nonneg_left hN k0
  nlinarith

/-- The coupled mass (proof of Paper `lem:scheme`). -/
lemma coupled_step {s : ℕ} (hr : CR * (1 + Real.log (A * (2 * H * (θ ^ (s * Nc + Nc))⁻¹ * K ^ P.γ) *
      ((C + 1) / rk (s * Nc + 1)) ^ 2)) ≤ ((r * Nc : ℕ) : ℝ))
    {π π' : Measure (E3 × E3)} (hπ : (π, π') ∈ T.coupled P X Nc s) :
    (∀ᵐ x ∂π, x ∈ T.Sigma P.sf) ∧ (∀ᵐ x ∂π', x ∈ T.Sigma P.sf) ∧
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 / 64 * (max θ (1 / 2) ^ Nc) ^ s ∧
      ∃ x ∈ T.coupled P X Nc (s + 1), ∃ ω ∈ T.cls P w B Nc r, ∃ ω' ∈ T.cls P w B Nc r,
        Measure.map (T.Fb P.sf)^[Nc] π = ENNReal.ofReal (1 - ε) • x.1 + ENNReal.ofReal ε • ω ∧
        Measure.map (T.Fb P.sf)^[Nc] π' = ENNReal.ofReal (1 - ε) • x.2 + ENNReal.ofReal ε • ω' := by
  obtain ⟨⟨𝒜, 𝒜', Q, Q', M⟩, hX, hx⟩ := hπ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  have h := S.paired _ hX
  dsimp only at h ⊢
  have hT := S.adm
  have hθ := S.θ_pos
  obtain ⟨k, hk⟩ : ∃ k, k = s * Nc := ⟨_, rfl⟩
  have hk1 : (s + 1) * Nc = k + Nc := by rw [hk]; ring
  rw [← hk] at hr ⊢
  have hm := h.masses
  obtain ⟨m, hm'⟩ : ∃ m, m = M k + rk k - (M (k + Nc) + rk (k + Nc)) := ⟨_, rfl⟩
  obtain ⟨hm0, ω, hω, e⟩ := h.left.push hT S.reg S.CR_pos hm S.posLe S.one_le_K S.one_le_A
    S.one_le_C S.one_le_H hθ S.θ_le S.one_le_Nc hr
  obtain ⟨-, ω', hω', e'⟩ := h.right.push hT S.reg S.CR_pos hm S.posLe S.one_le_K S.one_le_A
    S.one_le_C S.one_le_H hθ S.θ_le S.one_le_Nc hr
  rw [← hm'] at hm0 e e'
  obtain ⟨a, ha⟩ : ∃ a, a = M k + rk k := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = M (k + Nc) + rk (k + Nc) := ⟨_, rfl⟩
  have hs := rk_pos k
  have hs1 := rk_pos (k + Nc)
  have ha2 : 1 / 2 ≤ a := by rw [ha]; linarith [hm.ge k]
  have ha0 : 0 < a := by linarith
  have ha₁0 : 0 < a₁ := by rw [ha₁]; linarith [hm.ge (k + Nc)]
  have hma : m = a - a₁ := by rw [hm', ha, ha₁]
  have e1 : 1 - m / a = a₁ / a := by rw [hma]; field_simp; ring
  have hae := h.left.ae_sigma_lev hT k
  have hae' := h.right.ae_sigma_lev hT k
  -- the image of the normalized measures
  have key : ∀ {ℬ : ℕ → Coll} {R : ∀ k, (ℬ k).ι → E2 → ℝ} {ω : Measure (E3 × E3)},
      (∀ᵐ x ∂(T.lev P ℬ R k), x ∈ T.Sigma P.sf) →
      Measure.map (T.Fb P.sf)^[Nc] (T.lev P ℬ R k) =
        T.lev P ℬ R (k + Nc) + ENNReal.ofReal m • ω →
      Measure.map (T.Fb P.sf)^[Nc] (T.plev P ℬ R M k) =
        ENNReal.ofReal (1 - m / a) • T.plev P ℬ R M (k + Nc) + ENNReal.ofReal (m / a) • ω := by
    intro ℬ R ω h1 h2
    rw [plev, plev, Measure.map_smul _ (hT.iterate_Fb_ae h1 Nc).1, h2, smul_add, smul_smul,
      smul_smul, ← ha, ← ha₁, e1, ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le),
      ← ENNReal.ofReal_mul (by positivity), show a₁ / a * a₁⁻¹ = a⁻¹ by field_simp,
      show m / a = a⁻¹ * m by ring]
  refine ⟨Measure.ae_smul_measure hae _, Measure.ae_smul_measure hae' _, m / a, by positivity, ?_,
    (T.plev P 𝒜 Q M (k + Nc), T.plev P 𝒜' Q' M (k + Nc)),
    ⟨⟨𝒜, 𝒜', Q, Q', M⟩, hX, by rw [hk1]⟩, ω, hω, ω', hω', key hae e, key hae' e'⟩
  · rw [div_le_iff₀ ha0, ← pow_mul, mul_comm Nc, ← hk]
    have g1 : θ ^ k ≤ max θ (1 / 2) ^ k := pow_le_pow_left₀ hθ.le (le_max_left _ _) _
    have g2 : ((1 : ℝ) / 2) ^ k ≤ max θ (1 / 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
    have g3 : ε₁ * θ ^ k ≤ 1 / 256 * max θ (1 / 2) ^ k :=
      mul_le_mul S.ε₁_le g1 (pow_pos hθ k).le (by norm_num)
    have g4 : 0 ≤ max θ (1 / 2) ^ k := (pow_pos hθ k).le.trans g1
    have g5 := (hm.loss k Nc).2
    have g6 : rk k = (1 / 2) ^ k / 256 := rfl
    have g7 : 1 / 64 * max θ (1 / 2) ^ k * (1 / 2) ≤ 1 / 64 * max θ (1 / 2) ^ k * a :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    linarith

/-- One side of the recursion: the terms are collected class by class. -/
lemma side {c u c' u' ε : ℕ → ℝ} {p : ℝ} {r₀ β₁ β₂ : ℕ} (hβ : 1 ≤ β₁) (hc : ∀ r, 0 ≤ c r)
    (hu : ∀ r, 0 ≤ u r) (hε : ∀ r, 0 ≤ ε r ∧ ε r ≤ 1) (_hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc0 : c' 0 = p * u 0) (hcs : ∀ r, c' (r + 1) = (1 - ε r) * c r)
    (hu' : ∀ r, u' r = u (r + 1) + (if r = r₀ then (1 - p) * u 0 else 0) +
      ∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r), ε s * c s)
    {ν ω₀ : Measure (E3 × E3)} {π ω πn ωc : ℕ → Measure (E3 × E3)}
    (hν : ∀ᵐ x ∂ν, x ∈ T.Sigma P.sf) (hs : Splits c u ν π ω)
    (h1 : ∀ r, 0 < c r → (∀ᵐ x ∂(π r), x ∈ T.Sigma P.sf) ∧ Measure.map (T.Fb P.sf)^[Nc] (π r) =
      ENNReal.ofReal (1 - ε r) • πn (r + 1) + ENNReal.ofReal (ε r) • ωc r ∧
      ωc r ∈ T.cls P w B Nc (β₁ * r + β₂)) (h2 : ∀ r, 0 < u r → ω r ∈ T.cls P w B Nc r)
    (h0 : 0 < u 0 → ω₀ ∈ T.cls P w B Nc r₀ ∧ ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
      (∀ v x, f (tshift v x) = f x) → ∫⁻ y, f y ∂(Measure.map (T.Fb P.sf)^[Nc] (ω 0)) =
        ENNReal.ofReal p * ∫⁻ y, f y ∂(πn 0) + ENNReal.ofReal (1 - p) * ∫⁻ y, f y ∂ω₀) :
    ∃ ωn : ℕ → Measure (E3 × E3), (∀ r, 0 < u' r → ωn r ∈ T.cls P w B Nc r) ∧
      Splits c' u' (Measure.map (T.Fb P.sf)^[Nc] ν) πn ωn := by
  have hT := S.adm
  have hp1' : 0 ≤ 1 - p := by linarith
  have key : ∀ r, ∃ ωr : Measure (E3 × E3), (0 < u' r → ωr ∈ T.cls P w B Nc r) ∧
      ∀ f : E3 × E3 → ℝ≥0∞, ENNReal.ofReal (u' r) * ∫⁻ x, f x ∂ωr =
        ENNReal.ofReal (u (r + 1)) * ∫⁻ x, f x ∂(Measure.map (T.Fb P.sf)^[Nc] (ω (r + 1))) +
        ENNReal.ofReal (if r = r₀ then (1 - p) * u 0 else 0) * ∫⁻ x, f x ∂ω₀ +
        ∑' s, ENNReal.ofReal (if β₁ * s + β₂ = r then ε s * c s else 0) * ∫⁻ x, f x ∂(ωc s) := by
    intro r
    have n1 : ∀ s, 0 ≤ if β₁ * s + β₂ = r then ε s * c s else 0 := fun s => by
      split_ifs
      · exact mul_nonneg (hε s).1 (hc s)
      · exact le_rfl
    have n2 : 0 ≤ if r = r₀ then (1 - p) * u 0 else 0 := by
      split_ifs
      · exact mul_nonneg hp1' (hu 0)
      · exact le_rfl
    have hsum : HasSum (fun s => if β₁ * s + β₂ = r then ε s * c s else 0)
        (∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r), ε s * c s) := by
      have e : ∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r), ε s * c s =
          ∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r),
            if β₁ * s + β₂ = r then ε s * c s else 0 :=
        Finset.sum_congr rfl fun s hs => by rw [ite_eq_left (Finset.mem_filter.1 hs).2]
      rw [e]
      refine hasSum_sum_of_ne_finset_zero fun s hs => ite_eq_right fun h => hs ?_
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h⟩
      nlinarith
    obtain ⟨ω₁, a1, a2⟩ := S.cone (r := r) (ν := ωc) n1 hsum fun s hs => by
      by_cases h : β₁ * s + β₂ = r
      · rw [ite_eq_left h] at hs
        have hcs' : 0 < c s := (hc s).lt_of_ne fun h' => by rw [← h', mul_zero] at hs; exact hs.ne rfl
        have := (h1 s hcs').2.2
        rwa [h] at this
      · rw [ite_eq_right h] at hs; exact absurd hs (lt_irrefl _)
    obtain ⟨ω₂, b1, b2⟩ := S.cone₂ (r := r)
      (ω₁ := Measure.map (T.Fb P.sf)^[Nc] (ω (r + 1))) (ω₂ := ω₀) (hu (r + 1)) n2
      (fun h => S.map_cls r _ (h2 _ h)) fun h => by
        by_cases h' : r = r₀
        · rw [ite_eq_left h'] at h
          rw [h']
          refine (h0 ((hu 0).lt_of_ne fun h'' => ?_)).1
          rw [← h'', mul_zero] at h; exact h.ne rfl
        · rw [ite_eq_right h'] at h; exact absurd h (lt_irrefl _)
    obtain ⟨ω₃, d1, d2⟩ := S.cone₂ (r := r) (add_nonneg (hu (r + 1)) n2) (hsum.nonneg n1) b1 a1
    refine ⟨ω₃, fun h => d1 (by rwa [hu'] at h), fun f => ?_⟩
    rw [hu', d2, b2, a2]
  choose ωn k1 k2 using key
  refine ⟨ωn, k1, fun f hf hfp => ?_⟩
  have hgm : Measurable fun x => f ((T.Fbs P.sf)^[Nc] x) := hf.comp (measurable_Fbs.iterate Nc)
  have hgp : ∀ v x, f ((T.Fbs P.sf)^[Nc] (tshift v x)) = f ((T.Fbs P.sf)^[Nc] x) := fun v x => by
    rw [iterate_Fbs_tshift, hfp]
  rw [lintegral_map_Fb hT hν hf, hs _ hgm hgp]
  -- the coupled terms
  have t1 : ∀ r, ENNReal.ofReal (c r) * ∫⁻ x, f ((T.Fbs P.sf)^[Nc] x) ∂(π r) =
      ENNReal.ofReal (c' (r + 1)) * ∫⁻ x, f x ∂(πn (r + 1)) +
        ENNReal.ofReal (ε r * c r) * ∫⁻ x, f x ∂(ωc r) := fun r => by
    rcases (hc r).eq_or_lt with h | h
    · rw [hcs, ← h]; simp
    · obtain ⟨g1, g2, -⟩ := h1 r h
      rw [← lintegral_map_Fb hT g1 hf, g2, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, hcs, mul_comm (1 - ε r), mul_comm (ε r), ENNReal.ofReal_mul h.le,
        ENNReal.ofReal_mul h.le, smul_eq_mul, smul_eq_mul]
      ring
  have t2 : ENNReal.ofReal (u 0) * ∫⁻ x, f ((T.Fbs P.sf)^[Nc] x) ∂(ω 0) =
      ENNReal.ofReal (c' 0) * ∫⁻ x, f x ∂(πn 0) +
        ENNReal.ofReal ((1 - p) * u 0) * ∫⁻ x, f x ∂ω₀ := by
    rcases (hu 0).eq_or_lt with h | h
    · rw [hc0, ← h]; simp
    · rw [← lintegral_map_Fb hT (h2 0 h).2.1 hf, (h0 h).2 f hf hfp, hc0, mul_comm p,
        mul_comm (1 - p), ENNReal.ofReal_mul h.le, ENNReal.ofReal_mul h.le]
      ring
  have t3 : ∀ r, ENNReal.ofReal (u (r + 1)) * ∫⁻ x, f ((T.Fbs P.sf)^[Nc] x) ∂(ω (r + 1)) =
      ENNReal.ofReal (u (r + 1)) * ∫⁻ x, f x ∂(Measure.map (T.Fb P.sf)^[Nc] (ω (r + 1))) :=
    fun r => by
    rcases (hu (r + 1)).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [lintegral_map_Fb hT (h2 _ h).2.1 hf]
  have t4 : ∑' r, ENNReal.ofReal (if r = r₀ then (1 - p) * u 0 else 0) * ∫⁻ x, f x ∂ω₀ =
      ENNReal.ofReal ((1 - p) * u 0) * ∫⁻ x, f x ∂ω₀ := by
    rw [tsum_eq_single r₀ fun r hr => by rw [ite_eq_right hr]; simp, ite_eq_left rfl]
  have t5 : ∑' r, ∑' s, ENNReal.ofReal (if β₁ * s + β₂ = r then ε s * c s else 0) *
      ∫⁻ x, f x ∂(ωc s) = ∑' s, ENNReal.ofReal (ε s * c s) * ∫⁻ x, f x ∂(ωc s) := by
    rw [tsum_comm]
    refine tsum_congr fun s => ?_
    rw [tsum_eq_single (β₁ * s + β₂) fun r hr => by rw [ite_eq_right (Ne.symm hr)]; simp, ite_eq_left rfl]
  rw [tsum_congr t1, tsum_add, tsum_eq_zero_add' (f := fun r => ENNReal.ofReal (u r) *
      ∫⁻ x, f ((T.Fbs P.sf)^[Nc] x) ∂(ω r)) CompleteLattice.summable, t2, tsum_congr t3,
    tsum_eq_zero_add' (f := fun r => ENNReal.ofReal (c' r) * ∫⁻ x, f x ∂(πn r)) CompleteLattice.summable,
    tsum_congr fun r => k2 r f, tsum_add, tsum_add, t4, t5]
  ring

/-- **Paper `lem:scheme` (part 1 of 2: from the mass that enters the coupling, `Table.Enters`)** The numbers
`r₀, β₁, β₂` depend only on the constants. -/
theorem scheme {p : ℝ} {r₀ : ℕ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hE : T.Enters P w B X Nc p r₀) : ∃ K' : SchemeConst,
    ∀ (ν ν' : Measure (E3 × E3)) (c u : ℕ → ℝ), (∀ᵐ x ∂ν, x ∈ T.Sigma P.sf) →
      (∀ᵐ x ∂ν', x ∈ T.Sigma P.sf) → (∀ r, 0 ≤ c r) → (∀ r, 0 ≤ u r) →
      T.Decomp P w B X Nc ν ν' c u → ∃ c' u' : ℕ → ℝ, SchemeStep K' c u c' u' ∧
        T.Decomp P w B X Nc (Measure.map (T.Fb P.sf)^[Nc] ν)
          (Measure.map (T.Fb P.sf)^[Nc] ν') c' u' := by
  obtain ⟨β₁, β₂, hβ₁, hβ₂, hlev⟩ := S.exists_levels
  have hθ := S.θ_pos
  have hmax : max θ (1 / 2) ^ Nc ≤ 1 / 2 := by
    rcases max_choice θ (1 / 2) with h | h <;> rw [h]
    · exact S.θ_pow
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) S.one_le_Nc
      rwa [pow_one] at this
  have hmax0 : 0 ≤ max θ (1 / 2) ^ Nc := pow_nonneg (hθ.le.trans (le_max_left _ _)) _
  let K' : SchemeConst := ⟨p, 1 / 64, max θ (1 / 2) ^ Nc, r₀, β₁, β₂, hp, hp2, by norm_num, le_rfl,
    hmax0, hmax, hβ₁⟩
  refine ⟨K', fun ν ν' c u hν hν' hc hu ⟨π, π', ω, ω', h1, h2, h3, h4⟩ => ?_⟩
  -- the coupled masses
  have key : ∀ r, ∃ (ε : ℝ) (x : Measure (E3 × E3) × Measure (E3 × E3)) (ωc ωc' : Measure (E3 × E3)),
      (0 ≤ ε ∧ ε ≤ 1 / 64 * (max θ (1 / 2) ^ Nc) ^ r) ∧ (0 < c r →
        x ∈ T.coupled P X Nc (r + 1) ∧
        ((∀ᵐ x ∂(π r), x ∈ T.Sigma P.sf) ∧ Measure.map (T.Fb P.sf)^[Nc] (π r) =
          ENNReal.ofReal (1 - ε) • x.1 + ENNReal.ofReal ε • ωc ∧
          ωc ∈ T.cls P w B Nc (β₁ * r + β₂)) ∧
        ((∀ᵐ x ∂(π' r), x ∈ T.Sigma P.sf) ∧ Measure.map (T.Fb P.sf)^[Nc] (π' r) =
          ENNReal.ofReal (1 - ε) • x.2 + ENNReal.ofReal ε • ωc' ∧
          ωc' ∈ T.cls P w B Nc (β₁ * r + β₂))) := fun r => by
    by_cases h : 0 < c r
    · obtain ⟨a1, a2, ε, b1, b2, x, hx, ωc, d1, ωc', d2, e1, e2⟩ :=
        S.coupled_step (r := β₁ * r + β₂) (hlev r) (h1 r h)
      exact ⟨ε, x, ωc, ωc', ⟨b1, b2⟩, fun _ => ⟨hx, ⟨a1, e1, d1⟩, a2, e2, d2⟩⟩
    · exact ⟨0, (0, 0), 0, 0, ⟨le_rfl, by positivity⟩, fun h' => absurd h' h⟩
  choose ε x ωc ωc' hε hx using key
  have hε' : ∀ r, 0 ≤ ε r ∧ ε r ≤ 1 := fun r => ⟨(hε r).1, eps_le_one (K := K') hε r⟩
  -- the mass that enters
  obtain ⟨x₀, ω₀, ω₀', hx₀⟩ : ∃ (x₀ : Measure (E3 × E3) × Measure (E3 × E3))
      (ω₀ ω₀' : Measure (E3 × E3)), 0 < u 0 → x₀ ∈ T.coupled P X Nc 0 ∧
        (ω₀ ∈ T.cls P w B Nc r₀ ∧ ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
          (∀ v x, f (tshift v x) = f x) → ∫⁻ y, f y ∂(Measure.map (T.Fb P.sf)^[Nc] (ω 0)) =
            ENNReal.ofReal p * ∫⁻ y, f y ∂x₀.1 + ENNReal.ofReal (1 - p) * ∫⁻ y, f y ∂ω₀) ∧
        (ω₀' ∈ T.cls P w B Nc r₀ ∧ ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
          (∀ v x, f (tshift v x) = f x) → ∫⁻ y, f y ∂(Measure.map (T.Fb P.sf)^[Nc] (ω' 0)) =
            ENNReal.ofReal p * ∫⁻ y, f y ∂x₀.2 + ENNReal.ofReal (1 - p) * ∫⁻ y, f y ∂ω₀') := by
    by_cases h : 0 < u 0
    · obtain ⟨x₀, a1, ω₀, a2, ω₀', a3, a4⟩ := hE _ (h2 0 h).1 _ (h2 0 h).2
      exact ⟨x₀, ω₀, ω₀', fun _ => ⟨a1, ⟨a2, fun f hf hp => (a4 f hf hp).1⟩, a3,
        fun f hf hp => (a4 f hf hp).2⟩⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' h⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → Measure (E3 × E3) × Measure (E3 × E3),
      y = fun r => Nat.casesOn r x₀ x := ⟨_, rfl⟩
  have hy0 : y 0 = x₀ := by subst hy; rfl
  have hys : ∀ r, y (r + 1) = x r := fun r => by subst hy; rfl
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℝ, c' = fun r => Nat.casesOn r (p * u 0) fun r => (1 - ε r) * c r :=
    ⟨_, rfl⟩
  have hc0 : c' 0 = p * u 0 := by subst hc'; rfl
  have hcs : ∀ r, c' (r + 1) = (1 - ε r) * c r := fun r => by subst hc'; rfl
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ → ℝ, u' = fun r => u (r + 1) +
      (if r = r₀ then (1 - p) * u 0 else 0) +
      ∑ s ∈ (Finset.range (r + 1)).filter (fun s => β₁ * s + β₂ = r), ε s * c s := ⟨_, rfl⟩
  have hu'' := congrFun hu'
  obtain ⟨ωn, n1, n2⟩ := S.side (ω₀ := ω₀) (πn := fun r => (y r).1) (ωc := ωc) hβ₁ hc hu hε' hp.le
    (by linarith) hc0 hcs hu'' hν h3 (fun r h => by rw [hys]; exact (hx r h).2.1)
    (fun r h => (h2 r h).1) fun h => by rw [hy0]; exact (hx₀ h).2.1
  obtain ⟨ωn', n1', n2'⟩ := S.side (ω₀ := ω₀') (πn := fun r => (y r).2) (ωc := ωc') hβ₁ hc hu hε'
    hp.le (by linarith) hc0 hcs hu'' hν' h4 (fun r h => by rw [hys]; exact (hx r h).2.2)
    (fun r h => (h2 r h).2) fun h => by rw [hy0]; exact (hx₀ h).2.2
  refine ⟨c', u', ⟨ε, hε, hc0, hcs, hu''⟩, fun r => (y r).1, fun r => (y r).2, ωn, ωn',
    fun r h => ?_, fun r h => ⟨n1 r h, n1' r h⟩, n2, n2'⟩
  cases r with
  | zero =>
    rw [hc0] at h
    change y 0 ∈ _
    rw [hy0]
    exact (hx₀ ((pos_iff_pos_of_mul_pos h).1 hp)).1
  | succ r =>
    rw [hcs] at h
    change y (r + 1) ∈ _
    rw [hys]
    refine (hx r ((hc r).lt_of_ne fun h' => ?_)).1
    rw [← h', mul_zero] at h
    exact h.ne rfl

end SchemeHyp

end Table

end Billiard3D
