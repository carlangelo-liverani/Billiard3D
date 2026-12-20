module

public import Billiard3D.Coupling.Beta
public import Billiard3D.Coupling.Fronts

/-!
# Couplings, good partners, updates (Paper §9, definitions)

Everything is written in the charts: a point of `ℓ^♭` is given by `ξ ∈ D`, `μ^♭_ℓ` by the measure `ρ dξ` on
`D` (`StdPair.chartMeas`), and the partner map by a map `V : D → D'`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The measure `ρ dξ` on `D`. -/
def StdPair.chartMeas (ℓ : StdPair) : Measure E2 :=
  (volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)

namespace Table

/-- `cos φ` at the next collision of `x`, with the obstacle `(i,v)`. -/
def cosN (T : Table) (x : E3 × E3) (i : Fin T.k) (v : Fin 3 → ℤ) : ℝ :=
  -⟪x.2, (T.radius i)⁻¹ • (x.1 + T.tau1 x • x.2 - T.ctr i v)⟫

/-- The gap `𝔥` of the curvatures at the point `ξ` of `ℓ` and at its partner. -/
def gapB (T : Table) (P : Params) (ℓ ℓ' : StdGraph) (ξ ξ' : E2) (u : ℝ) : ℝ :=
  opN (T.Bf P.sf ℓ ξ - Uop u (T.Bf P.sf ℓ' ξ'))

/-- **Paper `def:good-partner`** The point `x = π_♭(𝔾(ξ))` of `ℓ^♭` has the good partner `x' = π_♭(𝔾'(ξ'))`.
`d` is a bound of the gap `𝔢` (Paper: `d = 𝔢`). The distances from the boundaries are in the charts. The
distance of `𝓕_♭ x'` from the boundary of `𝓕_♭(ℓ'^♭)`, which is made of images of the boundary of `ℓ'^♭` and of
points with a tangency, is replaced by the condition that the points of a disc of `ℓ'` about `ξ'` collide with
the same obstacle, without tangencies before. -/
structure GoodPartner (T : Table) (P : Params) (C c d : ℝ) (ℓ ℓ' : StdPair) (ξ ξ' : E2) (u : ℝ) :
    Prop where
  mem : ξ ∈ ℓ.D
  partner : T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u
  gap_le : ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ d
  small : C * d ≤ c ^ 3
  far : Metric.ball ξ (C ^ 2 * (d / c)) ⊆ ℓ.D
  far' : Metric.ball ξ' (C ^ 2 * (d / c)) ⊆ ℓ'.D
  col : ∃ i v, T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
    c ≤ T.cosN (T.xf P.sf ℓ.toStdGraph ξ) i v ∧
    T.IsCol (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) i v
      (T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ'))) ∧
    c ≤ T.cosN (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) i v ∧
    ∀ ζ ∈ Metric.ball ξ' (C ^ 2 * (d / c)), T.NoTang (T.xf P.sf ℓ'.toStdGraph ζ) ∧
      T.IsCol (T.xf P.sf ℓ'.toStdGraph ζ) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ζ))

/-- `𝓕_♭ x'`, `x' = π_♭(𝔾'(w))`, is the partner of `y` in `𝓕_♭(ℓ'^♭)`; `u` is the flight time. -/
structure IsPartner₁ (T : Table) (s : ℝ) (W' : StdGraph) (y : E3 × E3) (w : E2) (u : ℝ) : Prop where
  mem : w ∈ W'.D
  abs_le : |u| ≤ s / 2
  pos : (flow0 u (T.Fb s (T.xf s W' w))).1 = y.1

/-- The data of Paper `def:update`: a function `q` on `ℓ^♭`, with values in `[0,1]` and `γ`-Hölder with
constant `H`, whose support is mapped by `V` to the partners in `ℓ'`, with gaps at most `e`, `h`. -/
structure Part (T : Table) (P : Params) (ℓ ℓ' : StdPair) (q : E2 → ℝ) (V : E2 → E2) (u : E2 → ℝ)
    (e h H : ℝ) : Prop where
  nonneg : ∀ ξ ∈ ℓ.D, 0 ≤ q ξ
  le_one : ∀ ξ ∈ ℓ.D, q ξ ≤ 1
  holder_nonneg : 0 ≤ H
  holder : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |q ξ - q ζ| ≤
    H * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ^ P.γ
  partner : ∀ ξ ∈ ℓ.D, 0 < q ξ → T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) (V ξ) (u ξ)
  gap_le : ∀ ξ ∈ ℓ.D, 0 < q ξ → ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ e
  gapB_le : ∀ ξ ∈ ℓ.D, 0 < q ξ → T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ (V ξ) (u ξ) ≤ h

/-- The set `𝓧` of Paper `def:update`: the points with `q > 0` without a good partner, `c = e^β`. -/
def badSet (T : Table) (P : Params) (C e : ℝ) (ℓ ℓ' : StdPair) (q : E2 → ℝ) (V : E2 → E2)
    (u : E2 → ℝ) : Set E2 :=
  {ξ ∈ ℓ.D | 0 < q ξ ∧ ¬ T.GoodPartner P C (e ^ P.bet) e ℓ ℓ' ξ (V ξ) (u ξ)}

open Classical in
/-- The cutoff `min{1, r⁻¹ dist(x,𝓧)}`, equal to `1` if `𝓧 = ∅`. The distance is the one of `Σ_♭`. -/
def cutoff (T : Table) (P : Params) (ℓ : StdPair) (X : Set E2) (r : ℝ) (ξ : E2) : ℝ :=
  if X = ∅ then 1 else
    min 1 (r⁻¹ * Metric.infDist (T.xf P.sf ℓ.toStdGraph ξ) (T.xf P.sf ℓ.toStdGraph '' X))

/-- `𝔡̄ = 2C(h + e^{2β})`; the factor `1 + 𝔠 + Z` of the paper is included in `C`. -/
def dbar (P : Params) (C e h : ℝ) : ℝ := 2 * C * (h + e ^ (2 * P.bet))

/-- `ε_* = Hol(q) (C e^{1-β})^γ`. -/
def epsStar (P : Params) (C e H : ℝ) : ℝ := H * (C * e ^ (1 - P.bet)) ^ P.γ

/-- **Paper `def:update`** The update `q₁` of `q`, as the function `q₁ ∘ 𝓕_♭` on `ℓ^♭`. -/
def update (T : Table) (P : Params) (C e h H : ℝ) (ℓ ℓ' : StdPair) (q : E2 → ℝ) (V : E2 → E2)
    (u : E2 → ℝ) (ξ : E2) : ℝ :=
  Real.exp (-dbar P C e h) * T.cutoff P ℓ (T.badSet P C e ℓ ℓ' q V u) (e ^ (2 * P.bet)) ξ *
    max (q ξ - epsStar P C e H) 0

end Table

/-- **Paper `def:coupled`** An `η`-coupling of `𝒢` with `𝒢'`: the fraction `q i j` of the mass of the pair `i` at
each point is coupled with the pair `j` of `𝒢'`, and each point with its partner, given by `V i j` (Paper: `𝔳_ij`). The
paper works in the torus; here the partner is the one of the point translated by `v i j ∈ ℤ³`. The
functions `q i j` are defined on the whole `ℝ²`; only their values on the domain of the pair `i` matter. -/
structure Coupling (T : Table) (P : Params) (η : ℝ) (𝒢 𝒢' : Coll) where
  q : 𝒢.ι → 𝒢'.ι → E2 → ℝ
  V : 𝒢.ι → 𝒢'.ι → E2 → E2
  u : 𝒢.ι → 𝒢'.ι → E2 → ℝ
  v : 𝒢.ι → 𝒢'.ι → Fin 3 → ℤ
  meas_q : ∀ i j, Measurable (q i j)
  q_nonneg : ∀ i j ξ, 0 ≤ q i j ξ
  /-- (a) -/
  partner : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < q i j ξ →
    T.IsPartner P.sf (𝒢'.pair j).toStdGraph
        (tshift (v i j) (T.xf P.sf (𝒢.pair i).toStdGraph ξ)) (V i j ξ) (u i j ξ) ∧
      ‖(𝒢.pair i).vel ξ - (𝒢'.pair j).vel (V i j ξ)‖ ≤ η ∧
      T.gapB P (𝒢.pair i).toStdGraph (𝒢'.pair j).toStdGraph ξ (V i j ξ) (u i j ξ) ≤ η
  /-- (b), first family -/
  sum_le : ∀ i ξ, ∑' j, ENNReal.ofReal (q i j ξ) ≤ 1
  /-- (b), second family -/
  push_le : ∀ j, ∀ A : Set E2, MeasurableSet A → ∑' i, ENNReal.ofReal (𝒢.p i) *
      ((𝒢.pair i).chartMeas.withDensity fun ξ => ENNReal.ofReal (q i j ξ)) (V i j ⁻¹' A) ≤
    ENNReal.ofReal (𝒢'.p j) * (𝒢'.pair j).chartMeas A

namespace Coupling

variable {T : Table} {P : Params} {η : ℝ} {𝒢 𝒢' : Coll}

/-- The coupled mass. -/
def mass (K : Coupling T P η 𝒢 𝒢') : ℝ≥0∞ :=
  ∑' i, ∑' j, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas

lemma q_le (K : Coupling T P η 𝒢 𝒢') (i : 𝒢.ι) (j : 𝒢'.ι) (ξ : E2) : K.q i j ξ ≤ 1 :=
  ENNReal.ofReal_le_one.1 ((le_tsum (fun j => ENNReal.ofReal (K.q i j ξ)) j).trans (K.sum_le i ξ))

/-- The coupled part of each family is at most the fraction `θ` of its measure, pair by pair. In general this
holds with `θ = 1`; for the coupling constructed in the proof of Paper `prop:first` it holds with `θ = 1/2`. -/
structure AtMost (K : Coupling T P η 𝒢 𝒢') (θ : ℝ) : Prop where
  sum_le : ∀ i ξ, ∑' j, ENNReal.ofReal (K.q i j ξ) ≤ ENNReal.ofReal θ
  push_le : ∀ j, ∀ A : Set E2, MeasurableSet A → ∑' i, ENNReal.ofReal (𝒢.p i) *
      ((𝒢.pair i).chartMeas.withDensity fun ξ => ENNReal.ofReal (K.q i j ξ)) (K.V i j ⁻¹' A) ≤
    ENNReal.ofReal (θ * 𝒢'.p j) * (𝒢'.pair j).chartMeas A

lemma atMost_one (K : Coupling T P η 𝒢 𝒢') : K.AtMost 1 where
  sum_le i ξ := by rw [ENNReal.ofReal_one]; exact K.sum_le i ξ
  push_le j A hA := by rw [one_mul]; exact K.push_le j A hA

end Coupling

end Billiard3D
