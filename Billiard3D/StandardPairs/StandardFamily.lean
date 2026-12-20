module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Billiard3D.StandardPairs.BoundaryFunctional
public import Aesop

/-!
# Families, the functional `W` and the layer lemma (Paper, `sec:dir-families`, second part)

## Encoding of the families

`Coll` is a countable collection of weighted pairs: an index type `ι : Type` with `Countable ι`,
weights `p i > 0` and pairs `pair i`. The mass is not fixed in `Coll`; `P.IsGenFamily 𝒢` (the set
`𝓕₊` of the paper) says that the pairs are generalized standard and `∑ p_i = 1`, and
`P.IsStdFamily w B 𝒢` is the set `𝓕`. The index type is arbitrary, and not `ℕ`, because it is
then immediate to:

* take disjoint unions: `Coll.iUnion F`, with index type `Σ j, (F j).ι`;
* rescale the weights: `𝒢.smul c`;
* replace each pair of `𝒢` by a family: `𝒢.bind F`, with weights `p_i p'_{ij}` (the pushforward of a
  family by a map that cuts each pair in countably many children);
* split a family: `𝒢.restrict s`, for a set `s` of indices.

The functionals of a family are sums `𝒢.sum f = ∑_i p_i f(ℓ_i)` in `[0,∞]`, so there are no
questions of summability, and `sum_iUnion`, `sum_smul`, `sum_bind`, `sum_restrict_add_compl` hold
for all of them: `𝒢.mass`, `𝒢.bdry` = `𝔓(𝒢)`, `𝒢.dirBdry u` = `𝔓_u(𝒢)`, `𝒢.W w` = `W(𝒢)`,
`𝒢.layer ε` = `|∂_ε 𝒢|`. The measure `μ_𝒢` is `𝒢.meas`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## The `ε`-boundary of a pair -/

namespace StdPair

variable (ℓ : StdPair)

/-- **Paper `eq:boundary`** The `ε`-boundary `∂_ε ℓ = {ξ ∈ D : dist(ξ, ℝ² \ D) ≤ ε}`. The numbers
`|∂_ε ℓ|` and `|∂_ε 𝒢|` are `StdPair.layerMass` and `Coll.layer`. -/
def layer (ε : ℝ) : Set E2 := {ξ | ξ ∈ ℓ.D ∧ Metric.infDist ξ ℓ.Dᶜ ≤ ε}

/-- `|∂_ε ℓ| = ∫_{∂_ε ℓ} ρ`. -/
def layerMass (ε : ℝ) : ℝ := ∫ ξ in ℓ.layer ε, ℓ.ρ ξ

end StdPair

namespace Params.IsGenStdPair

variable {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ)
include h

lemma measurableSet_layer (ε : ℝ) : MeasurableSet (ℓ.layer ε) :=
  h.graph.isOpen.measurableSet.inter
    ((isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet)

lemma layerMass_nonneg (ε : ℝ) : 0 ≤ ℓ.layerMass ε :=
  setIntegral_nonneg (h.measurableSet_layer ε) fun ξ hξ => (h.ρ_pos ξ hξ.1).le

/-- The boundary of the domain of a pair is connected. -/
lemma isConnected_frontier : IsConnected (frontier ℓ.D) :=
  Billiard3D.isConnected_frontier h.graph.isOpen h.graph.admissible.isBounded
    h.graph.simplyConnected

/-- `|∂_ε ℓ| ≤ 8π e^{𝔠(ℓ)(2δ)^γ} ε 𝔓(ℓ)` for a generalized standard pair. -/
theorem layerMass_le {ε : ℝ} (hε : 0 < ε) :
    ℓ.layerMass ε ≤ 8 * Real.pi * Real.exp (P.lc ℓ * (2 * P.δ) ^ P.γ) * ε * ℓ.bdry := by
  set E := Real.exp (P.lc ℓ * (2 * P.δ) ^ P.γ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hD := h.graph.isOpen
  have hb := h.graph.admissible.isBounded
  have hfin := h.graph.admissible.length_lt_top
  have h0 := h.graph.zero_mem
  -- `M = sup_D ρ`
  set M := sSup (ℓ.ρ '' ℓ.D) with hM
  have hbdd : BddAbove (ℓ.ρ '' ℓ.D) := ⟨ℓ.ρ 0 * E, by
    rintro _ ⟨ξ, hξ, rfl⟩; exact h.ρ_le' hξ h0⟩
  have hM1 : ∀ ξ ∈ ℓ.D, ℓ.ρ ξ ≤ M := fun ξ hξ => le_csSup hbdd (mem_image_of_mem _ hξ)
  have hM0 : 0 ≤ M := (h.ρ_pos 0 h0).le.trans (hM1 0 h0)
  have hM2 : ∀ y ∈ closure ℓ.D, M ≤ E * ℓ.ρbar y := by
    intro y hy
    refine csSup_le ((nonempty_of_mem h0).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hne : NeBot (𝓝[ℓ.D] y) := mem_closure_iff_nhdsWithin_neBot.1 hy
    refine ge_of_tendsto ((h.tendsto_ρbar hy).const_mul E) ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [mul_comm]; exact h.ρ_le' hξ hζ
  -- the area of the layer
  have hA := volume_layer_le hD hb ⟨0, h0⟩ h.isConnected_frontier.isPreconnected hfin hε
  have hA' : volume.real (ℓ.layer ε) ≤ 8 * Real.pi * ε * (μH[1] (frontier ℓ.D)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hA
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hAfin : volume (ℓ.layer ε) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hA
  have k1 : ℓ.layerMass ε ≤ M * volume.real (ℓ.layer ε) := by
    calc ℓ.layerMass ε ≤ ∫ _ξ in ℓ.layer ε, M :=
          setIntegral_mono_on (h.integrableOn_ρ.mono_set fun ξ hξ => hξ.1)
            (integrableOn_const hAfin) (h.measurableSet_layer ε) fun ξ hξ => hM1 ξ hξ.1
      _ = M * volume.real (ℓ.layer ε) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have k2 : M * (μH[1] (frontier ℓ.D)).toReal ≤ E * ℓ.bdry := by
    calc M * (μH[1] (frontier ℓ.D)).toReal = ∫ _x in frontier ℓ.D, M ∂μH[1] := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ x in frontier ℓ.D, E * ℓ.ρbar x ∂μH[1] :=
          setIntegral_mono_on (integrableOn_const hfin.ne)
            ((h.integrableOn_ρbar h.isCurve_frontier).const_mul E) isClosed_frontier.measurableSet
            fun x hx => hM2 x (frontier_subset_closure hx)
      _ = E * ℓ.bdry := integral_const_mul _ _
  calc ℓ.layerMass ε ≤ M * (8 * Real.pi * ε * (μH[1] (frontier ℓ.D)).toReal) :=
        k1.trans (mul_le_mul_of_nonneg_left hA' hM0)
    _ = 8 * Real.pi * ε * (M * (μH[1] (frontier ℓ.D)).toReal) := by ring
    _ ≤ 8 * Real.pi * ε * (E * ℓ.bdry) := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = 8 * Real.pi * E * ε * ℓ.bdry := by ring

end Params.IsGenStdPair

/-- `|∂_ε ℓ| ≤ 8π e^{𝔠(2δ)^γ} ε 𝔓(ℓ)` for a standard pair (first part of Paper `lem:iso-layer`). -/
theorem Params.IsStdPair.layerMass_le {P : Params} {ℓ : StdPair} (h : P.IsStdPair ℓ) {ε : ℝ}
    (hε : 0 < ε) :
    ℓ.layerMass ε ≤ 8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * ε * ℓ.bdry := by
  refine (h.toIsGenStdPair.layerMass_le hε).trans ?_
  have h1 := h.toIsGenStdPair.bdry_nonneg
  have h2 : 0 ≤ (2 * P.δ) ^ P.γ := Real.rpow_nonneg (by linarith [P.δ_pos]) _
  have h3 := h.lc_le
  gcongr

/-! ## Collections -/

/-- A countable collection of weighted pairs `𝒢 = {(p_i, ℓ_i)}`, with `p_i > 0`. -/
structure Coll where
  /-- the set of the indices -/
  ι : Type
  [countable : Countable ι]
  /-- the weights -/
  p : ι → ℝ
  /-- the pairs -/
  pair : ι → StdPair
  p_pos : ∀ i, 0 < p i

attribute [instance] Coll.countable

namespace Coll

variable (𝒢 : Coll)

/-- `∑_i p_i f(ℓ_i)`, in `[0,∞]`. -/
def sum (f : StdPair → ℝ≥0∞) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (𝒢.p i) * f (𝒢.pair i)

/-- The mass `|𝒢| = ∑ p_i`. -/
def mass : ℝ≥0∞ := 𝒢.sum fun _ => 1

/-- `𝔓(𝒢) = ∑ p_i 𝔓(ℓ_i)`. -/
def bdry : ℝ≥0∞ := 𝒢.sum fun ℓ => ENNReal.ofReal ℓ.bdry

/-- `𝔓_u(𝒢) = ∑ p_i 𝔓_u(ℓ_i)`. -/
def dirBdry (u : E2) : ℝ≥0∞ := 𝒢.sum fun ℓ => ENNReal.ofReal (ℓ.dirBdry u)

/-- **Paper `eq:new-idea`** `W(𝒢) = ∑ p_i W(ℓ_i)`, `W(ℓ) = 𝔓(ℓ) + Λ min_u 𝔓_u(ℓ)`. -/
def W (w : WParams) : ℝ≥0∞ := 𝒢.sum fun ℓ => ENNReal.ofReal (w.pairW ℓ)

/-- `|∂_ε 𝒢| = ∑ p_i |∂_ε ℓ_i|`. -/
def layer (ε : ℝ) : ℝ≥0∞ := 𝒢.sum fun ℓ => ENNReal.ofReal (ℓ.layerMass ε)

/-- The measure `μ_𝒢 = ∑ p_i μ_{ℓ_i}`. -/
def meas : Measure (E3 × E3) :=
  Measure.sum fun i => ENNReal.ofReal (𝒢.p i) • (𝒢.pair i).meas

/-- The family `{(1, ℓ)}`. -/
def single (ℓ : StdPair) : Coll := ⟨Unit, fun _ => 1, fun _ => ℓ, fun _ => one_pos⟩

/-- The collection with weights `c p_i`. -/
def smul (c : ℝ) (hc : 0 < c) : Coll :=
  ⟨𝒢.ι, fun i => c * 𝒢.p i, 𝒢.pair, fun i => mul_pos hc (𝒢.p_pos i)⟩

/-- The disjoint union of countably many collections. -/
def iUnion {J : Type} [Countable J] (F : J → Coll) : Coll :=
  ⟨Σ j, (F j).ι, fun x => (F x.1).p x.2, fun x => (F x.1).pair x.2, fun x => (F x.1).p_pos x.2⟩

/-- The disjoint union of two collections. -/
def union (𝒢' : Coll) : Coll := iUnion fun b : Bool => cond b 𝒢 𝒢'

/-- Each pair `ℓ_i` of `𝒢` is replaced by the collection `F i`, with weights multiplied by `p_i`. -/
def bind (F : 𝒢.ι → Coll) : Coll := iUnion fun i => (F i).smul (𝒢.p i) (𝒢.p_pos i)

/-- The part of the collection with index in `s`. -/
def restrict (s : Set 𝒢.ι) : Coll :=
  ⟨s, fun i => 𝒢.p i, fun i => 𝒢.pair i, fun i => 𝒢.p_pos i⟩

variable {𝒢}

lemma sum_mono {f g : StdPair → ℝ≥0∞} (h : ∀ i, f (𝒢.pair i) ≤ g (𝒢.pair i)) :
    𝒢.sum f ≤ 𝒢.sum g :=
  tsum_le_tsum fun i => by dsimp only; gcongr; exact h i

lemma sum_const_mul (c : ℝ≥0∞) (f : StdPair → ℝ≥0∞) :
    𝒢.sum (fun ℓ => c * f ℓ) = c * 𝒢.sum f := by
  rw [sum, sum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => mul_left_comm _ _ _

@[simp] lemma sum_single (ℓ : StdPair) (f : StdPair → ℝ≥0∞) : (single ℓ).sum f = f ℓ := by
  have : (single ℓ).sum f = ∑' _ : Unit, ENNReal.ofReal 1 * f ℓ := rfl
  rw [this, tsum_fintype]; simp

lemma sum_smul {c : ℝ} (hc : 0 < c) (f : StdPair → ℝ≥0∞) :
    (𝒢.smul c hc).sum f = ENNReal.ofReal c * 𝒢.sum f := by
  rw [sum, sum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [smul]
  rw [ENNReal.ofReal_mul hc.le, mul_assoc]

lemma sum_iUnion {J : Type} [Countable J] (F : J → Coll) (f : StdPair → ℝ≥0∞) :
    (iUnion F).sum f = ∑' j, (F j).sum f :=
  tsum_sigma' fun x : Σ j, (F j).ι => ENNReal.ofReal ((F x.1).p x.2) * f ((F x.1).pair x.2)

lemma sum_union (𝒢' : Coll) (f : StdPair → ℝ≥0∞) : (𝒢.union 𝒢').sum f = 𝒢.sum f + 𝒢'.sum f := by
  rw [union, sum_iUnion, tsum_fintype, Fintype.sum_bool]; rfl

lemma sum_bind (F : 𝒢.ι → Coll) (f : StdPair → ℝ≥0∞) :
    (𝒢.bind F).sum f = ∑' i, ENNReal.ofReal (𝒢.p i) * (F i).sum f := by
  rw [bind, sum_iUnion]
  exact tsum_congr fun i => sum_smul _ _

lemma sum_restrict_add_compl (s : Set 𝒢.ι) (f : StdPair → ℝ≥0∞) :
    (𝒢.restrict s).sum f + (𝒢.restrict sᶜ).sum f = 𝒢.sum f :=
  CompleteLattice.summable.tsum_add_tsum_compl (f := fun i => ENNReal.ofReal (𝒢.p i) * f (𝒢.pair i))
    CompleteLattice.summable

/-- `W({(1,ℓ)}) = W(ℓ)`. -/
@[simp] lemma W_single (w : WParams) (ℓ : StdPair) :
    (single ℓ).W w = ENNReal.ofReal (w.pairW ℓ) := sum_single _ _

/-- `W` is additive over collections. -/
lemma W_iUnion (w : WParams) {J : Type} [Countable J] (F : J → Coll) :
    (iUnion F).W w = ∑' j, (F j).W w := sum_iUnion _ _

lemma W_union (w : WParams) (𝒢' : Coll) : (𝒢.union 𝒢').W w = 𝒢.W w + 𝒢'.W w := sum_union _ _

/-- If each pair of `𝒢` is replaced by a collection, `W = ∑ p_i W(F_i)`. -/
lemma W_bind (w : WParams) (F : 𝒢.ι → Coll) :
    (𝒢.bind F).W w = ∑' i, ENNReal.ofReal (𝒢.p i) * (F i).W w := sum_bind _ _

/-- `μ_{bind} = ∑ p_i μ_{F_i}`. -/
lemma meas_bind (F : 𝒢.ι → Coll) :
    (𝒢.bind F).meas = Measure.sum fun i => ENNReal.ofReal (𝒢.p i) • (F i).meas := by
  ext s hs
  have e : ∀ 𝒢' : Coll, 𝒢'.meas s = 𝒢'.sum fun ℓ => ℓ.meas s := fun 𝒢' => by
    rw [meas, Measure.sum_apply _ hs]; rfl
  rw [e, sum_bind, Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [smul_apply, smul_eq_mul, e]

lemma mass_eq_one_iff : 𝒢.mass = 1 ↔ HasSum 𝒢.p 1 := by
  have hp : ∀ i, 0 ≤ 𝒢.p i := fun i => (𝒢.p_pos i).le
  have e : 𝒢.mass = ∑' i, ENNReal.ofReal (𝒢.p i) := tsum_congr fun i => mul_one _
  rw [e]
  constructor
  · intro h
    have hs : Summable 𝒢.p := by
      have := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (𝒢.p i))
        (by rw [h]; exact ENNReal.one_ne_top)
      simpa only [ENNReal.toReal_ofReal (hp _)] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs, ENNReal.ofReal_eq_one] at h
    exact h ▸ hs.hasSum
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg hp h.summable, h.tsum_eq, ENNReal.ofReal_one]

end Coll

/-! ## Families -/

/-- The set `𝓕₊` of the generalized standard families (generalized standard collections): the
pairs are generalized standard and the weights have sum `1`. -/
structure Params.IsGenFamily (P : Params) (𝒢 : Coll) : Prop where
  pair : ∀ i, P.IsGenStdPair (𝒢.pair i)
  hasSum : HasSum 𝒢.p 1

/-- **Paper `def:standard-family` (partial: as for `Params.Γ`, `𝔾(D) ⊂ Ω₀` is not included)** The set
`𝓕` of the standard families: generalized standard families whose pairs are standard and with
`W(𝒢) ≤ δ⁻¹ B`. (the paper has `B > 0`; if `B ≤ 0` the set is empty, since `W > 0`.) -/
structure Params.IsStdFamily (P : Params) (w : WParams) (B : ℝ) (𝒢 : Coll) : Prop
    extends P.IsGenFamily 𝒢 where
  std : ∀ i, P.IsStdPair (𝒢.pair i)
  W_le : 𝒢.W w ≤ ENNReal.ofReal (P.δ⁻¹ * B)

namespace Params.IsGenFamily

variable {P : Params} {𝒢 : Coll} (h : P.IsGenFamily 𝒢)
include h

lemma mass_eq_one : 𝒢.mass = 1 := Coll.mass_eq_one_iff.2 h.hasSum

/-- If each pair of a family is replaced by a family, the result is a family. -/
lemma bind {F : 𝒢.ι → Coll} (hF : ∀ i, P.IsGenFamily (F i)) : P.IsGenFamily (𝒢.bind F) := by
  refine ⟨fun x => (hF x.1).pair x.2, Coll.mass_eq_one_iff.1 ?_⟩
  rw [Coll.mass, Coll.sum_bind]
  refine Eq.trans (tsum_congr fun i => ?_) h.mass_eq_one
  exact congrArg _ (hF i).mass_eq_one

/-- `μ_𝒢` is a probability measure. -/
lemma isProbabilityMeasure_meas : IsProbabilityMeasure 𝒢.meas := by
  refine ⟨?_⟩
  rw [Coll.meas, Measure.sum_apply _ MeasurableSet.univ, ← h.mass_eq_one]
  refine tsum_congr fun i => ?_
  have := (h.pair i).isProbabilityMeasure_meas
  rw [smul_apply, measure_univ, smul_eq_mul]

omit h in
/-- `μ_𝒢(φ) = ∑ p_i μ_{ℓ_i}(φ)`. -/
lemma hasSum_integral_meas {φ : E3 × E3 → ℝ} (hφ : Integrable φ 𝒢.meas) :
    HasSum (fun i => 𝒢.p i * ∫ x, φ x ∂(𝒢.pair i).meas) (∫ x, φ x ∂𝒢.meas) := by
  have := hasSum_integral_measure hφ
  refine this.congr_fun fun i => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (𝒢.p_pos i).le, smul_eq_mul]

/-- `𝔓(𝒢) ≤ W(𝒢) ≤ (1 + Λ) 𝔓(𝒢)`. -/
theorem bdry_le_W (w : WParams) :
    𝒢.bdry ≤ 𝒢.W w ∧ 𝒢.W w ≤ ENNReal.ofReal (1 + w.Λ) * 𝒢.bdry := by
  constructor
  · exact Coll.sum_mono fun i => ENNReal.ofReal_le_ofReal (w.bdry_le_pairW (h.pair i))
  · rw [Coll.bdry, ← Coll.sum_const_mul]
    refine Coll.sum_mono fun i => ?_
    rw [← ENNReal.ofReal_mul w.one_add_Λ_pos.le]
    exact ENNReal.ofReal_le_ofReal (w.pairW_le (h.pair i))

end Params.IsGenFamily

/-- **Paper `def:W`** The properties of `W(ℓ)` stated after the definition: for a (generalized) standard pair
the minimum of `𝔓_u(ℓ)` is attained and positive, and `𝔓(ℓ) ≤ W(ℓ) ≤ (1+Λ) 𝔓(ℓ)`. The definitions are
`WParams.pairW` and `Coll.W`. The invariance under the rotations of the chart is `pairW_isometry`; the
bounds for the families are `Params.IsGenFamily.bdry_le_W`; the additivity of `W` is `Coll.W_iUnion`,
`Coll.W_bind`. -/
theorem pairW_bounds {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ) (w : WParams) :
    0 < (⨅ u : Metric.sphere (0 : E2) 1, ℓ.dirBdry u) ∧
    (∃ u₀ : E2, ‖u₀‖ = 1 ∧ w.pairW ℓ = ℓ.bdry + w.Λ * ℓ.dirBdry u₀) ∧
    ℓ.bdry ≤ w.pairW ℓ ∧ w.pairW ℓ ≤ (1 + w.Λ) * ℓ.bdry :=
  ⟨h.iInf_dirBdry_pos, let ⟨u₀, h0, _, h1⟩ := w.exists_pairW_eq h; ⟨u₀, h0, h1⟩,
    w.bdry_le_pairW h, w.pairW_le h⟩

/-- **Paper `lem:iso-layer`** For a standard pair `ℓ` and `ε > 0`,
`|∂_ε ℓ| ≤ 8π e^{𝔠(2δ)^γ} ε 𝔓(ℓ)`; for a standard family `𝒢`,
`|∂_ε 𝒢| ≤ 8π e^{𝔠(2δ)^γ} ε W(𝒢) ≤ 8π e^{𝔠(2δ)^γ} δ⁻¹ B ε`. -/
theorem iso_layer {P : Params} {ε : ℝ} (hε : 0 < ε) :
    (∀ ℓ, P.IsStdPair ℓ →
      ℓ.layerMass ε ≤ 8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * ε * ℓ.bdry) ∧
    ∀ (w : WParams) (B : ℝ) (𝒢 : Coll), P.IsStdFamily w B 𝒢 →
      𝒢.layer ε ≤ ENNReal.ofReal (8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * ε) * 𝒢.W w ∧
      ENNReal.ofReal (8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * ε) * 𝒢.W w ≤
        ENNReal.ofReal (8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * P.δ⁻¹ * B * ε) := by
  set C := 8 * Real.pi * Real.exp (P.c * (2 * P.δ) ^ P.γ) * ε with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨fun ℓ h => h.layerMass_le hε, fun w B 𝒢 h => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_right (h.toIsGenFamily.bdry_le_W w).1 _)
    rw [Coll.bdry, ← Coll.sum_const_mul]
    refine Coll.sum_mono fun i => ?_
    rw [← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal ((h.std i).layerMass_le hε)
  · refine (mul_le_mul_right h.W_le _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC0]
    congr 1
    rw [hC]; ring

end Billiard3D

end
