module

public import Billiard3D.Setting.BilliardMeasure
public import Billiard3D.Coupling.Fronts

/-!
# Evolution of the families and equidistribution (Paper `lem:counts`, `def:E`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The conclusions of Paper `lem:counts` (`Billiard3D.counts`): `𝒜 n = 𝓕^n_{♭,*}(𝒜 0)`. In `split`,
`π j` is the ancestor of the pair `j`, `k` collisions before, and the descendants of a pair carry
the image of its measure, and are disjoint. This holds by construction, since each pair is replaced by its descendants
(`Table.IsSplit.bind`), but it does not seem to follow from `meas` and `anc`; the proof of the paper
`prop:first` (step "Regular points") uses it. `lc_le` is the bound of the log-Hölder constants after a
collision (proof of Paper `prop:children-densities`), used in Paper `lem:regular`. -/
structure Table.Evolution (T : Table) (P : Params) (w : WParams) (k₀ : ℕ) (C₀ : ℝ) (𝒜 : ℕ → Coll) :
    Prop where
  family : ∀ n, P.IsGenFamily (𝒜 n)
  pairs : ∀ n i, T.IsPair P ((𝒜 n).pair i)
  meas : ∀ n, T.flatMeasColl P.sf (𝒜 n) = Measure.map (T.Fb P.sf)^[n] (T.flatMeasColl P.sf (𝒜 0))
  W_le : ∀ n k, (𝒜 (n + k)).W w ≤
    ENNReal.ofReal ((1 / 2) ^ (k / k₀)) * (𝒜 n).W w + ENNReal.ofReal (C₀ * P.δ⁻¹)
  anc : ∀ n k j, ∃ i, T.IsAncestor P k ((𝒜 n).pair i) ((𝒜 (n + k)).pair j)
  split : ∀ n k, ∃ π : (𝒜 (n + k)).ι → (𝒜 n).ι,
    (∀ j, T.IsAncestor P k ((𝒜 n).pair (π j)) ((𝒜 (n + k)).pair j)) ∧
    (∀ i, (Measure.sum fun j : {j // π j = i} =>
        ENNReal.ofReal ((𝒜 (n + k)).p j) • T.flatMeas P.sf ((𝒜 (n + k)).pair j)) =
      ENNReal.ofReal ((𝒜 n).p i) • Measure.map (T.Fb P.sf)^[k] (T.flatMeas P.sf ((𝒜 n).pair i))) ∧
    ∀ j j', π j = π j' → j ≠ j' → ∀ ξ ∈ ((𝒜 (n + k)).pair j).D, ∀ ζ ∈ ((𝒜 (n + k)).pair j').D,
      T.xf P.sf ((𝒜 (n + k)).pair j).toStdGraph ξ ≠ T.xf P.sf ((𝒜 (n + k)).pair j').toStdGraph ζ
  lc_le : ∀ n i, P.lc ((𝒜 (n + 1)).pair i) ≤ T.lcOne P

/-- **Paper `def:E`** `(c_E,ε)`-equidistribution: a finite partition of `Σ_♭` in Borel sets of diameter
at most `ε` in the torus, and a time `n_E`. By `lem:counts`, `μ^♭` of the family after `n_E`
collisions is the image of `μ^♭_𝒢` under `𝓕_♭^{n_E}`. -/
def Table.Equi (T : Table) (P : Params) (w : WParams) (B cE ε : ℝ) : Prop :=
  ∃ (𝒬 : Finset (Set (E3 × E3))) (nE : ℕ), 1 ≤ nE ∧ T.Sigma P.sf = ⋃ Q ∈ 𝒬, Q ∧
    (𝒬 : Set (Set (E3 × E3))).PairwiseDisjoint id ∧
    (∀ Q ∈ 𝒬, MeasurableSet Q ∧ IsPeriodic Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ∃ v, ‖tshift v x - y‖ ≤ ε) ∧
    ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) → ∀ Q ∈ 𝒬,
      ENNReal.ofReal cE * T.muFlat P.sf Q ≤
        Measure.map (T.Fb P.sf)^[nE] (T.flatMeasColl P.sf 𝒢) Q

end Billiard3D
