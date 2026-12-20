module

public import Billiard3D.Setting.FlatSection
public import Billiard3D.Cones.SecantBlockFlow
public import Billiard3D.StandardPairs.StandardPair

/-!
# The constants of a table, and the standard pairs of a table

`StandardPair.lean` uses numerical constants `TableConst` (`τmin, τmax, κ, c₀, M`) and parameters
`Params` without a table. Here they are linked to a `Table T`.

* `Table.IsConst T c`: the numbers in `c` are valid constants of `T`. It is the only hypothesis on
  the table that is used downstream; `Table.exists_isConst` gives such a `c` for every table with
  finite horizon (the standing assumption of the paper).
* `Params.ΓOf P T`, `Params.ΓplusOf P T`: the classes `Γ`, `Γ₊` of Paper `eq:sp_manif`, with the
  condition `𝔾(D) ⊂ Ω₀`.
* `Params.IsGenStdPairOf P T`, `Params.IsStdPairOf P T`, `Params.IsInitialPairOf P T`:
  generalized standard, standard and initial-standard pairs of the table `T`.

As in the paper, the radii of the obstacles may differ. Here `κ` is a lower bound for the curvatures
(`κ_min` in the paper), so `κ⁻¹` bounds the radii from above.
-/

@[expose] public section

open Metric RealInnerProductSpace

noncomputable section

namespace Billiard3D

namespace Table

/-- The numbers `τmin, τmax, κ, c₀ = cos φ₀, M` are valid constants of the table `T`:
* `sep`: distinct obstacles of the periodic lift (two copies of the same obstacle included) are at
  distance at least `τmin`;
* `flight`: every orbit in `Ω` has a collision, at a time `≤ τmax`;
* `curv`: the curvatures are at least `κ`;
* `mild`, `one_le_M`, `c₀_lt_one`: Paper `def:mild-tangency`. -/
structure IsConst (T : Table) (c : TableConst) : Prop where
  sep : T.SepBound c.τmin
  flight : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ c.τmax
  curv : ∀ i, c.κ ≤ (T.radius i)⁻¹
  mild : T.MildTangency c.c₀ c.M
  one_le_M : 1 ≤ c.M
  c₀_lt_one : c.c₀ < 1

/-- Every table with finite horizon has valid constants. -/
theorem exists_isConst {T : Table} (hT : T.FiniteHorizon) : ∃ c, T.IsConst c := by
  obtain ⟨τm, hs⟩ := T.exists_sepBound
  obtain ⟨τM, κ, c₀, M, ⟨-, h1⟩, ⟨hκ, h2⟩, ⟨h3, h4, h5, h6⟩, -⟩ := secant_block_flow hT
  exact ⟨⟨τm, max τM τm, κ, c₀, M, hs.1, le_max_right _ _, hκ, h3⟩, hs,
    fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.trans (le_max_left _ _)⟩, h2, h6, h5, h4⟩

namespace IsConst

variable {T : Table} {c : TableConst} (h : T.IsConst c)
include h

/-- `κ⁻¹` bounds the radii. -/
lemma radius_le (i : Fin T.k) : T.radius i ≤ c.κ⁻¹ := by
  have := inv_anti₀ c.κ_pos (h.curv i)
  rwa [inv_inv] at this

/-- The flight time from a state of `𝓜` (after a collision, or grazing) to the next collision is
in `[τmin, τmax]`. -/
lemma tau1_mem_Icc {y : E3 × E3} (hy : y ∈ T.M) : T.tau1 y ∈ Set.Icc c.τmin c.τmax :=
  have k := h.flight y (M_subset_Omega hy)
  ⟨h.sep.le_tau1 hy k.1, k.2⟩

lemma gapBound : T.GapBound c.τmin :=
  ⟨c.τmin_pos, fun _ hy _ ht =>
    (h.sep.le_tau1 (MPos_subset_M hy) ⟨_, ht⟩).trans ((isLeast_tau1 ⟨_, ht⟩).2 ht)⟩

/-- `τmin < 1`: two copies of the same obstacle are at distance less than `1`. -/
lemma τmin_lt_one (i : Fin T.k) : c.τmin < 1 := by
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℤ, e = Pi.single 0 1 := ⟨_, rfl⟩
  have hne : (i, e) ≠ (i, (0 : Fin 3 → ℤ)) := by
    intro hh
    have := congrFun (Prod.mk.inj hh).2 0
    rw [he] at this
    simp at this
  have h1 := h.sep.2 i i e 0 hne
  have h2 : ‖T.ctr i e - T.ctr i 0‖ = 1 := by
    have : T.ctr i e - T.ctr i 0 = lattice e := by
      simp only [ctr, lattice_zero]; abel
    rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [lattice_apply, he]
  linarith [T.radius_pos i]

/-- Paper `cor:secant-block` with the constants of `c`. -/
theorem secant_block {W : Set (E3 × E3)} (hWΩ : W ⊆ T.Omega) {a b t δ₀ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hW : LocalCone a b W) (hδ₀ : 0 ≤ δ₀)
    (hitin : ∀ x ∈ W, ∀ x' ∈ W, T.SameItin t x x') (hδ : ∀ x ∈ W, T.NoColAfter δ₀ t x) :
    LocalCone (c.χ ^ c.M * min c.a₀ a) (3 / 4 * (t - δ₀)) (T.flow t '' W) :=
  secant_block_flow_of c.τmax_pos.le h.flight c.κ_pos.le h.curv c.c₀_pos.le h.mild h.one_le_M
    hWΩ ha hb hW hδ₀ hitin hδ

/-- The last claim of Paper `cor:secant-block`, with the constants of `c`: after `M + 1` collisions the
cone parameter is `a₊ = χ^M a₀`. -/
theorem secant_block_good {W : Set (E3 × E3)} (hWΩ : W ⊆ T.Omega) {a b t δ₀ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hW : LocalCone a b W)
    (hitin : ∀ x ∈ W, ∀ x' ∈ W, ∃ n, c.M ≤ n ∧ T.SameItinN (n + 1) t x x')
    (hδ : ∀ x ∈ W, T.NoColAfter δ₀ t x) :
    LocalCone c.aplus (3 / 4 * (t - δ₀)) (T.flow t '' W) :=
  secant_block_flow_good c.τmax_pos h.flight c.κ_pos.le h.curv c.c₀_pos.le h.mild hWΩ ha hb hW
    hitin hδ

end IsConst

end Table

/-! ## The classes `Γ`, `Γ₊` and the standard pairs of a table -/

namespace Params

/-- **Paper `eq:sp_manif`** The class `Γ` of admissible graphs, for the table `T`: the conditions
`Params.IsGraph` with cone parameters `(a,b)`, and `𝔾(D) ⊂ Ω₀` (a monotone set is a subset of `Ω₀`
in Paper `def:monotone`; `Ω₀` contains the boundary points, with every unit velocity). The class `Γ₊`
is `Params.ΓplusOf`. The constraints on `a, b, δ, Z, γ` are in `Params`; that `τmin`, `χ`, `a₀`,
`M` in these constraints are constants of `T` is the hypothesis `T.IsConst P.toTableConst`. -/
def ΓOf (P : Params) (T : Table) : Set StdGraph := {W | P.IsGraph P.a W ∧ W.InConfig T}

/-- The class `Γ₊` of Paper `eq:sp_manif`: as `Γ`, with `a₊ = χ^M a₀` in place of `a`. -/
def ΓplusOf (P : Params) (T : Table) : Set StdGraph := {W | P.IsGraph P.aplus W ∧ W.InConfig T}

/-- A generalized standard pair of the table `T` (Paper `def:standard-pairs`): `(D,G) ∈ Γ`, `ρ > 0`,
`∫_D ρ = 1` and `𝔠(ℓ) < ∞`. -/
structure IsGenStdPairOf (P : Params) (T : Table) (ℓ : StdPair) : Prop
    extends P.IsGenStdPair ℓ where
  inConfig : ℓ.InConfig T

/-- **Paper `def:standard-pairs`** A standard pair of the table `T`: a generalized standard pair
(`Params.IsGenStdPairOf`: `(D,G) ∈ Γ`, `ρ > 0`, `∫_D ρ = 1`, `𝔠(ℓ) < ∞`) with `𝔠(ℓ) ≤ 𝔠`;
equivalently `(D,G) ∈ Γ` and `ρ ∈ P.densities G` (`Params.isStdPairOf_iff`). Initial-standard pairs, with
moreover `(D,G) ∈ Γ₊`, are `Params.IsInitialPairOf`. -/
structure IsStdPairOf (P : Params) (T : Table) (ℓ : StdPair) : Prop extends P.IsStdPair ℓ where
  inConfig : ℓ.InConfig T

/-- An initial-standard pair of the table `T` (Paper `def:standard-pairs`): `(D,G) ∈ Γ₊`,
`ρ ∈ P.densities G`, that is `𝔠(ℓ) ≤ 𝔠`. -/
structure IsInitialPairOf (P : Params) (T : Table) (ℓ : StdPair) : Prop
    extends P.IsInitialPair ℓ where
  inConfig : ℓ.InConfig T

variable {P : Params} {T : Table} {ℓ : StdPair}

lemma ΓplusOf_subset_ΓOf : P.ΓplusOf T ⊆ P.ΓOf T := fun _ h => ⟨P.Γplus_subset_Γ h.1, h.2⟩

lemma IsGenStdPairOf.mem_Γ (h : P.IsGenStdPairOf T ℓ) : ℓ.toStdGraph ∈ P.ΓOf T :=
  ⟨h.graph, h.inConfig⟩

lemma IsStdPairOf.isGen (h : P.IsStdPairOf T ℓ) : P.IsGenStdPairOf T ℓ :=
  ⟨h.toIsGenStdPair, h.inConfig⟩

/-- `ℓ` is a standard pair iff `(D,G) ∈ Γ` and `ρ ∈ P.densities G`. -/
theorem isStdPairOf_iff :
    P.IsStdPairOf T ℓ ↔ ℓ.toStdGraph ∈ P.ΓOf T ∧ ℓ.ρ ∈ P.densities ℓ.toStdGraph := by
  constructor
  · intro h
    have k := isStdPair_iff.1 h.toIsStdPair
    exact ⟨⟨k.1, h.inConfig⟩, k.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨isStdPair_iff.2 ⟨h1, h3⟩, h2⟩

/-- A check of the definitions, not used in the proofs. `ℓ` is an initial-standard pair iff `(D,G) ∈ Γ₊` and `ρ ∈ P.densities G`. -/
theorem isInitialPairOf_iff :
    P.IsInitialPairOf T ℓ ↔ ℓ.toStdGraph ∈ P.ΓplusOf T ∧ ℓ.ρ ∈ P.densities ℓ.toStdGraph :=
  ⟨fun h => ⟨⟨h.graph, h.inConfig⟩, h.density⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- An initial-standard pair is a standard pair. -/
theorem IsInitialPairOf.isStdPairOf (h : P.IsInitialPairOf T ℓ) : P.IsStdPairOf T ℓ :=
  ⟨h.toIsInitialPair.isStdPair, h.inConfig⟩

end Params

end Billiard3D

end
