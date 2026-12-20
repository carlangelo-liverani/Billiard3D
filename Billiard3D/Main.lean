module

public import Billiard3D.CLT.PositiveVariance
public import Billiard3D.PeriodicOrbits.DoubledTable

/-!
# Billiard3D: the main definitions and theorems

This file is the entry point of the project. It collects, in a form meant to be read, the
definitions on which the main results depend and the main theorems of the paper

  *Sinai billiards and the Lorentz gas in dimension three*.

A reader who wants to check what has been proved only needs to read this file: every result
below is proved in the rest of the library, and Lean checks that the statements here are the ones
proved there. The statements of the main results from Mathlib only, with the billiard on the torus, are in
`Challenge.lean`; they are proved in `Solution.lean`. The commands `#print axioms` at the end check that the proofs use only the three
standard axioms of Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`).

Each definition is displayed through an `example` that states it explicitly. Nearly all are proved by
`rfl` (or `Iff.rfl`): this checks that the displayed formula is exactly the definition used in the
library. The others, such as the one of the billiard map, are proved equivalences or identities.

## Conventions

* `E3` is `ℝ³` with the Euclidean norm. A *state* is a pair `x = (q, p) ∈ ℝ³ × ℝ³`, position and
  velocity. On `ℝ³ × ℝ³` the norm is the maximum of the two Euclidean norms (the default norm of a
  product in Mathlib); this changes only the constants.
* The torus `𝕋³ = ℝ³/ℤ³` is not introduced here (it is in `Challenge.lean`): everything lives on the lift `ℝ³`, and a set or a
  function on the torus is a set or function on the lift that is invariant under the translations
  `tshift v`, `v ∈ ℤ³` (`IsPeriodic`, `HolderOn.periodic`).
* Labels such as `thm:main` are the LaTeX labels of the paper. In the docstrings of the library,
  `**Paper `label`**` marks the declaration that formalises the statement with that label.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace Matrix
open scoped ENNReal

namespace Billiard3D

/-! ## 1. The table, the billiard map and the invariant measure -/

/-- The integer translations: `lattice z` is `z ∈ ℤ³` seen in `ℝ³`, and `tshift v` translates a
state by `v ∈ ℤ³`. -/
example (v : Fin 3 → ℤ) (x : E3 × E3) : tshift v x = (x.1 + lattice v, x.2) := rfl

/-- A set of states of the torus is a periodic set of states of the lift. -/
example (A : Set (E3 × E3)) : IsPeriodic A ↔ ∀ v x, tshift v x ∈ A ↔ x ∈ A := Iff.rfl

/-
A table (`Table`, in `Setting/Setting.lean`) consists of `k` balls in `ℝ³`, with centres
`T.center i` and radii `T.radius i > 0`, such that all the balls and their translates by `ℤ³` are
pairwise disjoint. The obstacle `(i, z)` is the ball of centre `T.ctr i z = T.center i + lattice z`
and radius `T.radius i`.
-/

/-- **Finite horizon**: every straight line meets the interior of some obstacle. -/
example (T : Table) : T.FiniteHorizon ↔
    ∀ q v : E3, v ≠ 0 → ∃ t : ℝ, q + t • v ∈ interior T.scatterers := Iff.rfl

/-- The **collision space** `𝓜`: unit velocities on the boundary of an obstacle, pointing out of
it (states just after a collision, and grazing states). -/
example (T : Table) : T.M =
    {x | ‖x.2‖ = 1 ∧ ∃ i z, ‖x.1 - T.ctr i z‖ = T.radius i ∧ 0 ≤ ⟪x.2, x.1 - T.ctr i z⟫} := rfl

/-- **Collisions**: the straight line from `x = (q, p)` enters the obstacle `(i, z)` at the time `t > 0`, not
tangentially. -/
example (T : Table) (x : E3 × E3) (i : Fin T.k) (z : Fin 3 → ℤ) (t : ℝ) : T.IsCol x i z t ↔
    0 < t ∧ ‖x.1 + t • x.2 - T.ctr i z‖ = T.radius i ∧ ⟪x.2, x.1 + t • x.2 - T.ctr i z⟫ < 0 := Iff.rfl

/-- The **free flight time** `τ`: the time of the next collision (`0` if there is none). -/
example (T : Table) (x : E3 × E3) : T.tau1 x = sInf {t | ∃ i z, T.IsCol x i z t} := rfl

/-- The **billiard map** `𝓕`: the state just after the next collision, that is
`(q₊, p₊) = (q + τ p, p - 2⟪p, n⟫ n)`, where `n` is the outer normal of the obstacle at `q₊`. If there is no
collision, which finite horizon excludes, `𝓕 x = x`. -/
example (T : Table) (x : E3 × E3) (i : Fin T.k) (z : Fin 3 → ℤ) (h : T.IsCol x i z (T.tau1 x))
    (q n : E3) (hq : q = x.1 + T.tau1 x • x.2) (hn : n = (T.radius i)⁻¹ • (q - T.ctr i z)) :
    T.F x = (q, x.2 - (2 * ⟪x.2, n⟫) • n) := by
  subst hn hq
  simp [Table.F, Table.post_eq h, Hit.state, Hit.pout, Hit.normal, Hit.point]

example (T : Table) (x : E3 × E3) (h : ¬ ∃ t i z, T.IsCol x i z t) : T.F x = x := T.post_of_not h

/-- The **invariant measure** `μ = c ⟪p, n(q)⟫ dA(q) dω(p)` on `𝓜`, normalised to a probability:
`outMeasure c r` is `⟪p, n(q)⟫₊ dA(q) dω(p)` on the sphere of centre `c` and radius `r`, and
`cellMeasure` takes one copy `(i, 0)` of each obstacle, that is, one fundamental domain. -/
example (T : Table) : T.mu = (T.cellMeasure univ)⁻¹ • T.cellMeasure := rfl

example (T : Table) :
    T.cellMeasure = Measure.sum fun i : Fin T.k => outMeasure (T.ctr i 0) (T.radius i) := rfl

/-- **Mixing** (the result recalled in Remark `rem:mixing`, which the paper cites and which is a
hypothesis here): `μ(A ∩ 𝓕⁻ⁿ B) → μ(A) μ(B)` for all Borel sets `A`, `B` of the torus. -/
example (T : Table) : T.Mixing ↔
    ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B → IsPeriodic A → IsPeriodic B →
      Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)) := Iff.rfl

/-- **Hölder functions**: `HolderOn S α F f` says that `f` is periodic (a function on the torus),
`|f| ≤ F` on `S` and `|f x - f y| ≤ F ‖x - y‖^α` for `x, y ∈ S`. -/
example (S : Set (E3 × E3)) (α F : ℝ) (f : E3 × E3 → ℝ) : HolderOn S α F f ↔
    ((∀ v x, f (tshift v x) = f x) ∧ (∀ x ∈ S, |f x| ≤ F) ∧
      ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ F * ‖x - y‖ ^ α) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ## 2. Theorem A: mixing implies exponential mixing (`thm:main`) -/

/-- **Theorem A** (paper, `thm:main`). For a table with finite horizon, if the billiard map is
mixing then it is exponentially mixing: for every `α ∈ (0,1]` there are `C > 0` and `θ ∈ (0,1)`
such that, for all `α`-Hölder functions `f`, `g` with constants `F`, `G` and all `n ≥ 0`,
`|∫ f ∘ 𝓕ⁿ · g dμ - ∫ f dμ ∫ g dμ| ≤ C F G θⁿ`.

Mixing is the cited result of Remark `rem:mixing`; it is the only result that is not
proved in this library. -/
theorem main_theorem (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
        |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
          C * F * G * θ ^ n :=
  exp_mixing T hT hmix

/-! ## 3. The two halves of the proof

The proof of Theorem A has two parts, which are stated in the paper for fixed parameters:

* the constants of the table (`TableConst`: the minimal free flight `τ_min`, the time `s_♭` of the
  section `Σ_♭`, …), and the parameters `P : Params` of the standard pairs: the cone (`a`, `b`),
  the size `δ` of the pairs, the bound `Z` on their curvature, the exponent `γ` and the
  log-Hölder constant `𝔠` of their densities. `T.Adm P` says that the parameters are admissible
  for the table; `P.SameBut P₀` that `P` differs from `P₀` only in `δ`;
* the weights `w : WParams` of the functional `W`, and the bound `B` that defines the standard
  families (`W(𝒢) ≤ δ⁻¹ B`);
* `T.Evolves P w k₀ C₀`, the conclusion of Lemma `lem:counts` (the families stay standard under
  the dynamics), which the proof of Theorem A establishes from Lemma `lem:sources`.

Equidistribution (Definition `def:E`) connects the two parts. -/

/-- **Equidistribution** (paper, `def:E`): there are a finite partition `𝒬` of the section `Σ_♭`
into periodic Borel sets of diameter at most `ε` in the torus, and a time `n_E ≥ 1`, such that
every standard family gives to each cell `Q`, after `n_E` collisions, a mass at least `c_E μ^♭(Q)`.
Here `T.Fb P.sf` is the map `𝓕_♭` induced on `Σ_♭` and `T.muFlat P.sf` its invariant measure. -/
example (T : Table) (P : Params) (w : WParams) (B cE ε : ℝ) : T.Equi P w B cE ε ↔
    ∃ (𝒬 : Finset (Set (E3 × E3))) (nE : ℕ), 1 ≤ nE ∧ T.Sigma P.sf = ⋃ Q ∈ 𝒬, Q ∧
      (𝒬 : Set (Set (E3 × E3))).PairwiseDisjoint id ∧
      (∀ Q ∈ 𝒬, MeasurableSet Q ∧ IsPeriodic Q ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ∃ v, ‖tshift v x - y‖ ≤ ε) ∧
      ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) → ∀ Q ∈ 𝒬,
        ENNReal.ofReal cE * T.muFlat P.sf Q ≤
          Measure.map (T.Fb P.sf)^[nE] (T.flatMeasColl P.sf 𝒢) Q := Iff.rfl

/-- **Theorem B** (paper, `thm:decay`): equidistribution implies exponential mixing. If `δ` is
small and `(c_E, ε)`-equidistribution holds for some `ε ≤ ε'(c_E)`, then the billiard map is
exponentially mixing on Hölder functions. -/
theorem decay_of_equidistribution (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → 2 * P.sf⁻¹ ≤ P.Z →
      ∀ B cE : ℝ, 2 * C₀ ≤ B → 0 < cE → cE ≤ 1 →
      ∃ ε' > 0, ∀ ε, 0 < ε → ε ≤ ε' → T.Equi P w B cE ε →
      ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
          |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
            C * F * G * θ ^ n :=
  decay_equi T c ha

/-- **Theorem C** (paper, `thm:E`): mixing implies equidistribution. If the billiard map is mixing
and `δ` is small, `(c_E, ε)`-equidistribution holds for every `c_E ∈ (0,1)` and every `ε > 0`. -/
theorem equidistribution_of_mixing (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
    2 * P.sf⁻¹ ≤ P.Z → T.Mixing →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ B : ℝ), 1 ≤ k₀ → 0 < C₀ → 2 * C₀ ≤ B →
    T.Evolves P w k₀ C₀ → ∀ cE : ℝ, 0 < cE → cE < 1 → ∀ ε : ℝ, 0 < ε → T.Equi P w B cE ε :=
  equi_of_mixing T P₀

/-! ## 4. The Central Limit Theorem and the Lorentz gas (`sec:setting`, `sec:CLT`)

The observables are *adapted Hölder*: the Hölder condition is required only for couples of
states just after a (not tangent) collision that have the same next obstacle, in the lift. Borel
Hölder functions are such, and so are the free flight `τ` and the displacement `ϰ = τ p`, with
`α = 1/2`, if the horizon is finite (`Table.disp_dyn`).

As in Theorem A, finite horizon and mixing are assumed in all the theorems of this section. As in
the paper, Theorems E, F and F' are on `𝓜`, for `𝓕` and `μ`. Theorem D is a proposition of the
paper, stated there on the section `Σ_♭`, for `𝓕_♭` and `μ^♭`, which are conjugated to `𝓕` and `μ`
by the flight of duration `s_♭`; here it is on `𝓜`. The paper also gives the limit for the initial
laws in the classes `𝒰_r`: this is `Table.Setup.clt_cls`, in `CLT/CLTMap.lean`.

The objects not displayed here are in `Setting/`: `T.IsCol`, `T.tau1` and the flow `T.flow` in
`Flow.lean`; `T.scatterers`, the union of the closed balls, in `Setting.lean`; `area`, the area `dω`
of the unit sphere (not normalised), and `outMeasure` in `LineMeasure.lean`;
`flow0 t (q,p) = (q + t p, p)` is the free flight (`Cones/LocalCones.lean`). Tangent contacts are
not collisions: they are ignored by `T.tau1`, `T.F` and `T.flow`.

"Converges in law" is `TendstoInDistribution X l Z ν μ'` of Mathlib: the law of `X n` under `ν n`
converges weakly, along `l`, to the law of `Z` under `μ'`. Here `Z = id`, so that the limit is the
measure `μ'` itself. -/

/-- The states of `𝓜` whose contact is not tangent. -/
example (T : Table) : T.MPos =
    {x | ‖x.2‖ = 1 ∧ ∃ i z, ‖x.1 - T.ctr i z‖ = T.radius i ∧ 0 < ⟪x.2, x.1 - T.ctr i z⟫} := rfl

/-- **Dynamically Hölder functions** on `𝓜`, with exponent `α` and constant `F`. `T.IsCol x i v t`
says that the line from `x` enters the obstacle `(i,v)` at time `t > 0`, not tangentially, and
`T.tau1 x` is the time of the next collision (`0` if there is none, which finite horizon excludes).
-/
example (T : Table) (α F : ℝ) (f : E3 × E3 → ℝ) : T.DynHolderM α F f ↔
    (Measurable f ∧ (∀ v x, f (tshift v x) = f x) ∧ (∀ x ∈ T.M, |f x| ≤ F) ∧
      ∀ x ∈ T.MPos, ∀ y ∈ T.MPos,
        (∃ i v, T.IsCol x i v (T.tau1 x) ∧ T.IsCol y i v (T.tau1 y)) →
          |f x - f y| ≤ F * ‖x - y‖ ^ α) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The invariant measure `⟪p, n(q)⟫ dA(q) dω(p)` on the whole periodic set `𝓜 ⊂ ℝ³ × ℝ³`, that is,
on the lift. It is infinite; `T.mu` is its normalised restriction to one fundamental domain. -/
example (T : Table) : T.liftMeasure =
    Measure.sum fun a : Fin T.k × (Fin 3 → ℤ) => outMeasure (T.ctr a.1 a.2) (T.radius a.1) := rfl

/-- The **covariance** `Σ_f = ∫ f⊗f dμ + ∑_{k ≥ 1} ∫ (f⊗f∘𝓕^k + f∘𝓕^k⊗f) dμ`. -/
example (T : Table) {d : ℕ} (f : E3 × E3 → EuclideanSpace ℝ (Fin d)) : T.covM f =
    Matrix.of fun i j => ∫ x, f x i * f x j ∂T.mu +
      ∑' k : ℕ, (∫ x, f x i * f (T.F^[k + 1] x) j ∂T.mu +
        ∫ x, f (T.F^[k + 1] x) i * f x j ∂T.mu) := rfl

/-- **Theorem D** (paper, `thm:CLT`): the Central Limit Theorem. Let `f` be adapted Hölder, with
zero average. The series of `Σ_f` converges exponentially fast, `Σ_f ≥ 0`, and
`n^{-1/2} ∑_{k<n} f∘𝓕^k` converges in law to `𝒩(0,Σ_f)`, for every initial law absolutely continuous
with respect to the invariant measure on the lift; `T.mu` is such. -/
theorem central_limit_theorem (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {d : ℕ}
    {α F : ℝ} {f : E3 × E3 → EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolderM α F fun x => f x i) (hf0 : ∀ i, ∫ x, f x i ∂T.mu = 0) :
    (∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (i j : Fin d) (k : ℕ),
      |∫ x, f x i * f (T.F^[k] x) j ∂T.mu| ≤ C * θ ^ k) ∧
    (T.covM f).PosSemidef ∧
    ∀ (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν], ν ≪ T.liftMeasure →
      TendstoInDistribution (fun (n : ℕ) x => (√n)⁻¹ • ∑ k ∈ Finset.range n, f (T.F^[k] x)) atTop
        id (fun _ => ν) (ProbabilityTheory.multivariateGaussian 0 (T.covM f)) :=
  ⟨T.clt_corr hT hmix hα hα1 hf hf0, T.clt hT hmix hα hα1 hf hf0⟩

/-- The **Liouville measure** `dq dω(p)` on the states outside the obstacles, on the whole lift. A
law on a fundamental domain, as in the paper, is a special case. -/
example (T : Table) : T.liouville = (volume.restrict (interior T.scatterers)ᶜ).prod area := rfl

/-- The **diffusion matrix** `D = Σ_ϰ / μ(τ)`, with `ϰ(q,p) = τ(q,p) p` the displacement between two
collisions. -/
example (T : Table) : T.diffusion =
    (∫ x, T.tau1 x ∂T.mu)⁻¹ • T.covM fun x => T.tau1 x • x.2 := rfl

/-- **Theorem E** (paper, `thm:lorentz`): the periodic Lorentz gas. `D ≥ 0`, and the position
`q(t) = (T.flow t x).1 ∈ ℝ³` of the particle, divided by `√t`, converges in law to `𝒩(0,D)`, for
every initial law absolutely continuous with respect to the Liouville measure. `T.flow` is the
billiard flow in the lift, so `q(t)` is not reduced modulo `ℤ³`. -/
theorem lorentz_gas (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    T.diffusion.PosSemidef ∧ ∀ (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν], ν ≪ T.liouville →
      TendstoInDistribution (fun (t : ℝ) x => (√t)⁻¹ • (T.flow t x).1) atTop id (fun _ => ν)
        (ProbabilityTheory.multivariateGaussian 0 T.diffusion) :=
  T.lorentz_clt hT hmix

/-- The orbit of `a` has no tangent contact during its first `q` flights, strictly between the
collisions. For a periodic `a` the contact at `a` itself is a collision, hence not tangent. -/
example (T : Table) (q : ℕ) (a : E3 × E3) : T.Fwd q a ↔
    ∀ j < q, ∀ t, 0 < t → t < T.tau1 (T.F^[j] a) → ¬ ∃ i z,
      ‖(flow0 t (T.F^[j] a)).1 - T.ctr i z‖ = T.radius i ∧
        ⟪(flow0 t (T.F^[j] a)).2, (flow0 t (T.F^[j] a)).1 - T.ctr i z⟫ = 0 := Iff.rfl

/-- **Theorem F** (paper, `thm:CLT-var`): positive variance. Let `f` be as in Theorem D and let `a`
be a periodic point, `𝓕^q a = a` on the torus, whose orbit has no tangent contact. If `Σ_f ξ = 0`,
then `⟨ξ, ∑_{k<q} f(𝓕^k a)⟩ = 0`. -/
theorem positive_variance (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {d : ℕ} {α F : ℝ}
    {f : E3 × E3 → EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolderM α F fun x => f x i) (hf0 : ∀ i, ∫ x, f x i ∂T.mu = 0)
    {a : E3 × E3} (ha : a ∈ T.M) {q : ℕ} (hq : 1 ≤ q) {w : Fin 3 → ℤ}
    (hper : T.F^[q] a = tshift w a) (hns : T.Fwd q a) {ξ : Fin d → ℝ} (hξ : T.covM f *ᵥ ξ = 0) :
    ∑ i, ξ i * ∑ k ∈ Finset.range q, f (T.F^[k] a) i = 0 :=
  T.variance_periodic hT hmix hα hα1 hf hf0 ha hq hper hns hξ

/-- **Theorem F'** (paper, `cor:lorentz-D`): the kernel of the diffusion matrix is orthogonal to the
displacement `w ∈ ℤ³` of every periodic orbit without tangent contacts; if there are three such
orbits with linearly independent displacements, the diffusion matrix is positive definite. Theorems
G and H show that such orbits always exist. -/
theorem diffusion_positive (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    (∀ (a : E3 × E3) (q : ℕ) (w : Fin 3 → ℤ), a ∈ T.M → 1 ≤ q → T.F^[q] a = tshift w a →
      T.Fwd q a → ∀ ξ : Fin 3 → ℝ, T.diffusion *ᵥ ξ = 0 → ∑ i, ξ i * w i = 0) ∧
    ∀ (a : Fin 3 → E3 × E3) (q : Fin 3 → ℕ) (w : Fin 3 → Fin 3 → ℤ),
      (∀ j, a j ∈ T.M ∧ 1 ≤ q j ∧ T.F^[q j] (a j) = tshift (w j) (a j) ∧ T.Fwd (q j) (a j)) →
      LinearIndependent ℝ (fun j i => (w j i : ℝ)) → T.diffusion.PosDef :=
  T.diffusion_posDef hT hmix

/-! ## 5. Periodic orbits, and positivity of the diffusion matrix

Here the billiard is considered also on the larger torus `(ℝ/2ℤ)³`. Rescaled by `1/2`, this is again a
table, `T.double`, with eight copies of each obstacle of `T`. The hypothesis is the mixing of its
billiard map: it is the same cited result (`rem:mixing`), applied to `T.double`. -/

/-- The obstacles of the **doubled table**: `T.idx` numbers the pairs `(i, ε)`, with `i` an obstacle of
`T` and `ε ∈ {0,1}³`, and the obstacle `(i, ε)` has centre `(c_i + ε)/2` and half the radius. -/
example (T : Table) (j : Fin T.double.k) :
    T.double.center j = (2 : ℝ)⁻¹ • T.ctr (T.idx j).1 (fun l => (((T.idx j).2 l : ℕ) : ℤ)) ∧
      T.double.radius j = 2⁻¹ * T.radius (T.idx j).1 := ⟨rfl, rfl⟩

/-- The doubled table has finite horizon if `T` has, and if it is mixing so is `T`. -/
theorem doubled_table (T : Table) :
    (T.FiniteHorizon → T.double.FiniteHorizon) ∧ (T.double.Mixing → T.Mixing) :=
  ⟨T.double_finiteHorizon, T.mixing_of_double⟩

/-- **Theorem G** (paper, `lem:periodic`): for every `ν ∈ ℤ³` there is a periodic orbit, without tangent
contacts, whose displacement is in `ν + 2ℤ³`; and there are three periodic orbits, without tangent
contacts, with linearly independent displacements. -/
theorem periodic_orbits (T : Table) (hT : T.FiniteHorizon) (hmix : T.double.Mixing) :
    (∀ ν : Fin 3 → ℤ, ∃ a ∈ T.M, ∃ (q : ℕ) (w : Fin 3 → ℤ), 1 ≤ q ∧ (∃ v, w = ν + 2 • v) ∧
      T.F^[q] a = tshift w a ∧ T.Fwd q a) ∧
    ∃ (a : Fin 3 → E3 × E3) (q : Fin 3 → ℕ) (w : Fin 3 → Fin 3 → ℤ),
      (∀ j, a j ∈ T.M ∧ 1 ≤ q j ∧ T.F^[q j] (a j) = tshift (w j) (a j) ∧ T.Fwd (q j) (a j)) ∧
      LinearIndependent ℝ (fun j i => (w j i : ℝ)) := by
  refine ⟨fun ν => ?_, T.exists_three_periodic_of_double hT hmix⟩
  obtain ⟨a, ha, q, w, hq, hw, h1, h2⟩ := T.exists_periodic_of_double hT hmix ν
  exact ⟨a, Table.MPos_subset_M ha, q, w, by omega, hw, h1, h2⟩

/-- **Theorem H** (paper, `cor:lorentz-D`): the diffusion matrix of the Lorentz gas is positive
definite. -/
theorem diffusion_posDef (T : Table) (hT : T.FiniteHorizon) (hmix : T.double.Mixing) :
    T.diffusion.PosDef :=
  T.diffusion_posDef_of_double hT hmix

/-- The same, with the cited theorem as hypothesis: if the billiard map of every table with finite
horizon is mixing, then the diffusion matrix of every such table is positive definite. -/
theorem diffusion_posDef_of_mixing (hmix : ∀ T : Table, T.FiniteHorizon → T.Mixing) (T : Table)
    (hT : T.FiniteHorizon) : T.diffusion.PosDef :=
  T.diffusion_posDef_of_forall_mixing hmix hT

/-! ## 6. Axioms

`#guard_msgs` checks the output of `#print axioms`: the build fails if a proof uses `sorry` or any axiom
other than the three standard ones. -/

/-- info: 'Billiard3D.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_theorem

/-- info: 'Billiard3D.decay_of_equidistribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decay_of_equidistribution

/-- info: 'Billiard3D.equidistribution_of_mixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equidistribution_of_mixing

/-- info: 'Billiard3D.central_limit_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms central_limit_theorem

/-- info: 'Billiard3D.lorentz_gas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lorentz_gas

/-- info: 'Billiard3D.positive_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_variance

/-- info: 'Billiard3D.diffusion_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms diffusion_positive

/-- info: 'Billiard3D.periodic_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms periodic_orbits

/-- info: 'Billiard3D.diffusion_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms diffusion_posDef

/-- info: 'Billiard3D.diffusion_posDef_of_mixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms diffusion_posDef_of_mixing

end Billiard3D
