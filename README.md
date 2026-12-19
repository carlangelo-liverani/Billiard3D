# Billiard3D

A formalisation in [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4)
of the paper

> G. Canestrari, S. Chen, C. Liverani, *Sinai billiards in 3D are exponentially mixing*.

## What is proved

Consider a billiard in the three-dimensional torus `𝕋³ = ℝ³/ℤ³` with finitely many disjoint
spherical obstacles, and assume finite horizon (every straight line hits an obstacle). Let `𝓕` be
the billiard map on the collision space `𝓜` and `μ` its invariant probability measure.

**Main theorem** (`Billiard3D.main_theorem`, in [`Billiard3D/Main.lean`](Billiard3D/Main.lean)).
*If `𝓕` is mixing, then it is exponentially mixing: for every `α ∈ (0,1]` there are `C > 0` and
`θ ∈ (0,1)` such that, for all `α`-Hölder functions `f`, `g` on `𝓜` and all `n ≥ 0`,*

```
| ∫ f∘𝓕ⁿ · g dμ − ∫ f dμ ∫ g dμ |  ≤  C ‖f‖_α ‖g‖_α θⁿ .
```

In Lean:

```lean
theorem main_theorem (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
        |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
          C * F * G * θ ^ n
```

Mixing of these billiards is known from the literature (Remark `rem:mixing` of the paper). It is **the only input that is not formalised**: it appears as the hypothesis
`T.Mixing` (and `T.double.Mixing` in Theorems G and H below). Everything else is proved from Mathlib, and the proofs use only the three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`): there is no `sorry` and no additional axiom.

The paper proves the theorem in two halves, both formalised and stated in `Main.lean`:

* **Theorem B** (`thm:decay`, `decay_of_equidistribution`): equidistribution at one scale and one
  time implies exponential mixing (Sections 3–10 of the paper);
* **Theorem C** (`thm:E`, `equidistribution_of_mixing`): mixing implies equidistribution
  (Appendix A).

**Consequences: the Central Limit Theorem and the Lorentz gas** (Sections 2 and 11 of the paper), under
the same hypotheses, finite horizon and mixing:

* **Theorem D** (`thm:CLT`, `central_limit_theorem`): the Central Limit Theorem for `𝓕` and dynamically
  Hölder observables, for every initial law absolutely continuous with respect to the invariant
  measure;
* **Theorem E** (`thm:lorentz`, `lorentz_gas`): in the periodic Lorentz gas the position `q(t)` of the
  particle, divided by `√t`, converges in law to a centred Gaussian, with an explicit covariance `D`;
* **Theorem F** (`thm:CLT-var`, `positive_variance`): if the variance vanishes in a direction, so does,
  in that direction, the sum of the observable along every periodic orbit without tangent contacts;
* **Theorem F'** (`cor:lorentz-D`, `diffusion_positive`): `D` is positive definite if there are three
  periodic orbits without tangent contacts and with linearly independent displacements.

**Periodic orbits, and positivity of `D`** (Sections 2 and 11 and Appendix C of the paper). Here mixing is
assumed for the *doubled table* `T.double`: the same obstacles on the larger torus `(ℝ/2ℤ)³`, rescaled
by `1/2`. It is again a table with finite horizon (proved), so this is the same classical result, applied
to another table; and it implies the mixing of `T` (proved).

* **Theorem G** (`lem:periodic`, `periodic_orbits`): for every `ν ∈ ℤ³` there is a periodic orbit without
  tangent contacts whose displacement is in `ν + 2ℤ³`; hence there are three with linearly independent
  displacements;
* **Theorem H** (`cor:lorentz-D`, `diffusion_posDef`): `D` is positive definite. In particular
  (`diffusion_posDef_of_mixing`), if all the tables with finite horizon are mixing, `D` is positive
  definite for all of them.

## What a reader has to trust

Lean checks the proofs. A reader only has to check that the **statements** say what they should,
that is, read [`Billiard3D/Main.lean`](Billiard3D/Main.lean). That file displays explicitly, and
checks against the library, every definition the main theorem depends on: the table and finite
horizon, the collision space `𝓜`, the billiard map `𝓕`, the measure `μ`, mixing, and Hölder
functions. The same holds for the objects of Theorems D, E, F, F', G and H. Two conventions, both explained there:

* the torus is represented by its lift: sets and functions on the torus are `ℤ³`-periodic sets
  and functions on `ℝ³ × ℝ³`;
* on `ℝ³ × ℝ³` the norm is the maximum of the norms of position and velocity; this changes only
  the constants.

The obstacles may have different radii, as in the paper.

## Building

1. Install Lean with [`elan`](https://github.com/leanprover/elan) (see the
   [installation guide](https://lean-lang.org/install/)).
2. In this folder run
   ```
   lake exe cache get    # downloads the compiled Mathlib (a few GB)
   lake build
   ```
   The build ends with the output of `#print axioms` for the main theorems.

The Lean and Mathlib versions are fixed in `lean-toolchain` and `lake-manifest.json`.

## Organisation

| Folder | Paper | Content |
|---|---|---|
| `Billiard3D/Main.lean` | | the main definitions and theorems: **start here** |
| `Setting/` | §2–3 | the table, the billiard flow and map, the invariant measure, tangencies, singular sets |
| `Cones/` | §3 | Lagrangian subspaces, invariant cones, growth of distances |
| `StandardPairs/` | §4, App. B | standard graphs, pairs and families, admissible domains, density at the boundary |
| `Steps/` | §5–8 | one step of a standard pair: graph invariance, density invariance, crushing, the cutting rule |
| `WStep/` | §8 | one step contracts the functional `W` |
| `Coupling/` | §9 | partners, one collision of two partners, couplings, `lem:counts`, `lem:grow` |
| `FirstEncounter/` | §9 | the first encounter (`prop:first`) |
| `Persistence/` | §9 | the mass lost in one collision, densities after one collision, persistence (`prop:persistence`) |
| `Decay/` | §10 | sources, the classes `𝒰_r`, the scheme, two families, Theorem B (`thm:decay`) |
| `CLT/` | §2, §11 | the Central Limit Theorem, the Lorentz gas, positive variance (Theorems D, E, F and F') |
| `PeriodicOrbits/` | §2, App. C | periodic orbits with prescribed displacement, by minimisation of the length of a closed polygon (Theorems G and H) |
| `Equidistribution/` | App. `app:E` | small rigid motions of a piece of a pair, their average, the proof of Theorem C (`thm:E`) and of the main theorem |

Each file starts with a short description and the labels of the paper it formalises.

## Correspondence with the paper

In the docstrings, a tag `**Paper `label`**` marks the declaration that formalises the statement
of the paper with LaTeX label `label`; `(partial: …)` and `(part k of n)` mark statements that are
split among several declarations. The full table, generated from these tags, is in
[`home_page/labels.md`](home_page/labels.md). [`home_page/graph.html`](home_page/graph.html) is the
dependency graph of the statements of the paper, coloured by their Lean status (download it and open
it in a browser, or see the project website).

## Website

The workflow `.github/workflows/docs.yml` builds the documentation of the code (with doc-gen4) and
publishes it on GitHub Pages together with the folder `home_page/` (the dependency graph and the
table of labels). To enable it: *Settings → Pages → Source: GitHub Actions*.

The formalisation follows the proofs of the paper, with local differences (for instance some
statements are slightly stronger, or split differently); they are described in the docstrings.

## License

Copyright 2026 Giovanni Canestrari, Shuang Chen, Carlangelo Liverani. Released under the Apache 2.0
license, see [`LICENSE`](LICENSE).
