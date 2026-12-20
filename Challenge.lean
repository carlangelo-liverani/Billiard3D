module

public import Mathlib

/-!
# Sinai billiards and the Lorentz gas in dimension three: the statements

This file contains only definitions and statements, and it depends only on Mathlib. The proofs, here
replaced by `sorry`, are in the library `Billiard3D`, which formalises the paper

  G. Canestrari, S. Chen, C. Liverani, *Sinai billiards and the Lorentz gas in dimension three*.

A point particle moves with unit speed in the torus `𝕋³ = ℝ³/ℤ³`, outside finitely many disjoint balls
(the *obstacles*), and is reflected elastically by them. We assume *finite horizon*: every straight
line meets the interior of an obstacle. The result says that, if the billiard map is mixing, then

* it is exponentially mixing on Hölder functions (`exponential_mixing`);
* it satisfies the Central Limit Theorem (`central_limit_theorem`);
* the particle in the periodic Lorentz gas, that is in `ℝ³`, is diffusive (`lorentz_gas`), and the
  diffusion matrix is positive definite (`diffusion_posDef`).

That these billiards are mixing is known from the literature. It is a hypothesis here (`Table.Mixing`).

Points of the obstacle `i` are written `proj (T.center i + u)`, where `proj : ℝ³ → 𝕋³` is the projection and
`u ∈ ℝ³` is the vector from the centre to the point. On the boundary, `‖u‖ = T.radius i` and `u` is normal
to the obstacle, pointing out of it.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace SinaiBilliard

/-! ## The table -/

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The torus `𝕋³ = ℝ³/ℤ³`. Its distance in Mathlib is the maximum of the distances of the three
coordinates; with respect to the Euclidean one, only the constants change. -/
abbrev Torus := UnitAddTorus (Fin 3)

/-- The projection `ℝ³ → 𝕋³`. -/
def proj (q : E3) : Torus := fun i => (q i : UnitAddCircle)

/-- A state `(q, p)`: position and velocity. -/
abbrev State := Torus × E3

/-- The area of the unit sphere `𝕊² ⊂ ℝ³`, as a measure on `ℝ³`. -/
def sphereArea : Measure E3 := (volume : Measure E3).toSphere.map Subtype.val

/-- A billiard table: `k` balls in `𝕋³`. The condition `disjoint` says that the closed balls are embedded
in the torus and pairwise disjoint. -/
structure Table where
  k : ℕ
  center : Fin k → E3
  radius : Fin k → ℝ
  radius_pos : ∀ i, 0 < radius i
  disjoint : ∀ (i j : Fin k) (u v : E3), ‖u‖ ≤ radius i → ‖v‖ ≤ radius j →
    proj (center i + u) = proj (center j + v) → i = j ∧ u = v

namespace Table

variable (T : Table)

/-- **Finite horizon**: every straight line meets the interior of some obstacle. -/
def FiniteHorizon : Prop :=
  ∀ (q : Torus) (p : E3), p ≠ 0 →
    ∃ (t : ℝ) (i : Fin T.k) (u : E3), ‖u‖ < T.radius i ∧ q + proj (t • p) = proj (T.center i + u)

/-! ## The billiard map -/

/-- The **collision space** `𝓜`: unit velocities at the boundary of an obstacle, not pointing into it. -/
def collisionSpace : Set State :=
  {x | ‖x.2‖ = 1 ∧ ∃ (i : Fin T.k) (u : E3),
    ‖u‖ = T.radius i ∧ x.1 = proj (T.center i + u) ∧ 0 ≤ ⟪x.2, u⟫}

/-- The straight line from `x = (q, p)` enters the obstacle `i` at the time `t > 0`, at the point
`proj (T.center i + u)`. Tangent contacts (`⟪p, u⟫ = 0`) are not collisions. -/
def Enters (x : State) (t : ℝ) (i : Fin T.k) (u : E3) : Prop :=
  0 < t ∧ ‖u‖ = T.radius i ∧ x.1 + proj (t • x.2) = proj (T.center i + u) ∧ ⟪x.2, u⟫ < 0

/-- The times at which the straight line from `x` enters an obstacle. -/
def entranceTimes (x : State) : Set ℝ := {t | ∃ i u, T.Enters x t i u}

/-- `y` is the state just after the first collision of `x`: the position is the point of collision, and the
velocity is reflected in the plane tangent to the obstacle there. -/
def IsNext (x y : State) : Prop :=
  ∃ t i u, IsLeast (T.entranceTimes x) t ∧ T.Enters x t i u ∧
    y = (proj (T.center i + u), (ℝ ∙ u)ᗮ.reflection x.2)

open Classical in
/-- The **billiard map** `𝓕`: the state just after the next collision (`x` itself if there is none; finite
horizon excludes this). See `isNext_iff`. -/
def billiardMap (x : State) : State := if h : ∃ y, T.IsNext x y then h.choose else x

/-- The **free flight time** `τ`: the time of the next collision. -/
def freeFlight (x : State) : ℝ := sInf (T.entranceTimes x)

/-- The billiard map is what it should be: with finite horizon, the first collision of a unit velocity
exists and determines the next state. -/
theorem isNext_iff (hT : T.FiniteHorizon) {x : State} (hx : ‖x.2‖ = 1) (y : State) :
    T.IsNext x y ↔ y = T.billiardMap x := sorry

/-! ## The invariant measure -/

/-- The measure `⟪p, n(q)⟫ dA(q) dω(p)` on `𝓜`, where `n` is the outer normal, `dA` the area of the boundary
of the obstacles and `dω` that of the unit sphere. The point with normal `n` of the obstacle `i`, of radius
`r`, is `proj (T.center i + r • n)`, hence `dA = r² dω(n)`; `ENNReal.ofReal` is the positive part. -/
def collisionMeasure : Measure State :=
  ∑ i : Fin T.k, ENNReal.ofReal (T.radius i ^ 2) •
    ((sphereArea.prod sphereArea).withDensity fun x => ENNReal.ofReal ⟪x.2, x.1⟫).map
      fun x => (proj (T.center i + T.radius i • x.1), x.2)

/-- The **invariant measure** `μ`: the measure `⟪p, n(q)⟫ dA(q) dω(p)`, normalised to a probability. -/
def mu : Measure State := (T.collisionMeasure univ)⁻¹ • T.collisionMeasure

/-- `μ` is a probability on `𝓜`, invariant under the billiard map. -/
theorem mu_invariant (hT : T.FiniteHorizon) :
    IsProbabilityMeasure T.mu ∧ (∀ᵐ x ∂T.mu, x ∈ T.collisionSpace) ∧
      MeasurePreserving T.billiardMap T.mu T.mu := sorry

/-- **Mixing**: `μ(A ∩ 𝓕⁻ⁿ B) → μ(A) μ(B)` for all Borel sets `A`, `B`. -/
def Mixing : Prop :=
  ∀ A B : Set State, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => T.mu (A ∩ T.billiardMap^[n] ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B))

/-! ## Exponential mixing -/

/-- The **Hölder norm** on `𝓜`: the maximum of the sup norm and of the Hölder seminorm. It is meaningful if
`MemHolder α (T.collisionSpace.domRestrict f)`; then `f` is continuous on `𝓜`, which is compact. -/
def holderNorm (α : ℝ≥0) (f : State → ℝ) : ℝ :=
  max (⨆ x : T.collisionSpace, |f x|) (nnHolderNorm α (T.collisionSpace.domRestrict f))

/-- **Mixing implies exponential mixing** (paper, `thm:main`). -/
theorem exponential_mixing (hT : T.FiniteHorizon) (hmix : T.Mixing) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ f g : State → ℝ,
      MemHolder α (T.collisionSpace.domRestrict f) → MemHolder α (T.collisionSpace.domRestrict g) →
      ∀ n : ℕ, |∫ x, f (T.billiardMap^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
        C * T.holderNorm α f * T.holderNorm α g * θ ^ n := sorry

/-! ## The Central Limit Theorem -/

/-- The **covariance** `Σ_f = ∫ f⊗f dμ + ∑_{k ≥ 1} ∫ (f⊗f∘𝓕ᵏ + f∘𝓕ᵏ⊗f) dμ`. -/
def covariance {d : ℕ} (f : State → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ x, f x i * f x j ∂T.mu +
    ∑' k : ℕ, (∫ x, f x i * f (T.billiardMap^[k + 1] x) j ∂T.mu +
      ∫ x, f (T.billiardMap^[k + 1] x) i * f x j ∂T.mu)

/-- **The Central Limit Theorem** (paper, `thm:CLT`, for Hölder functions). If `f` is Hölder on `𝓜` with zero
average, the series of `Σ_f` converges, `Σ_f ≥ 0`, and `n^{-1/2} ∑_{k<n} f∘𝓕ᵏ` converges in law to
`𝒩(0, Σ_f)`, for every initial law `ν` absolutely continuous with respect to `μ`. -/
theorem central_limit_theorem (hT : T.FiniteHorizon) (hmix : T.Mixing) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) {d : ℕ} {f : State → EuclideanSpace ℝ (Fin d)}
    (hf : MemHolder α (T.collisionSpace.domRestrict f)) (hf0 : ∫ x, f x ∂T.mu = 0) :
    (∀ i j, Summable fun k : ℕ => ∫ x, f x i * f (T.billiardMap^[k] x) j ∂T.mu) ∧
    (T.covariance f).PosSemidef ∧
    ∀ (ν : Measure State) [IsProbabilityMeasure ν], ν ≪ T.mu →
      TendstoInDistribution
        (fun (n : ℕ) x => (√n)⁻¹ • ∑ k ∈ Finset.range n, f (T.billiardMap^[k] x)) atTop
        id (fun _ => ν) (ProbabilityTheory.multivariateGaussian 0 (T.covariance f)) := sorry

/-! ## The periodic Lorentz gas

The same particle, but in `ℝ³` instead of `𝕋³`: the obstacles are all the balls that project to those of the
table. A state is now a pair `(q, p) ∈ ℝ³ × ℝ³`. -/

/-- The time of the `n`-th collision, `∑_{k<n} τ(𝓕ᵏ x)`. -/
def collisionTime (x : State) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, T.freeFlight (T.billiardMap^[k] x)

/-- The **position** `q(t) ∈ ℝ³` at the time `t ≥ 0` of the particle that starts from `(q, p)`. Between the
collisions `k` and `k + 1` the velocity `p_k` is constant, so `q(t) = q + ∑_k ℓ_k(t) p_k`, where `ℓ_k(t)` is
the time spent between these two collisions before `t`. -/
def position (t : ℝ) (x : E3 × E3) : E3 :=
  x.1 + ∑' k : ℕ, (min t (T.collisionTime (proj x.1, x.2) (k + 1)) -
    min t (T.collisionTime (proj x.1, x.2) k)) • (T.billiardMap^[k] (proj x.1, x.2)).2

/-- The positions in `ℝ³` outside the (closed) obstacles. -/
def freeRegion : Set E3 := {q | ∀ i u, ‖u‖ ≤ T.radius i → proj q ≠ proj (T.center i + u)}

/-- The **Liouville measure** `dq dω(p)` on the states outside the obstacles, in `ℝ³ × ℝ³`. -/
def liouville : Measure (E3 × E3) := (volume.restrict T.freeRegion).prod sphereArea

/-- The **diffusion matrix** `D = Σ_ϰ / μ(τ)`, with `ϰ(q, p) = τ(q, p) p` the displacement between two
collisions. -/
def diffusion : Matrix (Fin 3) (Fin 3) ℝ :=
  (∫ x, T.freeFlight x ∂T.mu)⁻¹ • T.covariance fun x => T.freeFlight x • x.2

/-- **The periodic Lorentz gas** (paper, `thm:lorentz`): `q(t)/√t` converges in law to `𝒩(0, D)`, for every
initial law `ν` absolutely continuous with respect to the Liouville measure. -/
theorem lorentz_gas (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    T.diffusion.PosSemidef ∧
    ∀ (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν], ν ≪ T.liouville →
      TendstoInDistribution (fun (t : ℝ) x => (√t)⁻¹ • T.position t x) atTop id (fun _ => ν)
        (ProbabilityTheory.multivariateGaussian 0 T.diffusion) := sorry

/-- **The limit is not degenerate** (paper, `cor:lorentz-D`): if all the tables with finite horizon are mixing,
the diffusion matrix is positive definite for all of them. -/
theorem diffusion_posDef (hmix : ∀ T : Table, T.FiniteHorizon → T.Mixing) (hT : T.FiniteHorizon) :
    T.diffusion.PosDef := sorry

end Table

end SinaiBilliard
