module

public import Billiard3D.Coupling.CurvatureGap
public import Billiard3D.Steps.ChildrenStandard

/-!
# Pairs on the section `Σ_♭` and their fronts (Paper §9, definitions)

`s_♭ = τmin/4` is `TableConst.sf`. A point of `ℓ^♭ = π_♭(𝔾(D))` is written `T.xf s W ξ`, `ξ ∈ D`, and
the curvature of the front at this point is `T.Bf s W ξ`. The front of a pair near a point is also
described by a field of momenta on a ball of positions (`IsFront`): the partner of `(q,p)` is then
`(q, Q q)`, up to a free flight.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `s_♭ = τmin/4`. -/
def TableConst.sf (c : TableConst) : ℝ := c.τmin / 4

lemma TableConst.sf_pos (c : TableConst) : 0 < c.sf := by
  have := c.τmin_pos
  unfold TableConst.sf; linarith

namespace Table

/-- The conditions on the parameters under which the results of the paper §§5-8 hold. -/
structure Adm (T : Table) (P : Params) : Prop where
  const : T.IsConst P.toTableConst
  Z_ge : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z
  c_ge : T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c
  δ_le : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ

/-- The bound `ν_*^γ 𝔠 + C(1+Z)` of the log-Hölder constant of the children of a standard pair (proof of the paper
`prop:children-densities`). If `𝔠 ≥ 2𝔠_♭` it is at most `(1+ν_*^γ)𝔠/2 < 𝔠`. -/
def lcOne (T : Table) (P : Params) : ℝ :=
  P.νs P.a ^ P.γ * P.c + (T.Cjac P.toTableConst P.b + P.Clog P.b) * (1 + P.Z)

/-- The time elapsed since the last (non-tangent) collision of `x`: it is the first collision time
of the reversed state `(q,-p)`. -/
def back (T : Table) (x : E3 × E3) : ℝ := T.tau1 (x.1, -x.2)

/-- `π_♭(x)`: the point of the orbit of `x` at the time `s` after the last collision. -/
def piFlat (T : Table) (s : ℝ) (x : E3 × E3) : E3 × E3 := flow0 (s - T.back x) x

/-- **Paper `def:matdesc`** An heir: a standard pair of the table that is a descendant of a ready initial-standard
pair, and whose points have collided at least once after the starting time of the ancestor. -/
structure IsPair (T : Table) (P : Params) (ℓ : StdPair) : Prop where
  std : P.IsStdPairOf T ℓ
  desc : ∃ ℓ₀ s, P.IsInitialPairOf T ℓ₀ ∧ T.IsReady P.toTableConst ℓ₀.toStdGraph ∧
    T.Descends P ℓ₀ s ℓ ∧ ∀ y ∈ ℓ.leaf, ∃ x ∈ ℓ₀.leaf, T.ColBy x s ∧ T.flow s x = y

/-- The point `π_♭(𝔾(ξ))` of `ℓ^♭`. -/
def xf (T : Table) (s : ℝ) (W : StdGraph) (ξ : E2) : E3 × E3 := T.piFlat s (W.phase ξ)

/-- `ℓ^♭ = π_♭(𝔾(D))`. -/
def flatLeaf (T : Table) (s : ℝ) (W : StdGraph) : Set (E3 × E3) := T.piFlat s '' W.leaf

/-- The curvature `B_ℓ(x)` of the front of `ℓ` at `x = π_♭(𝔾(ξ))`: the curvature `B_G(ξ)` of the leaf
carried by the free flight of duration `s - back`, which is in general negative. -/
def Bf (T : Table) (s : ℝ) (W : StdGraph) (ξ : E2) : E3 →ₗ[ℝ] E3 :=
  Uop (s - T.back (W.phase ξ)) (W.B ξ : E3 →ₗ[ℝ] E3)

/-- `μ^♭_ℓ = (π_♭)_* μ_ℓ`. -/
def flatMeas (T : Table) (s : ℝ) (ℓ : StdPair) : Measure (E3 × E3) :=
  Measure.map (T.piFlat s) ℓ.meas

/-- `μ^♭_𝒢 = ∑ p_i μ^♭_{ℓ_i}`. -/
def flatMeasColl (T : Table) (s : ℝ) (𝒢 : Coll) : Measure (E3 × E3) :=
  Measure.sum fun i => ENNReal.ofReal (𝒢.p i) • T.flatMeas s (𝒢.pair i)

/-- **Paper `def:partners`**, in the charts: `π_♭(𝔾'(ξ'))` is the partner of `x`, reached by the flight
time `u`. The gaps are `‖p - p'‖` and `Table.gapB`. -/
structure IsPartner (T : Table) (s : ℝ) (W' : StdGraph) (x : E3 × E3) (ξ' : E2) (u : ℝ) : Prop where
  mem : ξ' ∈ W'.D
  abs_le : |u| ≤ s / 2
  pos : (flow0 u (T.xf s W' ξ')).1 = x.1

/-- Paper, before `def:close`: `ℓ̂` is an ancestor of `ℓ`, `N` collisions before. Each point of the leaf of
`ℓ` is the image under the flow of a point of the leaf of `ℓ̂`, and on `Σ_♭` it is its image under
`𝓕_♭^N`. -/
def IsAncestor (T : Table) (P : Params) (N : ℕ) (ℓh ℓ : StdPair) : Prop :=
  ∃ s, T.Descends P ℓh s ℓ ∧ ∀ ζ ∈ ℓ.D, ∃ ξ ∈ ℓh.D, ℓ.phase ζ = T.flow s (ℓh.phase ξ) ∧
    T.xf P.sf ℓ.toStdGraph ζ = (T.Fb P.sf)^[N] (T.xf P.sf ℓh.toStdGraph ξ)

end Table

/-- The front of a pair near the position `q₀`, as a field of momenta `Q` on the ball `B(q₀,R)`: `Q` is
differentiable, with symmetric derivative `0 ≤ DQ ≤ m` (the curvature), which is `γ`-Hölder with
constant `H`. -/
structure IsFront (Q : E3 → E3) (q₀ : E3) (R m H γ : ℝ) : Prop where
  norm_eq : ∀ q ∈ Metric.ball q₀ R, ‖Q q‖ = 1
  diff : ∀ q ∈ Metric.ball q₀ R, DifferentiableAt ℝ Q q
  symm : ∀ q ∈ Metric.ball q₀ R, ∀ u v, ⟪fderiv ℝ Q q u, v⟫ = ⟪u, fderiv ℝ Q q v⟫
  nonneg : ∀ q ∈ Metric.ball q₀ R, ∀ u, 0 ≤ ⟪u, fderiv ℝ Q q u⟫
  norm_le : ∀ q ∈ Metric.ball q₀ R, ‖fderiv ℝ Q q‖ ≤ m
  holder : ∀ q ∈ Metric.ball q₀ R, ∀ q' ∈ Metric.ball q₀ R,
    ‖fderiv ℝ Q q - fderiv ℝ Q q'‖ ≤ H * ‖q - q'‖ ^ γ

/-- The curvature of a front vanishes on the momentum. -/
lemma IsFront.fderiv_self {Q : E3 → E3} {q₀ : E3} {R m H γ : ℝ} (h : IsFront Q q₀ R m H γ) {q : E3}
    (hq : q ∈ Metric.ball q₀ R) : fderiv ℝ Q q (Q q) = 0 := by
  have h1 : HasFDerivAt (fun x => ⟪Q x, Q x⟫) _ q :=
    (h.diff q hq).hasFDerivAt.inner ℝ (h.diff q hq).hasFDerivAt
  have h2 : (fun x => ⟪Q x, Q x⟫) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    rw [real_inner_self_eq_norm_sq, h.norm_eq x hx]; norm_num
  have h3 := (h2.hasFDerivAt_iff.1 h1).unique (hasFDerivAt_const (1 : ℝ) q)
  have key : ∀ v, ⟪Q q, fderiv ℝ Q q v⟫ = 0 := fun v => by
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at this
    rw [real_inner_comm (Q q) (fderiv ℝ Q q v)] at this
    linarith
  refine ext_inner_right ℝ fun v => ?_
  rw [h.symm q hq, key, inner_zero_left]

end Billiard3D
