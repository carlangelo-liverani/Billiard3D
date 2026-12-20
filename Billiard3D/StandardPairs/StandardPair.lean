module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ExtendFrom
public import Billiard3D.StandardPairs.StandardGraph
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Standard pairs (Paper, Section "Standard pairs and standard families", first two subsections)

* `Admissible`, `HasDensity`, `NoSlits`, `HoleFree`: the domains (`def:admissible-domain`,
  `def:no-slits`);
* `TableConst`, `Params`: the constants of the table and the parameters `a, b, δ, Z, γ, 𝔠`, with
  the constraints imposed in the paper;
* `Params.IsGraph P α W`: the conditions of `eq:sp_manif` with cone parameters `(α, b)`;
  `P.Γ` (`α = a`) and `P.Γplus` (`α = a₊`) are the classes `Γ` and `Γ₊`;
* `P.densities W`: the densities with `𝔠(ℓ) ≤ 𝔠`; `StdPair` = the data `((D,G),ρ)`; `P.IsGenStdPair`, `P.IsStdPair`,
  `P.IsInitialPair` (`def:standard-pairs`); `P.logHolder ℓ` = `𝔠(ℓ)` in `[0,∞]`, `P.lc ℓ` = the
  same number in `ℝ`;
* `StdPair.ρbar` = the extension of `ρ` to `closure D`; `StdPair.meas` = `μ_ℓ`.

API for `h : P.IsGraph α W`: `h.smallLeaf` (so all the bounds of `lem:C2bound`),
`h.contDiffAt_of_mem`, `h.hasFDerivAt_pos`, `h.hasFDerivAt_vel`, `h.norm_B_le`, `h.holder_B_le`,
`h.lipschitzOn_pos`, …
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Domains -/

/-- **Paper `def:admissible-domain`** A bounded open set `D ⊂ ℝ²` is admissible if `ℋ¹(∂D) < ∞` and
`∂D` is contained in a countable union of Lipschitz curves. A curve is here the range of a
Lipschitz map `ℝ → ℝ²`; this is equivalent to using compact intervals, since a Lipschitz map of an
interval extends to `ℝ` (constant outside) and `ℝ` is a countable union of intervals. -/
structure Admissible (D : Set E2) : Prop where
  isBounded : Bornology.IsBounded D
  isOpen : IsOpen D
  length_lt_top : μH[1] (frontier D) < ∞
  rectifiable : ∃ σ : ℕ → ℝ → E2, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (σ n)) ∧
    frontier D ⊆ ⋃ n, range (σ n)

/-- `x` is a point of density `t` of `E ⊂ ℝ²`: `|E ∩ B(x,r)| / (π r²) → t` as `r → 0⁺`. -/
def HasDensity (E : Set E2) (x : E2) (t : ℝ) : Prop :=
  Tendsto (fun r : ℝ => volume.real (E ∩ Metric.ball x r) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 t)

/-- **Paper `def:no-slits`** (with `HoleFree`) `D` has no slits if `ℋ¹`-almost every point of `∂D`
is not a point of density one of `D`. The paper uses this for admissible `D`. -/
def NoSlits (D : Set E2) : Prop := μH[1] {x ∈ frontier D | HasDensity D x 1} = 0

/-- Second half of Paper `def:no-slits`: a set (open, in the paper) is hole-free if its connected
components are simply connected. -/
def HoleFree (V : Set E2) : Prop := ∀ x ∈ V, IsSimplyConnected (connectedComponentIn V x)

lemma holeFree_of_isSimplyConnected {D : Set E2} (h : IsSimplyConnected D) : HoleFree D := by
  intro x hx
  rwa [h.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx]

/-! ## Parameters -/

/-- The constants of the billiard table that enter in the choice of the parameters: the minimal
and maximal free flight times, the (minimal) curvature `κ` of the obstacles, `c₀ = cos φ₀` and `M`
of the mild tangency condition. -/
structure TableConst where
  τmin : ℝ
  τmax : ℝ
  κ : ℝ
  c₀ : ℝ
  M : ℕ
  τmin_pos : 0 < τmin
  τmin_le : τmin ≤ τmax
  κ_pos : 0 < κ
  c₀_pos : 0 < c₀

namespace TableConst

variable (T : TableConst)

/-- `χ = (1 + 2 τ_max)⁻¹`, as in `cor:secant-block`. -/
def χ : ℝ := (1 + 2 * T.τmax)⁻¹

/-- `𝔞₀ = χ min {κ cos φ₀ / 2, 1/4}`, as in `cor:secant-block`. -/
def a₀ : ℝ := T.χ * min (T.κ / 2 * T.c₀) (1 / 4)

lemma τmax_pos : 0 < T.τmax := T.τmin_pos.trans_le T.τmin_le

lemma χ_pos : 0 < T.χ := inv_pos.2 (by linarith [T.τmax_pos])

lemma χ_mul : T.χ * (1 + 2 * T.τmax) = 1 :=
  inv_mul_cancel₀ (by linarith [T.τmax_pos])

lemma χ_lt_one : T.χ < 1 := by nlinarith [T.χ_mul, T.χ_pos, mul_pos T.χ_pos T.τmax_pos]

lemma a₀_pos : 0 < T.a₀ :=
  mul_pos T.χ_pos (lt_min (mul_pos (half_pos T.κ_pos) T.c₀_pos) (by norm_num))

lemma a₀_le : T.a₀ ≤ T.χ / 4 := by
  have := mul_le_mul_of_nonneg_left (min_le_right (T.κ / 2 * T.c₀) (1 / 4)) T.χ_pos.le
  unfold a₀; linarith

/-- `𝔞₊ = χ^M 𝔞₀` (Paper, after `cor:secant-block`): the cone parameter after more than `M`
collisions. -/
def aplus : ℝ := T.χ ^ T.M * T.a₀

lemma aplus_pos : 0 < T.aplus := mul_pos (pow_pos T.χ_pos _) T.a₀_pos

lemma aplus_le : T.aplus ≤ T.a₀ :=
  mul_le_of_le_one_left T.a₀_pos.le (pow_le_one₀ T.χ_pos.le T.χ_lt_one.le)

end TableConst

/-- The parameters of standard pairs (text after Paper `eq:sp_manif`): `γ ∈ (0,1/2)`,
`a ∈ (0, χ^{M+1} a₊]`, `b ∈ (0, (3/16) τ_min]`, `δ ∈ (0, b/8]`, `Z ≥ Z₀` with `Z₀` the upper
bound in `eq:Bbound`, and the constant `𝔠 > 0` of the densities. -/
structure Params extends TableConst where
  a : ℝ
  b : ℝ
  δ : ℝ
  Z : ℝ
  γ : ℝ
  c : ℝ
  a_pos : 0 < a
  a_le : a ≤ toTableConst.χ ^ (M + 1) * toTableConst.aplus
  b_pos : 0 < b
  b_le : b ≤ 3 / 16 * τmin
  δ_pos : 0 < δ
  δ_le : δ ≤ b / 8
  Z_ge : (1 + √(1 - 4 * a * b)) / (2 * b) ≤ Z
  γ_pos : 0 < γ
  γ_lt : γ < 1 / 2
  c_pos : 0 < c

namespace Params

variable (P : Params)

lemma a_le_aplus : P.a ≤ P.aplus :=
  P.a_le.trans (mul_le_of_le_one_left P.aplus_pos.le (pow_le_one₀ P.χ_pos.le P.χ_lt_one.le))

lemma a_le_a₀ : P.a ≤ P.a₀ := P.a_le_aplus.trans P.aplus_le

lemma Z_pos : 0 < P.Z := lt_of_lt_of_le (by have := P.b_pos; positivity) P.Z_ge

/-- `4 a₀ b ≤ 1`, so the cones `𝒞_{a₀,b}` and `𝒞_{a,b}` are not trivial. -/
lemma four_a₀_b_le : 4 * P.a₀ * P.b ≤ 1 := by
  have h1 := P.a₀_le
  have h2 := P.b_le
  have h3 := P.τmin_le
  have h4 := P.χ_mul
  have h5 := P.χ_pos
  have h6 : 4 * P.a₀ * P.b ≤ P.χ * P.b := by nlinarith [P.b_pos]
  have h7 : P.χ * P.b ≤ P.χ * (1 + 2 * P.τmax) :=
    mul_le_mul_of_nonneg_left (by linarith [P.τmin_pos]) h5.le
  linarith

end Params

/-! ## Hölder norms with respect to `‖𝐆(ξ) - 𝐆(ξ')‖` -/

namespace StdGraph

variable (W : StdGraph) {F : Type*} [NormedAddCommGroup F]

/-- `sup_{ξ ≠ ξ' ∈ D} ‖ψ(ξ) - ψ(ξ')‖ / ‖𝐆(ξ) - 𝐆(ξ')‖^γ`, in `[0,∞]`. -/
def holderSemi (γ : ℝ) (ψ : E2 → F) : ℝ≥0∞ :=
  ⨆ (ξ ∈ W.D) (ξ' ∈ W.D) (_ : ξ ≠ ξ'),
    ENNReal.ofReal (‖ψ ξ - ψ ξ'‖ / ‖W.pos ξ - W.pos ξ'‖ ^ γ)

/-- The norm `‖ψ‖_{𝒞^γ(D)}` (before Paper `eq:sp_manif`), in `[0,∞]`. -/
def holderNorm (γ : ℝ) (ψ : E2 → F) : ℝ≥0∞ :=
  (⨆ ξ ∈ W.D, ENNReal.ofReal ‖ψ ξ‖) + W.holderSemi γ ψ

variable {W}

lemma norm_pos_sub_pos {ξ ξ' : E2} (h : ξ ≠ ξ') : 0 < ‖W.pos ξ - W.pos ξ'‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 (W.pos_injective.ne h))

lemma holderSemi_le_iff {γ C : ℝ} (hC : 0 ≤ C) {ψ : E2 → F} :
    W.holderSemi γ ψ ≤ ENNReal.ofReal C ↔
      ∀ ξ ∈ W.D, ∀ ξ' ∈ W.D, ‖ψ ξ - ψ ξ'‖ ≤ C * ‖W.pos ξ - W.pos ξ'‖ ^ γ := by
  simp only [holderSemi, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]
  refine forall₂_congr fun ξ _ => forall₂_congr fun ξ' _ => ?_
  constructor
  · intro h
    rcases eq_or_ne ξ ξ' with rfl | hne
    · rw [sub_self, norm_zero]; positivity
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_sub_pos hne) γ)).1 (h hne)
  · exact fun h hne => (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_sub_pos hne) γ)).2 h

/-- `‖ψ‖_{𝒞^γ(D)} ≤ Z` in terms of real numbers. -/
lemma holderNorm_le_iff {γ Z : ℝ} (hZ : 0 ≤ Z) {ψ : E2 → F} :
    W.holderNorm γ ψ ≤ ENNReal.ofReal Z ↔
      ∃ A H : ℝ, 0 ≤ A ∧ 0 ≤ H ∧ A + H ≤ Z ∧ (∀ ξ ∈ W.D, ‖ψ ξ‖ ≤ A) ∧
        ∀ ξ ∈ W.D, ∀ ξ' ∈ W.D, ‖ψ ξ - ψ ξ'‖ ≤ H * ‖W.pos ξ - W.pos ξ'‖ ^ γ := by
  constructor
  · intro h
    have hfin : W.holderNorm γ ψ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hfin
    refine ⟨(⨆ ξ ∈ W.D, ENNReal.ofReal ‖ψ ξ‖).toReal, (W.holderSemi γ ψ).toReal,
      ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_, ?_,
      (holderSemi_le_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal h2).ge⟩
    · rw [← ENNReal.toReal_add h1 h2]
      exact ENNReal.toReal_le_of_le_ofReal hZ h
    · intro ξ hξ
      refine (ENNReal.ofReal_le_iff_le_toReal h1).1 ?_
      exact le_iSup₂ (f := fun ξ (_ : ξ ∈ W.D) => ENNReal.ofReal ‖ψ ξ‖) ξ hξ
  · rintro ⟨A, H, hA, hH, hs, h1, h2⟩
    calc W.holderNorm γ ψ ≤ ENNReal.ofReal A + ENNReal.ofReal H :=
          add_le_add (iSup₂_le fun ξ hξ => ENNReal.ofReal_le_ofReal (h1 ξ hξ))
            ((holderSemi_le_iff hH).2 h2)
      _ = ENNReal.ofReal (A + H) := (ENNReal.ofReal_add hA hH).symm
      _ ≤ ENNReal.ofReal Z := ENNReal.ofReal_le_ofReal hs

end StdGraph

/-! ## The classes `Γ` and `Γ₊` -/

/-- The positions of the leaf are in the configuration space of the table `T` (lifted to `ℝ³`),
that is, `𝔾(D) ⊂ Ω₀`. -/
def StdGraph.InConfig (T : Table) (W : StdGraph) : Prop := ∀ ξ ∈ W.D, W.pos ξ ∈ T.config

namespace Params

variable (P : Params)

/-- The conditions of Paper `eq:sp_manif`, with cone parameters `(α, b)`. The condition
`sup_D ‖𝐆 - q_G‖ < δ` is `dist_lt'`; `G ∈ 𝒞²(D̄)` (restriction of a `𝒞²` function defined near
`closure D`) is `contDiff`. -/
structure IsGraph (α : ℝ) (W : StdGraph) : Prop where
  admissible : Admissible W.D
  simplyConnected : IsSimplyConnected W.D
  noSlits : NoSlits W.D
  zero_mem : 0 ∈ W.D
  contDiff : ∀ ξ ∈ closure W.D, ContDiffAt ℝ 2 W.G ξ
  G_zero : W.G 0 = 0
  grad_zero : ∇ W.G 0 = 0
  dist_lt' : ∃ δ' < P.δ, ∀ ξ ∈ W.D, ‖W.pos ξ - W.center‖ ≤ δ'
  holder_B : W.holderNorm P.γ W.B ≤ ENNReal.ofReal P.Z
  cone : LocalCone α P.b W.leaf

/-- **Paper `eq:sp_manif` (partial: the condition `𝔾(D) ⊂ Ω₀`, implicit in the paper, is not included)**
The class `Γ` of admissible graphs. The class `Γ₊` is `Params.Γplus`. The omitted condition is
`StdGraph.InConfig T W`: add it as a separate hypothesis where the table `T` matters. -/
def Γ : Set StdGraph := {W | P.IsGraph P.a W}

/-- The class `Γ₊`: as `Γ`, with `a₊` in place of `a`. -/
def Γplus : Set StdGraph := {W | P.IsGraph P.aplus W}

end Params

/-- The local cone condition is monotone in the parameters. -/
lemma LocalCone.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a a' b b' : ℝ} {S : Set (E × E)} (h : LocalCone a b S) (ha : a' ≤ a) (hb : b' ≤ b) :
    LocalCone a' b' S := ⟨h.1, fun x hx x' hx' =>
  (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))).trans (h.2 x hx x' hx')⟩

namespace Params.IsGraph

variable {P : Params} {α : ℝ} {W : StdGraph} {ξ ξ' : E2}

lemma mono (h : P.IsGraph α W) {α' : ℝ} (hα : α' ≤ α) : P.IsGraph α' W :=
  { h with cone := h.cone.mono hα le_rfl }

lemma _root_.Billiard3D.Params.Γplus_subset_Γ (P : Params) : P.Γplus ⊆ P.Γ :=
  fun _ h => IsGraph.mono h P.a_le_aplus

variable (h : P.IsGraph α W)
include h

lemma isOpen : IsOpen W.D := h.admissible.isOpen

lemma mem_nhds (hξ : ξ ∈ W.D) : W.D ∈ 𝓝 ξ := h.isOpen.mem_nhds hξ

lemma dist_lt (hξ : ξ ∈ W.D) : ‖W.pos ξ - W.center‖ < P.δ := by
  obtain ⟨δ', h1, h2⟩ := h.dist_lt'
  exact (h2 ξ hξ).trans_lt h1

/-- Two points of the graph are at distance less than `2δ`. -/
lemma norm_pos_sub_lt (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) : ‖W.pos ξ - W.pos ξ'‖ < 2 * P.δ := by
  have h1 := norm_sub_le (W.pos ξ - W.center) (W.pos ξ' - W.center)
  rw [sub_sub_sub_cancel_right] at h1
  linarith [h.dist_lt hξ, h.dist_lt hξ']

lemma measurableSet : MeasurableSet W.D := h.isOpen.measurableSet

/-- The domain is contained in the ball of radius `δ`. -/
lemma norm_lt (hξ : ξ ∈ W.D) : ‖ξ‖ < P.δ := by
  have h1 := W.norm_sub_le_norm_pos_sub 0 ξ
  have h2 : W.pos 0 = W.center := by simp [StdGraph.pos, h.G_zero]
  rw [sub_zero, h2] at h1
  exact h1.trans_lt (h.dist_lt hξ)

/-- The leaf is monotone. -/
lemma monotone : IsMonotoneSet W.leaf := h.cone.1

/-- The hypotheses of `lem:C2bound`: `h.smallLeaf hα` gives access to the lemmas
`StdGraph.SmallLeaf.*` (`N > 7/8`, `‖∇G‖ ≤ 1`, the Lipschitz bounds, …). -/
lemma smallLeaf (hα : 0 ≤ α) : W.SmallLeaf α P.b P.δ where
  ha := hα
  hδ := P.δ_le
  zero_mem := h.zero_mem
  G_zero := h.G_zero
  grad_zero := h.grad_zero
  dist_lt := fun _ hξ => h.dist_lt hξ
  cone := h.cone

/-- Paper `lem:C2bound` for a graph in `Γ` (`α = a`) or `Γ₊` (`α = a₊`). -/
lemma C2bound (hα : 0 < α) (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ((StdGraph.Cab α P.b)⁻¹ * ‖ξ - ξ'‖ ≤ ‖W.vel ξ - W.vel ξ'‖ ∧
      ‖W.vel ξ - W.vel ξ'‖ ≤ StdGraph.Cab α P.b * ‖ξ - ξ'‖) ∧
    (‖ξ - ξ'‖ ≤ ‖W.pos ξ - W.pos ξ'‖ ∧
      ‖W.pos ξ - W.pos ξ'‖ ≤ StdGraph.Cab α P.b * ‖ξ - ξ'‖) :=
  have k := W.C2bound (h.smallLeaf hα.le) hα hξ hξ'
  ⟨k.1, k.2.1⟩

lemma contDiffAt_of_mem (hξ : ξ ∈ W.D) : ContDiffAt ℝ 2 W.G ξ := h.contDiff ξ (subset_closure hξ)

/-- `D𝐆(ξ)` on `closure D`. -/
lemma hasFDerivAt_pos (hξ : ξ ∈ closure W.D) : HasFDerivAt W.pos (W.dpos ξ) ξ :=
  StdGraph.hasFDerivAt_pos (h.contDiff ξ hξ)

/-- `D𝐏(ξ)` on `closure D`. -/
lemma hasFDerivAt_vel (hξ : ξ ∈ closure W.D) : HasFDerivAt W.vel (W.dvel ξ) ξ :=
  StdGraph.hasFDerivAt_vel (h.contDiff ξ hξ)

/-- `D𝔾(ξ)` on `closure D`. -/
lemma hasFDerivAt_phase (hξ : ξ ∈ closure W.D) :
    HasFDerivAt W.phase ((W.dpos ξ).prod (W.dvel ξ)) ξ :=
  StdGraph.hasFDerivAt_phase (h.contDiff ξ hξ)

lemma continuousOn_phase : ContinuousOn W.phase (closure W.D) := fun _ hξ =>
  (h.hasFDerivAt_phase hξ).continuousAt.continuousWithinAt

lemma continuousOn_pos : ContinuousOn W.pos (closure W.D) := fun _ hξ =>
  (h.hasFDerivAt_pos hξ).continuousAt.continuousWithinAt

/-- `‖B_G(ξ)‖ ≤ Z`. -/
lemma norm_B_le (hξ : ξ ∈ W.D) : ‖W.B ξ‖ ≤ P.Z := by
  obtain ⟨A, H, -, hH, hs, h1, -⟩ := (StdGraph.holderNorm_le_iff P.Z_pos.le).1 h.holder_B
  linarith [h1 ξ hξ]

/-- `‖B_G(ξ) - B_G(ξ')‖ ≤ Z ‖𝐆(ξ) - 𝐆(ξ')‖^γ`. -/
lemma holder_B_le (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ‖W.B ξ - W.B ξ'‖ ≤ P.Z * ‖W.pos ξ - W.pos ξ'‖ ^ P.γ := by
  obtain ⟨A, H, hA, -, hs, -, h2⟩ := (StdGraph.holderNorm_le_iff P.Z_pos.le).1 h.holder_B
  exact (h2 ξ hξ ξ' hξ').trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))

/-- `‖D²G(ξ)‖ ≤ 2√2 Z`. -/
lemma norm_hess_le (hα : 0 ≤ α) (hξ : ξ ∈ W.D) : ‖W.hess ξ‖ ≤ 2 * √2 * P.Z :=
  (StdGraph.norm_hess_le (h.contDiffAt_of_mem hξ) ((h.smallLeaf hα).norm_grad_le_one hξ)).trans
    (mul_le_mul_of_nonneg_left (h.norm_B_le hξ) (by positivity))

/-- The tangent vectors of the leaf are in the cone `𝒞_{α,b}`. -/
lemma fderiv_mem_infCone (hξ : ξ ∈ W.D) (v : E2) :
    fderiv ℝ W.phase ξ v ∈ InfCone α P.b (W.phase ξ) :=
  W.fderiv_phase_mem_infCone (h.contDiffAt_of_mem hξ) (h.mem_nhds hξ) h.cone v

/-- `⟪v, -D²G(ξ) v⟫ ≥ α ‖v‖²`. -/
lemma positive_curvature (hα : 0 ≤ α) (hξ : ξ ∈ W.D) (v : E2) :
    α * ‖v‖ ^ 2 ≤ ⟪v, -W.hess ξ v⟫ :=
  W.positive_curvature hα P.b_pos.le (h.contDiffAt_of_mem hξ) (h.fderiv_mem_infCone hξ v)

/-- `𝐆` is Lipschitz on `D` with constant `2`. -/
lemma lipschitzOn_pos (hα : 0 ≤ α) : LipschitzOnWith 2 W.pos W.D :=
  LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' => by
    simpa [dist_eq_norm] using (h.smallLeaf hα).norm_pos_sub_le hξ' hξ

/-- `𝐏` is Lipschitz on `D` with constant `2b⁻¹`. -/
lemma lipschitzOn_vel (hα : 0 ≤ α) : LipschitzOnWith (Real.toNNReal (2 * P.b⁻¹)) W.vel W.D :=
  LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' => by
    rw [Real.coe_toNNReal _ (by have := P.b_pos; positivity), dist_eq_norm, dist_eq_norm]
    exact (h.smallLeaf hα).norm_vel_sub_le hξ' hξ

/-- `G` is Lipschitz on `D` with constant `1`. -/
lemma lipschitzOn_G (hα : 0 ≤ α) : LipschitzOnWith 1 W.G W.D :=
  LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' => by
    simpa [dist_eq_norm] using (h.smallLeaf hα).abs_G_sub_le hξ' hξ

/-- `∇G` is Lipschitz on `D` with constant `4b⁻¹`. -/
lemma lipschitzOn_grad (hα : 0 ≤ α) : LipschitzOnWith (Real.toNNReal (4 * P.b⁻¹)) (∇ W.G) W.D :=
  LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' => by
    rw [Real.coe_toNNReal _ (by have := P.b_pos; positivity), dist_eq_norm, dist_eq_norm]
    exact (h.smallLeaf hα).norm_grad_sub_le hξ' hξ

end Params.IsGraph

/-! ## Densities and standard pairs -/

/-- The data of a pair `ℓ = ((D,G),ρ)`; only the values of `ρ` on `D` matter. -/
structure StdPair extends StdGraph where
  /-- the density `ρ` on `D` -/
  ρ : E2 → ℝ

namespace Params

variable (P : Params)

/-- The densities of the standard pairs on the graph of `G`: `ρ ∈ 𝒞⁰(D, (0,∞))`, `∫_D ρ = 1` and
`ρ(ξ)/ρ(ζ) ≤ exp(𝔠 ‖𝐆(ξ) - 𝐆(ζ)‖^γ)` on `D`, that is `𝔠(ℓ) ≤ 𝔠`. The paper does not name this class. -/
def densities (W : StdGraph) : Set (E2 → ℝ) :=
  {ρ | ContinuousOn ρ W.D ∧ (∀ ξ ∈ W.D, 0 < ρ ξ) ∧
    (∀ ξ ∈ W.D, ∀ ζ ∈ W.D, ρ ξ / ρ ζ ≤ Real.exp (P.c * ‖W.pos ξ - W.pos ζ‖ ^ P.γ)) ∧
    ∫ ξ in W.D, ρ ξ = 1}

/-- The log-Hölder constant `𝔠(ℓ)`, as an element of `[0,∞]`. -/
def logHolder (ℓ : StdPair) : ℝ≥0∞ := ℓ.holderSemi P.γ (fun ξ => Real.log (ℓ.ρ ξ))

/-- The log-Hölder constant `𝔠(ℓ)`, as a real number (meaningful if `logHolder` is finite). -/
def lc (ℓ : StdPair) : ℝ := (P.logHolder ℓ).toReal

/-- Generalized standard pair: `(D,G) ∈ Γ`, `ρ > 0`, `∫_D ρ = 1` and `𝔠(ℓ) < ∞`. -/
structure IsGenStdPair (ℓ : StdPair) : Prop where
  graph : P.IsGraph P.a ℓ.toStdGraph
  ρ_pos : ∀ ξ ∈ ℓ.D, 0 < ℓ.ρ ξ
  integral_one : ∫ ξ in ℓ.D, ℓ.ρ ξ = 1
  logHolder_ne_top : P.logHolder ℓ ≠ ∞

/-- **Paper `def:standard-pairs` (partial: as for `Params.Γ`, `𝔾(D) ⊂ Ω₀` is not included)**
A standard pair is a generalized standard pair
(`Params.IsGenStdPair`) with `𝔠(ℓ) ≤ 𝔠`; see `isStdPair_iff` for the equivalent form
`ρ ∈ P.densities G`. Initial-standard pairs are `Params.IsInitialPair`. -/
structure IsStdPair (ℓ : StdPair) : Prop extends P.IsGenStdPair ℓ where
  logHolder_le : P.logHolder ℓ ≤ ENNReal.ofReal P.c

/-- Initial-standard pair: `(D,G) ∈ Γ₊` and `ρ ∈ P.densities G`, that is `𝔠(ℓ) ≤ 𝔠`. -/
structure IsInitialPair (ℓ : StdPair) : Prop where
  graph : P.IsGraph P.aplus ℓ.toStdGraph
  density : ℓ.ρ ∈ P.densities ℓ.toStdGraph

end Params

/-- A function `f` on `D` with `|f(ξ) - f(ξ')| ≤ C ‖𝐆(ξ) - 𝐆(ξ')‖^γ` has a limit at each point of
`closure D`. -/
lemma Params.IsGraph.exists_tendsto {P : Params} {α : ℝ} {W : StdGraph} (h : P.IsGraph α W)
    {C : ℝ} {f : E2 → ℝ}
    (hf : ∀ ξ ∈ W.D, ∀ ξ' ∈ W.D, ‖f ξ - f ξ'‖ ≤ C * ‖W.pos ξ - W.pos ξ'‖ ^ P.γ)
    {x : E2} (hx : x ∈ closure W.D) : ∃ y, Tendsto f (𝓝[W.D] x) (𝓝 y) := by
  have hne : NeBot (𝓝[W.D] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hpos : Tendsto W.pos (𝓝[W.D] x) (𝓝 (W.pos x)) :=
    (h.hasFDerivAt_pos hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun p : E2 × E2 => C * ‖W.pos p.1 - W.pos p.2‖ ^ P.γ)
      (𝓝[W.D] x ×ˢ 𝓝[W.D] x) (𝓝 0) := by
    have := (((hpos.comp tendsto_fst).sub (hpos.comp tendsto_snd)).norm.rpow_const
      (p := P.γ) (Or.inr P.γ_pos.le)).const_mul C
    simpa [Real.zero_rpow P.γ_pos.ne'] using this
  have hmem : ∀ᶠ p : E2 × E2 in 𝓝[W.D] x ×ˢ 𝓝[W.D] x, p.1 ∈ W.D ∧ p.2 ∈ W.D :=
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
  have hc : Cauchy (map f (𝓝[W.D] x)) := by
    refine cauchy_map_iff.2 ⟨hne, tendsto_uniformity_iff_dist_tendsto_zero.2 ?_⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
    filter_upwards [hmem] with p hp
    rw [dist_eq_norm]
    exact hf _ hp.1 _ hp.2
  exact CompleteSpace.complete hc

namespace Params.IsGenStdPair

variable {P : Params} {ℓ : StdPair} {z w : E2}

lemma lc_nonneg (P : Params) (ℓ : StdPair) : 0 ≤ P.lc ℓ := ENNReal.toReal_nonneg

variable (h : P.IsGenStdPair ℓ)
include h

/-- `|ln ρ(z) - ln ρ(w)| ≤ 𝔠(ℓ) ‖𝐆(z) - 𝐆(w)‖^γ` on `D`. -/
lemma abs_log_sub_le (hz : z ∈ ℓ.D) (hw : w ∈ ℓ.D) :
    |Real.log (ℓ.ρ z) - Real.log (ℓ.ρ w)| ≤ P.lc ℓ * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ :=
  (StdGraph.holderSemi_le_iff (lc_nonneg P ℓ)).1
    (ENNReal.ofReal_toReal h.logHolder_ne_top).ge z hz w hw

/-- `ρ(z) ≤ ρ(w) exp(𝔠(ℓ) ‖𝐆(z) - 𝐆(w)‖^γ)` on `D`. -/
lemma ρ_le (hz : z ∈ ℓ.D) (hw : w ∈ ℓ.D) :
    ℓ.ρ z ≤ ℓ.ρ w * Real.exp (P.lc ℓ * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ) := by
  have h1 := (abs_le.1 (h.abs_log_sub_le hz hw)).2
  calc ℓ.ρ z = Real.exp (Real.log (ℓ.ρ z)) := (Real.exp_log (h.ρ_pos z hz)).symm
    _ ≤ Real.exp (Real.log (ℓ.ρ w) + P.lc ℓ * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ) :=
        Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (h.ρ_pos w hw)]

/-- `ρ(z) ≤ ρ(w) exp(𝔠(ℓ) (2δ)^γ)` on `D`. -/
lemma ρ_le' (hz : z ∈ ℓ.D) (hw : w ∈ ℓ.D) :
    ℓ.ρ z ≤ ℓ.ρ w * Real.exp (P.lc ℓ * (2 * P.δ) ^ P.γ) := by
  refine (h.ρ_le hz hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.ρ_pos w hw).le)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (h.graph.norm_pos_sub_lt hz hw).le P.γ_pos.le) (lc_nonneg P ℓ)

/-- `inf_D ρ > 0`. -/
lemma exists_le_ρ : ∃ m > 0, ∀ z ∈ ℓ.D, m ≤ ℓ.ρ z := by
  refine ⟨ℓ.ρ 0 / Real.exp (P.lc ℓ * (2 * P.δ) ^ P.γ),
    div_pos (h.ρ_pos 0 h.graph.zero_mem) (Real.exp_pos _), fun z hz => ?_⟩
  exact (div_le_iff₀ (Real.exp_pos _)).2 (h.ρ_le' h.graph.zero_mem hz)

/-- `ln ρ`, hence `ρ`, has limits at the points of `closure D`; the limit of `ρ` is positive. -/
lemma exists_tendsto_ρ {x : E2} (hx : x ∈ closure ℓ.D) :
    ∃ y > 0, Tendsto ℓ.ρ (𝓝[ℓ.D] x) (𝓝 y) := by
  obtain ⟨y, hy⟩ := h.graph.exists_tendsto (f := fun ξ => Real.log (ℓ.ρ ξ))
    (fun ξ hξ ξ' hξ' => h.abs_log_sub_le hξ hξ') hx
  refine ⟨Real.exp y, Real.exp_pos y, ((Real.continuous_exp.tendsto y).comp hy).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ξ hξ using Real.exp_log (h.ρ_pos ξ hξ)

lemma continuousOn_ρ : ContinuousOn ℓ.ρ ℓ.D := fun x hx => by
  obtain ⟨y, -, hy⟩ := h.exists_tendsto_ρ (subset_closure hx)
  have : y = ℓ.ρ x := by
    rw [nhdsWithin_eq_nhds.2 (h.graph.mem_nhds hx)] at hy
    exact (tendsto_nhds_unique (hy.mono_left (pure_le_nhds x)) (tendsto_pure_nhds _ _))
  rwa [ContinuousWithinAt, ← this]

end Params.IsGenStdPair

namespace StdPair

/-- The extension of `ρ` to `closure D`, by limits from `D` (a junk value elsewhere). -/
def ρbar (ℓ : StdPair) : E2 → ℝ := extendFrom ℓ.D ℓ.ρ

/-- The measure `μ_ℓ`: the image under `𝔾` of `ρ dξ` on `D`. See `integral_meas` for the formula
`μ_ℓ(φ) = ∫_D φ(𝔾(z)) ρ(z) dz`. -/
def meas (ℓ : StdPair) : Measure (E3 × E3) :=
  Measure.map ℓ.phase ((volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z))

end StdPair

namespace Params.IsGenStdPair

variable {P : Params} {ℓ : StdPair} {z w : E2} (h : P.IsGenStdPair ℓ)
include h

lemma ρbar_eq (hz : z ∈ ℓ.D) : ℓ.ρbar z = ℓ.ρ z := extendFrom_extends h.continuousOn_ρ z hz

lemma tendsto_ρbar (hz : z ∈ closure ℓ.D) : Tendsto ℓ.ρ (𝓝[ℓ.D] z) (𝓝 (ℓ.ρbar z)) := by
  obtain ⟨y, -, hy⟩ := h.exists_tendsto_ρ hz
  exact tendsto_extendFrom ⟨y, hy⟩

/-- `ρ` extends continuously to `closure D`. -/
lemma continuousOn_ρbar : ContinuousOn ℓ.ρbar (closure ℓ.D) :=
  continuousOn_extendFrom subset_rfl fun _ hx =>
    let ⟨y, _, hy⟩ := h.exists_tendsto_ρ hx; ⟨y, hy⟩

/-- `ρ(z) ≤ ρ(w) exp(𝔠(ℓ) ‖𝐆(z) - 𝐆(w)‖^γ)` also on `closure D`. -/
lemma ρbar_le (hz : z ∈ closure ℓ.D) (hw : w ∈ closure ℓ.D) :
    ℓ.ρbar z ≤ ℓ.ρbar w * Real.exp (P.lc ℓ * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ) := by
  have hne : NeBot (𝓝[ℓ.D] z) := mem_closure_iff_nhdsWithin_neBot.1 hz
  have hne' : NeBot (𝓝[ℓ.D] w) := mem_closure_iff_nhdsWithin_neBot.1 hw
  have hp : ∀ {x : E2}, x ∈ closure ℓ.D → Tendsto ℓ.pos (𝓝[ℓ.D] x) (𝓝 (ℓ.pos x)) := fun hx =>
    (h.graph.hasFDerivAt_pos hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 := (h.tendsto_ρbar hz).comp (tendsto_fst (g := 𝓝[ℓ.D] w))
  have h2 := (h.tendsto_ρbar hw).comp (tendsto_snd (f := 𝓝[ℓ.D] z))
  have h3 := ((((hp hz).comp (tendsto_fst (g := 𝓝[ℓ.D] w))).sub
    ((hp hw).comp (tendsto_snd (f := 𝓝[ℓ.D] z)))).norm.rpow_const
      (p := P.γ) (Or.inr P.γ_pos.le)).const_mul (P.lc ℓ)
  refine le_of_tendsto_of_tendsto h1 (h2.mul ((Real.continuous_exp.tendsto _).comp h3)) ?_
  have hmem : ∀ᶠ p : E2 × E2 in 𝓝[ℓ.D] z ×ˢ 𝓝[ℓ.D] w, p.1 ∈ ℓ.D ∧ p.2 ∈ ℓ.D :=
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
  filter_upwards [hmem] with p hp' using h.ρ_le hp'.1 hp'.2

/-- `inf ρ > 0` on `closure D`. -/
lemma exists_le_ρbar : ∃ m > 0, ∀ z ∈ closure ℓ.D, m ≤ ℓ.ρbar z := by
  obtain ⟨m, hm, hle⟩ := h.exists_le_ρ
  refine ⟨m, hm, fun z hz => ?_⟩
  have hne : NeBot (𝓝[ℓ.D] z) := mem_closure_iff_nhdsWithin_neBot.1 hz
  refine ge_of_tendsto (h.tendsto_ρbar hz) ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ using hle ξ hξ

/-! ### The measure `μ_ℓ` -/

lemma integrableOn_ρ : IntegrableOn ℓ.ρ ℓ.D := by
  by_contra hc
  have := h.integral_one
  rw [integral_undef hc] at this
  exact zero_ne_one this

lemma aemeasurable_phase :
    AEMeasurable ℓ.phase ((volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)) :=
  ((h.graph.continuousOn_phase.mono subset_closure).aemeasurable
    h.graph.isOpen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- `μ_ℓ(φ) = ∫_D φ(𝔾(z)) ρ(z) dz`. -/
theorem integral_meas {φ : E3 × E3 → ℝ} (hφ : AEStronglyMeasurable φ ℓ.meas) :
    ∫ x, φ x ∂ℓ.meas = ∫ z in ℓ.D, φ (ℓ.phase z) * ℓ.ρ z := by
  rw [StdPair.meas, integral_map h.aemeasurable_phase hφ,
    integral_withDensity_eq_integral_toReal_smul₀
      (h.integrableOn_ρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun h.graph.isOpen.measurableSet fun z hz => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (h.ρ_pos z hz).le, mul_comm]

/-- `μ_ℓ` is a probability measure. -/
lemma isProbabilityMeasure_meas : IsProbabilityMeasure ℓ.meas := by
  refine ⟨?_⟩
  rw [StdPair.meas, Measure.map_apply_of_aemeasurable h.aemeasurable_phase MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrableOn_ρ, h.integral_one, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem h.graph.isOpen.measurableSet] with z hz using (h.ρ_pos z hz).le

end Params.IsGenStdPair

namespace Params

variable {P : Params} {ℓ : StdPair}

lemma IsStdPair.lc_le (h : P.IsStdPair ℓ) : P.lc ℓ ≤ P.c :=
  ENNReal.toReal_le_of_le_ofReal P.c_pos.le h.logHolder_le

/-- For a standard pair, `ρ(z) ≤ ρ(w) exp(𝔠 ‖𝐆(z) - 𝐆(w)‖^γ)` on `closure D`. -/
lemma IsStdPair.ρbar_le (h : P.IsStdPair ℓ) {z w : E2} (hz : z ∈ closure ℓ.D)
    (hw : w ∈ closure ℓ.D) :
    ℓ.ρbar z ≤ ℓ.ρbar w * Real.exp (P.c * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ) := by
  obtain ⟨m, hm, hle⟩ := h.toIsGenStdPair.exists_le_ρbar
  refine (h.toIsGenStdPair.ρbar_le hz hw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hm.le.trans (hle w hw)))
  exact mul_le_mul_of_nonneg_right h.lc_le (Real.rpow_nonneg (norm_nonneg _) _)

/-- For a standard pair, `ρ(z) ≤ ρ(w) exp(𝔠 ‖𝐆(z) - 𝐆(w)‖^γ)` on `D`. -/
lemma IsStdPair.ρ_le (h : P.IsStdPair ℓ) {z w : E2} (hz : z ∈ ℓ.D) (hw : w ∈ ℓ.D) :
    ℓ.ρ z ≤ ℓ.ρ w * Real.exp (P.c * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ) := by
  have := h.ρbar_le (subset_closure hz) (subset_closure hw)
  rwa [h.toIsGenStdPair.ρbar_eq hz, h.toIsGenStdPair.ρbar_eq hw] at this

/-- `ℓ` is a standard pair iff `(D,G) ∈ Γ` and `ρ ∈ P.densities G`. -/
theorem isStdPair_iff :
    P.IsStdPair ℓ ↔ ℓ.toStdGraph ∈ P.Γ ∧ ℓ.ρ ∈ P.densities ℓ.toStdGraph := by
  constructor
  · intro h
    refine ⟨h.graph, h.toIsGenStdPair.continuousOn_ρ, h.ρ_pos, fun ξ hξ ζ hζ => ?_,
      h.integral_one⟩
    rw [div_le_iff₀ (h.ρ_pos ζ hζ), mul_comm]
    exact h.ρ_le hξ hζ
  · rintro ⟨hg, -, hpos, hr, hi⟩
    have key : P.logHolder ℓ ≤ ENNReal.ofReal P.c := by
      refine (StdGraph.holderSemi_le_iff P.c_pos.le).2 fun ξ hξ ζ hζ => ?_
      have aux : ∀ x ∈ ℓ.D, ∀ y ∈ ℓ.D, Real.log (ℓ.ρ x) - Real.log (ℓ.ρ y) ≤
          P.c * ‖ℓ.pos x - ℓ.pos y‖ ^ P.γ := fun x hx y hy => by
        rw [← Real.log_div (hpos x hx).ne' (hpos y hy).ne']
        exact (Real.log_le_iff_le_exp (div_pos (hpos x hx) (hpos y hy))).2 (hr x hx y hy)
      have h2 := aux ζ hζ ξ hξ
      rw [norm_sub_rev (ℓ.pos ζ)] at h2
      exact abs_le.2 ⟨by linarith, aux ξ hξ ζ hζ⟩
    exact ⟨⟨hg, hpos, hi, ne_top_of_le_ne_top ENNReal.ofReal_ne_top key⟩, key⟩

/-- An initial-standard pair is a standard pair. -/
theorem IsInitialPair.isStdPair (h : P.IsInitialPair ℓ) : P.IsStdPair ℓ :=
  isStdPair_iff.2 ⟨P.Γplus_subset_Γ h.graph, h.density⟩

end Params

end Billiard3D

end
