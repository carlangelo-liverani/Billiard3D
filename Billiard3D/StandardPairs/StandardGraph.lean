module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Billiard3D.Setting.Setting
public import Billiard3D.Cones.LocalToInf

/-!
# Standard graphs (Paper, Section "Standard pairs and standard families", first two subsections)

The data of a graph are collected in `StdGraph`: the domain `D ⊂ ℝ²`, the function `G`, the
centre `q_G` and the rotation `R_G`. `G` is a function on the whole of `ℝ²`, of which only the
values near `closure D` matter (Paper: `G ∈ 𝒞²(D̄)` is the restriction of a `𝒞²` function defined
in a neighbourhood of `D̄`).

Dictionary: `W.pos` = `𝐆` (position), `W.vel` = `𝐏`, `W.phase` = `𝔾 = (𝐆,𝐏)`,
`W.leaf` = `𝔾(D)`, `W.N` = `N`, `W.varpi` = `ϖ_G`, `W.hess` = `D²G`, `W.B` = `B_G`,
`W.dpos`, `W.dvel` = `D𝐆`, `D𝐏` (formulas `eq:G-differ`).

`R_G ∈ SO(3)` is modelled by a linear isometry equivalence of `ℝ³`, that is, by an element of
`O(3)`: the orientation is never used, so everything here holds also for improper rotations.

The pair `(ξ, s) ∈ ℝ² × ℝ = ℝ³` is `inclE ξ + s • e3`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set

noncomputable section

namespace Billiard3D

/-! ## The decomposition `ℝ³ = ℝ² × ℝ` -/

/-- The Euclidean plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The inclusion `ξ ↦ (ξ, 0)` of `ℝ²` in `ℝ³`. -/
def inclE : E2 →ₗᵢ[ℝ] E3 where
  toFun v := !₂[v 0, v 1, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The third vector `(0, 1)` of the canonical basis. -/
def e3 : E3 := EuclideanSpace.single 2 1

/-- The projection of `ℝ³` on the first two coordinates. -/
def projE : E3 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[v 0, v 1]
    map_add' := fun v w => by ext i; fin_cases i <;> simp
    map_smul' := fun c v => by ext i; fin_cases i <;> simp }

@[simp] lemma projE_apply_zero (v : E3) : projE v 0 = v 0 := rfl
@[simp] lemma projE_apply_one (v : E3) : projE v 1 = v 1 := rfl
@[simp] lemma inclE_apply_zero (v : E2) : inclE v 0 = v 0 := rfl
@[simp] lemma inclE_apply_one (v : E2) : inclE v 1 = v 1 := rfl
@[simp] lemma inclE_apply_two (v : E2) : inclE v 2 = 0 := rfl

@[simp] lemma projE_inclE (v : E2) : projE (inclE v) = v := by
  ext i; fin_cases i <;> rfl

@[simp] lemma projE_e3 : projE e3 = 0 := by
  ext i; fin_cases i <;> simp [projE, e3]

@[simp] lemma norm_e3 : ‖e3‖ = 1 := by simp [e3]

@[simp] lemma inner_e3_self : ⟪e3, e3⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e3, one_pow]

@[simp] lemma inner_inclE_e3 (v : E2) : ⟪inclE v, e3⟫ = 0 := by
  simp [e3, EuclideanSpace.inner_single_right]

@[simp] lemma inner_e3_inclE (v : E2) : ⟪e3, inclE v⟫ = 0 := by
  rw [real_inner_comm, inner_inclE_e3]

lemma norm_projE_le (v : E3) : ‖projE v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, projE_apply_zero, projE_apply_one]
  linarith [sq_nonneg ‖v 2‖]

/-- `‖(ξ, s)‖² = ‖ξ‖² + s²`. -/
lemma norm_sq_inclE_add (v : E2) (s : ℝ) : ‖inclE v + s • e3‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 := by
  rw [@norm_add_sq_real, inner_smul_right, inner_inclE_e3, norm_smul, norm_e3,
    LinearIsometry.norm_map, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- `Id - v ⊗ v`. -/
def perp (v : E3) : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ v).smulRight v

lemma perp_apply (v w : E3) : perp v w = w - ⟪v, w⟫ • v := by
  simp [perp]

lemma inner_perp (v w z : E3) : ⟪perp v w, z⟫ = ⟪w, perp v z⟫ := by
  rw [perp_apply, perp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm w v]
  ring

lemma perp_of_orthogonal {v w : E3} (h : ⟪w, v⟫ = 0) : perp v w = w := by
  rw [perp_apply, real_inner_comm, h, zero_smul, sub_zero]

lemma perp_self {v : E3} (h : ‖v‖ = 1) : perp v v = 0 := by
  rw [perp_apply, real_inner_self_eq_norm_sq, h]; simp

lemma inner_perp_left_self {v : E3} (h : ‖v‖ = 1) (w : E3) : ⟪perp v w, v⟫ = 0 := by
  rw [inner_perp, perp_self h, inner_zero_right]

lemma norm_perp_le {v : E3} (h : ‖v‖ = 1) (w : E3) : ‖perp v w‖ ≤ ‖w‖ := by
  have e : ‖perp v w‖ ^ 2 = ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2 := by
    rw [perp_apply, @norm_sub_sq_real, real_inner_smul_right, norm_smul, h, Real.norm_eq_abs,
      mul_one, sq_abs, real_inner_comm v w]
    ring
  exact le_of_sq_le_sq (by rw [e]; linarith [sq_nonneg ⟪v, w⟫]) (norm_nonneg _)

/-! ## The data of a graph -/

/-- The data `(D, G)` of a standard graph, with the centre `q_G` and the rotation `R_G` which
place it in `ℝ³`. No condition is imposed here. -/
structure StdGraph where
  /-- the domain `D ⊂ ℝ²` -/
  D : Set E2
  /-- the function `G`; only its values near `closure D` matter -/
  G : E2 → ℝ
  /-- the centre `q_G` -/
  center : E3
  /-- the rotation `R_G` (an element of `O(3)`: the orientation is never used) -/
  rot : E3 ≃ₗᵢ[ℝ] E3

namespace StdGraph

variable (W : StdGraph) {ξ ξ' : E2}

/-- `N(ξ) = (‖∇G(ξ)‖² + 1)^{-1/2}`. -/
def N (ξ : E2) : ℝ := (√(‖∇ W.G ξ‖ ^ 2 + 1))⁻¹

/-- `ϖ_G(ξ) = N(ξ) (-∇G(ξ), 1)`. -/
def varpi (ξ : E2) : E3 := W.N ξ • (inclE (-∇ W.G ξ) + (1 : ℝ) • e3)

/-- `𝐆(ξ) = q_G + R_G (ξ, G(ξ))`. -/
def pos (ξ : E2) : E3 := W.center + W.rot (inclE ξ + W.G ξ • e3)

/-- `𝐏(ξ) = R_G ϖ_G(ξ)`. -/
def vel (ξ : E2) : E3 := W.rot (W.varpi ξ)

/-- **Paper `eq:etaG`** `𝔾 = (𝐆, 𝐏)`, with `𝐆(ξ) = q_G + R_G(ξ,G(ξ))` (`StdGraph.pos`),
`𝐏(ξ) = R_G ϖ_G(ξ)` (`StdGraph.vel`), `ϖ_G = N(-∇G,1)` (`StdGraph.varpi`) and
`N = (‖∇G‖²+1)^{-1/2}` (`StdGraph.N`). -/
def phase (ξ : E2) : E3 × E3 := (W.pos ξ, W.vel ξ)

/-- The leaf `𝔾(D)`. -/
def leaf : Set (E3 × E3) := W.phase '' W.D

/-- The second derivative `D²G(ξ)`, as a linear map of `ℝ²`. -/
def hess (ξ : E2) : E2 →L[ℝ] E2 := fderiv ℝ (∇ W.G) ξ

/-- The matrix `R_G (D²G(ξ), 0; 0, 0) R_G^*`. -/
def hess3 (ξ : E2) : E3 →L[ℝ] E3 :=
  (W.rot : E3 →L[ℝ] E3) ∘L inclE.toContinuousLinearMap ∘L W.hess ξ ∘L projE ∘L
    (W.rot.symm : E3 →L[ℝ] E3)

/-- **Paper `eq:BG-def`** The curvature
`B_G(ξ) = -N (Id - 𝐏⊗𝐏) R_G (D²G, 0; 0, 0) R_G^* (Id - 𝐏⊗𝐏)`. -/
def B (ξ : E2) : E3 →L[ℝ] E3 :=
  (-W.N ξ) • (perp (W.vel ξ) ∘L W.hess3 ξ ∘L perp (W.vel ξ))

/-- `D𝐆(ξ) δξ = R_G (δξ, ⟪∇G, δξ⟫)` (see `hasFDerivAt_pos`). -/
def dpos (ξ : E2) : E2 →L[ℝ] E3 :=
  (W.rot : E3 →L[ℝ] E3) ∘L
    (inclE.toContinuousLinearMap + (innerSL ℝ (∇ W.G ξ)).smulRight e3)

/-- `D𝐏(ξ) δξ = -N (Id - 𝐏⊗𝐏) R_G (D²G δξ, 0)` (see `hasFDerivAt_vel`). -/
def dvel (ξ : E2) : E2 →L[ℝ] E3 :=
  (-W.N ξ) • (perp (W.vel ξ) ∘L (W.rot : E3 →L[ℝ] E3) ∘L inclE.toContinuousLinearMap ∘L W.hess ξ)

lemma dpos_apply (ξ δ : E2) : W.dpos ξ δ = W.rot (inclE δ + ⟪∇ W.G ξ, δ⟫ • e3) := by
  simp [dpos]

lemma dvel_apply (ξ δ : E2) :
    W.dvel ξ δ = -(W.N ξ • perp (W.vel ξ) (W.rot (inclE (W.hess ξ δ)))) := by
  simp [dvel]

lemma B_apply (ξ : E2) (v : E3) : W.B ξ v = -(W.N ξ • perp (W.vel ξ)
    (W.rot (inclE (W.hess ξ (projE (W.rot.symm (perp (W.vel ξ) v))))))) := by
  simp [B, hess3]

/-! ## Elementary properties of `N`, `𝐏` -/

lemma N_pos (ξ : E2) : 0 < W.N ξ := by unfold N; positivity

lemma N_sq (ξ : E2) : W.N ξ ^ 2 * (‖∇ W.G ξ‖ ^ 2 + 1) = 1 := by
  have h : (0 : ℝ) < ‖∇ W.G ξ‖ ^ 2 + 1 := by positivity
  rw [N, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma N_le_one (ξ : E2) : W.N ξ ≤ 1 := by
  have h := W.N_sq ξ
  have h0 := W.N_pos ξ
  nlinarith [mul_nonneg (sq_nonneg (W.N ξ)) (sq_nonneg ‖∇ W.G ξ‖)]

lemma norm_varpi (ξ : E2) : ‖W.varpi ξ‖ = 1 := by
  have h : ‖W.varpi ξ‖ ^ 2 = 1 := by
    rw [varpi, norm_smul, mul_pow, norm_sq_inclE_add, norm_neg, Real.norm_eq_abs, sq_abs,
      one_pow, N_sq]
  nlinarith [norm_nonneg (W.varpi ξ)]

/-- Second identity of Paper `eq:constraints`: `‖𝐏(ξ)‖ = 1`. -/
@[simp] lemma norm_vel (ξ : E2) : ‖W.vel ξ‖ = 1 := by
  rw [vel, LinearIsometryEquiv.norm_map, norm_varpi]

/-- `⟪R_G (v, s), 𝐏(ξ)⟫ = N(ξ) (s - ⟪∇G(ξ), v⟫)`. -/
lemma inner_rot_vel (ξ v : E2) (s : ℝ) :
    ⟪W.rot (inclE v + s • e3), W.vel ξ⟫ = W.N ξ * (s - ⟪∇ W.G ξ, v⟫) := by
  rw [vel, LinearIsometryEquiv.inner_map_map, varpi, inner_smul_right, inner_add_left,
    inner_add_right, inner_add_right, LinearIsometry.inner_map_map, one_smul, inner_inclE_e3,
    real_inner_smul_left, real_inner_smul_left, inner_e3_inclE, inner_e3_self, inner_neg_right,
    real_inner_comm]
  ring

lemma inner_rot_e3_vel (ξ : E2) : ⟪W.rot e3, W.vel ξ⟫ = W.N ξ := by
  have := W.inner_rot_vel ξ 0 1
  simpa using this

/-- The first two components of `R_G⁻¹ 𝐏` are `-N ∇G`. -/
lemma projE_symm_vel (ξ : E2) : projE (W.rot.symm (W.vel ξ)) = -(W.N ξ • ∇ W.G ξ) := by
  rw [vel, LinearIsometryEquiv.symm_apply_apply, varpi, map_smul, map_add, map_smul, projE_e3,
    projE_inclE, smul_zero, add_zero, smul_neg]

lemma pos_sub (ξ ξ' : E2) :
    W.pos ξ' - W.pos ξ = W.rot (inclE (ξ' - ξ) + (W.G ξ' - W.G ξ) • e3) := by
  rw [pos, pos, add_sub_add_left_eq_sub, ← map_sub, map_sub inclE, sub_smul]
  congr 1
  abel

/-- `‖𝐆(ξ') - 𝐆(ξ)‖² = ‖ξ' - ξ‖² + (G(ξ') - G(ξ))²`. -/
lemma norm_sq_pos_sub (ξ ξ' : E2) :
    ‖W.pos ξ' - W.pos ξ‖ ^ 2 = ‖ξ' - ξ‖ ^ 2 + (W.G ξ' - W.G ξ) ^ 2 := by
  rw [pos_sub, LinearIsometryEquiv.norm_map, norm_sq_inclE_add]

/-- First lower bound of Paper `lem:C2bound` (valid for every graph): `‖ξ' - ξ‖ ≤ ‖𝐆(ξ') - 𝐆(ξ)‖`. -/
lemma norm_sub_le_norm_pos_sub (ξ ξ' : E2) : ‖ξ' - ξ‖ ≤ ‖W.pos ξ' - W.pos ξ‖ :=
  le_of_sq_le_sq (by rw [norm_sq_pos_sub]; linarith [sq_nonneg (W.G ξ' - W.G ξ)]) (norm_nonneg _)

lemma pos_injective : Function.Injective W.pos := fun ξ ξ' h => by
  have := W.norm_sub_le_norm_pos_sub ξ ξ'
  rw [h, sub_self, norm_zero] at this
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm

lemma phase_injective : Function.Injective W.phase := fun _ _ h =>
  W.pos_injective (congrArg Prod.fst h)

/-- `⟪𝐆(ξ') - 𝐆(ξ), 𝐏(ζ)⟫ = N(ζ) (G(ξ') - G(ξ) - ⟪∇G(ζ), ξ' - ξ⟫)`. -/
lemma inner_pos_sub_vel (ξ ξ' ζ : E2) :
    ⟪W.pos ξ' - W.pos ξ, W.vel ζ⟫ = W.N ζ * (W.G ξ' - W.G ξ - ⟪∇ W.G ζ, ξ' - ξ⟫) := by
  rw [pos_sub, inner_rot_vel]

lemma mem_leaf (h : ξ ∈ W.D) : W.phase ξ ∈ W.leaf := ⟨ξ, h, rfl⟩

/-! ## Derivatives -/

section deriv

variable {W}

lemma hasGradientAt (h : ContDiffAt ℝ 2 W.G ξ) : HasGradientAt W.G (∇ W.G ξ) ξ :=
  (h.differentiableAt (by norm_num)).hasGradientAt

lemma contDiffAt_gradient (h : ContDiffAt ℝ 2 W.G ξ) : ContDiffAt ℝ 1 (∇ W.G) ξ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ W.G) ξ := h.fderiv_right (by norm_num)
  exact (InnerProductSpace.toDual ℝ E2).symm.contDiff.contDiffAt.comp ξ h1

lemma hasFDerivAt_gradient (h : ContDiffAt ℝ 2 W.G ξ) : HasFDerivAt (∇ W.G) (W.hess ξ) ξ :=
  ((contDiffAt_gradient h).differentiableAt (by norm_num)).hasFDerivAt

/-- `D𝐆(ξ)δξ = R_G (δξ, ⟪∇G, δξ⟫)`. -/
lemma hasFDerivAt_pos (h : ContDiffAt ℝ 2 W.G ξ) : HasFDerivAt W.pos (W.dpos ξ) ξ := by
  have hG : HasFDerivAt W.G (innerSL ℝ (∇ W.G ξ)) ξ := (hasGradientAt h).hasFDerivAt
  have h1 := inclE.toContinuousLinearMap.hasFDerivAt (x := ξ)
  have h2 := h1.add (hG.smul_const e3)
  exact (((W.rot : E3 →L[ℝ] E3).hasFDerivAt).comp ξ h2).const_add W.center

/-- `DN(ξ)δξ = -N³ ⟪∇G, D²G δξ⟫`. -/
lemma hasFDerivAt_N (h : ContDiffAt ℝ 2 W.G ξ) :
    HasFDerivAt W.N ((-W.N ξ ^ 3) • (innerSL ℝ (∇ W.G ξ) ∘L W.hess ξ)) ξ := by
  have hp : (0 : ℝ) < ‖∇ W.G ξ‖ ^ 2 + 1 := by positivity
  have h1 := ((hasFDerivAt_gradient h).norm_sq).add_const (1 : ℝ)
  have h2 := HasDerivAt.inv (Real.hasDerivAt_sqrt hp.ne') (Real.sqrt_pos.2 hp).ne'
  have h3 := h2.comp_hasFDerivAt ξ h1
  refine h3.congr_fderiv ?_
  ext δ
  have hs : √(‖∇ W.G ξ‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  simp only [N, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- `D𝐏(ξ)δξ = -N (Id - 𝐏⊗𝐏) R_G (D²G δξ, 0)`. -/
lemma hasFDerivAt_vel (h : ContDiffAt ℝ 2 W.G ξ) : HasFDerivAt W.vel (W.dvel ξ) ξ := by
  have h1 := (inclE.toContinuousLinearMap.hasFDerivAt (x := -∇ W.G ξ)).comp ξ
    (hasFDerivAt_gradient h).neg
  have h2 := (hasFDerivAt_N h).smul (h1.add_const ((1 : ℝ) • e3))
  have h3 := ((W.rot : E3 →L[ℝ] E3).hasFDerivAt).comp ξ h2
  refine h3.congr_fderiv ?_
  ext1 δ
  have hi : ⟪W.vel ξ, W.rot (inclE (W.hess ξ δ))⟫ = W.N ξ * (-⟪∇ W.G ξ, W.hess ξ δ⟫) := by
    have := W.inner_rot_vel ξ (W.hess ξ δ) 0
    rw [zero_smul, add_zero, zero_sub] at this
    rw [real_inner_comm, this]
  rw [dvel_apply, perp_apply, hi]
  change W.rot (W.N ξ • inclE (-W.hess ξ δ) + (-W.N ξ ^ 3 * ⟪∇ W.G ξ, W.hess ξ δ⟫) •
    (inclE (-∇ W.G ξ) + (1 : ℝ) • e3)) = _
  simp only [vel, varpi, map_add, map_smul, map_neg]
  module

/-- The derivative of `𝔾 = (𝐆,𝐏)`. -/
lemma hasFDerivAt_phase (h : ContDiffAt ℝ 2 W.G ξ) :
    HasFDerivAt W.phase ((W.dpos ξ).prod (W.dvel ξ)) ξ :=
  (hasFDerivAt_pos h).prodMk (hasFDerivAt_vel h)

/-- **Paper `eq:G-differ`** If `G` is `𝒞²` near `ξ` and `(δq,δp) = D𝔾(ξ)δξ`, then
`δq = R_G(δξ, ⟪∇G,δξ⟫)` and `δp = -N (Id - 𝐏⊗𝐏) R_G (D²G δξ, 0)`. -/
theorem G_differ (h : ContDiffAt ℝ 2 W.G ξ) (δ : E2) :
    fderiv ℝ W.phase ξ δ = (W.rot (inclE δ + ⟪∇ W.G ξ, δ⟫ • e3),
      -(W.N ξ • perp (W.vel ξ) (W.rot (inclE (W.hess ξ δ))))) := by
  rw [(hasFDerivAt_phase h).fderiv, ContinuousLinearMap.prod_apply, dpos_apply, dvel_apply]

end deriv

/-- `⟪D𝐆(ξ)δξ, 𝐏(ξ)⟫ = 0`. -/
lemma inner_dpos_vel (ξ δ : E2) : ⟪W.dpos ξ δ, W.vel ξ⟫ = 0 := by
  rw [dpos_apply, inner_rot_vel, sub_self, mul_zero]

/-- `⟪D𝐏(ξ)δξ, 𝐏(ξ)⟫ = 0`. -/
lemma inner_dvel_vel (ξ δ : E2) : ⟪W.dvel ξ δ, W.vel ξ⟫ = 0 := by
  rw [dvel_apply, inner_neg_left, real_inner_smul_left, inner_perp_left_self (W.norm_vel ξ),
    mul_zero, neg_zero]

/-- **Paper `eq:constraints`** `⟪D𝐆 δξ, 𝐏(ξ)⟫ = 0` and `‖𝐏(ξ)‖ = 1`. -/
theorem constraints (h : ContDiffAt ℝ 2 W.G ξ) (δ : E2) :
    ⟪fderiv ℝ W.pos ξ δ, W.vel ξ⟫ = 0 ∧ ‖W.vel ξ‖ = 1 := by
  rw [(hasFDerivAt_pos h).fderiv]
  exact ⟨W.inner_dpos_vel ξ δ, W.norm_vel ξ⟩

lemma norm_sq_dpos (ξ δ : E2) : ‖W.dpos ξ δ‖ ^ 2 = ‖δ‖ ^ 2 + ⟪∇ W.G ξ, δ⟫ ^ 2 := by
  rw [dpos_apply, LinearIsometryEquiv.norm_map, norm_sq_inclE_add]

lemma inner_dpos_dvel (ξ δ : E2) : ⟪W.dpos ξ δ, W.dvel ξ δ⟫ = -(W.N ξ * ⟪δ, W.hess ξ δ⟫) := by
  rw [dvel_apply, inner_neg_right, real_inner_smul_right, ← inner_perp,
    perp_of_orthogonal (W.inner_dpos_vel ξ δ), dpos_apply, LinearIsometryEquiv.inner_map_map,
    inner_add_left, LinearIsometry.inner_map_map, real_inner_smul_left, inner_e3_inclE, mul_zero,
    add_zero]

/-- **Paper `eq:dqp-prop`** With `(δq,δp) = D𝔾(ξ)δξ`: `‖δq‖² = ‖δξ‖² + ⟪∇G,δξ⟫²` and
`⟪δq,δp⟫ = -N ⟪δξ, D²G δξ⟫`. -/
theorem dqp_prop (h : ContDiffAt ℝ 2 W.G ξ) (δ : E2) :
    ‖(fderiv ℝ W.phase ξ δ).1‖ ^ 2 = ‖δ‖ ^ 2 + ⟪∇ W.G ξ, δ⟫ ^ 2 ∧
    ⟪(fderiv ℝ W.phase ξ δ).1, (fderiv ℝ W.phase ξ δ).2⟫ = -(W.N ξ * ⟪δ, W.hess ξ δ⟫) := by
  rw [(hasFDerivAt_phase h).fderiv]
  exact ⟨W.norm_sq_dpos ξ δ, W.inner_dpos_dvel ξ δ⟩

lemma norm_le_norm_dpos (ξ δ : E2) : ‖δ‖ ≤ ‖W.dpos ξ δ‖ :=
  le_of_sq_le_sq (by rw [norm_sq_dpos]; linarith [sq_nonneg ⟪∇ W.G ξ, δ⟫]) (norm_nonneg _)

/-! ## The curvature `B_G` -/

/-- `B_G 𝐏 = 0`. -/
lemma B_vel (ξ : E2) : W.B ξ (W.vel ξ) = 0 := by
  rw [B_apply, perp_self (W.norm_vel ξ)]; simp

/-- `D𝐏 δξ = B_G D𝐆 δξ`. -/
lemma B_dpos (ξ δ : E2) : W.B ξ (W.dpos ξ δ) = W.dvel ξ δ := by
  rw [B_apply, perp_of_orthogonal (W.inner_dpos_vel ξ δ), dpos_apply,
    LinearIsometryEquiv.symm_apply_apply, map_add, map_smul, projE_inclE, projE_e3, smul_zero,
    add_zero, dvel_apply]

/-- `D²G` is symmetric where `G` is `𝒞²`. -/
lemma inner_hess_comm {W : StdGraph} {ξ : E2} (h : ContDiffAt ℝ 2 W.G ξ) (v w : E2) :
    ⟪W.hess ξ v, w⟫ = ⟪v, W.hess ξ w⟫ := by
  have hs : IsSymmSndFDerivAt ℝ W.G ξ := h.isSymmSndFDerivAt (by simp)
  have e : ∀ v w : E2, fderiv ℝ (fderiv ℝ W.G) ξ v w = ⟪W.hess ξ v, w⟫ := by
    intro v w
    have h1 : fderiv ℝ W.G = fun x => innerSL ℝ (∇ W.G x) := by
      funext x; exact (toDual_gradient (𝕜 := ℝ) (f := W.G) (x := x)).symm
    have h2 := ((innerSL ℝ (E := E2)).hasFDerivAt).comp ξ (hasFDerivAt_gradient h)
    have h3 : fderiv ℝ (fderiv ℝ W.G) ξ = (innerSL ℝ (E := E2)) ∘L W.hess ξ := by
      rw [h1]; exact h2.fderiv
    rw [h3]; rfl
  rw [← e, hs v w, e, real_inner_comm]

lemma inner_projE (v : E3) (w : E2) : ⟪projE v, w⟫ = ⟪v, inclE w⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- `B_G` is symmetric. -/
lemma B_symm {W : StdGraph} {ξ : E2} (h : ContDiffAt ℝ 2 W.G ξ) (v w : E3) :
    ⟪W.B ξ v, w⟫ = ⟪v, W.B ξ w⟫ := by
  have key : ∀ v w : E3, ⟪W.rot (inclE (W.hess ξ (projE (W.rot.symm v)))), w⟫ =
      ⟪W.hess ξ (projE (W.rot.symm v)), projE (W.rot.symm w)⟫ := by
    intro v w
    rw [real_inner_comm, ← W.rot.apply_symm_apply w, LinearIsometryEquiv.inner_map_map,
      ← inner_projE, real_inner_comm, LinearIsometryEquiv.symm_apply_apply]
  rw [B_apply, B_apply, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, inner_perp, ← inner_perp _ v, key,
    real_inner_comm _ (perp (W.vel ξ) v), key, inner_hess_comm h, real_inner_comm]

/-- `‖B_G(ξ)‖ ≤ ‖D²G(ξ)‖`. -/
lemma norm_B_le (ξ : E2) : ‖W.B ξ‖ ≤ ‖W.hess ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv := W.norm_vel ξ
  rw [B_apply, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (W.N_pos ξ)]
  calc W.N ξ * ‖perp (W.vel ξ) (W.rot (inclE (W.hess ξ (projE (W.rot.symm
            (perp (W.vel ξ) v))))))‖
      ≤ 1 * ‖W.rot (inclE (W.hess ξ (projE (W.rot.symm (perp (W.vel ξ) v)))))‖ :=
        mul_le_mul (W.N_le_one ξ) (norm_perp_le hv _) (norm_nonneg _) zero_le_one
    _ = ‖W.hess ξ (projE (W.rot.symm (perp (W.vel ξ) v)))‖ := by
        rw [one_mul, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    _ ≤ ‖W.hess ξ‖ * ‖projE (W.rot.symm (perp (W.vel ξ) v))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖W.hess ξ‖ * ‖v‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_projE_le _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact norm_perp_le hv v

/-- A symmetric operator is bounded by the supremum of its quadratic form (polarization). -/
lemma norm_le_of_quadratic {A : E2 →L[ℝ] E2} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ v, |⟪v, A v⟫| ≤ c * ‖v‖ ^ 2) : ‖A‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  rcases eq_or_ne (A v) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  rcases eq_or_ne v 0 with hv | hv
  · exact absurd (by rw [hv, map_zero]) h0
  have hA0 : 0 < ‖A v‖ := norm_pos_iff.2 h0
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- `2⟪x, A y⟫ ≤ c (‖x‖² + ‖y‖²)`
  have pol : ∀ x y : E2, 2 * ⟪x, A y⟫ ≤ c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have h1 := (abs_le.1 (h (x + y))).2
    have h2 := (abs_le.1 (h (x - y))).1
    have e1 : ⟪x + y, A (x + y)⟫ = ⟪x, A x⟫ + 2 * ⟪x, A y⟫ + ⟪y, A y⟫ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hA y x,
        real_inner_comm x (A y)]
      ring
    have e2 : ⟪x - y, A (x - y)⟫ = ⟪x, A x⟫ - 2 * ⟪x, A y⟫ + ⟪y, A y⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hA y x,
        real_inner_comm x (A y)]
      ring
    have e3 := parallelogram_law_with_norm ℝ x y
    rw [e1] at h1
    rw [e2] at h2
    nlinarith
  have := pol ((‖v‖ / ‖A v‖) • A v) v
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at this
  have e1 : ‖v‖ / ‖A v‖ * ‖A v‖ ^ 2 = ‖v‖ * ‖A v‖ := by field_simp
  have e2 : ‖v‖ / ‖A v‖ * ‖A v‖ = ‖v‖ := by field_simp
  rw [e1, e2] at this
  refine le_of_mul_le_mul_left ?_ hv0
  linarith

/-- `‖D²G(ξ)‖ ≤ 2√2 ‖B_G(ξ)‖` if `‖∇G(ξ)‖ ≤ 1`. -/
lemma norm_hess_le {W : StdGraph} {ξ : E2} (h : ContDiffAt ℝ 2 W.G ξ) (hg : ‖∇ W.G ξ‖ ≤ 1) :
    ‖W.hess ξ‖ ≤ 2 * √2 * ‖W.B ξ‖ := by
  refine norm_le_of_quadratic (inner_hess_comm h) (by positivity) fun v => ?_
  have hN := W.N_pos ξ
  have hs : √(‖∇ W.G ξ‖ ^ 2 + 1) ≤ √2 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (∇ W.G ξ)])
  have hN1 : 1 ≤ W.N ξ * √2 := by
    have : W.N ξ * √(‖∇ W.G ξ‖ ^ 2 + 1) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
    nlinarith
  have h1 : W.N ξ * |⟪v, W.hess ξ v⟫| ≤ ‖W.B ξ‖ * (2 * ‖v‖ ^ 2) := by
    have e : W.N ξ * |⟪v, W.hess ξ v⟫| = |⟪W.dpos ξ v, W.B ξ (W.dpos ξ v)⟫| := by
      rw [B_dpos, inner_dpos_dvel, abs_neg, abs_mul, abs_of_pos hN]
    have h2 : ‖W.dpos ξ v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      rw [norm_sq_dpos]
      have := abs_real_inner_le_norm (∇ W.G ξ) v
      have h3 : |⟪∇ W.G ξ, v⟫| ≤ ‖v‖ := this.trans (by nlinarith [norm_nonneg v])
      have := sq_le_sq' (by linarith [(abs_le.1 h3).1]) (abs_le.1 h3).2
      linarith
    calc W.N ξ * |⟪v, W.hess ξ v⟫| = |⟪W.dpos ξ v, W.B ξ (W.dpos ξ v)⟫| := e
      _ ≤ ‖W.dpos ξ v‖ * ‖W.B ξ (W.dpos ξ v)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W.dpos ξ v‖ * (‖W.B ξ‖ * ‖W.dpos ξ v‖) :=
          mul_le_mul_of_nonneg_left ((W.B ξ).le_opNorm _) (norm_nonneg _)
      _ = ‖W.B ξ‖ * ‖W.dpos ξ v‖ ^ 2 := by ring
      _ ≤ ‖W.B ξ‖ * (2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  calc |⟪v, W.hess ξ v⟫| ≤ (W.N ξ * √2) * |⟪v, W.hess ξ v⟫| :=
        le_mul_of_one_le_left (abs_nonneg _) hN1
    _ = √2 * (W.N ξ * |⟪v, W.hess ξ v⟫|) := by ring
    _ ≤ √2 * (‖W.B ξ‖ * (2 * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * √2 * ‖W.B ξ‖ * ‖v‖ ^ 2 := by ring

/-- **Paper `lem:p=Bq`** If `G` is `𝒞²` near `ξ`, then `δp = B_G(ξ) δq` for `(δq,δp) = D𝔾(ξ)δξ`,
`‖B_G(ξ)‖ ≤ ‖D²G(ξ)‖` and, if `‖∇G(ξ)‖ ≤ 1`, `‖D²G(ξ)‖ ≤ 2√2 ‖B_G(ξ)‖`. -/
theorem p_eq_Bq (h : ContDiffAt ℝ 2 W.G ξ) :
    (∀ δ : E2, (fderiv ℝ W.phase ξ δ).2 = W.B ξ (fderiv ℝ W.phase ξ δ).1) ∧
    ‖W.B ξ‖ ≤ ‖W.hess ξ‖ ∧ (‖∇ W.G ξ‖ ≤ 1 → ‖W.hess ξ‖ ≤ 2 * √2 * ‖W.B ξ‖) := by
  refine ⟨fun δ => ?_, W.norm_B_le ξ, norm_hess_le h⟩
  rw [(hasFDerivAt_phase h).fderiv]
  exact (W.B_dpos ξ δ).symm

/-! ## Curvature from the cone condition -/

/-- Lower bound for the curvature, at one point `ξ`: if `D𝔾(ξ)δξ ∈ 𝒞_{a,b}` then
`⟪δξ, -D²G(ξ) δξ⟫ ≥ a ‖δξ‖²`. Only `a, b ≥ 0` is used. -/
theorem positive_curvature {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ContDiffAt ℝ 2 W.G ξ)
    {δ : E2} (hδ : fderiv ℝ W.phase ξ δ ∈ InfCone a b (W.phase ξ)) :
    a * ‖δ‖ ^ 2 ≤ ⟪δ, -W.hess ξ δ⟫ := by
  have h1 := hδ.2
  rw [(W.dqp_prop h δ).2, (W.dqp_prop h δ).1] at h1
  have h2 : a * ‖δ‖ ^ 2 ≤ W.N ξ * ⟪δ, -W.hess ξ δ⟫ := by
    rw [inner_neg_right]
    nlinarith [mul_nonneg ha (sq_nonneg ⟪∇ W.G ξ, δ⟫),
      mul_nonneg hb (sq_nonneg ‖(fderiv ℝ W.phase ξ δ).2‖)]
  have h0 : 0 ≤ ⟪δ, -W.hess ξ δ⟫ := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (W.N_pos ξ) (not_le.1 hneg)
    nlinarith [mul_nonneg ha (sq_nonneg ‖δ‖)]
  exact h2.trans (mul_le_of_le_one_left h0 (W.N_le_one ξ))

/-- `lem:local-to-inf` for a leaf: if `𝔾(D)` satisfies the local cone condition and `D` is a
neighbourhood of `ξ`, then `D𝔾(ξ)δξ ∈ 𝒞_{a,b}(𝔾(ξ))`. This gives the hypothesis of
`positive_curvature`. -/
theorem fderiv_phase_mem_infCone {a b : ℝ} (h : ContDiffAt ℝ 2 W.G ξ) (hD : W.D ∈ nhds ξ)
    (hcone : LocalCone a b W.leaf) (δ : E2) :
    fderiv ℝ W.phase ξ δ ∈ InfCone a b (W.phase ξ) := by
  have hl : HasDerivAt (fun t : ℝ => ξ + t • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add ξ
  have e0 : ξ + (0 : ℝ) • δ = ξ := by simp
  have hf : HasFDerivAt W.phase (fderiv ℝ W.phase ξ) (ξ + (0 : ℝ) • δ) := by
    rw [e0]; exact (hasFDerivAt_phase h).differentiableAt.hasFDerivAt
  have hγ := hf.comp_hasDerivAt (0 : ℝ) hl
  have hmem : ∀ᶠ t in nhds (0 : ℝ), (W.phase ∘ fun t : ℝ => ξ + t • δ) t ∈ W.leaf := by
    have : ∀ᶠ t in nhds (0 : ℝ), ξ + t • δ ∈ W.D :=
      hl.continuousAt.eventually_mem (by rw [e0]; exact hD)
    filter_upwards [this] with t ht using W.mem_leaf ht
  have := local_to_inf hcone hγ hmem (Filter.Eventually.of_forall fun t => W.norm_vel _)
  simpa using this

/-- `⟪δξ, -D²G(ξ) δξ⟫ ≥ a ‖δξ‖²` when the leaf satisfies the local cone condition. -/
theorem positive_curvature_of_localCone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ContDiffAt ℝ 2 W.G ξ) (hD : W.D ∈ nhds ξ) (hcone : LocalCone a b W.leaf) (δ : E2) :
    a * ‖δ‖ ^ 2 ≤ ⟪δ, -W.hess ξ δ⟫ :=
  W.positive_curvature ha hb h (W.fderiv_phase_mem_infCone h hD hcone δ)

/-! ## Global bounds on the leaf: `lem:C2bound` -/

/-- Monotonicity of the leaf in the chart:
`⟪∇G(ξ'), ξ'-ξ⟫ ≤ G(ξ') - G(ξ) ≤ ⟪∇G(ξ), ξ'-ξ⟫`. -/
theorem monotone_chart (hm : IsMonotoneSet W.leaf) (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ⟪∇ W.G ξ', ξ' - ξ⟫ ≤ W.G ξ' - W.G ξ ∧ W.G ξ' - W.G ξ ≤ ⟪∇ W.G ξ, ξ' - ξ⟫ := by
  have h := (abs_fl_le_fm_iff _ _).1 (hm _ (W.mem_leaf hξ) _ (W.mem_leaf hξ'))
  simp only [phase, inner_pos_sub_vel] at h
  exact ⟨by linarith [(mul_nonneg_iff_of_pos_left (W.N_pos ξ')).1 h.2],
    by linarith [nonpos_of_mul_nonpos_right h.1 (W.N_pos ξ)]⟩

/-- From `eq:SC` and Cauchy–Schwarz: `a‖Δq‖ ≤ ‖Δp‖` and `b‖Δp‖ ≤ ‖Δq‖`, for `a, b ≥ 0`. -/
theorem norm_vel_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcone : LocalCone a b W.leaf)
    (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    a * ‖W.pos ξ' - W.pos ξ‖ ≤ ‖W.vel ξ' - W.vel ξ‖ ∧
    b * ‖W.vel ξ' - W.vel ξ‖ ≤ ‖W.pos ξ' - W.pos ξ‖ := by
  have h := hcone.2 _ (W.mem_leaf hξ) _ (W.mem_leaf hξ')
  simp only [phase, fm] at h
  have hcs := real_inner_le_norm (W.pos ξ' - W.pos ξ) (W.vel ξ' - W.vel ξ)
  have hq := norm_nonneg (W.pos ξ' - W.pos ξ)
  have hp := norm_nonneg (W.vel ξ' - W.vel ξ)
  generalize ‖W.pos ξ' - W.pos ξ‖ = x at *
  generalize ‖W.vel ξ' - W.vel ξ‖ = y at *
  have h1 : a * x ^ 2 + b * y ^ 2 ≤ x * y := h.trans hcs
  constructor
  · rcases hq.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hp
    · exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg hb (sq_nonneg y)]) h0
  · rcases hp.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hq
    · exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg ha (sq_nonneg x)]) h0

/-- The hypotheses of Paper `lem:C2bound` which do not concern the domain: `0 ∈ D`, `G(0) = 0`,
`∇G(0) = 0`, `‖𝐆(ξ) - q_G‖ < δ ≤ b/8` on `D` and the local cone condition (with monotonicity)
for `𝔾(D)`, with `a ≥ 0`. No regularity of `G` or `D` is needed, and `b > 0` follows. -/
structure SmallLeaf (a b δ : ℝ) : Prop where
  ha : 0 ≤ a
  hδ : δ ≤ b / 8
  zero_mem : 0 ∈ W.D
  G_zero : W.G 0 = 0
  grad_zero : ∇ W.G 0 = 0
  dist_lt : ∀ ξ ∈ W.D, ‖W.pos ξ - W.center‖ < δ
  cone : LocalCone a b W.leaf

namespace SmallLeaf

variable {W} {a b δ : ℝ} (h : W.SmallLeaf a b δ)
include h

lemma δ_pos : 0 < δ := (norm_nonneg _).trans_lt (h.dist_lt 0 h.zero_mem)

lemma b_pos : 0 < b := by linarith [h.δ_pos, h.hδ]

lemma pos_zero : W.pos 0 = W.center := by simp [pos, h.G_zero]

lemma N_zero : W.N 0 = 1 := by simp [N, h.grad_zero]

lemma vel_zero : W.vel 0 = W.rot e3 := by simp [vel, varpi, h.N_zero, h.grad_zero]

/-- `‖𝐏(ξ) - 𝐏(0)‖ < 1/8`. -/
lemma norm_vel_sub_zero_lt (hξ : ξ ∈ W.D) : ‖W.vel ξ - W.vel 0‖ < 1 / 8 := by
  have h1 := (W.norm_vel_sub_bounds h.ha h.b_pos.le h.cone h.zero_mem hξ).2
  rw [h.pos_zero] at h1
  have h2 := h.dist_lt ξ hξ
  have h3 := h.hδ
  exact lt_of_mul_lt_mul_left (by linarith : b * _ < b * (1 / 8)) h.b_pos.le

/-- `N > 7/8` on `D`. -/
lemma N_gt (hξ : ξ ∈ W.D) : 7 / 8 < W.N ξ := by
  have h1 := h.norm_vel_sub_zero_lt hξ
  have h2 : ⟪W.rot e3, W.vel ξ - W.vel 0⟫ = W.N ξ - 1 := by
    rw [inner_sub_right, inner_rot_e3_vel, inner_rot_e3_vel, h.N_zero]
  have h3 := abs_real_inner_le_norm (W.rot e3) (W.vel ξ - W.vel 0)
  rw [h2, LinearIsometryEquiv.norm_map, norm_e3, one_mul] at h3
  linarith [(abs_le.1 h3).1]

/-- `‖∇G‖² < 1/3` on `D`. -/
lemma norm_grad_sq_lt (hξ : ξ ∈ W.D) : ‖∇ W.G ξ‖ ^ 2 < 1 / 3 := by
  have h1 := h.N_gt hξ
  have h2 := W.N_sq ξ
  have h3 : (7 / 8 : ℝ) ^ 2 < W.N ξ ^ 2 := by nlinarith
  by_contra hc
  nlinarith [not_lt.1 hc, sq_nonneg ‖∇ W.G ξ‖]

lemma norm_grad_le_one (hξ : ξ ∈ W.D) : ‖∇ W.G ξ‖ ≤ 1 := by
  nlinarith [h.norm_grad_sq_lt hξ, norm_nonneg (∇ W.G ξ)]

/-- `|G(ξ') - G(ξ)| ≤ ‖ξ' - ξ‖`, whatever the shape of `D`. -/
lemma abs_G_sub_le (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) : |W.G ξ' - W.G ξ| ≤ ‖ξ' - ξ‖ := by
  have hm := W.monotone_chart h.cone.1 hξ hξ'
  have aux : ∀ ζ ∈ W.D, |⟪∇ W.G ζ, ξ' - ξ⟫| ≤ ‖ξ' - ξ‖ := fun ζ hζ =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h.norm_grad_le_one hζ))
  exact abs_le.2 ⟨(abs_le.1 (aux ξ' hξ')).1.trans hm.1, hm.2.trans (abs_le.1 (aux ξ hξ)).2⟩

/-- `‖𝐆(ξ') - 𝐆(ξ)‖ ≤ 2 ‖ξ' - ξ‖`. -/
lemma norm_pos_sub_le (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ‖W.pos ξ' - W.pos ξ‖ ≤ 2 * ‖ξ' - ξ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_pos_sub]
  have h1 := h.abs_G_sub_le hξ hξ'
  nlinarith [sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2, sq_nonneg ‖ξ' - ξ‖]

/-- `‖𝐏(ξ') - 𝐏(ξ)‖ ≤ 2b⁻¹ ‖ξ' - ξ‖`. -/
lemma norm_vel_sub_le (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ‖W.vel ξ' - W.vel ξ‖ ≤ 2 * b⁻¹ * ‖ξ' - ξ‖ := by
  have h1 := (W.norm_vel_sub_bounds h.ha h.b_pos.le h.cone hξ hξ').2
  have h2 := h.norm_pos_sub_le hξ hξ'
  have hb := h.b_pos
  refine le_of_mul_le_mul_left ?_ hb
  calc b * ‖W.vel ξ' - W.vel ξ‖ ≤ 2 * ‖ξ' - ξ‖ := h1.trans h2
    _ = b * (2 * b⁻¹ * ‖ξ' - ξ‖) := by field_simp

/-- `a ‖ξ' - ξ‖ ≤ ‖𝐏(ξ') - 𝐏(ξ)‖`. -/
lemma le_norm_vel_sub (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    a * ‖ξ' - ξ‖ ≤ ‖W.vel ξ' - W.vel ξ‖ :=
  (mul_le_mul_of_nonneg_left (W.norm_sub_le_norm_pos_sub ξ ξ') h.ha).trans
    (W.norm_vel_sub_bounds h.ha h.b_pos.le h.cone hξ hξ').1

/-- `‖∇G(ξ') - ∇G(ξ)‖ ≤ 2 ‖𝐏(ξ') - 𝐏(ξ)‖`. -/
lemma norm_grad_sub_le_vel (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ‖∇ W.G ξ' - ∇ W.G ξ‖ ≤ 2 * ‖W.vel ξ' - W.vel ξ‖ := by
  have hN := h.N_gt hξ'
  -- `N' (∇G' - ∇G) = -(π Δ) - (N' - N) ∇G`, `Δ = R_G⁻¹ (𝐏' - 𝐏)`
  have e : W.N ξ' • (∇ W.G ξ' - ∇ W.G ξ) =
      -projE (W.rot.symm (W.vel ξ' - W.vel ξ)) - (W.N ξ' - W.N ξ) • ∇ W.G ξ := by
    rw [map_sub, map_sub, projE_symm_vel, projE_symm_vel]
    module
  have h1 : ‖projE (W.rot.symm (W.vel ξ' - W.vel ξ))‖ ≤ ‖W.vel ξ' - W.vel ξ‖ :=
    (norm_projE_le _).trans (LinearIsometryEquiv.norm_map _ _).le
  have h2 : |W.N ξ' - W.N ξ| ≤ ‖W.vel ξ' - W.vel ξ‖ := by
    have e2 : ⟪W.rot e3, W.vel ξ' - W.vel ξ⟫ = W.N ξ' - W.N ξ := by
      rw [inner_sub_right, inner_rot_e3_vel, inner_rot_e3_vel]
    have := abs_real_inner_le_norm (W.rot e3) (W.vel ξ' - W.vel ξ)
    rwa [e2, LinearIsometryEquiv.norm_map, norm_e3, one_mul] at this
  have hg : ‖∇ W.G ξ‖ ≤ 3 / 4 := by
    nlinarith [h.norm_grad_sq_lt hξ, norm_nonneg (∇ W.G ξ)]
  have h3 : W.N ξ' * ‖∇ W.G ξ' - ∇ W.G ξ‖ ≤
      ‖W.vel ξ' - W.vel ξ‖ + ‖W.vel ξ' - W.vel ξ‖ * (3 / 4) := by
    calc W.N ξ' * ‖∇ W.G ξ' - ∇ W.G ξ‖ = ‖W.N ξ' • (∇ W.G ξ' - ∇ W.G ξ)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (W.N_pos ξ')]
      _ ≤ ‖projE (W.rot.symm (W.vel ξ' - W.vel ξ))‖ + |W.N ξ' - W.N ξ| * ‖∇ W.G ξ‖ := by
          rw [e]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ _ := add_le_add h1 (mul_le_mul h2 hg (norm_nonneg _) (norm_nonneg _))
  nlinarith [norm_nonneg (∇ W.G ξ' - ∇ W.G ξ)]

/-- `‖∇G(ξ') - ∇G(ξ)‖ ≤ 4b⁻¹ ‖ξ' - ξ‖`. -/
lemma norm_grad_sub_le (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ‖∇ W.G ξ' - ∇ W.G ξ‖ ≤ 4 * b⁻¹ * ‖ξ' - ξ‖ := by
  linarith [h.norm_grad_sub_le_vel hξ hξ', h.norm_vel_sub_le hξ hξ']

end SmallLeaf

/-- The constant `C_{a,b} = max{2b⁻¹, a⁻¹, 2}` of Paper `lem:C2bound`. -/
def Cab (a b : ℝ) : ℝ := max (max (2 * b⁻¹) a⁻¹) 2

lemma two_le_Cab (a b : ℝ) : 2 ≤ Cab a b := le_max_right _ _

lemma Cab_pos (a b : ℝ) : 0 < Cab a b := lt_of_lt_of_le two_pos (two_le_Cab a b)

/-- **Paper `lem:C2bound`**, with the explicit constant `C = Cab a b = max{2b⁻¹, a⁻¹, 2}`. The
hypotheses are those of `SmallLeaf` and `a > 0`; `D` is an arbitrary set and no regularity of `G`
is used. The last two bounds are the final claim of the lemma for `G` and `∇G`. -/
theorem C2bound {a b δ : ℝ} (h : W.SmallLeaf a b δ) (ha : 0 < a) (hξ : ξ ∈ W.D)
    (hξ' : ξ' ∈ W.D) :
    ((Cab a b)⁻¹ * ‖ξ - ξ'‖ ≤ ‖W.vel ξ - W.vel ξ'‖ ∧
      ‖W.vel ξ - W.vel ξ'‖ ≤ Cab a b * ‖ξ - ξ'‖) ∧
    (‖ξ - ξ'‖ ≤ ‖W.pos ξ - W.pos ξ'‖ ∧ ‖W.pos ξ - W.pos ξ'‖ ≤ Cab a b * ‖ξ - ξ'‖) ∧
    |W.G ξ - W.G ξ'| ≤ ‖ξ - ξ'‖ ∧ ‖∇ W.G ξ - ∇ W.G ξ'‖ ≤ 2 * Cab a b * ‖ξ - ξ'‖ := by
  have hn := norm_nonneg (ξ - ξ')
  have c1 : 2 * b⁻¹ ≤ Cab a b := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : a⁻¹ ≤ Cab a b := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : (Cab a b)⁻¹ ≤ a := inv_le_of_inv_le₀ ha c2
  have hv : ‖W.vel ξ - W.vel ξ'‖ ≤ Cab a b * ‖ξ - ξ'‖ :=
    (h.norm_vel_sub_le hξ' hξ).trans (mul_le_mul_of_nonneg_right c1 hn)
  refine ⟨⟨(mul_le_mul_of_nonneg_right c3 hn).trans (h.le_norm_vel_sub hξ' hξ), hv⟩,
    ⟨W.norm_sub_le_norm_pos_sub ξ' ξ, (h.norm_pos_sub_le hξ' hξ).trans
      (mul_le_mul_of_nonneg_right (two_le_Cab a b) hn)⟩, h.abs_G_sub_le hξ' hξ, ?_⟩
  linarith [h.norm_grad_sub_le_vel hξ' hξ]

end StdGraph

end Billiard3D

end
