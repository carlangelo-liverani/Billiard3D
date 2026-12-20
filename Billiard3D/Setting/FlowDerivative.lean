module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Module
public import Billiard3D.Cones.LocalCones

/-!
# The differential of the billiard flow (Paper, §3.1–3.2)

Linear algebra of one collision with a sphere, in an abstract real inner product space `E`
(the paper uses `E = ℝ³`).

Conventions (as in `LocalCones.lean`): `n` is the unit normal pointing out of the obstacle,
`p` the incoming velocity, `⟪p, n⟫ < 0`, `cos φ = -⟪p, n⟫ = ⟪p₊, n⟫`, `p₊ = 𝓡 p`.
Rank-one operators: `(a ⊗ b) v = ⟪b, v⟫ a`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The operators `𝓡`, `Π`, `Π*`, `𝓚` -/

/-- **Paper `eq:collder`** (unlabelled definition at the start of §3, used in `eq:collder`).
The reflection `𝓡(q) ξ = ξ - 2⟪ξ, n⟫ n`. -/
def reflOp (n : E) : E →ₗ[ℝ] E where
  toFun v := v - (2 * ⟪v, n⟫) • n
  map_add' u v := by simp only [inner_add_left]; module
  map_smul' s v := by simp only [real_inner_smul_left, RingHom.id_apply]; module

@[simp] lemma reflOp_apply (n v : E) : reflOp n v = v - (2 * ⟪v, n⟫) • n := rfl

/-- **Paper `eq:collder`** (unlabelled definition at the start of §3, used in `eq:collder`).
The projection along `p` onto `n^⊥`: `Π(q,p) ξ = ξ - ⟪ξ, n⟫ / ⟪p, n⟫ p`. -/
def projOp (n p : E) : E →ₗ[ℝ] E where
  toFun v := v - (⟪v, n⟫ / ⟪p, n⟫) • p
  map_add' u v := by simp only [inner_add_left, add_div]; module
  map_smul' s v := by simp only [real_inner_smul_left, RingHom.id_apply, mul_div_assoc]; module

@[simp] lemma projOp_apply (n p v : E) : projOp n p v = v - (⟪v, n⟫ / ⟪p, n⟫) • p := rfl

/-- The adjoint `Π(q,p)* ξ = ξ - ⟪ξ, p⟫ / ⟪p, n⟫ n` (see `projAdjOp_eq_adjoint`). -/
def projAdjOp (n p : E) : E →ₗ[ℝ] E where
  toFun v := v - (⟪v, p⟫ / ⟪p, n⟫) • n
  map_add' u v := by simp only [inner_add_left, add_div]; module
  map_smul' s v := by simp only [real_inner_smul_left, RingHom.id_apply, mul_div_assoc]; module

@[simp] lemma projAdjOp_apply (n p v : E) : projAdjOp n p v = v - (⟪v, p⟫ / ⟪p, n⟫) • n := rfl

/-- `Id - n ⊗ n`. -/
def perpOp (n : E) : E →ₗ[ℝ] E where
  toFun v := v - ⟪n, v⟫ • n
  map_add' u v := by simp only [inner_add_right]; module
  map_smul' s v := by simp only [real_inner_smul_right, RingHom.id_apply]; module

@[simp] lemma perpOp_apply (n v : E) : perpOp n v = v - ⟪n, v⟫ • n := rfl

/-- **Paper `eq:collder`** (unlabelled definition at the start of §3, used in `eq:collder`).
The curvature operator of a sphere of radius `κ⁻¹`: `𝓚(q) = κ (Id - n ⊗ n)`. -/
def curvOp (κ : ℝ) (n : E) : E →ₗ[ℝ] E := κ • perpOp n

@[simp] lemma curvOp_apply (κ : ℝ) (n v : E) : curvOp κ n v = κ • (v - ⟪n, v⟫ • n) := rfl

/-! ### Elementary identities -/

section Elementary

variable {n p : E}

private lemma inner_self_one (hn : ‖n‖ = 1) : ⟪n, n⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hn, one_pow]

/-- `𝓡` is symmetric. -/
lemma inner_reflOp_left (n u v : E) : ⟪reflOp n u, v⟫ = ⟪u, reflOp n v⟫ := by
  simp only [reflOp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm n u, real_inner_comm n v]
  ring

lemma reflOp_normal (hn : ‖n‖ = 1) : reflOp n n = -n := by
  rw [reflOp_apply, inner_self_one hn]; module

/-- `𝓡` is an involution. -/
lemma reflOp_reflOp (hn : ‖n‖ = 1) (v : E) : reflOp n (reflOp n v) = v := by
  simp only [reflOp_apply, inner_sub_left, real_inner_smul_left, inner_self_one hn]
  module

/-- `𝓡` is an isometry. -/
lemma inner_reflOp_reflOp (hn : ‖n‖ = 1) (u v : E) :
    ⟪reflOp n u, reflOp n v⟫ = ⟪u, v⟫ := by
  rw [inner_reflOp_left, reflOp_reflOp hn]

lemma norm_reflOp (hn : ‖n‖ = 1) (v : E) : ‖reflOp n v‖ = ‖v‖ := by
  have h := inner_reflOp_reflOp hn v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `𝓡` fixes `n^⊥`. -/
lemma reflOp_of_perp {v : E} (hv : ⟪v, n⟫ = 0) : reflOp n v = v := by
  rw [reflOp_apply, hv]; simp

/-- `⟪p₊, n⟫ = -⟪p, n⟫`, i.e. `cos φ = -⟪p, n⟫ = ⟪p₊, n⟫`. -/
lemma inner_reflOp_normal (hn : ‖n‖ = 1) (v : E) : ⟪reflOp n v, n⟫ = -⟪v, n⟫ := by
  simp only [reflOp_apply, inner_sub_left, real_inner_smul_left, inner_self_one hn]; ring

/-- `Π(q,p)*` is the adjoint of `Π(q,p)`. -/
lemma inner_projAdjOp_left (n p u v : E) : ⟪projAdjOp n p u, v⟫ = ⟪u, projOp n p v⟫ := by
  simp only [projAdjOp_apply, projOp_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm n v]
  ring

/-- A check of the definitions, not used in the proofs. In finite dimension `projAdjOp n p` is Mathlib's adjoint of `projOp n p`. -/
lemma projAdjOp_eq_adjoint [FiniteDimensional ℝ E] (n p : E) :
    projAdjOp n p = LinearMap.adjoint (projOp n p) :=
  (LinearMap.eq_adjoint_iff _ _).2 (inner_projAdjOp_left n p)

/-- `Π(q,p)` maps into `n^⊥`. -/
lemma inner_projOp_normal (hpn : ⟪p, n⟫ ≠ 0) (v : E) : ⟪projOp n p v, n⟫ = 0 := by
  rw [projOp_apply, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hpn, sub_self]

/-- `Π(q,p) p = 0`. -/
lemma projOp_self (hpn : ⟪p, n⟫ ≠ 0) : projOp n p p = 0 := by
  rw [projOp_apply, div_self hpn, one_smul, sub_self]

/-- The projection does not shrink vectors orthogonal to `p` (cf. `norm_le_norm_proj` in
`Lagrangian.lean`). -/
lemma norm_le_norm_projOp {v : E} (hv : ⟪v, p⟫ = 0) : ‖v‖ ≤ ‖projOp n p v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [projOp_apply, @norm_sub_sq_real, inner_smul_right, hv, norm_smul]
  nlinarith [sq_nonneg (‖(⟪v, n⟫ / ⟪p, n⟫)‖ * ‖p‖)]

end Elementary

/-! ## The identities of `eq:GcK` -/

section GcK

variable {n p : E}

/-- **Paper `lem:phit_differential` (part 3 of 6)**, used for the second equality of `eq:GcK`:
`Π(q₊,p) 𝓡 = 𝓡 Π(q₊,p₊)` with `p₊ = 𝓡 p`. -/
theorem projOp_comp_reflOp (hn : ‖n‖ = 1) :
    projOp n p ∘ₗ reflOp n = reflOp n ∘ₗ projOp n (reflOp n p) := by
  ext v
  simp only [LinearMap.comp_apply]
  rw [projOp_apply, projOp_apply, inner_reflOp_normal hn, inner_reflOp_normal hn, map_sub,
    map_smul, reflOp_reflOp hn, div_neg, neg_div]

/-- **Paper `lem:phit_differential` (part 4 of 6)**, used for the second equality of `eq:GcK`:
`(Id - n⊗n) 𝓡 = Id - n⊗n`. -/
theorem perpOp_comp_reflOp (hn : ‖n‖ = 1) : perpOp n ∘ₗ reflOp n = perpOp n := by
  ext v
  simp only [LinearMap.comp_apply, perpOp_apply, reflOp_apply, inner_sub_right,
    real_inner_smul_right, inner_self_one hn, real_inner_comm n v]
  module

/-- **Paper `lem:phit_differential` (part 5 of 6)**, used for the second equality of `eq:GcK`:
`(Id - n⊗n) Π(q₊,p₊) = Π(q₊,p₊)`. -/
theorem perpOp_comp_projOp {u : E} (hun : ⟪u, n⟫ ≠ 0) : perpOp n ∘ₗ projOp n u = projOp n u := by
  ext v
  simp only [LinearMap.comp_apply, perpOp_apply]
  rw [real_inner_comm, inner_projOp_normal hun, zero_smul, sub_zero]

/-- First form of the last identity of Paper `lem:phit_differential`, for a unit vector `u = p₊`:
`Π* Π = Id - (u⊗n + n⊗u)/c + n⊗n/c²`, `c = ⟪u, n⟫`. -/
theorem projAdjOp_projOp_apply {u : E} (hu : ‖u‖ = 1) (v : E) :
    projAdjOp n u (projOp n u v) =
      v - (⟪n, v⟫ / ⟪u, n⟫) • u - (⟪u, v⟫ / ⟪u, n⟫) • n + (⟪n, v⟫ / ⟪u, n⟫ ^ 2) • n := by
  simp only [projAdjOp_apply, projOp_apply, inner_sub_left, real_inner_smul_left,
    inner_self_one hu, real_inner_comm n v, real_inner_comm u v]
  match_scalars <;> ring

/-- **Paper `lem:phit_differential` (part 6 of 6)**, used for the third line of `eq:GcK`. If `n = -s η̂₊ + c u` with `c = ⟪u, n⟫`,
`‖u‖ = 1` (`u = p₊`, `c = cos φ`, `s = sin φ`), then
`Π* Π = Id - u⊗u + (s/c)² η̂₊⊗η̂₊`. -/
theorem projAdjOp_projOp_eq {u e : E} {s c : ℝ} (hu : ‖u‖ = 1) (hc : c ≠ 0) (huc : ⟪u, n⟫ = c)
    (hne : n = -(s • e) + c • u) (v : E) :
    projAdjOp n u (projOp n u v) = v - ⟪u, v⟫ • u + ((s / c) ^ 2 * ⟪e, v⟫) • e := by
  rw [projAdjOp_projOp_apply hu, huc, hne]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
  match_scalars <;> field_simp <;> ring

end GcK

/-! ## The map `𝐊` -/

/-- **Paper `eq:GcK`**: `𝐊(B̃) = 𝓡 B̃ 𝓡 + 2κ cos φ Π(q₊,p₊)* (Id - n⊗n) Π(q₊,p) 𝓡`,
with `cos φ = -⟪p, n⟫` and `p₊ = 𝓡 p`. -/
def Kop (κ : ℝ) (n p : E) (B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  reflOp n ∘ₗ B ∘ₗ reflOp n +
    (2 * κ * (-⟪p, n⟫)) • (projAdjOp n (reflOp n p) ∘ₗ perpOp n ∘ₗ projOp n p ∘ₗ reflOp n)

section Kmap

variable {n p : E}

/-- **Paper `eq:GcK`** (second equality): `𝐊(B̃) = 𝓡 B̃ 𝓡 + 2κ cos φ Π(q₊,p₊)* Π(q₊,p₊)`. -/
theorem Kop_eq (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ : ℝ) (B : E →ₗ[ℝ] E) :
    Kop κ n p B = reflOp n ∘ₗ B ∘ₗ reflOp n +
      (2 * κ * (-⟪p, n⟫)) • (projAdjOp n (reflOp n p) ∘ₗ projOp n (reflOp n p)) := by
  have hpn' : ⟪reflOp n p, n⟫ ≠ 0 := by rw [inner_reflOp_normal hn]; exact neg_ne_zero.2 hpn
  have h : perpOp n ∘ₗ projOp n p ∘ₗ reflOp n = projOp n (reflOp n p) := by
    rw [projOp_comp_reflOp hn, ← LinearMap.comp_assoc, perpOp_comp_reflOp hn,
      perpOp_comp_projOp hpn']
  rw [Kop, h]

/-- **Paper `eq:GcK`** (third equality), with `n = -sin φ η̂₊ + cos φ p₊` (`n_coord`):
`𝐊(B̃) = 𝓡 B̃ 𝓡 + 2κ cos φ [Id - p₊⊗p₊ + tan²φ η̂₊⊗η̂₊]`. -/
theorem Kop_eq' (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) {e : E} {s : ℝ}
    (hne : n = -(s • e) + (-⟪p, n⟫) • reflOp n p) (κ : ℝ) (B : E →ₗ[ℝ] E) (v : E) :
    Kop κ n p B v = reflOp n (B (reflOp n v)) +
      (2 * κ * (-⟪p, n⟫)) • (v - ⟪reflOp n p, v⟫ • reflOp n p +
        ((s / (-⟪p, n⟫)) ^ 2 * ⟪e, v⟫) • e) := by
  rw [Kop_eq hn hpn]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [projAdjOp_projOp_eq (by rw [norm_reflOp hn, hp]) (neg_ne_zero.2 hpn)
    (inner_reflOp_normal hn p) hne]

/-- **Paper `eq:bound`** (identity in the proof of part `𝐊`):
`⟪v, 𝐊(B̃) v⟫ = ⟪𝓡 v, B̃ 𝓡 v⟫ + 2κ cos φ ‖Π(q₊,p₊) v‖²` (for every `v`). -/
theorem inner_Kop (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ : ℝ) (B : E →ₗ[ℝ] E) (v : E) :
    ⟪v, Kop κ n p B v⟫ = ⟪reflOp n v, B (reflOp n v)⟫ +
      2 * κ * (-⟪p, n⟫) * ‖projOp n (reflOp n p) v‖ ^ 2 := by
  rw [Kop_eq hn hpn]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_add_right,
    real_inner_smul_right]
  rw [← inner_reflOp_left, real_inner_comm (projAdjOp _ _ _) v, inner_projAdjOp_left,
    real_inner_self_eq_norm_sq]

/-- **Paper `eq:bound`** (part `𝐊`). If `cos φ = -⟪p,n⟫ > 0`, `κ ≥ 0` and `B̃ ≥ b Id` on `p^⊥`,
then `𝐊(B̃) ≥ (b + 2κ cos φ) Id` on `p₊^⊥`. In particular (`b = 0`) `𝐊` maps matrices
positive on `p^⊥` to matrices positive on `p₊^⊥`. -/
theorem Kop_bound (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ < 0) {κ b : ℝ} (hκ : 0 ≤ κ) {B : E →ₗ[ℝ] E}
    (hB : ∀ w, ⟪w, p⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) (v : E) (hv : ⟪v, reflOp n p⟫ = 0) :
    (b + 2 * κ * (-⟪p, n⟫)) * ‖v‖ ^ 2 ≤ ⟪v, Kop κ n p B v⟫ := by
  rw [inner_Kop hn hpn.ne]
  have h1 := hB (reflOp n v) (by rw [← inner_reflOp_reflOp hn, reflOp_reflOp hn]; exact hv)
  rw [norm_reflOp hn] at h1
  have h2 : ‖v‖ ^ 2 ≤ ‖projOp n (reflOp n p) v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_projOp hv) 2
  have hc : 0 ≤ 2 * κ * (-⟪p, n⟫) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

/-- **Paper `eq:B-evol`** (part of the proof): if `B̃ p = 0` then `𝐊(B̃) p₊ = 0`. -/
theorem Kop_apply_pout (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ : ℝ) {B : E →ₗ[ℝ] E}
    (hBp : B p = 0) : Kop κ n p B (reflOp n p) = 0 := by
  have hpn' : ⟪reflOp n p, n⟫ ≠ 0 := by rw [inner_reflOp_normal hn]; exact neg_ne_zero.2 hpn
  rw [Kop_eq hn hpn]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [reflOp_reflOp hn, hBp, map_zero, projOp_self hpn', map_zero, smul_zero, add_zero]

end Kmap

/-! ## The tangent map across one collision (`lem:aa`) -/

/-- **Paper `lem:aa`** The velocity part of the differential across one collision
(`eq:deriv_flow-2`): `δp(t) = 𝓡 δp + 2 cos φ Π(q₊,p₊)* 𝓚(q₊) δq₊`, with `δq₊ = Π(q₊,p)(δq + τ δp)` (`eq:collder`),
`cos φ = -⟪p, n⟫`, `p₊ = 𝓡 p`. -/
def dpOne (κ : ℝ) (n p : E) (τ : ℝ) (δ : E × E) : E :=
  reflOp n δ.2 +
    (2 * (-⟪p, n⟫)) • projAdjOp n (reflOp n p) (curvOp κ n (projOp n p (δ.1 + τ • δ.2)))

/-- **Paper `lem:aa`** (the linear map `δ ↦ (δq(t), δp(t))` of `eq:deriv_flow-2`; that it is the
differential of the flow is `Hit.fderiv_flowOne`):
`δq(t) = 𝓡(δq + τδp) + (t - τ) δp(t)`, `δp(t) = dpOne κ n p τ δ`. -/
def dPhiOne (κ : ℝ) (n p : E) (τ t : ℝ) (δ : E × E) : E × E :=
  (reflOp n (δ.1 + τ • δ.2) + (t - τ) • dpOne κ n p τ δ, dpOne κ n p τ δ)

section TangentMap

variable {n p : E}

/-- `Π(q₊,p₊)* 𝓚(q₊) Π(q₊,p) u = κ Π(q₊,p₊)* Π(q₊,p₊) 𝓡 u` (proof of `lem:phit_differential`). -/
lemma projAdjOp_curvOp_projOp (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ : ℝ) (u : E) :
    projAdjOp n (reflOp n p) (curvOp κ n (projOp n p u)) =
      κ • projAdjOp n (reflOp n p) (projOp n (reflOp n p) (reflOp n u)) := by
  have hpn' : ⟪reflOp n p, n⟫ ≠ 0 := by rw [inner_reflOp_normal hn]; exact neg_ne_zero.2 hpn
  have h : perpOp n (projOp n p u) = projOp n (reflOp n p) (reflOp n u) := by
    have := congrArg (fun f : E →ₗ[ℝ] E => f (reflOp n u))
      (show perpOp n ∘ₗ projOp n p ∘ₗ reflOp n = projOp n (reflOp n p) by
        rw [projOp_comp_reflOp hn, ← LinearMap.comp_assoc, perpOp_comp_reflOp hn,
          perpOp_comp_projOp hpn'])
    simpa only [LinearMap.comp_apply, reflOp_reflOp hn] using this
  rw [← h, ← map_smul]
  rfl

/-- The differential across one collision maps `V(q,p)` into `V(q(t),p₊)`; see `dPhiOne_image_contactV`. -/
theorem dPhiOne_contact (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ t : ℝ) {δ : E × E}
    (h1 : ⟪δ.1, p⟫ = 0) (h2 : ⟪δ.2, p⟫ = 0) :
    ⟪(dPhiOne κ n p τ t δ).1, reflOp n p⟫ = 0 ∧ ⟪(dPhiOne κ n p τ t δ).2, reflOp n p⟫ = 0 := by
  have hpn' : ⟪reflOp n p, n⟫ ≠ 0 := by rw [inner_reflOp_normal hn]; exact neg_ne_zero.2 hpn
  have hv : ⟪dpOne κ n p τ δ, reflOp n p⟫ = 0 := by
    rw [dpOne, inner_add_left, inner_reflOp_reflOp hn, h2, real_inner_smul_left,
      inner_projAdjOp_left, projOp_self hpn', inner_zero_right, mul_zero, add_zero]
  refine ⟨?_, hv⟩
  rw [dPhiOne, inner_add_left, inner_reflOp_reflOp hn, real_inner_smul_left, hv,
    inner_add_left, real_inner_smul_left, h1, h2]
  ring

/-- The set `V(q,p) = {(δq,δp) : ⟪δq,p⟫ = 0, ⟪δp,p⟫ = 0}` of Paper `eq:contact`; it depends only on `p`. -/
def contactV (p : E) : Set (E × E) := {δ | ⟪δ.1, p⟫ = 0 ∧ ⟪δ.2, p⟫ = 0}

/-- **Paper `eq:contact`** (partial: one collision, linear algebra). The differential across one
collision maps `V(q,p)` onto `V(q(t),p₊)`. -/
theorem dPhiOne_image_contactV (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ ≠ 0) (κ τ t : ℝ) :
    dPhiOne κ n p τ t '' contactV p = contactV (reflOp n p) := by
  have hpn' : ⟪reflOp n p, n⟫ ≠ 0 := by rw [inner_reflOp_normal hn]; exact neg_ne_zero.2 hpn
  refine Set.Subset.antisymm ?_ fun δ' hδ' => ?_
  · rintro _ ⟨δ, hδ, rfl⟩
    exact dPhiOne_contact hn hpn κ τ t hδ.1 hδ.2
  obtain ⟨h1, h2⟩ := hδ'
  obtain ⟨w, hw⟩ : ∃ w, w = reflOp n (δ'.1 - (t - τ) • δ'.2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (2 * (-⟪p, n⟫)) • projAdjOp n (reflOp n p)
      (curvOp κ n (projOp n p w)) := ⟨_, rfl⟩
  have hwp : ⟪w, p⟫ = 0 := by
    rw [hw, inner_reflOp_left, inner_sub_left, real_inner_smul_left, h1, h2, mul_zero, sub_zero]
  have hap : ⟪a, reflOp n p⟫ = 0 := by
    rw [ha, real_inner_smul_left, inner_projAdjOp_left, projOp_self hpn', inner_zero_right, mul_zero]
  have h3 : ⟪reflOp n (δ'.2 - a), p⟫ = 0 := by
    rw [inner_reflOp_left, inner_sub_left, h2, hap, sub_zero]
  refine ⟨(w - τ • reflOp n (δ'.2 - a), reflOp n (δ'.2 - a)), ⟨?_, h3⟩, ?_⟩
  · show ⟪w - τ • reflOp n (δ'.2 - a), p⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, hwp, h3, mul_zero, sub_zero]
  have e2 : dpOne κ n p τ (w - τ • reflOp n (δ'.2 - a), reflOp n (δ'.2 - a)) = δ'.2 := by
    simp only [dpOne, sub_add_cancel]
    rw [← ha, reflOp_reflOp hn, sub_add_cancel]
  refine Prod.ext ?_ ?_
  · simp only [dPhiOne, sub_add_cancel]
    rw [e2, hw, reflOp_reflOp hn, sub_add_cancel]
  · exact e2

/-- **Paper `lem:phit_differential` (part 2 of 6)** `n = -sin φ η̂₊ + cos φ p₊`, where `η̂₊ = 𝓡 η̂` and
`n = sin φ η̂ - cos φ p` (i.e. `η = n - ⟪n,p⟫p = sin φ η̂`, see `eq:eta-piu`). -/
lemma n_coord (hn : ‖n‖ = 1) {e : E} {s c : ℝ} (hne : n = s • e - c • p) :
    n = -(s • reflOp n e) + c • reflOp n p := by
  have h := congrArg (reflOp n) hne
  rw [reflOp_normal hn, map_sub, map_smul, map_smul] at h
  calc n = -(-n) := (neg_neg n).symm
    _ = -(s • reflOp n e - c • reflOp n p) := by rw [h]
    _ = _ := by abel

/-- **Paper `eq:eta-piu`**, **Paper `lem:phit_differential` (part 1 of 6)** In the setting of `n_coord`, `η₊ = n - ⟪n,p₊⟫p₊ = -sin φ η̂₊`, and
`η̂₊ = 𝓡 η̂` is a unit vector orthogonal to `p₊`; moreover `sin²φ + cos²φ = 1`. -/
lemma eta_plus (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) {e : E} {s : ℝ} (he : ‖e‖ = 1)
    (hep : ⟪e, p⟫ = 0) (hne : n = s • e - (-⟪p, n⟫) • p) :
    n - ⟪n, reflOp n p⟫ • reflOp n p = -(s • reflOp n e) ∧ ‖reflOp n e‖ = 1 ∧
      ⟪reflOp n e, reflOp n p⟫ = 0 ∧ s ^ 2 + ⟪p, n⟫ ^ 2 = 1 := by
  refine ⟨?_, by rw [norm_reflOp hn, he], by rw [inner_reflOp_reflOp hn, hep], ?_⟩
  · rw [real_inner_comm, inner_reflOp_normal hn, sub_eq_iff_eq_add]
    exact n_coord hn hne
  · have h1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
    have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    set c := ⟪p, n⟫
    have : ⟪n, n⟫ = s ^ 2 + c ^ 2 := by
      conv_lhs => rw [hne]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hee, hpp, hep, real_inner_comm e p]
      ring
    linarith

/-- Remark, not used in the proofs. Existence of `η̂` when `φ ≠ 0` (Paper: `η̂ = η / sin φ`, `sin φ = ‖η‖`). -/
lemma exists_etaHat (hp : ‖p‖ = 1) (h0 : n + (-⟪p, n⟫) • p ≠ 0) :
    ∃ (e : E) (s : ℝ), 0 < s ∧ ‖e‖ = 1 ∧ ⟪e, p⟫ = 0 ∧ n = s • e - (-⟪p, n⟫) • p := by
  have hs : 0 < ‖n + (-⟪p, n⟫) • p‖ := norm_pos_iff.2 h0
  refine ⟨‖n + (-⟪p, n⟫) • p‖⁻¹ • (n + (-⟪p, n⟫) • p), ‖n + (-⟪p, n⟫) • p‖, hs, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
  · have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hpp, real_inner_comm]
    ring
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel

/-- Remark, not used in the proofs. The differential in the adapted coordinates: the anisotropy described after Paper
`lem:phit_differential`, as a consequence of `lem:aa`. Let `n = sin φ η̂ - cos φ p` with
`η̂` a unit vector orthogonal to `p` (if `φ = 0`, `η̂` is any such vector), `cos φ = -⟪p,n⟫ > 0`,
`η̂₊ = 𝓡 η̂`, `p₊ = 𝓡 p`. If `δq = a η̂ + b`, `δp = α η̂ + β` with `b, β ⊥ n, p`, then the
differential `dPhiOne` of `lem:aa` gives `δq(t) = a₊ η̂₊ + b₊`, `δp(t) = α₊ η̂₊ + β₊` with the
coefficients written below. -/
theorem phit_differential (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ < 0) {e : E} {s : ℝ}
    (he : ‖e‖ = 1) (hep : ⟪e, p⟫ = 0) (hne : n = s • e - (-⟪p, n⟫) • p)
    (κ τ t a α : ℝ) {b β : E} (hbn : ⟪b, n⟫ = 0) (hbp : ⟪b, p⟫ = 0) (hβn : ⟪β, n⟫ = 0)
    (hβp : ⟪β, p⟫ = 0) :
    dPhiOne κ n p τ t (a • e + b, α • e + β) =
      ((a + t * α + (t - τ) * (2 * κ * (a + τ * α) / (-⟪p, n⟫))) • reflOp n e +
          ((b + t • β) + ((t - τ) * (2 * κ * (-⟪p, n⟫))) • (b + τ • β)),
        (α + 2 * κ * (a + τ * α) / (-⟪p, n⟫)) • reflOp n e +
          (β + (2 * κ * (-⟪p, n⟫)) • (b + τ • β))) := by
  set c := -⟪p, n⟫ with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  obtain ⟨-, he', hep', hsc⟩ := eta_plus hn hp he hep hne
  have hsc' : s ^ 2 + c ^ 2 = 1 := by rw [hc_def, neg_sq]; exact hsc
  set e' := reflOp n e
  set p' := reflOp n p
  have hnc : n = -(s • e') + c • p' := n_coord hn hne
  have hp' : ‖p'‖ = 1 := by rw [norm_reflOp hn, hp]
  have hp'n : ⟪p', n⟫ = c := by rw [inner_reflOp_normal hn]
  -- `Π₊* Π₊ (x η̂₊ + y) = x / cos²φ η̂₊ + y` for `y ⊥ n, p₊` (from `projAdjOp_projOp_eq`)
  have hA : ∀ (x : ℝ) (y : E), ⟪y, n⟫ = 0 → ⟪y, p'⟫ = 0 →
      projAdjOp n p' (projOp n p' (x • e' + y)) = (x / c ^ 2) • e' + y := by
    intro x y hyn hyp
    have hsy : s * ⟪e', y⟫ = 0 := by
      have : ⟪n, y⟫ = 0 := by rw [real_inner_comm]; exact hyn
      rw [hnc, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm y p', hyp] at this
      linarith
    have he'e' : ⟪e', e'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he', one_pow]
    rw [projAdjOp_projOp_eq hp' hc.ne' hp'n hnc]
    simp only [inner_add_right, real_inner_smul_right, he'e', real_inner_comm e' p', hep',
      real_inner_comm y p', hyp]
    have h2 : s ^ 2 * ⟪e', y⟫ = 0 := by rw [sq, mul_assoc, hsy, mul_zero]
    match_scalars
    · field_simp
      linear_combination h2 + x * hsc'
    · ring
    · ring
  have hRb : reflOp n b = b := reflOp_of_perp hbn
  have hRβ : reflOp n β = β := reflOp_of_perp hβn
  have hy1 : ⟪b + τ • β, n⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, hbn, hβn]; ring
  have hy2 : ⟪b + τ • β, p'⟫ = 0 := by
    rw [← inner_reflOp_reflOp hn, map_add, map_smul, hRb, hRβ, reflOp_reflOp hn, inner_add_left,
      real_inner_smul_left, hbp, hβp]; ring
  have hRq : reflOp n ((a • e + b) + τ • (α • e + β)) = (a + τ * α) • e' + (b + τ • β) := by
    rw [map_add, map_add, map_smul, map_smul, map_add, map_smul, hRb, hRβ]; module
  have hdp : dpOne κ n p τ (a • e + b, α • e + β) =
      (α + 2 * κ * (a + τ * α) / c) • e' + (β + (2 * κ * c) • (b + τ • β)) := by
    rw [dpOne, projAdjOp_curvOp_projOp hn hpn.ne, hRq, hA _ _ hy1 hy2, map_add, map_smul, hRβ]
    match_scalars <;> field_simp <;> ring
  rw [dPhiOne, hdp, hRq]
  ext
  · simp only
    match_scalars <;> field_simp <;> ring
  · rfl

end TangentMap

/-! ## Evolution of Lagrangian subspaces (`eq:B-evol`) -/

/-- **Paper `eq:GcK`** `𝐔_t(B) = (Id + tB)⁻¹ B` (`Ring.inverse`: the inverse if it exists). -/
def Uop (t : ℝ) (B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := Ring.inverse (1 + t • B) * B

section Lagr

variable {n p : E}

private lemma one_add_smul_apply (t : ℝ) (B : E →ₗ[ℝ] E) (w : E) :
    (1 + t • B) w = w + t • B w := rfl

/-- `𝐔_t(B)(w + tBw) = Bw`. -/
lemma Uop_apply_add {t : ℝ} {B : E →ₗ[ℝ] E} (h : IsUnit (1 + t • B)) (w : E) :
    Uop t B (w + t • B w) = B w := by
  have hc : B * (1 + t • B) = (1 + t • B) * B := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  rw [← one_add_smul_apply, Uop, ← mul_apply_eq_comp, mul_assoc, hc, ← mul_assoc,
    Ring.inverse_mul_cancel _ h, one_mul]

/-- `𝐔_t(B) p = 0` if `B p = 0` (proof of `eq:B-evol`). -/
lemma Uop_apply_of_eq_zero {t : ℝ} {B : E →ₗ[ℝ] E} {v : E} (hv : B v = 0) : Uop t B v = 0 := by
  rw [Uop, mul_apply_eq_comp, hv, map_zero]

/-- If `B ≥ 0` and `t ≥ 0`, `Id + tB` is invertible (finite dimension). -/
lemma isUnit_one_add_smul [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 ≤ t) {B : E →ₗ[ℝ] E}
    (hB : ∀ w, 0 ≤ ⟪w, B w⟫) : IsUnit (1 + t • B) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  rw [one_add_smul_apply] at hw
  have h : ⟪w, w + t • B w⟫ = 0 := by rw [hw, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have : ‖w‖ ^ 2 = 0 := by nlinarith [hB w, mul_nonneg ht (hB w), sq_nonneg ‖w‖]
  simpa using this

/-- **Paper `eq:bound`** (positivity of `𝐔_t`, on the whole space; the bounds for `𝐔_t` are
`U_bound` in `Lagrangian.lean`). -/
lemma Uop_nonneg {t : ℝ} (ht : 0 ≤ t) {B : E →ₗ[ℝ] E} (h : IsUnit (1 + t • B))
    (hB : ∀ w, 0 ≤ ⟪w, B w⟫) (u : E) : 0 ≤ ⟪u, Uop t B u⟫ := by
  set w := Ring.inverse (1 + t • B) u
  have hu : u = w + t • B w := by
    rw [← one_add_smul_apply, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h,
      one_apply_eq_self]
  rw [hu, Uop_apply_add h, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [hB w, mul_nonneg ht (sq_nonneg ‖B w‖)]

/-- `𝐊` preserves positivity on the whole space (used for `eq:B-evol`). -/
lemma Kop_nonneg (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ < 0) {κ : ℝ} (hκ : 0 ≤ κ) {B : E →ₗ[ℝ] E}
    (hB : ∀ w, 0 ≤ ⟪w, B w⟫) (v : E) : 0 ≤ ⟪v, Kop κ n p B v⟫ := by
  rw [inner_Kop hn hpn.ne]
  have hc : 0 ≤ 2 * κ * (-⟪p, n⟫) := by nlinarith
  nlinarith [hB (reflOp n v), mul_nonneg hc (sq_nonneg ‖projOp n (reflOp n p) v‖)]

/-- **Paper `eq:B-evol`** (linear algebra). If the tangent vector `(v, Bv)` is transported by the
differential `dPhiOne` of one collision (free flight `τ`, collision, free flight `t - τ`), then
`δp(t) = 𝐔_{t-τ}(𝐊(𝐔_τ(B))) δq(t)`, provided `Id + τB` and `Id + (t-τ)𝐊(𝐔_τ B)` are invertible
(see `B_evol_of_nonneg`). -/
theorem B_evol (hn : ‖n‖ = 1) (κ τ t : ℝ) {B : E →ₗ[ℝ] E} (h1 : IsUnit (1 + τ • B))
    (h2 : IsUnit (1 + (t - τ) • Kop κ n p (Uop τ B))) (v : E) :
    (dPhiOne κ n p τ t (v, B v)).2 =
      Uop (t - τ) (Kop κ n p (Uop τ B)) (dPhiOne κ n p τ t (v, B v)).1 := by
  have hK : dpOne κ n p τ (v, B v) = Kop κ n p (Uop τ B) (reflOp n (v + τ • B v)) := by
    rw [dpOne, Kop]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      reflOp_reflOp hn, Uop_apply_add h1, curvOp, LinearMap.smul_apply, map_smul, smul_smul]
    congr 2
    ring
  simp only [dPhiOne]
  rw [hK, Uop_apply_add h2]

/-- **Paper `eq:B-evol`** with the invertibility hypotheses discharged: `B ≥ 0`, `0 ≤ τ ≤ t`,
`κ ≥ 0`, `cos φ > 0`, finite dimension. -/
theorem B_evol_of_nonneg [FiniteDimensional ℝ E] (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ < 0) {κ τ t : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hτt : τ ≤ t) {B : E →ₗ[ℝ] E} (hB : ∀ w, 0 ≤ ⟪w, B w⟫) (v : E) :
    (dPhiOne κ n p τ t (v, B v)).2 =
      Uop (t - τ) (Kop κ n p (Uop τ B)) (dPhiOne κ n p τ t (v, B v)).1 := by
  have h1 := isUnit_one_add_smul hτ hB
  exact B_evol hn κ τ t h1 (isUnit_one_add_smul (sub_nonneg.2 hτt)
    (Kop_nonneg hn hpn hκ (Uop_nonneg hτ h1 hB))) v

end Lagr

/-! ## Differentiating the flow near one collision (`eq:collder`, `lem:aa`)

For a sphere `S(c,r)` the collision time is explicit: it is the smaller root of
`‖q + τ p - c‖² = r²`, `τ(q,p) = (-⟪q-c,p⟫ - √D) / ‖p‖²` with
`D = ⟪q-c,p⟫² - ‖p‖² (‖q-c‖² - r²)`. The functions below are defined on all of `E × E`
(no constraint `‖p‖ = 1`); the paper differentiates in directions of `V(q,p)`, here any direction is
allowed. -/

/-- The discriminant `D(q,p)` of the collision equation. -/
def colDisc (c : E) (r : ℝ) (y : E × E) : ℝ :=
  ⟪y.1 - c, y.2⟫ ^ 2 - ‖y.2‖ ^ 2 * (‖y.1 - c‖ ^ 2 - r ^ 2)

/-- The collision time `τ(q,p)` with the sphere `S(c,r)`, as the smaller root of the equation in the proof
of Paper `lem:collder-lemma`. -/
def colTime (c : E) (r : ℝ) (y : E × E) : ℝ :=
  (-⟪y.1 - c, y.2⟫ - √(colDisc c r y)) / ‖y.2‖ ^ 2

/-- The collision point `q₋ = q₊ = q + τ(q,p) p`. -/
def colPoint (c : E) (r : ℝ) (y : E × E) : E := y.1 + colTime c r y • y.2

/-- The outer normal `n(q₋) = (q₋ - c)/r` at the collision point. -/
def colNormal (c : E) (r : ℝ) (y : E × E) : E := r⁻¹ • (colPoint c r y - c)

/-- **Paper `eq:coll`** The outgoing velocity `p₊ = p - 2⟪p, n(q₋)⟫ n(q₋)`. -/
def colVel (c : E) (r : ℝ) (y : E × E) : E :=
  y.2 - (2 * ⟪y.2, colNormal c r y⟫) • colNormal c r y

/-- **Paper `eq:q-two`** The state at time `t` after one collision:
`(q₊ + (t - τ(q,p)) p₊, p₊)`. -/
def flowOne (c : E) (r : ℝ) (t : ℝ) (y : E × E) : E × E :=
  (colPoint c r y + (t - colTime c r y) • colVel c r y, colVel c r y)

section Collision

variable {c : E} {r : ℝ}

/-- `colTime` solves the collision equation wherever `D ≥ 0` and `p ≠ 0`. -/
lemma colPoint_on_sphere {y : E × E} (hD : 0 ≤ colDisc c r y) (hp : y.2 ≠ 0) :
    ‖colPoint c r y - c‖ ^ 2 = r ^ 2 := by
  have hP : ‖y.2‖ ^ 2 ≠ 0 := by positivity
  set T := colTime c r y
  have hT : T * ‖y.2‖ ^ 2 = -⟪y.1 - c, y.2⟫ - √(colDisc c r y) := by
    simp only [T, colTime]; field_simp
  have hsq : √(colDisc c r y) ^ 2 = colDisc c r y := Real.sq_sqrt hD
  have e1 : colPoint c r y - c = (y.1 - c) + T • y.2 := by simp only [colPoint, T]; abel
  rw [e1, @norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold colDisc at hsq hT
  have : ‖y.2‖ ^ 2 * (‖y.1 - c‖ ^ 2 + 2 * (T * ⟪y.1 - c, y.2⟫) + T ^ 2 * ‖y.2‖ ^ 2 - r ^ 2) = 0 := by
    linear_combination (T * ‖y.2‖ ^ 2 + ⟪y.1 - c, y.2⟫ -
      √(⟪y.1 - c, y.2⟫ ^ 2 - ‖y.2‖ ^ 2 * (‖y.1 - c‖ ^ 2 - r ^ 2))) * hT + hsq
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hP
  · linarith

lemma differentiableAt_colDisc (y : E × E) : DifferentiableAt ℝ (colDisc c r) y := by
  have h1 : DifferentiableAt ℝ (fun y : E × E => y.1 - c) y := differentiableAt_fst.sub_const c
  have h2 : DifferentiableAt ℝ (fun y : E × E => y.2) y := differentiableAt_snd
  exact ((h1.inner ℝ h2).pow 2).sub ((h2.norm_sq ℝ).mul ((h1.norm_sq ℝ).sub_const _))

lemma differentiableAt_colTime {y : E × E} (hD : 0 < colDisc c r y) (hp : y.2 ≠ 0) :
    DifferentiableAt ℝ (colTime c r) y := by
  have h1 : DifferentiableAt ℝ (fun y : E × E => y.1 - c) y := differentiableAt_fst.sub_const c
  have h2 : DifferentiableAt ℝ (fun y : E × E => y.2) y := differentiableAt_snd
  have hA : DifferentiableAt ℝ (fun y : E × E => -⟪y.1 - c, y.2⟫ - √(colDisc c r y)) y :=
    ((h1.inner ℝ h2).fun_neg).fun_sub ((differentiableAt_colDisc (c := c) (r := r) y).sqrt
      hD.ne')
  have e : colTime c r = fun y : E × E => (-⟪y.1 - c, y.2⟫ - √(colDisc c r y)) * (‖y.2‖ ^ 2)⁻¹ :=
    funext fun y => div_eq_mul_inv _ _
  rw [e]
  exact hA.fun_mul ((h2.norm_sq ℝ).fun_inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hp)))

/-- Derivative of `q₋ = q + τ p` in terms of the derivative of `τ`. -/
private lemma hasFDerivAt_colPoint_aux {y : E × E} (hτ : DifferentiableAt ℝ (colTime c r) y) :
    HasFDerivAt (colPoint c r)
      (ContinuousLinearMap.fst ℝ E E + (colTime c r y • ContinuousLinearMap.snd ℝ E E +
        (fderiv ℝ (colTime c r) y).smulRight y.2)) y :=
  hasFDerivAt_fst.add (hτ.hasFDerivAt.fun_smul hasFDerivAt_snd)

/-- **Paper `eq:tauder`** (general form): differentiating the constraint `‖q₋ - c‖ = r`,
`⟪q₋ - c, δq + τ δp⟫ + ⟨∇τ, δ⟩ ⟪q₋ - c, p⟫ = 0`. -/
lemma fderiv_colTime_constraint {y : E × E} (hD : 0 < colDisc c r y) (hp : y.2 ≠ 0)
    (δ : E × E) :
    ⟪colPoint c r y - c, δ.1 + colTime c r y • δ.2⟫ +
      fderiv ℝ (colTime c r) y δ * ⟪colPoint c r y - c, y.2⟫ = 0 := by
  have hτ := differentiableAt_colTime hD hp
  have hq := (hasFDerivAt_colPoint_aux hτ).sub_const c
  have hg := hq.norm_sq
  -- near `y`, `‖q₋ - c‖² = r²`
  have hev : ∀ᶠ z in nhds y, 0 < colDisc c r z ∧ z.2 ≠ 0 :=
    ((differentiableAt_colDisc y).continuousAt.eventually (lt_mem_nhds hD)).and
      (continuous_snd.continuousAt.eventually_ne hp)
  have hconst : HasFDerivAt (fun z => ‖colPoint c r z - c‖ ^ 2) (0 : E × E →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (r ^ 2) y).congr_of_eventuallyEq
      (hev.mono fun z hz => colPoint_on_sphere hz.1.le hz.2)
  have := congrArg (fun L : E × E →L[ℝ] ℝ => L δ) (hg.unique hconst)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, zero_apply, inner_add_right,
    real_inner_smul_right, nsmul_eq_mul, Nat.cast_ofNat] at this
  rw [inner_add_right, real_inner_smul_right]
  linarith

end Collision

namespace Hit

variable {c : E} {r : ℝ} {x : E × E} (h : Hit c r x)
include h

/-- The discriminant at a collision: `D = (r ⟪p, n⟫)²`. -/
lemma colDisc_eq (hr : 0 < r) : colDisc c r x = (r * ⟪x.2, h.normal⟫) ^ 2 := by
  have e1 : x.1 + h.τ • x.2 - c = (x.1 - c) + h.τ • x.2 := by abel
  have hs := h.on_sphere
  rw [e1] at hs
  have hs2 : ‖(x.1 - c) + h.τ • x.2‖ ^ 2 = r ^ 2 := by rw [hs]
  rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hs2
  have hn : r * ⟪x.2, h.normal⟫ = ⟪x.1 - c, x.2⟫ + h.τ * ‖x.2‖ ^ 2 := by
    rw [normal, point, e1, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [hn, colDisc]
  linear_combination (-‖x.2‖ ^ 2) * hs2

/-- At a non-tangent collision, `D > 0` and `p ≠ 0`. -/
lemma colDisc_pos (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) :
    0 < colDisc c r x ∧ x.2 ≠ 0 := by
  refine ⟨by rw [h.colDisc_eq hr]; have := mul_neg_of_pos_of_neg hr hin; nlinarith, ?_⟩
  rintro h0
  rw [h0, inner_zero_left] at hin
  exact lt_irrefl _ hin

/-- The collision time of a `Hit` is the explicit `colTime` (the incoming
condition selects the smaller root). -/
lemma τ_eq_colTime (hr : 0 < r) (hp : x.2 ≠ 0) : h.τ = colTime c r x := by
  have hP : 0 < ‖x.2‖ ^ 2 := by positivity
  have hn : r * ⟪x.2, h.normal⟫ = ⟪x.1 - c, x.2⟫ + h.τ * ‖x.2‖ ^ 2 := by
    have e1 : x.1 + h.τ • x.2 - c = (x.1 - c) + h.τ • x.2 := by abel
    rw [normal, point, e1, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  have hneg : r * ⟪x.2, h.normal⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le h.inner_normal_nonpos
  rw [colTime, h.colDisc_eq hr, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg, hn]
  field_simp
  ring

lemma point_eq (hr : 0 < r) (hp : x.2 ≠ 0) : h.point = colPoint c r x := by
  rw [point, colPoint, h.τ_eq_colTime hr hp]

lemma normal_eq (hr : 0 < r) (hp : x.2 ≠ 0) : h.normal = colNormal c r x := by
  rw [normal, colNormal, h.point_eq hr hp]

lemma pout_eq (hr : 0 < r) (hp : x.2 ≠ 0) : h.pout = colVel c r x := by
  rw [pout, colVel, h.normal_eq hr hp]

/-- `Hit.state` (`eq:flow-one-coll`) is `flowOne`. -/
lemma state_eq_flowOne (hr : 0 < r) (hp : x.2 ≠ 0) (t : ℝ) : h.state t = flowOne c r t x := by
  rw [state, flowOne, h.point_eq hr hp, h.pout_eq hr hp, h.τ_eq_colTime hr hp]

/-- **Paper `eq:tauder`** At a non-tangent collision `τ` is differentiable and
`∇τ · (δq, δp) = -⟪n, δq + τ δp⟫ / ⟪p, n⟫`. -/
theorem fderiv_colTime (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) :
    DifferentiableAt ℝ (colTime c r) x ∧ ∀ δ : E × E,
      fderiv ℝ (colTime c r) x δ = -⟪h.normal, δ.1 + h.τ • δ.2⟫ / ⟪x.2, h.normal⟫ := by
  obtain ⟨hD, hp⟩ := h.colDisc_pos hr hin
  refine ⟨differentiableAt_colTime hD hp, fun δ => ?_⟩
  have key := fderiv_colTime_constraint hD hp δ
  rw [← h.τ_eq_colTime hr hp, ← h.point_eq hr hp] at key
  have hpn : ⟪x.2, h.normal⟫ ≠ 0 := hin.ne
  rw [eq_div_iff hpn]
  simp only [normal, real_inner_smul_left, real_inner_smul_right] at key ⊢
  rw [real_inner_comm (h.point - c) x.2]
  linear_combination r⁻¹ * key

private lemma fderiv_colTime_apply (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) (δ : E × E) :
    fderiv ℝ (colTime c r) x δ = -⟪δ.1 + h.τ • δ.2, h.normal⟫ / ⟪x.2, h.normal⟫ := by
  rw [(h.fderiv_colTime hr hin).2, real_inner_comm]

private lemma hasFDerivAt_colPoint (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) :
    ∃ L : E × E →L[ℝ] E, HasFDerivAt (colPoint c r) L x ∧
      ∀ δ, L δ = projOp h.normal x.2 (δ.1 + h.τ • δ.2) := by
  obtain ⟨hD, hp⟩ := h.colDisc_pos hr hin
  refine ⟨_, hasFDerivAt_colPoint_aux (differentiableAt_colTime hD hp), fun δ => ?_⟩
  simp only [add_apply, ContinuousLinearMap.coe_fst',
    smul_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, projOp_apply]
  rw [h.fderiv_colTime_apply hr hin, ← h.τ_eq_colTime hr hp, neg_div, neg_smul, sub_eq_add_neg,
    add_assoc]

/-- **Paper `lem:collder-lemma` (part 1 of 2)**, first line of **Paper `eq:collder`**: `δq₊ = δq₋ = Π(q₊,p)(δq + τ δp)`, as the derivative of the
collision point `q₋(q,p) = q + τ(q,p) p` (non-tangent collision with a sphere). -/
theorem fderiv_colPoint (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) :
    DifferentiableAt ℝ (colPoint c r) x ∧ ∀ δ : E × E,
      fderiv ℝ (colPoint c r) x δ = projOp h.normal x.2 (δ.1 + h.τ • δ.2) := by
  obtain ⟨L, hL, hLδ⟩ := h.hasFDerivAt_colPoint hr hin
  exact ⟨hL.differentiableAt, fun δ => by rw [hL.fderiv, hLδ]⟩

private lemma hasFDerivAt_colVel (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) :
    ∃ L : E × E →L[ℝ] E, HasFDerivAt (colVel c r) L x ∧
      ∀ δ, L δ = δ.2 - (2 * ⟪δ.2, h.normal⟫) • h.normal -
        (2 * ⟪x.2, h.normal⟫) • projAdjOp h.normal h.pout
          (curvOp r⁻¹ h.normal (projOp h.normal x.2 (δ.1 + h.τ • δ.2))) := by
  obtain ⟨-, hp⟩ := h.colDisc_pos hr hin
  obtain ⟨Lq, hLq, hLqδ⟩ := h.hasFDerivAt_colPoint hr hin
  have hN : HasFDerivAt (colNormal c r) (r⁻¹ • Lq) x := (hLq.sub_const c).const_smul r⁻¹
  have hI := (hasFDerivAt_snd (p := x)).inner ℝ hN
  have hV := (hasFDerivAt_snd (p := x)).sub ((hI.const_mul 2).fun_smul hN)
  refine ⟨_, hV, fun δ => ?_⟩
  have hn1 : ‖h.normal‖ = 1 := h.norm_normal hr
  have hpn : ⟪x.2, h.normal⟫ ≠ 0 := hin.ne
  have hnn : colNormal c r x = h.normal := (h.normal_eq hr hp).symm
  simp only [sub_apply, ContinuousLinearMap.coe_snd',
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, hLqδ, hnn]
  set d := projOp h.normal x.2 (δ.1 + h.τ • δ.2) with hd
  have hdn : ⟪d, h.normal⟫ = 0 := inner_projOp_normal hpn _
  have hp1 : h.pout = reflOp h.normal x.2 := rfl
  rw [hp1]
  simp only [projAdjOp_apply, curvOp_apply, real_inner_smul_left,
    inner_sub_left, real_inner_comm h.normal d, reflOp_apply,
    inner_sub_right, real_inner_smul_right, real_inner_comm x.2 d, real_inner_comm x.2 h.normal]
  have hnn1 : ⟪h.normal, h.normal⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
  have hr0 : r ≠ 0 := hr.ne'
  rw [real_inner_comm d h.normal, hdn, hnn1]
  have hpn2 : ⟪x.2, h.normal⟫ - 2 * ⟪x.2, h.normal⟫ = -⟪x.2, h.normal⟫ := by ring
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
  match_scalars
  · ring
  · ring
  · simp only [mul_zero, neg_zero, sub_zero, zero_mul, sub_self, hpn2]
    field_simp
    linear_combination (-2 * ⟪x.2, d⟫ - 2 * r * ⟪δ.2, h.normal⟫) * hrr

/-- **Paper `lem:collder-lemma` (part 2 of 2)**, second line of **Paper `eq:collder`**: `δp₊ = δp - 2⟪δp,n⟫n - 2⟪p,n⟫ Π(q₊,p₊)* 𝓚(q₊) δq₋`,
with `𝓚 = r⁻¹(Id - n⊗n)`, as the derivative of the outgoing velocity `p₊(q,p)`. -/
theorem fderiv_colVel (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) :
    DifferentiableAt ℝ (colVel c r) x ∧ ∀ δ : E × E,
      fderiv ℝ (colVel c r) x δ = δ.2 - (2 * ⟪δ.2, h.normal⟫) • h.normal -
        (2 * ⟪x.2, h.normal⟫) • projAdjOp h.normal h.pout
          (curvOp r⁻¹ h.normal (projOp h.normal x.2 (δ.1 + h.τ • δ.2))) := by
  obtain ⟨L, hL, hLδ⟩ := h.hasFDerivAt_colVel hr hin
  exact ⟨hL.differentiableAt, fun δ => by rw [hL.fderiv, hLδ]⟩

/-- The derivative of `p₊` is the velocity part `dpOne` of the tangent map (with `κ = r⁻¹`). -/
lemma fderiv_colVel_eq_dpOne (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) (δ : E × E) :
    fderiv ℝ (colVel c r) x δ = dpOne r⁻¹ h.normal x.2 h.τ δ := by
  rw [(h.fderiv_colVel hr hin).2, dpOne, reflOp_apply h.normal δ.2,
    show h.pout = reflOp h.normal x.2 from rfl]
  module

/-- **Paper `lem:aa`** (`eq:deriv_flow-2`): for a non-tangent collision with the sphere `S(c,r)`
(`κ = r⁻¹`), the state after one collision `flowOne c r t` is differentiable at `x` and its
differential is `dPhiOne`:
`δq(t) = 𝓡(δq + τδp) + (t - τ) δp(t)`, `δp(t) = 𝓡 δp + 2 cos φ Π(q₊,p₊)* 𝓚(q₊) δq₊`. -/
theorem fderiv_flowOne (hr : 0 < r) (hin : ⟪x.2, h.normal⟫ < 0) (t : ℝ) :
    DifferentiableAt ℝ (flowOne c r t) x ∧ ∀ δ : E × E,
      fderiv ℝ (flowOne c r t) x δ = dPhiOne r⁻¹ h.normal x.2 h.τ t δ := by
  obtain ⟨hD, hp⟩ := h.colDisc_pos hr hin
  obtain ⟨Lq, hLq, hLqδ⟩ := h.hasFDerivAt_colPoint hr hin
  obtain ⟨Lv, hLv, hLvδ⟩ := h.hasFDerivAt_colVel hr hin
  have hτ := (differentiableAt_colTime hD hp).hasFDerivAt
  have hF := (hLq.add (((hτ.const_sub t)).fun_smul hLv)).prodMk hLv
  have hF' : HasFDerivAt (flowOne c r t) _ x := hF
  refine ⟨hF'.differentiableAt, fun δ => ?_⟩
  rw [hF'.fderiv]
  have hn1 : ‖h.normal‖ = 1 := h.norm_normal hr
  have hpn : ⟪x.2, h.normal⟫ ≠ 0 := hin.ne
  have hv : Lv δ = dpOne r⁻¹ h.normal x.2 h.τ δ := by
    rw [← h.fderiv_colVel_eq_dpOne hr hin, hLv.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    neg_apply, hLqδ, hv, dPhiOne]
  rw [← h.τ_eq_colTime hr hp, ← h.pout_eq hr hp, h.fderiv_colTime_apply hr hin]
  congr 1
  have hp1 : h.pout = reflOp h.normal x.2 := rfl
  rw [hp1]
  simp only [projOp_apply, reflOp_apply]
  match_scalars <;> field_simp
  ring

end Hit

end Billiard3D
