module

public import Billiard3D.Steps.ImageStep
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The image of a standard pair (Paper `sec:graph`)

Setting and notation as in `ImageStep.lean`: `ℓ` is a generalized standard pair, `t` an admissible
step, `Ds = D_*`, and `h : T.StarStep P ℓ t i z Ds` collects the hypotheses of the section.

* `Table.Fu`, `Table.Fs`: the maps `𝓕^u_G`, `𝓕^s_G` in the chart based at `ξ₀ ∈ D_*` (the paper's `ξ̄`),
  with a rotation `R` such that `R e₃ = p(t,ξ₀)`; such an `R` exists (`exists_rot`).
* `Table.expansion`: Paper `lem:expansion` and `eq:proj`.
* `Table.Ups`: the inverse `Υ` of `𝓕^u_G` on `D_1 = 𝓕^u_G(D_*)`.
* `Table.imGraph`: the new graph `(D_1, G_1)`, `G_1 = 𝓕^s_G ∘ Υ`, with centre `q(t,ξ₀)`, rotation `R`.
* `Table.image_graph`: its properties (the paragraph after Paper `lem:expansion`).
* `Table.imPair`: the new graph with the density `ρ_1 = ρ∘Υ |det DΥ|`.
* `Table.image_sp`: Paper `eq:immage_sp`, `eq:density1`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

section Step

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2}

/-! ## The maps `𝓕^u_G`, `𝓕^s_G`, and the new graph -/

section Defs

variable (T : Table) (W : StdGraph) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ : E2) (Ds : Set E2)

/-- `𝓕^u_G(ξ)`: the first two coordinates of `R⁻¹(q(t,ξ) - q(t,ξ₀))`. -/
def Fu (ξ : E2) : E2 := projE (R.symm (T.imPos W t ξ - T.imPos W t ξ₀))

/-- `𝓕^s_G(ξ)`: the third coordinate of `R⁻¹(q(t,ξ) - q(t,ξ₀))`. -/
def Fs (ξ : E2) : ℝ := (R.symm (T.imPos W t ξ - T.imPos W t ξ₀)) 2

/-- `Υ : D_1 → D_*`, the inverse of `𝓕^u_G` on `D_1 = 𝓕^u_G(D_*)`. -/
def Ups : E2 → E2 := Function.invFunOn (T.Fu W t R ξ₀) Ds

/-- The new graph: `D_1 = 𝓕^u_G(D_*)`, `G_1 = 𝓕^s_G ∘ Υ`, with centre `q_{G_1} = q(t,ξ₀)` and
rotation `R_{G_1} = R`. -/
def imGraph : StdGraph where
  D := T.Fu W t R ξ₀ '' Ds
  G := fun ζ => T.Fs W t R ξ₀ (T.Ups W t R ξ₀ Ds ζ)
  center := T.imPos W t ξ₀
  rot := R

/-- The image of a pair: the new graph with the density `ρ_1 = ρ∘Υ |det DΥ|` (Paper `eq:density1`).
Its mass is `μ_ℓ(𝔾(D_*))`. -/
def imPair (ℓ : StdPair) : StdPair where
  toStdGraph := T.imGraph ℓ.toStdGraph t R ξ₀ Ds
  ρ := fun ζ => ℓ.ρ (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) *
    |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det|

end Defs

/-- `q(t,ξ) = q_{G_1} + R_{G_1}(𝓕^u_G(ξ), 𝓕^s_G(ξ))`, the definition of `𝓕^u_G`, `𝓕^s_G`. -/
lemma imPos_eq (T : Table) (W : StdGraph) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ ξ : E2) :
    T.imPos W t ξ =
      T.imPos W t ξ₀ + R (inclE (T.Fu W t R ξ₀ ξ) + T.Fs W t R ξ₀ ξ • e3) := by
  rw [Fu, Fs, inclE_projE_add, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

namespace StarStep

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (h : T.StarStep P ℓ t i z Ds)
include h

/-- `C_p² δ ≤ 1 - ν_*`. -/
lemma small_sq : (T.Cp P.toTableConst P.b * √P.δ) ^ 2 ≤ 1 - P.νs P.a := by
  rw [mul_pow, Real.sq_sqrt P.δ_pos.le]
  exact small_gr P.δ_pos h.small

variable (hξ₀ : ξ₀ ∈ Ds) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
include hξ₀ hR

/-- `eq:proj`, with the constant `C_p²`. -/
lemma proj_bound (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) *
        ‖T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = T.Cp P.toTableConst P.b * √P.δ := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hη]; exact mul_nonneg (T.Cp_nonneg P.b_pos) (Real.sqrt_nonneg _)
  have e : T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ = projE (R.symm Δ) := by
    rw [Fu, Fu, ← map_sub, ← map_sub, hΔ, sub_sub_sub_cancel_right]
  have hm := (abs_fl_le_fm_iff _ _).1 (h.monotone_image _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    _ ⟨_, ⟨ξ', hξ', rfl⟩, rfl⟩)
  change ⟪T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ, T.imVel ℓ.toStdGraph t ξ⟫ ≤ 0 ∧
    0 ≤ ⟪T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ, T.imVel ℓ.toStdGraph t ξ'⟫ at hm
  rw [← hΔ] at hm
  have key : ∀ ζ ∈ Ds, |⟪Δ, T.imVel ℓ.toStdGraph t ζ - T.imVel ℓ.toStdGraph t ξ₀⟫| ≤ ‖Δ‖ * η :=
    fun ζ hζ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hη ▸ h.norm_imVel_sub_le hζ hξ₀) (norm_nonneg _))
  have k1 := abs_le.1 (key ξ hξ)
  have k2 := abs_le.1 (key ξ' hξ')
  rw [inner_sub_right] at k1 k2
  have e2 : (R.symm Δ) 2 = ⟪Δ, T.imVel ℓ.toStdGraph t ξ₀⟫ := by
    rw [← inner_e3, ← R.inner_map_map, hR, R.apply_symm_apply, real_inner_comm]
  have k3 : ((R.symm Δ) 2) ^ 2 ≤ (‖Δ‖ * η) ^ 2 := by
    rw [e2]
    exact sq_le_sq' (by linarith) (by linarith)
  have e3' : T.Cp P.toTableConst P.b ^ 2 * P.δ = η ^ 2 := by
    rw [hη, mul_pow, Real.sq_sqrt P.δ_pos.le]
  have h1 : 0 ≤ 1 - η ^ 2 := by
    have := h.small_sq
    rw [← hη] at this
    linarith [P.νs_pos P.a_pos]
  rw [e, ← hΔ, e3', ← Real.sqrt_eq_rpow]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt h1, norm_sq_projE, LinearIsometryEquiv.norm_map]
  linarith

/-- `lem:expansion`. -/
lemma expansion_bound (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ := by
  have hν := P.νs_pos P.a_pos
  have hνe := P.νe_pos P.a_pos
  have h1 := h.proj_bound hξ₀ hR hξ hξ'
  have h2 := (separation_star h.const h.gen h.small₀ h.step h.star).2 ξ hξ ξ' hξ'
  have h3 := (ℓ.norm_sub_le_norm_pos_sub ξ ξ').trans h2
  have h4 : P.νe P.a ≤ (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith [small_gr P.δ_pos h.small])
  have h5 : P.νe P.a * P.νe P.a = P.νs P.a := Real.mul_self_sqrt hν.le
  rw [← h5] at h3
  rw [inv_mul_le_iff₀ hνe]
  refine h3.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans h1) hνe.le

end StarStep

/-- **Paper `lem:expansion`**, with **Paper `eq:proj`**. Let `T.δgr c a b > 0` be the threshold for `δ`,
`C = C_p²` and `ν = c.νe a ∈ (0,1)`; they depend only on the table, `a` and `b`. For every
generalized standard pair `ℓ`, admissible step `t`, point `ξ₀ ∈ D_*` and isometry `R` with
`R e₃ = p(t,ξ₀)`, the map `𝓕^u_G` in the chart based at `ξ₀` satisfies, for all `ξ, ξ' ∈ D_*`,
`‖𝓕^u_G(ξ')-𝓕^u_G(ξ)‖ ≥ ν⁻¹‖ξ'-ξ‖` and
`‖𝓕^u_G(ξ')-𝓕^u_G(ξ)‖ ≥ (1-Cδ)^{1/2} ‖q(t,ξ')-q(t,ξ)‖`. -/
theorem expansion (h : T.StarStep P ℓ t i z Ds) {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) :
    0 < T.δgr P.toTableConst P.a P.b ∧ (0 < P.νe P.a ∧ P.νe P.a < 1) ∧
    ∀ ξ ∈ Ds, ∀ ξ' ∈ Ds,
      (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤
        ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ ∧
      (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (1 / 2 : ℝ) *
          ‖T.imPos ℓ.toStdGraph t ξ' - T.imPos ℓ.toStdGraph t ξ‖ ≤
        ‖T.Fu ℓ.toStdGraph t R ξ₀ ξ' - T.Fu ℓ.toStdGraph t R ξ₀ ξ‖ :=
  ⟨T.δgr_pos P.a_pos P.b_pos, ⟨P.νe_pos P.a_pos, P.νe_lt_one P.a_pos⟩, fun _ hξ _ hξ' =>
    ⟨h.expansion_bound hξ₀ hR hξ hξ', h.proj_bound hξ₀ hR hξ hξ'⟩⟩

/-! ## The new graph -/

@[simp] lemma Fu_base (T : Table) (W : StdGraph) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ : E2) :
    T.Fu W t R ξ₀ ξ₀ = 0 := by simp [Fu]

@[simp] lemma Fs_base (T : Table) (W : StdGraph) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ : E2) :
    T.Fs W t R ξ₀ ξ₀ = 0 := by simp [Fs]

namespace StarStep

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ ζ' : E2} (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
  (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)

include h in
lemma contDiffAt_symm_sub (hξ : ξ ∈ Ds) :
    ContDiffAt ℝ 1 (fun ξ => R.symm (T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ₀)) ξ :=
  R.symm.contDiff.contDiffAt.comp ξ ((h.contDiffAt_im hξ).fst.sub contDiffAt_const)

include h in
lemma contDiffAt_Fu (hξ : ξ ∈ Ds) : ContDiffAt ℝ 1 (T.Fu ℓ.toStdGraph t R ξ₀) ξ :=
  projE.contDiff.contDiffAt.comp ξ (h.contDiffAt_symm_sub hξ)

include h in
lemma contDiffAt_Fs (hξ : ξ ∈ Ds) : ContDiffAt ℝ 1 (T.Fs ℓ.toStdGraph t R ξ₀) ξ := by
  have h1 := (contDiffAt_const (c := e3)).inner ℝ (h.contDiffAt_symm_sub (R := R) (ξ₀ := ξ₀) hξ)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact (inner_e3 _).symm

lemma Ups_mem (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ Ds := Function.invFunOn_mem hζ

lemma Fu_Ups (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    T.Fu ℓ.toStdGraph t R ξ₀ (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) = ζ := Function.invFunOn_eq hζ

include h hξ₀ hR

/-- `𝓕^u_G` is injective on `D_*`, `D_1` is open and `Υ` is `𝒞¹` on `D_1`. -/
lemma diffeo : InjOn (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧ IsOpen (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) ∧
    ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, ContDiffAt ℝ 1 (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ :=
  inverse_of_expanding h.isOpen (fun _ hξ => h.contDiffAt_Fu hξ) (inv_pos.2 (P.νe_pos P.a_pos))
    fun _ hξ _ hξ' => h.expansion_bound hξ₀ hR hξ hξ'

lemma Ups_Fu (hξ : ξ ∈ Ds) :
    T.Ups ℓ.toStdGraph t R ξ₀ Ds (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = ξ :=
  (h.diffeo hξ₀ hR).1 (Ups_mem (mem_image_of_mem _ hξ)) hξ (Fu_Ups (mem_image_of_mem _ hξ))

/-- `Υ` is Lipschitz on `D_1` with constant `ν`. -/
lemma Ups_lip (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hζ' : ζ' ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ‖T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ - T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  have := h.expansion_bound hξ₀ hR (Ups_mem hζ') (Ups_mem hζ)
  rwa [Fu_Ups hζ, Fu_Ups hζ', inv_mul_le_iff₀ (P.νe_pos P.a_pos)] at this

omit h hξ₀ hR in
/-- `𝐆_1 = q(t, Υ(·))` on `D_1`. -/
lemma imGraph_pos (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ =
      T.imPos ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := by
  rw [imPos_eq T ℓ.toStdGraph t R ξ₀, Fu_Ups hζ]
  rfl

omit hξ₀ hR in
/-- The positions of the new graph are in the configuration space. -/
lemma imGraph_inConfig : (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).InConfig T := fun ζ hζ => by
  rw [imGraph_pos hζ]
  exact flow_fst_mem_config (h.mem_Omega (Ups_mem hζ)) h.t_nonneg

/-- `G_1` is `𝒞¹` on `D_1`. -/
lemma contDiffAt_imGraph_one (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ContDiffAt ℝ 1 (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ :=
  (h.contDiffAt_Fs (Ups_mem hζ)).comp ζ ((h.diffeo hξ₀ hR).2.2 ζ hζ)

/-- The momenta of the image have a positive component along `p_{G_1}`. -/
lemma symm_imVel_pos (hξ : ξ ∈ Ds) : 0 < (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 := by
  have e : (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 =
      ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ := by
    rw [← inner_e3, ← R.inner_map_map, hR, R.apply_symm_apply]
  have h1 := @norm_sub_sq_real _ _ _ (T.imVel ℓ.toStdGraph t ξ₀) (T.imVel ℓ.toStdGraph t ξ)
  rw [h.norm_imVel hξ, h.norm_imVel hξ₀] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_imVel_sub_le hξ₀ hξ) 2
  have h3 := h.small_sq
  have h4 := P.νs_pos P.a_pos
  rw [e]
  linarith

/-- The tangent vectors of the graph of `G_1` are orthogonal to the momenta (Paper `eq:contact`):
with `R⁻¹ p(t,Υ(ζ)) = (w, s)`, `w = -s ∇G_1(ζ)`. -/
lemma projE_symm_imVel (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    projE (R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))) =
      -((R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))) 2 •
        ∇ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = T.imGraph ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  obtain ⟨Y, hYY⟩ : ∃ Y, Y = T.Ups ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  have hpos : ∀ x ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, W₁.pos x = T.imPos ℓ.toStdGraph t (Y x) :=
    fun x hx => by rw [hW₁, hYY]; exact imGraph_pos hx
  have hrot : W₁.rot = R := by rw [hW₁]; rfl
  have hY' : ContDiffAt ℝ 1 Y ζ := hYY ▸ hY ζ hζ
  have hG : HasFDerivAt W₁.G (innerSL ℝ (∇ W₁.G ζ)) ζ := by
    rw [hW₁]
    exact ((h.contDiffAt_imGraph_one hξ₀ hR hζ).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  have hmemY : ∀ x ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, Y x ∈ Ds := fun x hx => hYY ▸ Ups_mem hx
  rw [← hW₁, ← hYY]
  obtain ⟨p, hp⟩ : ∃ p, p = T.imVel ℓ.toStdGraph t (Y ζ) := ⟨_, rfl⟩
  rw [← hp]
  -- `⟪R(v, ⟪∇G₁,v⟫), p⟫ = 0`
  have key : ∀ v : E2, ⟪R (inclE v + ⟪∇ W₁.G ζ, v⟫ • e3), p⟫ = 0 := fun v => by
    have hl : HasDerivAt (fun s : ℝ => ζ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
    have e0 : ζ + (0 : ℝ) • v = ζ := by simp
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), ζ + s • v ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds :=
      (show Tendsto (fun s : ℝ => ζ + s • v) (𝓝 0) (𝓝 ζ) by
        simpa using hl.continuousAt.tendsto).eventually (hopen.mem_nhds hζ)
    have hΦ : DifferentiableAt ℝ (fun x => T.flow t (ℓ.phase (Y x))) (ζ + (0 : ℝ) • v) := by
      rw [e0]
      exact ((h.contDiffAt_im (hmemY ζ hζ)).comp ζ hY').differentiableAt one_ne_zero
    have hγ := hΦ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have h1 := inner_fst_eq_zero_of_monotone h.monotone_image hγ
      (hmem.mono fun s hs => ⟨_, ⟨_, hmemY _ hs, rfl⟩, rfl⟩)
    have hpos' : HasFDerivAt W₁.pos (W₁.dpos ζ) (ζ + (0 : ℝ) • v) := by
      rw [e0]
      have h2 := (inclE.toContinuousLinearMap.hasFDerivAt (x := ζ)).add (hG.smul_const e3)
      exact (((W₁.rot : E3 →L[ℝ] E3).hasFDerivAt).comp ζ h2).const_add W₁.center
    have h3 := (hpos'.comp_hasDerivAt (0 : ℝ) hl).congr_of_eventuallyEq
      (f₁ := fun s : ℝ => T.imPos ℓ.toStdGraph t (Y (ζ + s • v)))
      (hmem.mono fun s hs => (hpos _ hs).symm)
    have h4 := h3.unique (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hγ)
    rw [← hrot, ← StdGraph.dpos_apply, h4, hp]
    simpa [e0, imVel] using h1
  refine ext_inner_left ℝ fun v => ?_
  have h1 := key v
  have h2 : ⟪inclE v, R.symm p⟫ = ⟪v, projE (R.symm p)⟫ := by
    rw [real_inner_comm, real_inner_comm (projE _), StdGraph.inner_projE]
  rw [← R.symm.inner_map_map, R.symm_apply_apply, inner_add_left, real_inner_smul_left, inner_e3,
    h2] at h1
  rw [inner_neg_right, real_inner_smul_right, real_inner_comm (∇ W₁.G ζ) v] at *
  linarith

/-- `𝐏_1 = p(t, Υ(·))` on `D_1`: `p(t,Υ)` is the unit normal of the graph of `G_1`. -/
lemma imGraph_vel (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).vel ζ =
      T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := by
  have h1 := h.projE_symm_imVel hξ₀ hR hζ
  have h2 := h.symm_imVel_pos hξ₀ hR (Ups_mem hζ)
  have h3 := h.norm_imVel (Ups_mem hζ)
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = T.imGraph ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  have hrot : W₁.rot = R := by rw [hW₁]; rfl
  obtain ⟨p, hp⟩ : ∃ p, p = T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) := ⟨_, rfl⟩
  rw [← hp] at h1 h2 h3 ⊢
  rw [← hW₁] at h1 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = (R.symm p) 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  have e : R.symm p = s • (inclE (-∇ W₁.G ζ) + (1 : ℝ) • e3) := by
    conv_lhs => rw [← inclE_projE_add (R.symm p), h1, ← hs]
    rw [map_neg, map_smul, map_neg]
    module
  have h4 : s ^ 2 * (‖∇ W₁.G ζ‖ ^ 2 + 1) = 1 := by
    have := congrArg (fun v => ‖v‖ ^ 2) e
    simp only [LinearIsometryEquiv.norm_map, h3, norm_smul, mul_pow, norm_sq_inclE_add, norm_neg,
      Real.norm_eq_abs, sq_abs] at this
    linarith
  have h5 : s = W₁.N ζ := by
    have h6 := W₁.N_sq ζ
    have h7 := W₁.N_pos ζ
    have h8 : s ^ 2 = W₁.N ζ ^ 2 :=
      mul_right_cancel₀ (by positivity : ‖∇ W₁.G ζ‖ ^ 2 + 1 ≠ 0) (h4.trans h6.symm)
    exact (pow_left_inj₀ h2.le h7.le two_ne_zero).1 h8
  rw [StdGraph.vel, StdGraph.varpi, ← h5, ← e, hrot, R.apply_symm_apply]

/-- `𝔾_1 = Φ_t ∘ 𝔾 ∘ Υ` on `D_1`. -/
lemma imGraph_phase (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).phase ζ =
      T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) :=
  Prod.ext (imGraph_pos hζ) (h.imGraph_vel hξ₀ hR hζ)

/-- `G_1` is `𝒞²` on `D_1`, because its normal is `𝒞¹`. -/
lemma contDiffAt_imGraph (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    ContDiffAt ℝ 2 (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  have hg : ContDiffOn ℝ 1 (∇ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G)
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := by
    have hv : ∀ x ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, ContDiffAt ℝ 1
        (fun x => R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x))) x :=
      fun x hx => R.symm.contDiff.contDiffAt.comp x
        (((h.contDiffAt_im (Ups_mem hx)).snd).comp x (hY x hx))
    have hf : ContDiffOn ℝ 1 (fun x =>
        -((⟪e3, R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x))⟫)⁻¹ •
          projE (R.symm (T.imVel ℓ.toStdGraph t (T.Ups ℓ.toStdGraph t R ξ₀ Ds x)))))
        (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := fun x hx => by
      refine ContDiffAt.contDiffWithinAt ?_
      refine ((((contDiffAt_const.inner ℝ (hv x hx)).inv ?_)).smul
        (projE.contDiff.contDiffAt.comp x (hv x hx))).neg
      rw [inner_e3]
      exact (h.symm_imVel_pos hξ₀ hR (Ups_mem hx)).ne'
    refine hf.congr fun x hx => ?_
    have h2 := h.symm_imVel_pos hξ₀ hR (Ups_mem hx)
    rw [h.projE_symm_imVel hξ₀ hR hx, inner_e3, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ h2.ne', one_smul]
  have h2 : ContDiffOn ℝ (1 + 1) (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hopen).2 ⟨fun x hx => ?_, by simp, ?_⟩
    · exact ((h.contDiffAt_imGraph_one hξ₀ hR hx).differentiableAt
        one_ne_zero).differentiableWithinAt
    · refine ((innerSL ℝ (E := E2)).contDiff.comp_contDiffOn hg).congr fun x _ => ?_
      exact (toDual_gradient (𝕜 := ℝ) (x := x)).symm
  have h3 := h2.contDiffAt (hopen.mem_nhds hζ)
  rwa [one_add_one_eq_two] at h3

end StarStep

/-- A check of the definitions, not used in the proofs. For each `ξ₀ ∈ D_*` there is an isometry `R` with `R e₃ = p(t,ξ₀)`, i.e. a chart based at `ξ₀`. -/
lemma StarStep.exists_chart (h : T.StarStep P ℓ t i z Ds) {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, R e3 = T.imVel ℓ.toStdGraph t ξ₀ := exists_rot (h.norm_imVel hξ₀)

/-- **Paper `txt:5.3`** (the formulas `eq:immage_sp` and `eq:density1` for the measure are in
`Table.image_sp`) The paragraph after Paper `lem:expansion`. Under the hypotheses of the section, for
`ξ₀ ∈ D_*` and an isometry `R` with `R e₃ = p(t,ξ₀)`:
* `𝓕^u_G` is a `𝒞¹` diffeomorphism of `D_*` onto the open set `D_1 = 𝓕^u_G(D_*) ∋ 0`, with inverse
  `Υ`, and `‖Υ(ζ)-Υ(ζ')‖ ≤ ν ‖ζ-ζ'‖` on `D_1`;
* `G_1 = 𝓕^s_G ∘ Υ` is `𝒞²` on `D_1`, `G_1(0) = 0` and `∇G_1(0) = 0`;
* the graph with data `(D_1, G_1)`, centre `q(t,ξ₀)` and rotation `R` satisfies
  `𝔾_1 = Φ_t ∘ 𝔾 ∘ Υ` on `D_1`; in particular its leaf is `Φ_t(𝔾(D_*))`. -/
theorem image_graph (h : T.StarStep P ℓ t i z Ds) {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {W₁ : StdGraph} {F Y : E2 → E2}
    (hW₁ : W₁ = T.imGraph ℓ.toStdGraph t R ξ₀ Ds) (hF : F = T.Fu ℓ.toStdGraph t R ξ₀)
    (hY : Y = T.Ups ℓ.toStdGraph t R ξ₀ Ds) :
    (W₁.D = F '' Ds ∧ IsOpen W₁.D ∧ 0 ∈ W₁.D) ∧
    (ContDiffOn ℝ 1 F Ds ∧ ContDiffOn ℝ 1 Y W₁.D ∧ MapsTo Y W₁.D Ds ∧
      (∀ ξ ∈ Ds, Y (F ξ) = ξ) ∧ ∀ ζ ∈ W₁.D, F (Y ζ) = ζ) ∧
    (∀ ζ ∈ W₁.D, ∀ ζ' ∈ W₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖) ∧
    ((∀ ζ, W₁.G ζ = T.Fs ℓ.toStdGraph t R ξ₀ (Y ζ)) ∧ ContDiffOn ℝ 2 W₁.G W₁.D ∧
      W₁.G 0 = 0 ∧ ∇ W₁.G 0 = 0) ∧
    (∀ ζ ∈ W₁.D, W₁.phase ζ = T.flow t (ℓ.phase (Y ζ))) ∧
    W₁.leaf = T.flow t '' (ℓ.phase '' Ds) := by
  subst hW₁ hF hY
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  have h0 : (0 : E2) ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds := ⟨ξ₀, hξ₀, Fu_base ..⟩
  have hY0 : T.Ups ℓ.toStdGraph t R ξ₀ Ds 0 = ξ₀ := by
    have := h.Ups_Fu hξ₀ hR hξ₀
    rwa [Fu_base] at this
  refine ⟨⟨rfl, hopen, h0⟩, ⟨fun ξ hξ => (h.contDiffAt_Fu hξ).contDiffWithinAt,
    fun ζ hζ => (hY ζ hζ).contDiffWithinAt, fun ζ hζ => StarStep.Ups_mem hζ,
    fun ξ hξ => h.Ups_Fu hξ₀ hR hξ, fun ζ hζ => StarStep.Fu_Ups hζ⟩,
    fun ζ hζ ζ' hζ' => h.Ups_lip hξ₀ hR hζ hζ',
    ⟨fun _ => rfl, fun ζ hζ => (h.contDiffAt_imGraph hξ₀ hR hζ).contDiffWithinAt, ?_, ?_⟩,
    fun ζ hζ => h.imGraph_phase hξ₀ hR hζ, ?_⟩
  · show T.Fs ℓ.toStdGraph t R ξ₀ (T.Ups ℓ.toStdGraph t R ξ₀ Ds 0) = 0
    rw [hY0, Fs_base]
  · have := h.projE_symm_imVel hξ₀ hR h0
    rw [hY0, ← hR, R.symm_apply_apply, projE_e3, show e3 2 = 1 by simp [e3], one_smul] at this
    exact neg_eq_zero.1 this.symm
  · ext y
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨_, ⟨_, StarStep.Ups_mem hζ, rfl⟩, (h.imGraph_phase hξ₀ hR hζ).symm⟩
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      have hζ : T.Fu ℓ.toStdGraph t R ξ₀ ξ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds := ⟨ξ, hξ, rfl⟩
      exact ⟨_, hζ, by rw [h.imGraph_phase hξ₀ hR hζ, h.Ups_Fu hξ₀ hR hξ]⟩

/-! ## The image of the measure -/

namespace StarStep

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ : E2} (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
  (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)

include h in
lemma continuousOn_phase : ContinuousOn ℓ.phase Ds :=
  h.gen.graph.continuousOn_phase.mono (h.subset.trans subset_closure)

include h in
lemma measurableSet_leaf : MeasurableSet (ℓ.phase '' Ds) :=
  h.isOpen.measurableSet.image_of_continuousOn_injOn h.continuousOn_phase
    ℓ.phase_injective.injOn

include h in
/-- `μ_ℓ` restricted to `𝔾(D_*)` is the image under `𝔾` of `ρ dξ` on `D_*`. -/
lemma meas_restrict : ℓ.meas.restrict (ℓ.phase '' Ds) =
    Measure.map ℓ.phase ((volume.restrict Ds).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)) := by
  rw [StdPair.meas, Measure.restrict_map_of_aemeasurable h.gen.aemeasurable_phase
    h.measurableSet_leaf, ℓ.phase_injective.preimage_image,
    restrict_withDensity h.isOpen.measurableSet, Measure.restrict_restrict h.isOpen.measurableSet,
    inter_eq_left.2 h.subset]

include h in
lemma aemeasurable_phase : AEMeasurable ℓ.phase
    ((volume.restrict Ds).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)) :=
  (h.continuousOn_phase.aemeasurable h.isOpen.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

include h in
lemma aemeasurable_flow : AEMeasurable (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) := by
  obtain ⟨g, hg, hgΦ⟩ := h.exists_map
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_restrict_mem h.measurableSet_leaf]
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (hgΦ ξ hξ).1

include h hξ₀ hR

lemma Ups_image : T.Ups ℓ.toStdGraph t R ξ₀ Ds '' (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) = Ds := by
  ext ξ
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact Ups_mem hζ
  · exact fun hξ => ⟨_, ⟨ξ, hξ, rfl⟩, h.Ups_Fu hξ₀ hR hξ⟩

omit h hξ₀ hR in
lemma Ups_injOn : InjOn (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :=
  fun ζ hζ ζ' hζ' e => by rw [← Fu_Ups hζ, e, Fu_Ups hζ']

lemma hasFDerivWithinAt_Ups : ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds,
    HasFDerivWithinAt (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ)
      (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) ζ := fun ζ hζ =>
  (((h.diffeo hξ₀ hR).2.2 ζ hζ).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

/-- `det DΥ ≠ 0` on `D_1`. -/
lemma det_Ups_ne_zero (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det ≠ 0 := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  have h1 := ((hY ζ hζ).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((h.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) (Ups_mem hζ)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun x => x) ((fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) ∘L fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ) ζ := by
    refine (h2.comp ζ h1).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hζ] with x hx using (Fu_Ups hx).symm
  have h4 := congrArg ContinuousLinearMap.det (h3.unique (hasFDerivAt_id ζ))
  intro h5
  rw [show (ContinuousLinearMap.id ℝ E2).det = 1 from LinearMap.det_id,
    show (_ ∘L fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det = _ from LinearMap.det_comp _ _] at h4
  rw [show LinearMap.det _ = (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det from rfl, h5,
    mul_zero] at h4
  exact zero_ne_one h4

/-- The density `ρ_1` is positive on `D_1`. -/
lemma imPair_ρ_pos (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :
    0 < (T.imPair t R ξ₀ Ds ℓ).ρ ζ :=
  mul_pos (h.gen.ρ_pos _ (h.subset (Ups_mem hζ))) (abs_pos.2 (h.det_Ups_ne_zero hξ₀ hR hζ))

lemma continuousOn_imPair_ρ :
    ContinuousOn (T.imPair t R ξ₀ Ds ℓ).ρ (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  have hY' : ContDiffOn ℝ 1 (T.Ups ℓ.toStdGraph t R ξ₀ Ds) (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) :=
    fun ζ hζ => (hY ζ hζ).contDiffWithinAt
  refine ContinuousOn.mul ?_ (ContinuousOn.abs ?_)
  · exact h.gen.continuousOn_ρ.comp hY'.continuousOn fun ζ hζ => h.subset (Ups_mem hζ)
  · exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (hY'.continuousOn_fderiv_of_isOpen hopen le_rfl)

lemma aemeasurable_Ups : AEMeasurable (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
    ((volume.restrict (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)).withDensity
      fun ζ => ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ ζ)) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo hξ₀ hR
  exact (ContinuousOn.aemeasurable (fun ζ hζ => (hY ζ hζ).continuousAt.continuousWithinAt)
    hopen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- The change of variables `ξ = Υ(ζ)`: the image under `Υ` of `ρ_1 dζ` on `D_1` is `ρ dξ` on
`D_*`. -/
lemma map_Ups : Measure.map (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
    ((volume.restrict (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)).withDensity
      fun ζ => ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ ζ)) =
    (volume.restrict Ds).withDensity fun z => ENNReal.ofReal (ℓ.ρ z) := by
  have hY := h.aemeasurable_Ups hξ₀ hR
  have hopen := (h.diffeo hξ₀ hR).2.1
  have hY' : AEMeasurable (T.Ups ℓ.toStdGraph t R ξ₀ Ds)
      (volume.restrict (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)) :=
    ContinuousOn.aemeasurable (fun ζ hζ => ((h.diffeo hξ₀ hR).2.2 ζ
      hζ).continuousAt.continuousWithinAt) hopen.measurableSet
  ext s hs
  have hn := hY'.nullMeasurableSet_preimage hs
  rw [Measure.map_apply_of_aemeasurable hY hs, withDensity_apply₀ _ hn, withDensity_apply _ hs,
    ← lintegral_indicator₀ hn, ← lintegral_indicator hs]
  conv_rhs => rw [← h.Ups_image hξ₀ hR]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hopen.measurableSet
    (h.hasFDerivWithinAt_Ups hξ₀ hR) Ups_injOn]
  refine setLIntegral_congr_fun hopen.measurableSet fun ζ hζ => ?_
  by_cases hm : T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ s
  · rw [indicator_of_mem (show ζ ∈ _ ⁻¹' s from hm), indicator_of_mem hm, ← ENNReal.ofReal_mul
      (abs_nonneg _), mul_comm]
    rfl
  · rw [indicator_of_notMem (show ζ ∉ _ ⁻¹' s from hm), indicator_of_notMem hm, mul_zero]

/-- The image under `Φ_t` of `μ_ℓ` restricted to `𝔾(D_*)` is the measure of the image pair. -/
lemma map_flow_meas : Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) =
    (T.imPair t R ξ₀ Ds ℓ).meas := by
  obtain ⟨g, hg, hgΦ⟩ := h.exists_map
  have hopen := (h.diffeo hξ₀ hR).2.1
  have hgp := hg.comp_aemeasurable h.aemeasurable_phase
  have e1 : T.flow t =ᵐ[ℓ.meas.restrict (ℓ.phase '' Ds)] g := by
    filter_upwards [ae_restrict_mem h.measurableSet_leaf]
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hgΦ ξ hξ).1
  rw [Measure.map_congr e1, h.meas_restrict,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.aemeasurable_phase,
    ← h.map_Ups hξ₀ hR]
  rw [← h.map_Ups hξ₀ hR] at hgp
  rw [AEMeasurable.map_map_of_aemeasurable hgp (h.aemeasurable_Ups hξ₀ hR), StdPair.meas]
  refine Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [ae_restrict_mem hopen.measurableSet] with ζ hζ
  exact (hgΦ _ (Ups_mem hζ)).1.symm.trans (h.imGraph_phase hξ₀ hR hζ).symm

end StarStep

/-- For a step of type F or T, `D_* = D` and `μ_ℓ` restricted to `𝔾(D)` is `μ_ℓ`. -/
lemma StarStep.meas_restrict_D (h : T.StarStep P ℓ t i z ℓ.D) :
    ℓ.meas.restrict (ℓ.phase '' ℓ.D) = ℓ.meas := h.meas_restrict

/-- **Paper `eq:immage_sp`**, **Paper `eq:density1`** Under the hypotheses of the section, let `ξ₀ ∈ D_*`,
`R e₃ = p(t,ξ₀)` and let `ℓ₁ = ((D_1,G_1),ρ_1)`, `ρ_1 = ρ∘Υ |det DΥ|`, be the image pair in the
chart based at `ξ₀`. Then `ρ_1` is positive and continuous on `D_1`,
`(Φ_t)_*(μ_ℓ|_{𝔾(D_*)}) = μ_{ℓ₁}` and, for every `φ ∈ 𝒞⁰(Ω)`,
`(Φ_t)_*(μ_ℓ|_{𝔾(D_*)})(φ) = (μ_ℓ|_{𝔾(D_*)})(φ∘Φ_t) = ∫_{D_*} φ(Φ_t(𝔾(ξ))) ρ(ξ) dξ
= ∫_{D_1} φ(𝔾_1(ζ)) ρ_1(ζ) dζ`. If `t` is of type F or T, then `D_* = D` and the restriction of
`μ_ℓ` is `μ_ℓ` (`Table.StarStep.meas_restrict_D`). -/
theorem image_sp (h : T.StarStep P ℓ t i z Ds) {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {ℓ₁ : StdPair} (hℓ₁ : ℓ₁ = T.imPair t R ξ₀ Ds ℓ) :
    (∀ ζ, ℓ₁.ρ ζ = ℓ.ρ (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) *
      |(fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ).det|) ∧
    (∀ ζ ∈ ℓ₁.D, 0 < ℓ₁.ρ ζ) ∧ ContinuousOn ℓ₁.ρ ℓ₁.D ∧
    Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) = ℓ₁.meas ∧
    ∀ φ : E3 × E3 → ℝ, ContinuousOn φ T.Omega →
      ∫ y, φ y ∂(Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds))) =
        ∫ x in ℓ.phase '' Ds, φ (T.flow t x) ∂ℓ.meas ∧
      ∫ x in ℓ.phase '' Ds, φ (T.flow t x) ∂ℓ.meas =
        ∫ ξ in Ds, φ (T.flow t (ℓ.phase ξ)) * ℓ.ρ ξ ∧
      ∫ ξ in Ds, φ (T.flow t (ℓ.phase ξ)) * ℓ.ρ ξ = ∫ ζ in ℓ₁.D, φ (ℓ₁.phase ζ) * ℓ₁.ρ ζ := by
  have hopen := (h.diffeo hξ₀ hR).2.1
  have hmap := h.map_flow_meas hξ₀ hR
  refine ⟨fun ζ => by rw [hℓ₁]; rfl, fun ζ hζ => ?_, ?_, by rw [hmap, hℓ₁], fun φ hφ => ?_⟩
  · subst hℓ₁; exact h.imPair_ρ_pos hξ₀ hR hζ
  · subst hℓ₁; exact h.continuousOn_imPair_ρ hξ₀ hR
  -- `φ` is measurable for the image measure, which is carried by `Φ_t(𝔾(D_*)) ⊂ Ω`
  have hΩ : MapsTo (T.flow t) (ℓ.phase '' Ds) T.Omega := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact flow_mem_Omega (h.mem_Omega hξ) h.t_nonneg
  have hleaf : MeasurableSet (T.flow t '' (ℓ.phase '' Ds)) := by
    rw [image_image]
    refine h.isOpen.measurableSet.image_of_continuousOn_injOn
      (fun ξ hξ => (h.contDiffAt_im hξ).continuousAt.continuousWithinAt) fun ξ hξ ξ' hξ' e => ?_
    refine (h.diffeo hξ₀ hR).1 hξ hξ' ?_
    have e' : T.imPos ℓ.toStdGraph t ξ = T.imPos ℓ.toStdGraph t ξ' := congrArg Prod.fst e
    rw [Fu, Fu, e']
  have hφm : AEStronglyMeasurable φ
      (Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds))) := by
    have h1 : Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) =
        (Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds))).restrict
          (T.flow t '' (ℓ.phase '' Ds)) := by
      rw [Measure.restrict_map_of_aemeasurable h.aemeasurable_flow hleaf,
        Measure.restrict_eq_self_of_ae_mem (s := T.flow t ⁻¹' _)]
      filter_upwards [ae_restrict_mem h.measurableSet_leaf] with x hx using mem_image_of_mem _ hx
    rw [h1]
    exact (hφ.mono hΩ.image_subset).aestronglyMeasurable hleaf
  refine ⟨integral_map h.aemeasurable_flow hφm, ?_, ?_⟩
  · have h1 : AEStronglyMeasurable (fun x => φ (T.flow t x)) (ℓ.meas.restrict (ℓ.phase '' Ds)) :=
      hφm.comp_aemeasurable h.aemeasurable_flow
    rw [h.meas_restrict] at h1 ⊢
    rw [integral_map h.aemeasurable_phase h1, integral_withDensity_eq_integral_toReal_smul₀
      ((h.gen.integrableOn_ρ.mono_set h.subset).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun h.isOpen.measurableSet fun ξ hξ => ?_
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (h.gen.ρ_pos ξ (h.subset hξ)).le, mul_comm]
  · subst hℓ₁
    conv_lhs => rw [← h.Ups_image hξ₀ hR]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hopen.measurableSet
      (h.hasFDerivWithinAt_Ups hξ₀ hR) StarStep.Ups_injOn]
    refine setIntegral_congr_fun hopen.measurableSet fun ζ hζ => ?_
    have e : (T.imPair t R ξ₀ Ds ℓ).phase ζ = _ := h.imGraph_phase hξ₀ hR hζ
    simp only [e, smul_eq_mul]
    simp only [imPair]
    ring

end Step

end Table

end Billiard3D

end
