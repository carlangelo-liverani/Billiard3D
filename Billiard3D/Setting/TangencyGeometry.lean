module

public import Billiard3D.Steps.ImageStep
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Geometry near tangency (Paper `lem:singularity`)

`ℓ` is a (generalized) standard pair of the table `T`, near tangency with the obstacle `(i,z)`
(`Table.NearTangent`), of radius `r = κ⁻¹`; `h = T.hAt ℓ i z` (Paper `eq:hdef`).

* `Table.impactW`: the impact vector `w = (Id - ⟪q,p⟫ B_G) q_⊥`, `Table.varsigma`: `ς_G`, with
  `∇h = 2 ς_G` (`Table.gradient_hAt`, Paper `eq:varsigma`).
* `Table.qperp_ge`: Paper `eq:qperp`.
* `IsC1Curve S`: `S ⊂ ℝ²` is an embedded `𝒞¹` curve (a one dimensional `𝒞¹` submanifold of the
  plane, not necessarily connected, possibly empty).
* `Table.varsigma_hoelder`: Paper `eq:varsigma-hoelder`.
* `Table.singularity`: Paper `lem:singularity`.

Constants, depending only on the table and on `b`: the threshold `T.δtg c b` for `δ`, `c.Cς b`
(the constant of `eq:varsigma-hoelder`) and `T.Cn c b` (the constant of the bound on the normals).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology

noncomputable section

namespace Billiard3D

/-! ## Constants -/

/-- The constant of Paper `eq:varsigma-hoelder`, for the factor `1 + Z`. -/
def TableConst.Cς (c : TableConst) (b : ℝ) : ℝ :=
  2 * (2 * lipS b⁻¹ c.R₀ + lipS b⁻¹ c.R₀ * c.R₀ + c.R₀ ^ 2 + c.R₀ * (2 * lipS b⁻¹ c.R₀)) +
    2 * b⁻¹ * (c.R₀ + c.R₀ ^ 2)

/-- The constant of Paper `lem:singularity` (the bound on the normals), for the factor `1 + Z`. -/
def Table.Cn (T : Table) (c : TableConst) (b : ℝ) : ℝ := 8 * T.rmin⁻¹ * c.Cς b

/-- The threshold for `δ` in Paper `lem:singularity`: `C_g δ ≤ ¾ κ⁻²`. -/
def Table.δtg (T : Table) (c : TableConst) (b : ℝ) : ℝ := 3 / 4 * T.rmin ^ 2 / c.Cg b

lemma TableConst.Cς_nonneg {c : TableConst} {b : ℝ} (hb : 0 < b) : 0 ≤ c.Cς b := by
  have := c.R₀_pos
  have := c.lipS_nonneg hb
  unfold Cς; positivity

lemma Table.δtg_pos (T : Table) {c : TableConst} {b : ℝ} (hb : 0 < b) : 0 < T.δtg c b := by
  have := T.rmin_pos
  have := c.one_le_Cg hb
  unfold δtg; positivity

/-! ## Level sets of a `𝒞¹` function -/

/-- `S ⊂ ℝ²` is an embedded `𝒞¹` curve: near each of its points there are `𝒞¹` coordinates of the
plane (a `𝒞¹` diffeomorphism `e` of a neighbourhood onto an open subset of `ℝ × ℝ`) in which `S` is
the axis `{first coordinate = 0}`. -/
def IsC1Curve (S : Set E2) : Prop := ∀ x ∈ S, ∃ e : OpenPartialHomeomorph E2 (ℝ × ℝ),
  x ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
    ∀ y ∈ e.source, y ∈ S ↔ (e y).1 = 0

/-- The inverse function theorem, with the inverse `𝒞¹` on the whole target. -/
lemma exists_c1_chart {f : E2 → ℝ × ℝ} {x : E2} (hf : ContDiffAt ℝ 1 f x) {L : E2 ≃L[ℝ] ℝ × ℝ}
    (hL : HasFDerivAt f (L : E2 →L[ℝ] ℝ × ℝ) x) {U : Set E2} (hU : U ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph E2 (ℝ × ℝ), x ∈ e.source ∧ e.source ⊆ U ∧ (∀ y, e y = f y) ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  obtain ⟨e, he⟩ : ∃ e, e = hf.toOpenPartialHomeomorph f hL one_ne_zero := ⟨_, rfl⟩
  have hef : ∀ y, e y = f y := fun y => by rw [he]; rfl
  have hx : x ∈ e.source := by
    rw [he]; exact hf.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  have hsymm : ContDiffAt ℝ 1 e.symm (e x) := by
    refine e.contDiffAt_symm (e.map_source hx) (f₀' := L) ?_ ?_ <;> rw [e.left_inv hx]
    · exact hL.congr_of_eventuallyEq (Eventually.of_forall hef)
    · exact hf.congr_of_eventuallyEq (Eventually.of_forall hef)
  obtain ⟨s, hs⟩ : ∃ s, s = {y | y ∈ U ∧ ContDiffAt ℝ 1 f y ∧ ContDiffAt ℝ 1 e.symm (e y)} :=
    ⟨_, rfl⟩
  have hsx : s ∈ 𝓝 x := by
    rw [hs]
    filter_upwards [hU, hf.eventually (by simp),
      (e.continuousAt hx).eventually (hsymm.eventually (by simp))] with y h1 h2 h3
      using ⟨h1, h2, h3⟩
  have hsub : ∀ y ∈ interior s, y ∈ U ∧ ContDiffAt ℝ 1 f y ∧ ContDiffAt ℝ 1 e.symm (e y) :=
    fun y hy => by
      have := interior_subset hy
      rwa [hs] at this
  have hsrc : (e.restr s).source = e.source ∩ interior s := e.restr_source s
  refine ⟨e.restr s, ?_, ?_, hef, ?_, ?_⟩
  · rw [hsrc]; exact ⟨hx, mem_interior_iff_mem_nhds.2 hsx⟩
  · rw [hsrc]; exact fun y hy => (hsub y hy.2).1
  · rw [hsrc]
    exact fun y hy => ((hsub y hy.2).2.1.congr_of_eventuallyEq
      (Eventually.of_forall hef)).contDiffWithinAt
  · intro y hy
    have h1 : e.symm y ∈ e.source ∩ interior s := hsrc ▸ (e.restr s).map_target hy
    have h2 : e (e.symm y) = y := (e.restr s).right_inv hy
    have h3 := (hsub _ h1.2).2.2
    rw [h2] at h3
    exact h3.contDiffWithinAt

/-- The implicit function theorem for level sets: if `f` is `𝒞¹` near the points of `S`, with
gradient different from zero, and `S` is locally the level set `{f = b}`, then `S` is a `𝒞¹`
curve. -/
lemma isC1Curve_level {f : E2 → ℝ} {S : Set E2} {b : ℝ}
    (h : ∀ x ∈ S, ContDiffAt ℝ 1 f x ∧ ∇ f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = b) :
    IsC1Curve S := by
  intro x hx
  obtain ⟨hf, hg, hS⟩ := h x hx
  obtain ⟨g, hgg⟩ : ∃ g, g = ∇ f x := ⟨_, rfl⟩
  rw [← hgg] at hg
  obtain ⟨u, hu⟩ : ∃ u : E2, u = !₂[-g 1, g 0] := ⟨_, rfl⟩
  have hin : ∀ v w : E2, ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := fun v w => by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  let A : E2 →L[ℝ] ℝ × ℝ := (innerSL ℝ g).prod (innerSL ℝ u)
  have hA : Function.Injective A := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : ⟪g, v⟫ = 0 := congrArg Prod.fst hv
    have h2 : ⟪u, v⟫ = 0 := congrArg Prod.snd hv
    have e0 : u 0 = -g 1 := by rw [hu]; rfl
    have e1 : u 1 = g 0 := by rw [hu]; rfl
    rw [hin] at h1 h2
    rw [e0, e1] at h2
    have h3 : 0 < g 0 ^ 2 + g 1 ^ 2 := by
      have := real_inner_self_eq_norm_sq g
      rw [hin] at this
      have := norm_pos_iff.2 hg
      nlinarith
    have k0 : v 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : (g 0 ^ 2 + g 1 ^ 2) * v 0 = 0)).resolve_left h3.ne'
      linear_combination g 0 * h1 - g 1 * h2
    have k1 : v 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (g 0 ^ 2 + g 1 ^ 2) * v 1 = 0)).resolve_left h3.ne'
      linear_combination g 1 * h1 + g 0 * h2
    ext j; fin_cases j
    · exact k0
    · exact k1
  let L : E2 ≃L[ℝ] ℝ × ℝ :=
    (LinearMap.linearEquivOfInjective (A : E2 →ₗ[ℝ] ℝ × ℝ) hA (by simp)).toContinuousLinearEquiv
  have hLA : (L : E2 →L[ℝ] ℝ × ℝ) = A := by ext1 v; rfl
  have hfd : HasFDerivAt f (innerSL ℝ g) x :=
    hgg ▸ ((hf.differentiableAt one_ne_zero).hasGradientAt).hasFDerivAt
  have hF : HasFDerivAt (fun y => (f y - b, ⟪u, y⟫)) (L : E2 →L[ℝ] ℝ × ℝ) x := by
    rw [hLA]
    exact (hfd.sub_const b).prodMk (innerSL ℝ u).hasFDerivAt
  have hFc : ContDiffAt ℝ 1 (fun y => (f y - b, ⟪u, y⟫)) x :=
    (hf.sub contDiffAt_const).prodMk (innerSL ℝ u).contDiff.contDiffAt
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_c1_chart hFc hF hS
  refine ⟨e, h1, h4, h5, fun y hy => (h2 hy).trans ?_⟩
  rw [h3 y]
  exact sub_eq_zero.symm

/-- `‖v/‖v‖ - v'/‖v'‖‖ ≤ 2‖v-v'‖/‖v‖`. -/
lemma norm_unit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v v' : E}
    (hv : v ≠ 0) (hv' : v' ≠ 0) :
    ‖‖v‖⁻¹ • v - ‖v'‖⁻¹ • v'‖ ≤ 2 * ‖v - v'‖ / ‖v‖ := by
  have h0 := norm_pos_iff.2 hv
  have h0' := norm_pos_iff.2 hv'
  have e : ‖v‖⁻¹ • v - ‖v'‖⁻¹ • v' =
      ‖v‖⁻¹ • ((v - v') + ((‖v'‖ - ‖v‖) * ‖v'‖⁻¹) • v') := by
    match_scalars <;> field_simp
    ring
  have h1 : ‖((‖v'‖ - ‖v‖) * ‖v'‖⁻¹) • v'‖ ≤ ‖v - v'‖ := by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ h0'.ne', mul_one,
      Real.norm_eq_abs, norm_sub_rev v v']
    exact abs_norm_sub_norm_le _ _
  rw [e, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h0).le
  linarith [norm_add_le (v - v') (((‖v'‖ - ‖v‖) * ‖v'‖⁻¹) • v')]

/-! ## The gradient of `h` -/

/-- `q_⊥ ⊥ p`. -/
lemma inner_tanPerp' {c : E3} {y : E3 × E3} (hp : ‖y.2‖ = 1) : ⟪tanPerp c y, y.2⟫ = 0 := by
  rw [tanPerp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp, tanS]; ring

namespace StdGraph

variable {W : StdGraph} {ξ : E2}

/-- `D𝐆(ξ)` is onto `𝐏(ξ)^⊥`: if `u ⊥ 𝐏(ξ)`, then `D𝐆(ξ) δξ = u` for `δξ = π_d R_G⁻¹ u`. -/
lemma dpos_projE {u : E3} (hu : ⟪u, W.vel ξ⟫ = 0) : W.dpos ξ (projE (W.rot.symm u)) = u := by
  obtain ⟨v, hv⟩ : ∃ v, v = W.rot.symm u := ⟨_, rfl⟩
  have huv : u = W.rot (inclE (projE v) + v 2 • e3) := by
    rw [inclE_projE_add, hv, W.rot.apply_symm_apply]
  have h1 := W.inner_rot_vel ξ (projE v) (v 2)
  rw [← huv, hu] at h1
  have h2 : v 2 = ⟪∇ W.G ξ, projE v⟫ :=
    sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (W.N_pos ξ).ne')
  rw [← hv, W.dpos_apply, ← h2, ← huv]

/-- `B_G(ξ) u ⊥ 𝐏(ξ)`. -/
lemma inner_B_vel (h : ContDiffAt ℝ 2 W.G ξ) (u : E3) : ⟪W.B ξ u, W.vel ξ⟫ = 0 := by
  rw [B_symm h, B_vel, inner_zero_right]

end StdGraph

/-- `B_G(ξ) ≥ 0` on `𝐏(ξ)^⊥`. -/
lemma Params.IsGraph.B_nonneg {P : Params} {α : ℝ} {W : StdGraph} {ξ : E2} (hα : 0 ≤ α)
    (h : P.IsGraph α W) (hξ : ξ ∈ W.D) {u : E3} (hu : ⟪u, W.vel ξ⟫ = 0) : 0 ≤ ⟪u, W.B ξ u⟫ := by
  obtain ⟨v, hv⟩ : ∃ v, W.dpos ξ v = u := ⟨_, StdGraph.dpos_projE hu⟩
  have h1 := h.positive_curvature hα hξ v
  rw [inner_neg_right] at h1
  rw [← hv, W.B_dpos, W.inner_dpos_dvel]
  nlinarith [W.N_pos ξ, mul_nonneg hα (sq_nonneg ‖v‖)]

namespace Table

section Defs

variable (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ)

/-- `w = (Id - ⟪q,p⟫ B_G) q_⊥` (Paper `eq:varsigma`), with the origin at the centre of `(i,z)`. -/
def impactW (ξ : E2) : E3 := tanW (T.ctr i z) (W.B ξ : E3 →ₗ[ℝ] E3) (W.phase ξ)

/-- `ς_G = π_d R_G⁻¹ w + ⟪R_G⁻¹ w, e₃⟫ ∇G`. -/
def varsigma (ξ : E2) : E2 :=
  projE (W.rot.symm (T.impactW W i z ξ)) + ⟪W.rot.symm (T.impactW W i z ξ), e3⟫ • ∇ W.G ξ

/-- `ς̂_G = ∇h / ‖∇h‖`, the unit normal of the level sets of `h`. -/
def unitNormal (ξ : E2) : E2 := ‖∇ (T.hAt W i z) ξ‖⁻¹ • ∇ (T.hAt W i z) ξ

end Defs

variable {T : Table} {W : StdGraph} {i : Fin T.k} {z : Fin 3 → ℤ} {ξ ξ' : E2}

lemma impactW_eq : T.impactW W i z ξ = tanPerp (T.ctr i z) (W.phase ξ) -
    tanS (T.ctr i z) (W.phase ξ) • W.B ξ (tanPerp (T.ctr i z) (W.phase ξ)) := rfl

/-- `⟪w, D𝐆 δξ⟫ = ⟪ς_G, δξ⟫`. -/
lemma inner_impactW_dpos (v : E2) : ⟪T.impactW W i z ξ, W.dpos ξ v⟫ = ⟪T.varsigma W i z ξ, v⟫ := by
  rw [W.dpos_apply, ← W.rot.symm.inner_map_map, W.rot.symm_apply_apply, inner_add_right,
    real_inner_smul_right, ← StdGraph.inner_projE, varsigma, inner_add_left, real_inner_smul_left]
  ring

lemma contDiffAt_hAt (h : ContDiffAt ℝ 2 W.G ξ) : ContDiffAt ℝ 1 (T.hAt W i z) ξ := by
  have hp := StdGraph.contDiffAt_phase h
  have h1 : ContDiffAt ℝ 1 (fun ξ => (W.phase ξ).1 - T.ctr i z) ξ := hp.fst.sub contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun ξ => (W.phase ξ).2) ξ := hp.snd
  exact ((h1.sub ((h1.inner ℝ h2).smul h2)).norm_sq ℝ).sub contDiffAt_const

/-- **Paper `eq:varsigma`** If `G` is `𝒞²` near `ξ` then, with `(δq,δp) = D𝔾 δξ` and
`w = (Id - ⟪q,p⟫ B_G) q_⊥`,
`½⟪∇h,δξ⟫ = ⟪q,δq⟫ - ⟪q,p⟫⟪q,δp⟫ = ⟪q_⊥, δq - ⟪q,p⟫ B_G δq⟫ = ⟪w,δq⟫`; hence `∇h = 2 ς_G`, with
`ς_G = π_d R_G⁻¹ w + ⟪R_G⁻¹ w, e₃⟫ ∇G`. -/
theorem gradient_hAt (h : ContDiffAt ℝ 2 W.G ξ) :
    (∀ v : E2, 1 / 2 * ⟪∇ (T.hAt W i z) ξ, v⟫ = ⟪W.pos ξ - T.ctr i z, W.dpos ξ v⟫ -
        tanS (T.ctr i z) (W.phase ξ) * ⟪W.pos ξ - T.ctr i z, W.dvel ξ v⟫ ∧
      1 / 2 * ⟪∇ (T.hAt W i z) ξ, v⟫ = ⟪tanPerp (T.ctr i z) (W.phase ξ),
        W.dpos ξ v - tanS (T.ctr i z) (W.phase ξ) • W.B ξ (W.dpos ξ v)⟫ ∧
      1 / 2 * ⟪∇ (T.hAt W i z) ξ, v⟫ = ⟪T.impactW W i z ξ, W.dpos ξ v⟫) ∧
    ∇ (T.hAt W i z) ξ = (2 : ℝ) • T.varsigma W i z ξ := by
  have hg := ((contDiffAt_hAt (T := T) (i := i) (z := z) h).differentiableAt
    one_ne_zero).hasGradientAt.hasFDerivAt
  have key : ∀ v : E2, 1 / 2 * ⟪∇ (T.hAt W i z) ξ, v⟫ = ⟪T.impactW W i z ξ, W.dpos ξ v⟫ := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => ξ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
    have e0 : ξ = ξ + (0 : ℝ) • v := by simp
    have hq0 : HasFDerivAt W.pos (W.dpos ξ) (ξ + (0 : ℝ) • v) := by
      rw [← e0]; exact StdGraph.hasFDerivAt_pos h
    have hp0 : HasFDerivAt W.vel (W.dvel ξ) (ξ + (0 : ℝ) • v) := by
      rw [← e0]; exact StdGraph.hasFDerivAt_vel h
    have hg0 : HasFDerivAt (T.hAt W i z) (innerSL ℝ (∇ (T.hAt W i z) ξ)) (ξ + (0 : ℝ) • v) := by
      rw [← e0]; exact hg
    have hq : HasDerivAt (fun s : ℝ => W.pos (ξ + s • v)) (W.dpos ξ v) 0 := by
      have := hq0.comp_hasDerivAt (0 : ℝ) hl
      exact this
    have hp : HasDerivAt (fun s : ℝ => W.vel (ξ + s • v)) (W.B ξ (W.dpos ξ v)) 0 := by
      rw [W.B_dpos]
      have := hp0.comp_hasDerivAt (0 : ℝ) hl
      exact this
    have h1 := hasDerivAt_tanH_front (c := T.ctr i z) (r := T.radius i)
      (B := (W.B ξ : E3 →ₗ[ℝ] E3)) (StdGraph.B_symm h) (fun _ => W.norm_vel _) hq hp
      (by rw [← e0]; exact W.inner_dpos_vel ξ v) (by rw [← e0]; exact StdGraph.inner_B_vel h _)
    have h2 : HasDerivAt (fun s : ℝ => T.hAt W i z (ξ + s • v)) ⟪∇ (T.hAt W i z) ξ, v⟫ 0 := by
      have := hg0.comp_hasDerivAt (0 : ℝ) hl
      exact this
    have h3 := h2.unique h1
    rw [← e0] at h3
    rw [h3]
    change 1 / 2 * (2 * ⟪T.impactW W i z ξ, W.dpos ξ v⟫) = _
    ring
  have h1 : ∀ v : E2, ⟪T.impactW W i z ξ, W.dpos ξ v⟫ = ⟪tanPerp (T.ctr i z) (W.phase ξ),
      W.dpos ξ v - tanS (T.ctr i z) (W.phase ξ) • W.B ξ (W.dpos ξ v)⟫ := fun v => by
    rw [impactW_eq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      StdGraph.B_symm h]
  refine ⟨fun v => ⟨?_, (key v).trans (h1 v), key v⟩, ext_inner_right ℝ fun v => ?_⟩
  · rw [key, h1, inner_sub_right, real_inner_smul_right, inner_tanPerp (W.inner_dpos_vel ξ v),
      inner_tanPerp (StdGraph.inner_B_vel h _), W.B_dpos]
    rfl
  · rw [real_inner_smul_left, ← inner_impactW_dpos, ← key]
    ring

/-! ## A pair near tangency -/

section Near

variable {P : Params} {ℓ : StdPair}

/-- **Paper `eq:qperp`** If `ℓ` is near tangency and `δ ≤ T.δtg c b`, a positive threshold depending
only on the table and on `b`, then `‖q_⊥‖ ≥ (2κ)⁻¹` on `D`, `κ⁻¹ = radius i`. -/
theorem qperp_ge (hδ : P.δ ≤ T.δtg P.toTableConst P.b)
    (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z) (hξ : ξ ∈ ℓ.D) :
    T.radius i / 2 ≤ ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ := by
  refine norm_tanPerp_ge ((hN.abs_h_le ξ hξ).trans ?_)
  have h1 := P.one_le_Cg P.b_pos
  have h2 := T.rmin_pos
  have h3 := pow_le_pow_left₀ h2.le (T.rmin_le i) 2
  rw [δtg, le_div_iff₀ (by linarith)] at hδ
  linarith

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
  (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)

include hℓ hN in
/-- `‖∇h‖ ≥ 2‖w‖ ≥ 2‖q_⊥‖` on `D`. -/
lemma norm_gradient_ge (hξ : ξ ∈ ℓ.D) :
    2 * ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by
  have hG := hℓ.graph.contDiffAt_of_mem hξ
  have h1 : ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ ≤ ‖T.impactW ℓ.toStdGraph i z ξ‖ :=
    (norm_tanPerp_le_tanW (y := ℓ.phase ξ) (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (ℓ.norm_vel ξ)
      (fun _ hv => hℓ.graph.B_nonneg P.a_pos.le hξ hv) (hN.inner_nonpos ξ hξ)).2
  obtain ⟨w, hw⟩ : ∃ w, w = T.impactW ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  have hperp : ⟪w, ℓ.vel ξ⟫ = 0 := by
    rw [hw, impactW_eq, inner_sub_left, real_inner_smul_left, StdGraph.inner_B_vel hG, mul_zero,
      sub_zero]
    exact inner_tanPerp' (y := ℓ.phase ξ) (ℓ.norm_vel ξ)
  obtain ⟨v, hv⟩ : ∃ v, v = projE (ℓ.rot.symm w) := ⟨_, rfl⟩
  have hd : ℓ.dpos ξ v = w := by rw [hv]; exact StdGraph.dpos_projE hperp
  have h2 := ((gradient_hAt (T := T) (i := i) (z := z) hG).1 v).2.2
  rw [hd, ← hw, real_inner_self_eq_norm_sq] at h2
  have h3 := ℓ.norm_le_norm_dpos ξ v
  rw [hd] at h3
  have h4 := real_inner_le_norm (∇ (T.hAt ℓ.toStdGraph i z) ξ) v
  rw [← hw] at h1
  have h5 : 2 * ‖w‖ ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h0
      have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (∇ (T.hAt ℓ.toStdGraph i z) ξ))
      nlinarith
  linarith

include hP hℓ hN in
/-- **Paper `eq:varsigma-hoelder`** `‖ς_G(ξ) - ς_G(ξ')‖ ≤ C_ς (1+Z) ‖q(ξ)-q(ξ')‖^γ` on `D`, with
`C_ς = c.Cς b` depending only on the table and on `b`. -/
theorem varsigma_hoelder (hξ : ξ ∈ ℓ.D) (hξ' : ξ' ∈ ℓ.D) :
    ‖T.varsigma ℓ.toStdGraph i z ξ - T.varsigma ℓ.toStdGraph i z ξ'‖ ≤
      P.Cς P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ := by
  have hb := inv_pos.2 P.b_pos
  have hZ := P.Z_pos
  have hR := P.R₀_pos
  have hL0 := P.lipS_nonneg P.b_pos
  obtain ⟨ζ, hζ, hc, hcτ⟩ := hN.first
  have hm := meets_of_isCol (c := P.toTableConst) hζ hc hcτ
  have hq := hm.norm_le hP hℓ.graph hξ
  have hq' := hm.norm_le hP hℓ.graph hξ'
  have hv := norm_vel_sub_le_inv P.a_pos.le hℓ.graph hξ hξ'
  have hS := abs_tanS_sub_le (c := T.ctr i z) (y := ℓ.phase ξ) (y' := ℓ.phase ξ')
    (ℓ.norm_vel ξ) hq' hv
  have hSb := abs_tanS_le (c := T.ctr i z) (y := ℓ.phase ξ) (ℓ.norm_vel ξ) hq
  have hSb' := abs_tanS_le (c := T.ctr i z) (y := ℓ.phase ξ') (ℓ.norm_vel ξ') hq'
  have hB := hℓ.graph.norm_B_le hξ
  have hB' := hℓ.graph.norm_B_le hξ'
  have hBB := hℓ.graph.holder_B_le hξ hξ'
  have hgr := (hℓ.graph.smallLeaf P.a_pos.le).norm_grad_sub_le_vel hξ' hξ
  have hgr1 := (hℓ.graph.smallLeaf P.a_pos.le).norm_grad_le_one hξ
  have hd1 : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ≤ 1 :=
    (hℓ.graph.norm_pos_sub_lt hξ hξ').le.trans (hP.two_δ_le i)
  change ‖ℓ.pos ξ - T.ctr i z‖ ≤ _ at hq
  change ‖ℓ.pos ξ' - T.ctr i z‖ ≤ _ at hq'
  change _ ≤ _ * ‖ℓ.pos ξ - ℓ.pos ξ'‖ at hS
  obtain ⟨d, hd⟩ : ∃ d, d = ‖ℓ.pos ξ - ℓ.pos ξ'‖ := ⟨_, rfl⟩
  obtain ⟨dγ, hdγ⟩ : ∃ dγ, dγ = d ^ P.γ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  rw [← hd] at hv hS hBB hd1 ⊢
  rw [← hdγ] at hBB ⊢
  have hγ0 : 0 ≤ dγ := hdγ ▸ Real.rpow_nonneg hd0 _
  have hdd : d ≤ dγ := by
    rw [hdγ]
    exact Real.self_le_rpow_of_le_one hd0 hd1 (by linarith [P.γ_lt])
  obtain ⟨L, hL⟩ : ∃ L, L = lipS P.b⁻¹ P.R₀ := ⟨_, rfl⟩
  have hLdef : L = 1 + P.R₀ * P.b⁻¹ := hL
  rw [← hL] at hS hL0
  obtain ⟨S, hSd⟩ : ∃ S, S = tanS (T.ctr i z) (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨S', hSd'⟩ : ∃ S', S' = tanS (T.ctr i z) (ℓ.phase ξ') := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = tanPerp (T.ctr i z) (ℓ.phase ξ) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = tanPerp (T.ctr i z) (ℓ.phase ξ') := ⟨_, rfl⟩
  rw [← hSd, ← hSd'] at hS
  rw [← hSd] at hSb
  rw [← hSd'] at hSb'
  have hub : ∀ y : E3 × E3, ‖y.2‖ = 1 → ‖y.1 - T.ctr i z‖ ≤ P.R₀ →
      ‖tanPerp (T.ctr i z) y‖ ≤ P.R₀ := fun y hy hy' => by
    refine le_trans ?_ hy'
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_tanPerp_sq hy]
    linarith [sq_nonneg (tanS (T.ctr i z) y)]
  have hu1 : ‖u‖ ≤ P.R₀ := hu ▸ hub (ℓ.phase ξ) (ℓ.norm_vel ξ) hq
  have hu1' : ‖u'‖ ≤ P.R₀ := hu' ▸ hub (ℓ.phase ξ') (ℓ.norm_vel ξ') hq'
  -- `q_⊥`
  have huu : ‖u - u'‖ ≤ 2 * L * d := by
    have e : u - u' = (ℓ.pos ξ - ℓ.pos ξ') - ((S - S') • ℓ.vel ξ + S' • (ℓ.vel ξ - ℓ.vel ξ')) := by
      rw [hu, hu', tanPerp, tanPerp, ← hSd, ← hSd']
      simp only [StdGraph.phase]
      module
    have h1 := norm_sub_le (ℓ.pos ξ - ℓ.pos ξ') ((S - S') • ℓ.vel ξ + S' • (ℓ.vel ξ - ℓ.vel ξ'))
    have h2 := norm_add_le ((S - S') • ℓ.vel ξ) (S' • (ℓ.vel ξ - ℓ.vel ξ'))
    rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 := mul_le_mul hSb' hv (norm_nonneg _) hR.le
    rw [← e, ← hd] at h1
    have h4 : P.R₀ * (P.b⁻¹ * d) = (L - 1) * d := by rw [hLdef]; ring
    rw [h4] at h3
    linarith
  -- `w`
  obtain ⟨w, hw⟩ : ∃ w, w = T.impactW ℓ.toStdGraph i z ξ := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = T.impactW ℓ.toStdGraph i z ξ' := ⟨_, rfl⟩
  have hBu : ‖ℓ.B ξ u‖ ≤ P.Z * P.R₀ :=
    ((ℓ.B ξ).le_opNorm u).trans (mul_le_mul hB hu1 (norm_nonneg _) hZ.le)
  have hBu' : ‖ℓ.B ξ' u'‖ ≤ P.Z * P.R₀ :=
    ((ℓ.B ξ').le_opNorm u').trans (mul_le_mul hB' hu1' (norm_nonneg _) hZ.le)
  have hww : ‖w - w'‖ ≤ (2 * L + L * P.R₀ + P.R₀ ^ 2 + P.R₀ * (2 * L)) * (1 + P.Z) * dγ := by
    have e : w - w' = (u - u') - ((S - S') • ℓ.B ξ u + S' • ((ℓ.B ξ - ℓ.B ξ') u) +
        S' • ℓ.B ξ' (u - u')) := by
      rw [hw, hw', impactW_eq, impactW_eq, ← hSd, ← hSd', ← hu, ← hu', sub_apply, map_sub]
      module
    have h1 := norm_sub_le (u - u') ((S - S') • ℓ.B ξ u + S' • ((ℓ.B ξ - ℓ.B ξ') u) +
        S' • ℓ.B ξ' (u - u'))
    have h2 := norm_add₃_le (a := (S - S') • ℓ.B ξ u) (b := S' • ((ℓ.B ξ - ℓ.B ξ') u))
      (c := S' • ℓ.B ξ' (u - u'))
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have h3 := mul_le_mul hS hBu (norm_nonneg _) (by positivity)
    have h4 : ‖(ℓ.B ξ - ℓ.B ξ') u‖ ≤ P.Z * dγ * P.R₀ :=
      ((ℓ.B ξ - ℓ.B ξ').le_opNorm u).trans (mul_le_mul hBB hu1 (norm_nonneg _) (by positivity))
    have h5 := mul_le_mul hSb' h4 (norm_nonneg _) hR.le
    have h6 : ‖ℓ.B ξ' (u - u')‖ ≤ P.Z * (2 * L * d) :=
      ((ℓ.B ξ').le_opNorm _).trans (mul_le_mul hB' huu (norm_nonneg _) hZ.le)
    have h7 := mul_le_mul hSb' h6 (norm_nonneg _) hR.le
    rw [← e] at h1
    have k1 : 2 * L * d ≤ 2 * L * dγ := by gcongr
    have k2 : L * d * (P.Z * P.R₀) ≤ L * dγ * (P.Z * P.R₀) := by gcongr
    have k3 : P.R₀ * (P.Z * (2 * L * d)) ≤ P.R₀ * (P.Z * (2 * L * dγ)) := by gcongr
    have k4 : 0 ≤ (L * P.R₀ + P.R₀ ^ 2 + P.R₀ * (2 * L)) * dγ + 2 * L * P.Z * dγ := by positivity
    linarith
  have hwb : ‖w'‖ ≤ (P.R₀ + P.R₀ ^ 2) * (1 + P.Z) := by
    have h1 := norm_sub_le u' (S' • ℓ.B ξ' u')
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul hSb' hBu' (norm_nonneg _) hR.le
    rw [hw', impactW_eq, ← hSd', ← hu']
    have : 0 ≤ P.R₀ * P.Z + P.R₀ ^ 2 := by positivity
    linarith
  -- `ς_G`
  have e : T.varsigma ℓ.toStdGraph i z ξ - T.varsigma ℓ.toStdGraph i z ξ' =
      projE (ℓ.rot.symm (w - w')) + (⟪ℓ.rot.symm (w - w'), e3⟫ • ∇ ℓ.G ξ +
        ⟪ℓ.rot.symm w', e3⟫ • (∇ ℓ.G ξ - ∇ ℓ.G ξ')) := by
    rw [varsigma, varsigma, ← hw, ← hw', map_sub, map_sub, inner_sub_left]
    module
  have he3 : ∀ x : E3, |⟪ℓ.rot.symm x, e3⟫| ≤ ‖x‖ := fun x => by
    have := abs_real_inner_le_norm (ℓ.rot.symm x) e3
    rwa [norm_e3, mul_one, LinearIsometryEquiv.norm_map] at this
  have h1 := norm_add_le (projE (ℓ.rot.symm (w - w'))) (⟪ℓ.rot.symm (w - w'), e3⟫ • ∇ ℓ.G ξ +
        ⟪ℓ.rot.symm w', e3⟫ • (∇ ℓ.G ξ - ∇ ℓ.G ξ'))
  have h2 := norm_add_le (⟪ℓ.rot.symm (w - w'), e3⟫ • ∇ ℓ.G ξ)
    (⟪ℓ.rot.symm w', e3⟫ • (∇ ℓ.G ξ - ∇ ℓ.G ξ'))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  have h3 := (norm_projE_le (ℓ.rot.symm (w - w'))).trans (LinearIsometryEquiv.norm_map _ _).le
  have h4 := mul_le_mul (he3 (w - w')) hgr1 (norm_nonneg _) (norm_nonneg _)
  have h5 : ‖∇ ℓ.G ξ - ∇ ℓ.G ξ'‖ ≤ 2 * (P.b⁻¹ * dγ) :=
    hgr.trans (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hdd hb.le))
      two_pos.le)
  have h6 := mul_le_mul ((he3 w').trans hwb) h5 (norm_nonneg _) (by positivity)
  rw [e, TableConst.Cς, ← hL]
  linarith

include hP hℓ hN in
/-- **Paper `lem:singularity`** Let `ℓ` be a (generalized) standard pair of the table `T` near tangency,
with the obstacle `(i,z)` of curvature `κ = (radius i)⁻¹`, and let `δ ≤ T.δtg c b`, a positive
threshold depending only on the table and on `b` (through `C_g`). Then:

on `D` the function `h` is `𝒞¹` and `‖∇h‖ ≥ (2κ)⁻¹`; the tangency set `𝒮₀` and all the level
sets `𝒮_b` (in particular those with `b < 0`) are `𝒞¹` curves, i.e. one dimensional embedded `𝒞¹`
submanifolds of the plane (`IsC1Curve`), possibly empty or not connected;

moreover, the unit normals `ς̂_G = ∇h/‖∇h‖` satisfy, for all `ξ, ξ' ∈ D`,
`‖ς̂_G(ξ) - ς̂_G(ξ')‖ ≤ C (1+Z) ‖q(ξ)-q(ξ')‖^γ ≤ 2 C (1+Z) δ^γ`, with `C = T.Cn c b` depending only
on the table and on `b`. -/
theorem singularity (hδ : P.δ ≤ T.δtg P.toTableConst P.b) :
    0 < T.δtg P.toTableConst P.b ∧
    (ContDiffOn ℝ 1 (T.hAt ℓ.toStdGraph i z) ℓ.D ∧
      (∀ ξ ∈ ℓ.D, T.radius i / 2 ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖) ∧
      IsC1Curve (T.S₀ ℓ.toStdGraph i z) ∧ ∀ b, IsC1Curve (T.Strata ℓ.toStdGraph i z b)) ∧
    ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖T.unitNormal ℓ.toStdGraph i z ξ‖ = 1 ∧
      ‖T.unitNormal ℓ.toStdGraph i z ξ - T.unitNormal ℓ.toStdGraph i z ξ'‖ ≤
        T.Cn P.toTableConst P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ ∧
      T.Cn P.toTableConst P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ ≤
        2 * T.Cn P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := by
  have hr := T.radius_pos i
  have hm := T.rmin_pos
  have hC := P.Cς_nonneg P.b_pos
  have hZ := P.Z_pos
  have hCn : 0 ≤ T.Cn P.toTableConst P.b := by unfold Cn; positivity
  have hgrad : ∀ ξ ∈ ℓ.D, T.radius i / 2 ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := fun ξ hξ => by
    have := norm_gradient_ge hℓ hN hξ
    linarith [qperp_ge hδ hN hξ]
  have hne : ∀ ξ ∈ ℓ.D, ∇ (T.hAt ℓ.toStdGraph i z) ξ ≠ 0 := fun ξ hξ =>
    norm_pos_iff.1 ((half_pos hr).trans_le (hgrad ξ hξ))
  have hcd : ∀ ξ ∈ ℓ.D, ContDiffAt ℝ 1 (T.hAt ℓ.toStdGraph i z) ξ := fun ξ hξ =>
    contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hξ)
  have hlev : ∀ b, IsC1Curve (T.Strata ℓ.toStdGraph i z b) := fun b =>
    isC1Curve_level fun x hx => ⟨hcd x hx.1, hne x hx.1, by
      filter_upwards [hℓ.graph.mem_nhds hx.1] with y hy using ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩⟩
  refine ⟨T.δtg_pos P.b_pos, ⟨fun ξ hξ => (hcd ξ hξ).contDiffWithinAt, hgrad, hlev 0, hlev⟩,
    fun ξ hξ ξ' hξ' => ⟨?_, ?_, ?_⟩⟩
  · rw [unitNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne ξ hξ))]
  · have h1 := varsigma_hoelder hP hℓ hN hξ hξ'
    have h2 := norm_unit_sub_le (hne ξ hξ) (hne ξ' hξ')
    have h3 : ‖∇ (T.hAt ℓ.toStdGraph i z) ξ - ∇ (T.hAt ℓ.toStdGraph i z) ξ'‖ =
        2 * ‖T.varsigma ℓ.toStdGraph i z ξ - T.varsigma ℓ.toStdGraph i z ξ'‖ := by
      rw [(gradient_hAt (hℓ.graph.contDiffAt_of_mem hξ)).2,
        (gradient_hAt (hℓ.graph.contDiffAt_of_mem hξ')).2, ← smul_sub, norm_smul]
      norm_num
    refine h2.trans ?_
    have h4 : T.rmin / 2 ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by
      linarith [hgrad ξ hξ, T.rmin_le i]
    have h0 : 0 ≤ ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ := Real.rpow_nonneg (norm_nonneg _) _
    rw [h3, div_le_iff₀ (by linarith)]
    have e : T.Cn P.toTableConst P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ * (T.rmin / 2) =
        2 * (2 * (P.Cς P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ)) := by
      rw [Cn]; field_simp; ring
    calc 2 * (2 * ‖T.varsigma ℓ.toStdGraph i z ξ - T.varsigma ℓ.toStdGraph i z ξ'‖)
        ≤ 2 * (2 * (P.Cς P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ)) := by linarith
      _ = _ := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  · have h1 : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ ≤ 2 * P.δ ^ P.γ := by
      refine (Real.rpow_le_rpow (norm_nonneg _) (hℓ.graph.norm_pos_sub_lt hξ hξ').le
        P.γ_pos.le).trans ?_
      rw [Real.mul_rpow two_pos.le P.δ_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg P.δ_pos.le _)
      exact Real.rpow_le_self_of_one_le one_le_two (by linarith [P.γ_lt])
    calc T.Cn P.toTableConst P.b * (1 + P.Z) * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ
        ≤ T.Cn P.toTableConst P.b * (1 + P.Z) * (2 * P.δ ^ P.γ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

end Near

end Table

end Billiard3D

end
