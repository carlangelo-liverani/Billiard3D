module

public import Billiard3D.Setting.TangencyGeometry
public import Billiard3D.Coupling.CurvatureCore

/-!
# The points of a standard pair at a collision (Paper `sec:graph-inv`, first part)

`ℓ` is a generalized standard pair of the table `T`, `t` an admissible step for `ℓ` with the obstacle
`(i,z)`, of curvature `κ = (radius i)⁻¹`, and some point of the pair collides.

* `Table.cosAt`, `Table.tauAt`, `Table.qAt`, `Table.nAt`: `cos φ(ξ)`, `τ(ξ)`, `q₋(ξ)` (the explicit
  functions of Paper `eq:tau-explicit`) and the normal `n(ξ)`.
* `Table.ColPt`: what is known at a point `ξ ∈ D_c` (`Table.colPt`).
* `Table.tauY_reg`: Paper `sublem:tauYreg`.
* `Table.ColPt.gaps`: the gaps of `τ`, `cos φ`, `n`, `p₊`, `η₊` are at most `C d`, with
  `d = ‖q(t,ξ)-q(t,ξ')‖`.
* `Table.ColPt.hasFDerivAt_im`, `Table.hasFDerivAt_im_free`: the differential of `ξ ↦ Φ_t(𝔾(ξ))`.

Constants: `c.Yc b`, `c.Yt b`, `c.Yq b`, `c.Cy b` and `T.Cgap c b`; they depend only on the table
and on `b`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology

noncomputable section

namespace Billiard3D

/-! ## Constants -/

/-- Lipschitz constant of `cos φ` with respect to the distance of the images. -/
def TableConst.Yc (c : TableConst) (b : ℝ) : ℝ := (4 / c.τmin + b⁻¹) / 2

/-- Lipschitz constant of `τ`. -/
def TableConst.Yt (c : TableConst) (b : ℝ) : ℝ := lipS b⁻¹ c.R₀ + c.κ⁻¹ * c.Yc b

/-- Lipschitz constant of `q₋`. -/
def TableConst.Yq (c : TableConst) (b : ℝ) : ℝ := 1 + c.Yt b + c.τmax * b⁻¹

/-- The constant of Paper `sublem:tauYreg`. -/
def TableConst.Cy (c : TableConst) (b : ℝ) : ℝ := c.Yt b + c.Yc b + c.Yq b + 4 / c.τmin

/-- The constant for the gaps of `τ`, `cos φ`, `n`, `p₊`, `η₊`. -/
def Table.Cgap (T : Table) (c : TableConst) (b : ℝ) : ℝ := (T.rmin⁻¹ + 1) * c.Cy b

section Const

variable {T : Table} {c : TableConst} {b : ℝ}

lemma TableConst.Y_nonneg (hb : 0 < b) : 0 ≤ c.Yc b ∧ 0 ≤ c.Yt b ∧ 0 ≤ c.Yq b ∧ 0 ≤ c.Cy b := by
  have h1 := c.τmin_pos
  have h2 := c.τmax_pos
  have h3 := c.κ_pos
  have h4 := c.lipS_nonneg hb
  have a1 : 0 ≤ c.Yc b := by unfold Yc; positivity
  have a2 : 0 ≤ c.Yt b := by unfold Yt; positivity
  have a3 : 0 ≤ c.Yq b := by unfold Yq; positivity
  refine ⟨a1, a2, a3, ?_⟩
  unfold Cy; positivity

lemma Table.Cgap_nonneg (hb : 0 < b) : 0 ≤ T.Cgap c b := by
  have := T.rmin_pos
  have := (c.Y_nonneg hb).2.2.2
  unfold Cgap; positivity

lemma Table.Cy_le_Cgap (hb : 0 < b) : c.Cy b ≤ T.Cgap c b := by
  have := T.rmin_pos
  have h := (c.Y_nonneg hb).2.2.2
  have : 0 ≤ T.rmin⁻¹ * c.Cy b := by positivity
  unfold Cgap; linarith

end Const

/-! ## The curvature of a graph in `Γ` -/

namespace Params.IsGraph

variable {P : Params} {α : ℝ} {W : StdGraph} {ξ : E2} (hα : 0 ≤ α) (h : P.IsGraph α W)
  (hξ : ξ ∈ W.D)
include hα h hξ

/-- `B_G(ξ) ≥ 0` on `ℝ³`. -/
lemma B_nonneg' (u : E3) : 0 ≤ ⟪u, W.B ξ u⟫ :=
  nonneg_of_perp (B := (W.B ξ : E3 →ₗ[ℝ] E3)) (b := 0) (W.norm_vel ξ) le_rfl
    (StdGraph.B_symm (h.contDiffAt_of_mem hξ)) (W.B_vel ξ)
    (fun w hw => by rw [zero_mul]; exact h.B_nonneg hα hξ hw) u

/-- `‖B_G(ξ) u‖ ≤ b⁻¹ ‖u‖`, from the cone condition. (the paper uses the upper bound `Z₀ ≤ b⁻¹` of
`eq:Bbound`.) -/
lemma norm_B_apply_le (u : E3) : ‖W.B ξ u‖ ≤ P.b⁻¹ * ‖u‖ := by
  have hb := P.b_pos
  -- vectors orthogonal to `p`
  have key : ∀ w : E3, ⟪w, W.vel ξ⟫ = 0 → P.b * ‖W.B ξ w‖ ≤ ‖w‖ := fun w hw => by
    obtain ⟨v, rfl⟩ : ∃ v, W.dpos ξ v = w := ⟨_, StdGraph.dpos_projE hw⟩
    have h1 := (h.fderiv_mem_infCone hξ v).2
    rw [(StdGraph.hasFDerivAt_phase (h.contDiffAt_of_mem hξ)).fderiv,
      ContinuousLinearMap.prod_apply, ← W.B_dpos] at h1
    have h2 := real_inner_le_norm (W.dpos ξ v) (W.B ξ (W.dpos ξ v))
    rcases (norm_nonneg (W.B ξ (W.dpos ξ v))).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h0
      have := mul_nonneg hα (sq_nonneg ‖W.dpos ξ v‖)
      change α * ‖W.dpos ξ v‖ ^ 2 + P.b * ‖W.B ξ (W.dpos ξ v)‖ ^ 2 ≤ _ at h1
      nlinarith
  have hp := W.norm_vel ξ
  have e : W.B ξ u = W.B ξ (perp (W.vel ξ) u) := by
    rw [perp_apply, map_sub, map_smul, W.B_vel, smul_zero, sub_zero]
  rw [e, le_inv_mul_iff₀ hb]
  exact (key _ (inner_perp_left_self hp u)).trans (norm_perp_le hp u)

end Params.IsGraph

namespace Table

/-! ## The collision of `𝔾(ξ)` -/

section Defs

variable (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (ξ : E2)

/-- `cos φ(ξ) = κ √(-h(ξ))` (Paper `eq:tau-explicit`). -/
def cosAt : ℝ := tanCos (T.ctr i z) (T.radius i) (W.phase ξ)

/-- `τ(ξ) = -⟪q,p⟫ - κ⁻¹ cos φ` (Paper `eq:tau-explicit`). -/
def tauAt : ℝ := tanTau (T.ctr i z) (T.radius i) (W.phase ξ)

/-- `q₋(ξ) = q + τ p` (Paper `eq:tau-explicit`). -/
def qAt : E3 := tanPoint (T.ctr i z) (T.radius i) (W.phase ξ)

/-- The normal `n(ξ) = κ q₋(ξ)`, with the origin at the centre of the obstacle. -/
def nAt : E3 := (T.radius i)⁻¹ • (T.qAt W i z ξ - T.ctr i z)

end Defs

/-- What is known at a point `ξ` whose orbit collides in the step `t`, with the obstacle `(i,z)`. -/
structure ColPt (T : Table) (c : TableConst) (W : StdGraph) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (ξ : E2) : Prop where
  mem : ξ ∈ W.D
  hit : ∃ H : Hit (T.ctr i z) (T.radius i) (W.phase ξ), H.τ = T.tauAt W i z ξ ∧
    H.point = T.qAt W i z ξ ∧ H.normal = T.nAt W i z ξ ∧ T.flow t (W.phase ξ) = H.state t
  tau1_eq : T.tau1 (W.phase ξ) = T.tauAt W i z ξ
  cos_eq : -⟪W.vel ξ, T.nAt W i z ξ⟫ = T.cosAt W i z ξ
  cos_pos : 0 < T.cosAt W i z ξ
  le_tau : c.τmin / 4 ≤ T.tauAt W i z ξ
  le_s : c.τmin / 4 ≤ t - T.tauAt W i z ξ
  t_le : t ≤ c.τmax

section Step

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2}

/-- The points of `D_c` collide, as in Paper `lem:one-obstacle` (second statement). -/
lemma colPt (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ) (hδ : P.δ ≤ P.δ₀ P.b)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t) (hξ : ξ ∈ T.Dc ℓ.toStdGraph i z) :
    T.ColPt P.toTableConst ℓ.toStdGraph t i z ξ := by
  have hτ := P.τmin_pos
  obtain ⟨h1, h2⟩ := one_obstacle_b hP hℓ hδ hs hcol
  obtain ⟨hc, c1, c2, c3⟩ := h2 ξ hξ
  have hcb : T.ColBy (ℓ.phase ξ) t := by
    have := hξ; rw [h1] at this; exact this.2
  obtain ⟨-, s2, s3, s4⟩ := hs.col ξ hξ.1 (hcb.mono (by linarith))
  have hn : (Table.hit hc).normal = T.nAt ℓ.toStdGraph i z ξ := by rw [Hit.normal, c3]; rfl
  refine ⟨hξ.1, ⟨Table.hit hc, c2, c3, hn, ?_⟩, c2, by rw [← hn]; exact c1, ?_, ?_, ?_, hs.t_le⟩
  · exact flow_eq_hit_state hc hcb.2 fun h => s4 (h.mono (by linarith))
  · exact mul_pos (inv_pos.2 (T.radius_pos i)) (Real.sqrt_pos.2 (neg_pos.2 hξ.2))
  · rw [show T.tauAt ℓ.toStdGraph i z ξ = T.tau1 (ℓ.phase ξ) from c2.symm]; exact s2
  · rw [show T.tauAt ℓ.toStdGraph i z ξ = T.tau1 (ℓ.phase ξ) from c2.symm]; linarith

namespace ColPt

variable {c : TableConst} {W : StdGraph} (h : T.ColPt c W t i z ξ)
include h

lemma norm_n : ‖T.nAt W i z ξ‖ = 1 := by
  obtain ⟨H, -, -, e, -⟩ := h.hit
  rw [← e]; exact H.norm_normal (T.radius_pos i)

lemma inner_neg : ⟪W.vel ξ, T.nAt W i z ξ⟫ < 0 := by linarith [h.cos_eq, h.cos_pos]

lemma tau_nonneg : 0 ≤ T.tauAt W i z ξ := by linarith [h.le_tau, c.τmin_pos]

lemma s_nonneg : 0 ≤ t - T.tauAt W i z ξ := by linarith [h.le_s, c.τmin_pos]

lemma tau_le : T.tauAt W i z ξ ≤ c.τmax := by linarith [h.le_s, c.τmin_pos, h.t_le]

lemma s_le : t - T.tauAt W i z ξ ≤ c.τmax := by linarith [h.le_tau, c.τmin_pos, h.t_le]

lemma cos_le_one : T.cosAt W i z ξ ≤ 1 := by
  have := (abs_le.1 (abs_cos_le h.norm_n (W.norm_vel ξ))).1
  linarith [h.cos_eq]

/-- `p(t,ξ) = p₊ = 𝓡 p`. -/
lemma imVel_eq : T.imVel W t ξ = reflOp (T.nAt W i z ξ) (W.vel ξ) := by
  obtain ⟨H, -, -, e, e'⟩ := h.hit
  rw [imVel, e', ← e]; rfl

end ColPt

/-! ## Paper `sublem:tauYreg` -/

/-- The estimates of Paper `sublem:tauYreg` for two colliding points, with `‖q-q'‖ ≤ d`,
`d = ‖q(t,ξ)-q(t,ξ')‖`. -/
lemma ColPt.lip {α : ℝ} {W : StdGraph} (hP : T.IsConst P.toTableConst) (hα : 0 ≤ α)
    (hW : P.IsGraph α W) (h : T.ColPt P.toTableConst W t i z ξ)
    (h' : T.ColPt P.toTableConst W t i z ξ')
    (hsep : ‖W.pos ξ - W.pos ξ'‖ ≤ ‖T.imPos W t ξ - T.imPos W t ξ'‖) :
    ‖W.vel ξ - W.vel ξ'‖ ≤ P.b⁻¹ * ‖T.imPos W t ξ - T.imPos W t ξ'‖ ∧
    |T.tauAt W i z ξ - T.tauAt W i z ξ'| ≤ P.Yt P.b * ‖T.imPos W t ξ - T.imPos W t ξ'‖ ∧
    |T.cosAt W i z ξ - T.cosAt W i z ξ'| ≤ P.Yc P.b * ‖T.imPos W t ξ - T.imPos W t ξ'‖ ∧
    ‖T.qAt W i z ξ - T.qAt W i z ξ'‖ ≤ P.Yq P.b * ‖T.imPos W t ξ - T.imPos W t ξ'‖ ∧
    ‖T.imVel W t ξ - T.imVel W t ξ'‖ ≤
      4 / P.τmin * ‖T.imPos W t ξ - T.imPos W t ξ'‖ := by
  have hr := T.radius_pos i
  have hb := P.b_pos
  have hb' := inv_pos.2 hb
  have hτ := P.τmin_pos
  obtain ⟨d, hd⟩ : ∃ d, d = ‖T.imPos W t ξ - T.imPos W t ξ'‖ := ⟨_, rfl⟩
  rw [← hd] at hsep ⊢
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hv := norm_vel_sub_le_inv hα hW h.mem h'.mem
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hsep hb'.le)
  obtain ⟨H, a1, a2, a3, a4⟩ := h.hit
  obtain ⟨H', b1, b2, b3, b4⟩ := h'.hit
  -- `p(t)`, from `eq:m-identity`
  have hm : 0 ≤ fm (W.phase ξ) (W.phase ξ') :=
    (abs_nonneg _).trans (hW.monotone _ (W.mem_leaf h.mem) _ (W.mem_leaf h'.mem))
  have hsec := H.secant hr H' (W.norm_vel ξ) (W.norm_vel ξ') t
  rw [← a4, ← b4, a1, b1] at hsec
  have hpout : H'.pout - H.pout = T.imVel W t ξ' - T.imVel W t ξ := by
    rw [imVel, imVel, a4, b4]; rfl
  rw [hpout] at hsec
  have hfm : fm (T.flow t (W.phase ξ)) (T.flow t (W.phase ξ')) ≤
      d * ‖T.imVel W t ξ - T.imVel W t ξ'‖ := by
    rw [hd, norm_sub_rev (T.imPos W t ξ), norm_sub_rev (T.imVel W t ξ)]
    exact real_inner_le_norm _ _
  have hP' : ‖T.imVel W t ξ - T.imVel W t ξ'‖ ≤ 4 / P.τmin * d := by
    rw [norm_sub_rev (T.imVel W t ξ')] at hsec
    obtain ⟨u, hu⟩ : ∃ u, u = ‖T.imVel W t ξ - T.imVel W t ξ'‖ := ⟨_, rfl⟩
    rw [← hu] at hsec hfm ⊢
    have hu0 : 0 ≤ u := hu ▸ norm_nonneg _
    have h1 : P.τmin / 4 * u ^ 2 ≤ d * u := by
      have := mul_le_mul_of_nonneg_right
        (show P.τmin / 4 ≤ (2 * t - T.tauAt W i z ξ - T.tauAt W i z ξ') / 2 by
          linarith [h.le_s, h'.le_s]) (sq_nonneg u)
      linarith
    have h2 : P.τmin / 4 * u ≤ d := by
      rcases hu0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact hd0
      · exact le_of_mul_le_mul_right (by rw [mul_assoc, ← sq]; exact h1) h0
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    linarith
  -- `cos φ`, from the collision law
  have hk : |T.cosAt W i z ξ - T.cosAt W i z ξ'| ≤ P.Yc P.b * d := by
    have e1 : ∀ {ζ} (g : T.ColPt P.toTableConst W t i z ζ),
        2 * T.cosAt W i z ζ = ‖T.imVel W t ζ - W.vel ζ‖ := fun {ζ} g => by
      have e2 : T.imVel W t ζ - W.vel ζ = (2 * T.cosAt W i z ζ) • T.nAt W i z ζ := by
        rw [g.imVel_eq, reflOp_apply, ← g.cos_eq]; module
      rw [e2, norm_smul, g.norm_n, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [g.cos_pos])]
    have e3 := abs_norm_sub_norm_le (T.imVel W t ξ - W.vel ξ) (T.imVel W t ξ' - W.vel ξ')
    rw [← e1 h, ← e1 h', ← mul_sub, abs_mul, abs_two] at e3
    have e4 : (T.imVel W t ξ - W.vel ξ) - (T.imVel W t ξ' - W.vel ξ') =
        (T.imVel W t ξ - T.imVel W t ξ') - (W.vel ξ - W.vel ξ') := by abel
    have e5 := norm_sub_le (T.imVel W t ξ - T.imVel W t ξ') (W.vel ξ - W.vel ξ')
    rw [← e4] at e5
    rw [TableConst.Yc]
    linarith
  -- `τ`
  have hmeets : T.Meets P.toTableConst W i z :=
    ⟨ξ, h.mem, T.tauAt W i z ξ, h.tau_nonneg, h.tau_le, by
      have := H.on_sphere; rw [a1] at this; exact this.le⟩
  have hS := abs_tanS_sub_le (c := T.ctr i z) (y := W.phase ξ) (y' := W.phase ξ')
    (W.norm_vel ξ) (hmeets.norm_le hP hW h'.mem) hv
  change _ ≤ _ * ‖W.pos ξ - W.pos ξ'‖ at hS
  have hS' := hS.trans (mul_le_mul_of_nonneg_left hsep (P.lipS_nonneg hb))
  have ht : |T.tauAt W i z ξ - T.tauAt W i z ξ'| ≤ P.Yt P.b * d := by
    have e1 : T.tauAt W i z ξ - T.tauAt W i z ξ' =
        -(tanS (T.ctr i z) (W.phase ξ) - tanS (T.ctr i z) (W.phase ξ')) -
          T.radius i * (T.cosAt W i z ξ - T.cosAt W i z ξ') := by
      rw [tauAt, tauAt, tanTau, tanTau, cosAt, cosAt]; ring
    rw [e1, TableConst.Yt]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hr]
    have := mul_le_mul (hP.radius_le i) hk (abs_nonneg _) (inv_pos.2 P.κ_pos).le
    linarith
  refine ⟨hv', ht, hk, ?_, hP'⟩
  have e1 : T.qAt W i z ξ - T.qAt W i z ξ' = (W.pos ξ - W.pos ξ') +
      (T.tauAt W i z ξ - T.tauAt W i z ξ') • W.vel ξ +
        T.tauAt W i z ξ' • (W.vel ξ - W.vel ξ') := by
    have : ∀ ζ, T.qAt W i z ζ = W.pos ζ + T.tauAt W i z ζ • W.vel ζ := fun _ => rfl
    rw [this, this]; module
  rw [e1, TableConst.Yq]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, W.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h'.tau_nonneg]
  have := mul_le_mul h'.tau_le hv' (norm_nonneg _) P.τmax_pos.le
  linarith

/-- In a step in which some point collides, `D_c` is one of the choices of `D_*`. -/
lemma isStar_Dc (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ) (hδ : P.δ ≤ P.δ₀ P.b)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t) :
    T.IsStar ℓ.toStdGraph P.δ t i z (T.Dc ℓ.toStdGraph i z) := by
  rcases T.types_cases ℓ.toStdGraph P.δ t i z with ⟨hF, -⟩ | ⟨-, hT, -⟩ | ⟨-, -, hN⟩
  · obtain ⟨ξ, hξ, hc⟩ := hcol
    exact absurd hc (hF ξ hξ)
  · exact .inr ⟨.inr hT, ((types hP hℓ hδ hs).1 hT).1⟩
  · exact .inl ⟨hN, .inl rfl⟩

/-- **Paper `sublem:tauYreg`** Let `ℓ` be a generalized standard pair of `T`, `δ ≤ c.δ₀ b` (a threshold
which depends only on the table and on `b`), and `t` an admissible step for `ℓ` in which some point
collides, with the obstacle `(i,z)`. For all `ξ, ξ' ∈ D_c`,
`|τ(ξ)-τ(ξ')| + |cos φ(ξ)-cos φ(ξ')| + ‖q₋(ξ)-q₋(ξ')‖ + ‖p(t,ξ)-p(t,ξ')‖ ≤ C ‖q(t,ξ)-q(t,ξ')‖`,
where `τ(ξ)` is the collision time, `cos φ`, `q₋` are as in Paper `eq:tau-explicit`, and `C = c.Cy b`
depends only on the table and on `b`. That `ℓ` is a descendant of a ready pair is not needed. -/
theorem tauY_reg (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t) (hξ : ξ ∈ T.Dc ℓ.toStdGraph i z)
    (hξ' : ξ' ∈ T.Dc ℓ.toStdGraph i z) :
    |T.tau1 (ℓ.phase ξ) - T.tau1 (ℓ.phase ξ')| +
        |T.cosAt ℓ.toStdGraph i z ξ - T.cosAt ℓ.toStdGraph i z ξ'| +
        ‖T.qAt ℓ.toStdGraph i z ξ - T.qAt ℓ.toStdGraph i z ξ'‖ +
        ‖T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ'‖ ≤
      P.Cy P.b * ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖ := by
  have h := colPt hP hℓ hδ hs hcol hξ
  have h' := colPt hP hℓ hδ hs hcol hξ'
  obtain ⟨⟨-, n1⟩, n2⟩ := separation_star hP hℓ hδ hs (isStar_Dc hP hℓ hδ hs hcol)
  have hsep := (n2 ξ' hξ' ξ hξ).trans (mul_le_of_le_one_left (norm_nonneg _) n1.le)
  obtain ⟨-, k1, k2, k3, k4⟩ := h.lip hP P.a_pos.le hℓ.graph h' hsep
  rw [h.tau1_eq, h'.tau1_eq, TableConst.Cy]
  linarith

/-! ## The gaps -/

/-- The gaps of `τ`, `cos φ`, `n`, `p₊`, `η₊` at two colliding points are at most `C d`. -/
lemma ColPt.gaps {α : ℝ} {W : StdGraph} (hP : T.IsConst P.toTableConst) (hα : 0 ≤ α)
    (hW : P.IsGraph α W) (h : T.ColPt P.toTableConst W t i z ξ)
    (h' : T.ColPt P.toTableConst W t i z ξ') {d : ℝ}
    (hd : ‖T.imPos W t ξ - T.imPos W t ξ'‖ = d) (hsep : ‖W.pos ξ - W.pos ξ'‖ ≤ d) :
    |T.tauAt W i z ξ - T.tauAt W i z ξ'| ≤ T.Cgap P.toTableConst P.b * d ∧
    |T.cosAt W i z ξ - T.cosAt W i z ξ'| ≤ T.Cgap P.toTableConst P.b * d ∧
    ‖T.nAt W i z ξ - T.nAt W i z ξ'‖ ≤ T.Cgap P.toTableConst P.b * d ∧
    ‖T.imVel W t ξ - T.imVel W t ξ'‖ ≤ T.Cgap P.toTableConst P.b * d ∧
    ‖etaOut (T.nAt W i z ξ) (W.vel ξ) - etaOut (T.nAt W i z ξ') (W.vel ξ')‖ ≤
      T.Cgap P.toTableConst P.b * d := by
  have hb := P.b_pos
  have hτ := P.τmin_pos
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  obtain ⟨-, k1, k2, k3, k4⟩ := h.lip hP hα hW h' (hsep.trans hd.ge)
  rw [hd] at k1 k2 k3 k4
  obtain ⟨y1, y2, y3, y4⟩ := P.Y_nonneg hb
  have y5 : 0 ≤ 4 / P.τmin := by positivity
  have hm := T.rmin_pos
  have hm' := inv_pos.2 hm
  have g0 := mul_le_mul_of_nonneg_right (T.Cy_le_Cgap (c := P.toTableConst) hb) hd0
  have z1 := mul_nonneg y1 hd0
  have z2 := mul_nonneg y2 hd0
  have z3 := mul_nonneg y3 hd0
  have z5 := mul_nonneg y5 hd0
  have eCy : P.Cy P.b * d = P.Yt P.b * d + P.Yc P.b * d + P.Yq P.b * d + 4 / P.τmin * d := by
    rw [TableConst.Cy]; ring
  have hn : ‖T.nAt W i z ξ - T.nAt W i z ξ'‖ ≤ T.rmin⁻¹ * (P.Yq P.b * d) := by
    rw [nAt, nAt, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (T.radius_pos i))]
    exact mul_le_mul (inv_anti₀ hm (T.rmin_le i)) k3 (norm_nonneg _) hm'.le
  have hG : T.Cgap P.toTableConst P.b * d = T.rmin⁻¹ * (P.Cy P.b * d) + P.Cy P.b * d := by
    rw [Cgap]; ring
  have hq : T.rmin⁻¹ * (P.Yq P.b * d) ≤ T.rmin⁻¹ * (P.Cy P.b * d) :=
    mul_le_mul_of_nonneg_left (by linarith) hm'.le
  have hq0 : 0 ≤ T.rmin⁻¹ * (P.Yq P.b * d) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have e : etaOut (T.nAt W i z ξ) (W.vel ξ) - etaOut (T.nAt W i z ξ') (W.vel ξ') =
      (T.nAt W i z ξ - T.nAt W i z ξ') -
        (T.cosAt W i z ξ - T.cosAt W i z ξ') • T.imVel W t ξ -
          T.cosAt W i z ξ' • (T.imVel W t ξ - T.imVel W t ξ') := by
    rw [etaOut, etaOut, h.cos_eq, h'.cos_eq, h.imVel_eq, h'.imVel_eq]; module
  have hone : ‖T.imVel W t ξ‖ = 1 := by rw [h.imVel_eq, norm_reflOp h.norm_n, W.norm_vel]
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, hone, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos h'.cos_pos]
  have := mul_le_of_le_one_left (norm_nonneg (T.imVel W t ξ - T.imVel W t ξ')) h'.cos_le_one
  linarith

/-! ## The differential of the image -/

/-- `D(Φ_t ∘ 𝔾)(ξ) v = dΦ_t(D𝐆 v, D𝐏 v)`, with `dΦ_t` the map `dPhiOne` of Paper `lem:aa`. -/
lemma ColPt.hasFDerivAt_im (hst : IsOpen Ds) (hξ : ξ ∈ Ds)
    (h : ∀ ζ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ζ)
    (hG : ContDiffAt ℝ 2 ℓ.G ξ) :
    ∃ L : E2 →L[ℝ] E3 × E3, HasFDerivAt (fun ζ => T.flow t (ℓ.phase ζ)) L ξ ∧
      ∀ v, L v = dPhiOne (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)
        (T.tauAt ℓ.toStdGraph i z ξ) t (ℓ.dpos ξ v, ℓ.B ξ (ℓ.dpos ξ v)) := by
  have hr := T.radius_pos i
  obtain ⟨H, a1, -, a3, -⟩ := (h ξ hξ).hit
  have hin : ⟪(ℓ.phase ξ).2, H.normal⟫ < 0 := by rw [a3]; exact (h ξ hξ).inner_neg
  obtain ⟨k1, k2⟩ := H.fderiv_flowOne hr hin t
  have h1 := k1.hasFDerivAt.comp ξ (StdGraph.hasFDerivAt_phase hG)
  refine ⟨_, h1.congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [hst.mem_nhds hξ] with ζ hζ
    obtain ⟨H', -, -, -, b4⟩ := (h ζ hζ).hit
    have hp : (ℓ.phase ζ).2 ≠ 0 := by
      have := ℓ.norm_vel ζ
      intro h0
      rw [show ℓ.vel ζ = 0 from h0, norm_zero] at this
      exact zero_ne_one this
    exact b4.trans (H'.state_eq_flowOne hr hp t)
  · rw [ContinuousLinearMap.comp_apply, k2, a1, a3, ContinuousLinearMap.prod_apply, ℓ.B_dpos]
    rfl

/-- The differential of the free flight. -/
lemma hasFDerivAt_im_free (hst : IsOpen Ds) (hξ : ξ ∈ Ds)
    (h : ∀ ζ ∈ Ds, T.flow t (ℓ.phase ζ) = flow0 t (ℓ.phase ζ)) (hG : ContDiffAt ℝ 2 ℓ.G ξ) :
    ∃ L : E2 →L[ℝ] E3 × E3, HasFDerivAt (fun ζ => T.flow t (ℓ.phase ζ)) L ξ ∧
      ∀ v, L v = (ℓ.dpos ξ v + t • ℓ.B ξ (ℓ.dpos ξ v), ℓ.B ξ (ℓ.dpos ξ v)) := by
  have h1 := ((StdGraph.hasFDerivAt_pos hG).add ((StdGraph.hasFDerivAt_vel hG).const_smul t)).prodMk
    (StdGraph.hasFDerivAt_vel hG)
  refine ⟨_, h1.congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [hst.mem_nhds hξ] with ζ hζ using h ζ hζ
  · rw [ℓ.B_dpos]; rfl

end Step

end Table

end Billiard3D

end
