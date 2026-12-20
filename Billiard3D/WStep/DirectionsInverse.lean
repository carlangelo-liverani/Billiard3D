module

public import Billiard3D.WStep.DirectionsAligned

/-!
# The inverse of `D𝓕^u_G` is almost constant (Paper `lem:free-directions`)

Setting: `Table.ChartStep` (`Directions.lean`). The statements hold for every `D_*` of Paper `sec:graph`: for
`D_* = D_f` in type N and `D_* = D` in types F and T, as in the paper, and also for `D_* = D_c` in type N.

* `Table.inverse_const`: Paper `eq:inverse-const`.
* `Table.free_directions`: Paper `lem:free-directions`.

The proof of Paper `eq:inverse-const` in the case of a collision uses
`(Id + sΘ)⁻¹ = Id - s 𝐔_s(Θ)` and the estimate of `𝐔_s(Θ) - 𝐔_{s'}(Θ')` in the proof of the paper
`lem:graph_regularity` (`ColPt.norm_curv_sub_le`), in place of the explicit formula for the inverse.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- The gap of `y = U - σF` when `F = 𝐔_σ(Θ)U`. The unit of measure is `Q`. -/
lemma resolvent_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y y' U U' F F' : E}
    {σ σ' M m A G H Q : ℝ} (hU : U = y + σ • F) (hU' : U' = y' + σ' • F') (hm : 0 ≤ m)
    (hσ' : 0 ≤ σ') (hM : σ' ≤ M) (h1 : ‖U - U'‖ ≤ A * Q) (h2 : |σ - σ'| * ‖F‖ ≤ G * Q)
    (h3 : ‖F - F'‖ ≤ H * Q + m * ‖U - U'‖) :
    ‖y - y'‖ ≤ ((1 + M * m) * A + G + M * H) * Q := by
  have e : y - y' = (U - U') - (σ - σ') • F - σ' • (F - F') := by rw [hU, hU']; module
  have n1 := norm_sub_le ((U - U') - (σ - σ') • F) (σ' • (F - F'))
  have n2 := norm_sub_le (U - U') ((σ - σ') • F)
  rw [norm_smul, Real.norm_eq_abs] at n1 n2
  rw [abs_of_nonneg hσ'] at n1
  have hMQ := hσ'.trans hM
  have k : σ' * ‖F - F'‖ ≤ M * (H * Q + m * (A * Q)) :=
    mul_le_mul hM (h3.trans (by gcongr)) (norm_nonneg _) hMQ
  rw [e]
  linarith

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {K : ℝ}

/-- `q(t,ξ) = q₋ + s p₊`. -/
lemma ColPt.imPos_eq_qAt {c : TableConst} {W : StdGraph} (h : T.ColPt c W t i z ξ) :
    T.imPos W t ξ = T.qAt W i z ξ + (t - T.tauAt W i z ξ) • T.imVel W t ξ := by
  obtain ⟨H, e1, e2, -, e⟩ := h.hit
  rw [imPos, imVel, e, ← e1, ← e2]; rfl

/-- The points of the image are at distance at most `C_d δ^{1/2}`. -/
def Cd (T : Table) (c : TableConst) (b : ℝ) : ℝ := √2 * T.Cq c b + c.τmax * T.Cp c b

lemma Cd_nonneg {c : TableConst} {b : ℝ} (hb : 0 < b) : 0 ≤ T.Cd c b := by
  have := c.τmax_pos
  have := T.Cq_nonneg (c := c) hb
  have := T.Cp_nonneg (c := c) hb
  unfold Cd; positivity

lemma StarStep.norm_imPos_gap_le (h : T.StarStep P ℓ t i z Ds)
    (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖ ≤ T.Cd P.toTableConst P.b * √P.δ := by
  have hcol := h.colPt_all hcb
  have c1 := hcol ξ hξ
  have c1' := hcol ξ' hξ'
  have hτ := P.τmin_pos
  have hb := P.b_pos
  have hD := h.subset hξ
  have hD' := h.subset hξ'
  have hk : ∀ ζ ∈ Ds, T.IsCol (ℓ.phase ζ) i z (T.tau1 (ℓ.phase ζ)) := fun ζ hζ => by
    have c := hcol ζ hζ
    have hh := T.cosAt ℓ.toStdGraph i z ζ
    rcases (h.star.dichotomy h.const h.gen h.small₀ h.step).2 with k | k
    · obtain ⟨ζ₀, hζ₀, hc⟩ := hcb; exact absurd hc (k ζ₀ hζ₀)
    · exact (h.step.col ζ (h.subset hζ) ((k ζ hζ).mono (by linarith))).1
  have hm : T.Meets P.toTableConst ℓ.toStdGraph i z := meets_of_isCol hD (hk ξ hξ)
    (by rw [c1.tau1_eq]; exact c1.tau_le)
  have k2 := two_point_pair h.const P.a_pos.le h.gen.graph hm
    ⟨hD, (isCol_phase_iff.1 (hk ξ hξ)).2.1⟩ ⟨hD', (isCol_phase_iff.1 (hk ξ' hξ')).2.1⟩
  have hs' : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ (1 / 2 : ℝ) ≤ √2 * √P.δ := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (h.gen.graph.norm_pos_sub_lt hD hD').le
  have hC := T.Cq_nonneg (c := P.toTableConst) hb
  have k3 : |T.tauAt ℓ.toStdGraph i z ξ - T.tauAt ℓ.toStdGraph i z ξ'| +
      ‖T.qAt ℓ.toStdGraph i z ξ - T.qAt ℓ.toStdGraph i z ξ'‖ ≤
      T.Cq P.toTableConst P.b * (√2 * √P.δ) := by
    refine (le_trans ?_ k2).trans (mul_le_mul (h.const.hoelC_le hb i) hs' (by positivity) hC)
    rw [add_assoc]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have k4 := h.norm_imVel_sub_le hξ hξ'
  have e : T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ' =
      (T.qAt ℓ.toStdGraph i z ξ - T.qAt ℓ.toStdGraph i z ξ') -
      (T.tauAt ℓ.toStdGraph i z ξ - T.tauAt ℓ.toStdGraph i z ξ') • T.imVel ℓ.toStdGraph t ξ +
      (t - T.tauAt ℓ.toStdGraph i z ξ') •
        (T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ') := by
    rw [c1.imPos_eq_qAt, c1'.imPos_eq_qAt]; module
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, h.norm_imVel hξ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg c1'.s_nonneg]
  have k5 := mul_le_mul c1'.s_le k4 (norm_nonneg _) P.τmax_pos.le
  rw [Cd]
  linarith

/-- The constant of Paper `eq:inverse-const`; it depends only on the table and on the cone. With
`m = 4/τmin`, `g = C_gap C_d`: `c₁ = 4(1+τmax m)C_p + 2gm + 2τmax(2 + C_curv C_d)` for `(Id+sΘ)⁻¹π⁻¹`,
`c₂ = c₁ + 8g` for `𝓡(Id+sΘ)⁻¹π⁻¹`, and then `(Id+τB_G)⁻¹`. -/
def Cinv (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  (1 + c.τmax * b⁻¹) * ((1 + c.τmax * (c.τmin / 4)⁻¹) * (4 * T.Cp c b) +
    2 * (T.Cgap c b * T.Cd c b) * (c.τmin / 4)⁻¹ + c.τmax * (2 * (2 + T.Ccurv c b * T.Cd c b)) +
    8 * (T.Cgap c b * T.Cd c b)) +
  2 * (T.Cgap c b * T.Cd c b) * b⁻¹ +
    c.τmax * (2 * (2 + b⁻¹ * b⁻¹ * (T.Cgap c b * T.Cd c b)))

/-- `√δ ≤ δ^γ` and `‖B_G(ξ) - B_G(ξ')‖ ≤ 2Zδ^γ`. -/
lemma StarStep.rpow_bounds (h : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    √P.δ ≤ P.δ ^ P.γ ∧ ‖ℓ.B ξ - ℓ.B ξ'‖ ≤ 2 * P.Z * P.δ ^ P.γ := by
  have hδ := P.δ_pos
  have h1 : P.δ ≤ 1 := by linarith [h.const.two_δ_le i]
  constructor
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hδ h1 P.γ_lt.le
  · refine (h.gen.graph.holder_B_le (h.subset hξ) (h.subset hξ')).trans ?_
    have k1 : ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ ≤ (2 * P.δ) ^ P.γ :=
      Real.rpow_le_rpow (norm_nonneg _)
        (h.gen.graph.norm_pos_sub_lt (h.subset hξ) (h.subset hξ')).le P.γ_pos.le
    rw [Real.mul_rpow two_pos.le hδ.le] at k1
    have k2 : (2 : ℝ) ^ P.γ ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [P.γ_lt])).trans_eq
        (Real.rpow_one 2)
    have k3 := Real.rpow_nonneg hδ.le P.γ
    have k4 := mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_right k2 k3)) P.Z_pos.le
    linarith

/-- Paper `eq:inverse-const` in terms of the solutions `x`, `x'` of `T(ξ)x = y = T(ξ')x'`. -/
lemma ChartStep.preimage_sub_le (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds)
    {x x' : E2} (he : fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ x =
      fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ' x') :
    ‖x - x'‖ ≤ T.Cinv P.toTableConst P.b * ((1 + P.Z) * P.δ ^ P.γ *
      ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ' x'‖) := by
  have hst := h.st
  have hα := P.a_pos.le
  have hb := inv_pos.2 P.b_pos
  have hτ := P.τmin_pos
  have hτM := P.τmax_pos
  have hZ := P.Z_pos
  have hW := hst.gen.graph
  obtain ⟨w1, w2⟩ := hst.rpow_bounds hξ hξ'
  have hE := Real.rpow_nonneg P.δ_pos.le P.γ
  obtain ⟨E, hEe⟩ : ∃ E, E = P.δ ^ P.γ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ' x'‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + P.Z) * E * N := ⟨_, rfl⟩
  rw [← hEe] at w1 w2 hE ⊢
  rw [← hN, ← hQ]
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg _
  have hEN : 0 ≤ E * N := by positivity
  have hZEN : 0 ≤ P.Z * (E * N) := by positivity
  have eQ : Q = E * N + P.Z * (E * N) := by rw [hQ]; ring
  have hQ0 : 0 ≤ Q := by rw [eQ]; positivity
  have hEQ : E * N ≤ Q := by rw [eQ]; linarith
  have hZQ : P.Z * (E * N) ≤ Q := by rw [eQ]; linarith
  have hCp := T.Cp_nonneg (c := P.toTableConst) P.b_pos
  have hCd := T.Cd_nonneg (c := P.toTableConst) P.b_pos
  have hCg := T.Cgap_nonneg (c := P.toTableConst) P.b_pos
  have hCc := T.Ccurv_nonneg (c := P.toTableConst) P.b_pos
  have hp := hst.norm_imVel hξ
  have hp' := hst.norm_imVel hξ'
  have hh := h.half_le_inner hξ
  have hh' := h.half_le_inner hξ'
  -- the last factor
  have hfin : ‖x - x'‖ ≤ ‖ℓ.dpos ξ x - ℓ.dpos ξ' x'‖ := by
    have e : ∀ ζ v, v = projE (ℓ.rot.symm (ℓ.dpos ζ v)) := fun ζ v => by
      simp [StdGraph.dpos]
    conv_lhs => rw [e ξ x, e ξ' x']
    rw [← map_sub, ← map_sub]
    exact (norm_projE_le _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  -- the factor `π⁻¹`
  have hπ : ∀ {U U' : E3}, ⟪U, T.imVel ℓ.toStdGraph t ξ⟫ = 0 → ⟪U', T.imVel ℓ.toStdGraph t ξ'⟫ = 0 →
      fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ x = projE (R.symm U) →
      fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ' x' = projE (R.symm U') →
      ‖U‖ ≤ 2 * N ∧ ‖U - U'‖ ≤ 4 * T.Cp P.toTableConst P.b * Q := fun {U U'} a a' f f' => by
    constructor
    · have := half_norm_le_proj a hp hh
      rw [← f, he, ← hN] at this; linarith
    · have k := norm_sub_le_of_proj_eq a a' hp' hh hh' (by rw [← f, ← f', he])
      rw [← f', ← hN] at k
      have k1 := hst.norm_imVel_sub_le hξ hξ'
      have k2 := k1.trans (mul_le_mul_of_nonneg_left w1 hCp)
      calc _ ≤ 4 * (T.Cp P.toTableConst P.b * E) * N := k.trans (by gcongr)
        _ = 4 * T.Cp P.toTableConst P.b * (E * N) := by ring
        _ ≤ _ := by gcongr
  by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
  · have hcol := hst.colPt_all hcb
    have c1 := hcol ξ hξ
    have c1' := hcol ξ' hξ'
    obtain ⟨U, y, hU, hy, hUp, hFU⟩ := hst.fderiv_col (R := R) (ξ₀ := ξ₀) hcol hξ x
    obtain ⟨U', y', hU', hy', hUp', hFU'⟩ := hst.fderiv_col (R := R) (ξ₀ := ξ₀) hcol hξ' x'
    obtain ⟨nU, dU⟩ := hπ hUp hUp' hFU hFU'
    have hsep := hst.sep hξ hξ'
    have hd := hst.norm_imPos_gap_le hcb hξ hξ'
    obtain ⟨d, hde⟩ : ∃ d, d = ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖ := ⟨_, rfl⟩
    rw [← hde] at hsep hd
    have hd0 : 0 ≤ d := hde ▸ norm_nonneg _
    have hdE : d ≤ T.Cd P.toTableConst P.b * E := hd.trans (mul_le_mul_of_nonneg_left w1 hCd)
    obtain ⟨g, hg⟩ : ∃ g, g = T.Cgap P.toTableConst P.b * T.Cd P.toTableConst P.b := ⟨_, rfl⟩
    have hg0 : 0 ≤ g := hg ▸ mul_nonneg hCg hCd
    have hgE : T.Cgap P.toTableConst P.b * d ≤ g * E := by
      rw [hg, mul_assoc]; exact mul_le_mul_of_nonneg_left hdE hCg
    obtain ⟨g1, -, g3, -, -⟩ := c1.gaps hst.const hα hW c1' hde.symm hsep
    have hKd := c1.norm_curv_sub_le hα hW hst.const c1' hde.symm hsep U
    have hXd := c1.opN_curvX_sub_le hα hW hst.const c1' hde.symm hsep
    obtain ⟨-, x2⟩ := c1.curvT_props hα hW
    obtain ⟨-, x2'⟩ := c1'.curvT_props hα hW
    obtain ⟨-, -, X3⟩ := c1.curvX_props hα hW
    obtain ⟨-, -, X3'⟩ := c1'.curvX_props hα hW
    obtain ⟨m, hm⟩ : ∃ m, m = (P.τmin / 4)⁻¹ := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; positivity
    -- `Θy = 𝐔_s(Θ)U`
    have u1 : T.curvT ℓ.toStdGraph i z ξ y =
        Uop (t - T.tauAt ℓ.toStdGraph i z ξ) (T.curvT ℓ.toStdGraph i z ξ) U := by
      rw [hU, Uop_apply_add (isUnit_one_add_smul c1.s_nonneg x2)]
    have u1' : T.curvT ℓ.toStdGraph i z ξ' y' =
        Uop (t - T.tauAt ℓ.toStdGraph i z ξ') (T.curvT ℓ.toStdGraph i z ξ') U' := by
      rw [hU', Uop_apply_add (isUnit_one_add_smul c1'.s_nonneg x2')]
    have bd : ∀ {σ : ℝ} {Y : E3 →ₗ[ℝ] E3}, P.τmin / 4 ≤ σ → (∀ w, 0 ≤ ⟪w, Y w⟫) →
        ∀ u, ‖Uop σ Y u‖ ≤ m * ‖u‖ := fun {σ Y} hσ hY u => by
      rw [hm, le_inv_mul_iff₀ (by linarith)]
      exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans
        (resolvent_le (by linarith) hY u).2
    have ny : ‖y‖ ≤ 2 * N := by
      have := (resolvent_bounds c1.s_nonneg (x2 y)).1
      rw [← hU] at this; linarith
    -- the factor `(Id + sΘ)⁻¹`
    have s1 : ‖y - y'‖ ≤ ((1 + P.τmax * m) * (4 * T.Cp P.toTableConst P.b) + 2 * g * m +
        P.τmax * (2 * (2 + T.Ccurv P.toTableConst P.b * T.Cd P.toTableConst P.b))) * Q := by
      refine resolvent_gap hU hU' hm0 c1'.s_nonneg c1'.s_le dU ?_ ?_
      · rw [sub_sub_sub_cancel_left, abs_sub_comm, u1]
        calc _ ≤ (g * E) * (m * (2 * N)) := by
              have := (bd c1.le_s x2 U).trans (mul_le_mul_of_nonneg_left nU hm0)
              exact mul_le_mul (g1.trans hgE) this (norm_nonneg _) (by positivity)
          _ = 2 * g * m * (E * N) := by ring
          _ ≤ _ := by gcongr
      · rw [u1, u1']
        have e : ∀ B B' : E3 →ₗ[ℝ] E3, B U - B' U' = (B U - B' U) + B' (U - U') := fun B B' => by
          rw [map_sub]; abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ (bd c1'.le_s x2' _))
        calc _ ≤ (2 * P.Z * E + T.Ccurv P.toTableConst P.b * (T.Cd P.toTableConst P.b * E)) *
                (2 * N) := hKd.trans (by gcongr)
          _ = 4 * (P.Z * (E * N)) +
              2 * (T.Ccurv P.toTableConst P.b * T.Cd P.toTableConst P.b) * (E * N) := by ring
          _ ≤ 4 * Q + 2 * (T.Ccurv P.toTableConst P.b * T.Cd P.toTableConst P.b) * Q := by gcongr
          _ = _ := by ring
    -- the factor `𝓡`
    have s2 : ‖reflOp (T.nAt ℓ.toStdGraph i z ξ) y - reflOp (T.nAt ℓ.toStdGraph i z ξ') y'‖ ≤
        ((1 + P.τmax * m) * (4 * T.Cp P.toTableConst P.b) + 2 * g * m +
        P.τmax * (2 * (2 + T.Ccurv P.toTableConst P.b * T.Cd P.toTableConst P.b)) + 8 * g) * Q := by
      have e : reflOp (T.nAt ℓ.toStdGraph i z ξ) y - reflOp (T.nAt ℓ.toStdGraph i z ξ') y' =
          (reflOp (T.nAt ℓ.toStdGraph i z ξ) y - reflOp (T.nAt ℓ.toStdGraph i z ξ') y) +
          reflOp (T.nAt ℓ.toStdGraph i z ξ') (y - y') := by rw [map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_reflOp c1'.norm_n, add_mul _ (8 * g), add_comm]
      refine add_le_add s1 ?_
      calc _ ≤ 4 * (g * E) * (2 * N) :=
            (norm_reflOp_sub_le c1.norm_n c1'.norm_n (g3.trans hgE) y).trans (by gcongr)
        _ = 8 * g * (E * N) := by ring
        _ ≤ _ := by gcongr
    -- the factor `(Id + τB_G)⁻¹`
    have b1 : ℓ.B ξ (ℓ.dpos ξ x) =
        T.curvX ℓ.toStdGraph i z ξ (reflOp (T.nAt ℓ.toStdGraph i z ξ) y) := by
      rw [hy, curvX]
      exact (Uop_apply_add (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (isUnit_one_add_smul c1.tau_nonneg
        (hW.B_nonneg' hα c1.mem)) _).symm
    have b1' : ℓ.B ξ' (ℓ.dpos ξ' x') =
        T.curvX ℓ.toStdGraph i z ξ' (reflOp (T.nAt ℓ.toStdGraph i z ξ') y') := by
      rw [hy', curvX]
      exact (Uop_apply_add (B := (ℓ.B ξ' : E3 →ₗ[ℝ] E3)) (isUnit_one_add_smul c1'.tau_nonneg
        (hW.B_nonneg' hα c1'.mem)) _).symm
    have nw : ‖reflOp (T.nAt ℓ.toStdGraph i z ξ) y‖ ≤ 2 * N := by rwa [norm_reflOp c1.norm_n]
    have s3 := resolvent_gap (G := 2 * g * P.b⁻¹) (H := 2 * (2 + P.b⁻¹ * P.b⁻¹ * g))
      hy hy' hb.le c1'.tau_nonneg c1'.tau_le s2 (by
        rw [b1]
        calc _ ≤ (g * E) * (P.b⁻¹ * (2 * N)) :=
              mul_le_mul (g1.trans hgE) ((X3 _).trans (mul_le_mul_of_nonneg_left nw hb.le))
                (norm_nonneg _) (by positivity)
          _ = 2 * g * P.b⁻¹ * (E * N) := by ring
          _ ≤ _ := by gcongr) (by
        rw [b1, b1']
        have e : ∀ (B B' : E3 →ₗ[ℝ] E3) (w w' : E3), B w - B' w' = (B - B') w + B' (w - w') :=
          fun B B' w w' => by rw [map_sub, LinearMap.sub_apply]; abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ (X3' _))
        calc _ ≤ (2 * P.Z * E + P.b⁻¹ * P.b⁻¹ * (g * E)) * (2 * N) := by
              refine (norm_apply_le_opN _ _).trans (mul_le_mul (hXd.trans ?_) nw (norm_nonneg _)
                (by positivity))
              gcongr
          _ = 4 * (P.Z * (E * N)) + 2 * (P.b⁻¹ * P.b⁻¹ * g) * (E * N) := by ring
          _ ≤ 4 * Q + 2 * (P.b⁻¹ * P.b⁻¹ * g) * Q := by gcongr
          _ = _ := by ring)
    refine hfin.trans (s3.trans_eq ?_)
    rw [Cinv, hg, hm]
  · have hno : ∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t := fun ξ hξ hc => hcb ⟨ξ, hξ, hc⟩
    obtain ⟨U, hU, hUp, hFU⟩ := hst.fderiv_free (R := R) (ξ₀ := ξ₀) hno hξ x
    obtain ⟨U', hU', hUp', hFU'⟩ := hst.fderiv_free (R := R) (ξ₀ := ξ₀) hno hξ' x'
    obtain ⟨nU, dU⟩ := hπ hUp hUp' hFU hFU'
    have B0 := hW.B_nonneg' hα (hst.subset hξ)
    have B0' := hW.B_nonneg' hα (hst.subset hξ')
    have b1 : ℓ.B ξ (ℓ.dpos ξ x) = Uop t (ℓ.B ξ : E3 →ₗ[ℝ] E3) U := by
      rw [hU]
      exact (Uop_apply_add (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3))
        (isUnit_one_add_smul hst.t_nonneg B0) _).symm
    have b1' : ℓ.B ξ' (ℓ.dpos ξ' x') = Uop t (ℓ.B ξ' : E3 →ₗ[ℝ] E3) U' := by
      rw [hU']
      exact (Uop_apply_add (B := (ℓ.B ξ' : E3 →ₗ[ℝ] E3))
        (isUnit_one_add_smul hst.t_nonneg B0') _).symm
    have s3 := resolvent_gap (G := 0) (H := 4) (m := P.b⁻¹)
      hU hU' hb.le hst.t_nonneg hst.step.t_le dU (by simp) (by
        rw [b1, b1']
        have e : ∀ (B B' : E3 →ₗ[ℝ] E3) (w w' : E3), B w - B' w' = (B - B') w + B' (w - w') :=
          fun B B' w w' => by rw [map_sub, LinearMap.sub_apply]; abel
        rw [e]
        have k := opN_Uop_sub_le (Y := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (Y' := (ℓ.B ξ' : E3 →ₗ[ℝ] E3))
          hst.t_nonneg hst.t_nonneg B0 B0' (StdGraph.B_symm (hW.contDiffAt_of_mem (hst.subset hξ')))
          hb.le (hW.norm_B_apply_le hα (hst.subset hξ)) (hW.norm_B_apply_le hα (hst.subset hξ'))
        rw [sub_self, abs_zero, mul_zero, add_zero] at k
        have k' : opN ((ℓ.B ξ : E3 →ₗ[ℝ] E3) - (ℓ.B ξ' : E3 →ₗ[ℝ] E3)) ≤ ‖ℓ.B ξ - ℓ.B ξ'‖ :=
          opN_le (norm_nonneg _) fun v => (ℓ.B ξ - ℓ.B ξ').le_opNorm v
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_Uop_le hst.t_nonneg
          (isUnit_one_add_smul hst.t_nonneg B0') B0' hb.le
          (hW.norm_B_apply_le hα (hst.subset hξ')) _))
        calc _ ≤ (2 * P.Z * E) * (2 * N) := (norm_apply_le_opN _ _).trans
              (mul_le_mul (k.trans (k'.trans w2)) nU (norm_nonneg _) (by positivity))
          _ = 4 * (P.Z * (E * N)) := by ring
          _ ≤ _ := by gcongr)
    refine hfin.trans (s3.trans (mul_le_mul_of_nonneg_right ?_ hQ0))
    have i1 := mul_nonneg hCg hCd
    have i2 := mul_nonneg hCc hCd
    have i3 : 0 < (P.τmin / 4)⁻¹ := by positivity
    rw [Cinv]
    have j1 : 4 * T.Cp P.toTableConst P.b ≤
        (1 + P.τmax * (P.τmin / 4)⁻¹) * (4 * T.Cp P.toTableConst P.b) +
        2 * (T.Cgap P.toTableConst P.b * T.Cd P.toTableConst P.b) * (P.τmin / 4)⁻¹ +
        P.τmax * (2 * (2 + T.Ccurv P.toTableConst P.b * T.Cd P.toTableConst P.b)) +
        8 * (T.Cgap P.toTableConst P.b * T.Cd P.toTableConst P.b) := by
      have l1 : 0 ≤ P.τmax * (P.τmin / 4)⁻¹ * (4 * T.Cp P.toTableConst P.b) := by positivity
      have l2 : 0 ≤ 2 * (T.Cgap P.toTableConst P.b * T.Cd P.toTableConst P.b) * (P.τmin / 4)⁻¹ := by
        positivity
      have l3 : 0 ≤ P.τmax * (2 * (2 + T.Ccurv P.toTableConst P.b * T.Cd P.toTableConst P.b)) := by
        positivity
      linarith
    have j2 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ 1 + P.τmax * P.b⁻¹)
    have j3 : 0 ≤ 2 * (T.Cgap P.toTableConst P.b * T.Cd P.toTableConst P.b) * P.b⁻¹ := by positivity
    have j4 : 0 ≤ P.τmax * (P.b⁻¹ * P.b⁻¹ * (T.Cgap P.toTableConst P.b * T.Cd P.toTableConst P.b)) := by
      positivity
    linarith

/-- **Paper `eq:inverse-const` (partial: the bound `‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_*` is the
hypothesis `ChartStep.near`; it is proved for a base point in `D_*`)** Let `T(ξ) = D𝓕^u_G(ξ)`. Then
`T(ξ)` is invertible and `‖T(ξ)⁻¹ - T(ξ')⁻¹‖ ≤ C (1+Z) δ^γ` for all `ξ, ξ' ∈ D_*`, with
`C = T.Cinv c b`, which does not depend on `K`. `D_*` is any of the sets of Paper `sec:graph`: in type N also
`D_c`. -/
theorem inverse_const (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).IsInvertible ∧
    ‖(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).inverse -
        (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ').inverse‖ ≤
      T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := by
  have key : ∀ ζ ∈ Ds, ∃ e : E2 ≃L[ℝ] E2, (e : E2 →L[ℝ] E2) =
      fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ζ := fun ζ hζ =>
    ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ (h.det_ne_zero hζ),
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
  obtain ⟨e, he⟩ := key ξ hξ
  obtain ⟨e', he'⟩ := key ξ' hξ'
  refine ⟨⟨e, he⟩, ?_⟩
  have hle : ∀ y, ‖e.symm y - e'.symm y‖ ≤
      T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ * ‖y‖ := fun y => by
    have a : fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ (e.symm y) = y := by rw [← he]; simp
    have a' : fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ' (e'.symm y) = y := by rw [← he']; simp
    have k := h.preimage_sub_le hξ hξ' (a.trans a'.symm)
    rw [a'] at k
    exact k.trans_eq (by ring)
  rw [← he, ← he', ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ hle
  have := (norm_nonneg _).trans (hle (dirU 0))
  rwa [norm_dirU, mul_one] at this

/-- **Paper `lem:free-directions` (partial: the bound `‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_*` is the
hypothesis `ChartStep.near`; it is proved for a base point in `D_*`)** Let `D_*` be any of the sets of the paper
`sec:graph` (in particular `D_f` in type N, `D` in types F and T). For each unit vector `u` there is a unit
vector `v` such that, for the extension `F` of `𝓕^u_G` to the set `S` of `curve_weight_dir` (that is
`closure D_*` in Paper `lem:free-directions`), each Borel set `σ ⊂ S` contained in a countable union of
Lipschitz curves and each Borel density `ρ ≥ 0`,

`𝔓_v(F(σ)) ≤ ν 𝔓_u(σ) + C (1+Z) δ^γ 𝔓(σ)`,

where `𝔓_v(F(σ))` is computed as in `curve_weight_dir`, `𝔓_u(σ) = ∫_σ ρ |⟪n,u⟫| dℋ¹`, `ν = P.νe P.a` is
the constant of Paper `lem:expansion`, and `C = T.Cinv c b`. -/
theorem free_directions (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) {u : E2} (hu : ‖u‖ = 1) :
    ∃ v : E2, ‖v‖ = 1 ∧ ∀ F, T.ChartExt P ℓ t i z Ds ξ₀ R F → ∀ σ : Set E2, MeasurableSet σ →
      σ ⊆ T.starCl ℓ.toStdGraph t i z Ds → CurveCovered σ → ∀ n n' : E2 → E2, IsUnitNormal σ n →
      IsUnitNormal (F '' σ) n' → ∀ ρ : E2 → ℝ≥0∞, Measurable (σ.indicator ρ) → ∀ Y : E2 → E2,
      (∀ x ∈ σ, Y (F x) = x) →
      ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
          ENNReal.ofReal |⟪n' y, v⟫| ∂μH[1] ≤
        ENNReal.ofReal (P.νe P.a) * ∫⁻ x in σ, ρ x * ENNReal.ofReal |⟪n x, u⟫| ∂μH[1] +
        ENNReal.ofReal (T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ) *
          ∫⁻ x in σ, ρ x ∂μH[1] := by
  rcases Ds.eq_empty_or_nonempty with hDe | ⟨ξ₁, hξ₁⟩
  · refine ⟨u, hu, fun F hF σ hσ hσS hσc n n' hn hn' ρ hρ Y hY => ?_⟩
    have : σ = ∅ := by
      refine subset_empty_iff.1 fun x hx => ?_
      have := (hσS hx).1
      rwa [hDe, closure_empty] at this
    simp [this]
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ₁ := ⟨_, rfl⟩
  have hν := P.νe_pos P.a_pos
  have k1 := h.norm_le_fderiv_Fu hξ₁ u
  rw [hu, ← hA₁] at k1
  obtain ⟨N, hN⟩ : ∃ N, N = ‖A₁ u‖ := ⟨_, rfl⟩
  rw [← hN] at k1
  have hN0 : 0 < N := by
    by_contra hc
    have := mul_nonneg hν.le (neg_nonneg.2 (not_lt.1 hc)); linarith
  have hNν : N⁻¹ ≤ P.νe P.a := by rw [inv_le_iff_one_le_mul₀ hN0]; exact k1
  obtain ⟨v, hv⟩ : ∃ v, v = A₁ (N⁻¹ • u) := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := by
    rw [hv, map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hN0, ← hN,
      inv_mul_cancel₀ hN0.ne']
  refine ⟨v, hv1, fun F hF σ hσ hσS hσc n n' hn hn' ρ hρ Y hY => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ (norm_nonneg _).trans (inverse_const h hξ₁ hξ₁).2
  have hb : ∀ x ∈ σ, |⟪fderiv ℝ F x (rot90 (n x)), rot90 v⟫| / |(fderiv ℝ F x).det| ≤
      P.νe P.a * |⟪n x, u⟫| + C := fun x hx => by
    refine hF.ratio_le h.st (hσS hx) (g := fun _ => P.νe P.a * |⟪n x, u⟫| + C)
      continuousAt_const fun y hy => ?_
    have hd := h.det_ne_zero hy
    obtain ⟨w, hw⟩ := exists_preimage hd v
    have a := h.preimage_sub_le hy hξ₁ (x := w) (x' := N⁻¹ • u) (by rw [hw, hv, hA₁])
    rw [← hA₁, ← hv, hv1, mul_one, ← mul_assoc, ← hC] at a
    have e : |⟪fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y (rot90 (n x)), rot90 v⟫| /
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y).det| = |⟪n x, w⟫| := by
      rw [← hw, abs_inner_map_rot90, rot90_rot90, inner_neg_left, abs_neg,
        mul_div_cancel_left₀ _ (abs_ne_zero.2 hd)]
    rw [e, show w = N⁻¹ • u + (w - N⁻¹ • u) by abel, inner_add_right, real_inner_smul_right]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (inv_pos.2 hN0)]
      exact mul_le_mul_of_nonneg_right hNν (abs_nonneg _)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hn.norm_eq_one x, one_mul]
      exact a
  refine (curve_weight_dir_le h.st hF hσ hσS hσc hn hn' hρ hY hb).trans ?_
  rw [← hC, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun x => ?_).trans_eq (lintegral_add_right' _
    ((((aemeasurable_indicator_iff hσ).1 hρ.aemeasurable)).const_mul _))
  rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_mul hν.le]
  apply le_of_eq; ring

end Table

end Billiard3D
