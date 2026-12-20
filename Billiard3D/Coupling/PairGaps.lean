module

public import Billiard3D.Coupling.DiscCollisionPartner
public import Billiard3D.Coupling.JacGap
public import Billiard3D.Coupling.DiscCollisionCore

/-!
# The gaps of two pairs across one collision (Paper `lem:normal-map`, `lem:curv-points`, `lem:curv-gap`,
`lem:jac-gap`)

The statements for symmetric operators (`Hit.normal_map`, `curv_points`, `curv_gap`, `jac_gap`) are applied
to the curvatures `T.Bf` of the fronts of two pairs `ℓ`, `ℓ'`, with the bounds of `eq:B-section`
(`Table.IsPair.B_section`). Here `x = π_♭(𝔾(ξ))`, `y = π_♭(𝔾'(ξ'))` and `z = Φ_u y`, `|u| ≤ s_♭/2`. The curvatures
at `𝓕_♭x`, `𝓕_♭y` are `Table.Bnext` (see `Table.IsPair.flat_child`).
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ ξ' : E2}

/-- Constants for each obstacle, and one that bounds them all. -/
lemma exists_uniform {F : Fin T.k → ℝ → Prop} (h : ∀ i, ∃ C, 1 ≤ C ∧ F i C) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ i, ∃ C, 1 ≤ C ∧ C ≤ S ∧ F i C := by
  choose f h1 h2 using h
  refine ⟨1 + ∑ i, f i, ?_, fun i => ⟨f i, h1 i, ?_, h2 i⟩⟩
  · have : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => zero_le_one.trans (h1 i)
    linarith
  · have := Finset.single_le_sum (f := f) (fun i _ => zero_le_one.trans (h1 i)) (Finset.mem_univ i)
    linarith

/-- The data of a point of `ℓ^♭` and of its next collision. -/
lemma IsPair.point_data (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    T.xf P.sf ℓ.toStdGraph ξ ∈ T.Sigma P.sf ∧
    3 * P.sf ≤ T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) ∧ T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) ≤ P.τmax := by
  have hx := (h.flat_point hT hξ).2.2.1
  obtain ⟨-, b1, b2, -⟩ := hT.const.sigma_shift (u := 0) hx
    (by rw [abs_zero]; linarith [P.sf_pos])
  exact ⟨hx, b1, b2⟩

/-- The second point `z = Φ_u y`: its collision, its curvature and the curvature after the collision. -/
lemma IsPair.shift_data (hT : T.Adm P) (h : T.IsPair P ℓ') (hξ : ξ' ∈ ℓ'.D) {i : Fin T.k}
    {v : Fin 3 → ℤ} {u : ℝ}
    (hy : T.IsCol (T.xf P.sf ℓ'.toStdGraph ξ') i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ξ')))
    (hu : |u| ≤ P.sf / 2) :
    let z := flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')
    let B' := Uop u (T.Bf P.sf ℓ'.toStdGraph ξ')
    ∃ hk' : T.IsCol z i v (T.tau1 z), (hit hk').normal = (hit hy).normal ∧
      T.tau1 z ≤ P.τmax + P.sf ∧
      (∀ w w', ⟪B' w, w'⟫ = ⟪w, B' w'⟫) ∧ B' z.2 = 0 ∧ (∀ w, 0 ≤ ⟪w, B' w⟫) ∧
      opN B' ≤ 2 * P.sf⁻¹ ∧
      Uop (T.tau1 z) B' = Uop (T.tau1 (T.xf P.sf ℓ'.toStdGraph ξ')) (T.Bf P.sf ℓ'.toStdGraph ξ') := by
  intro z B'
  obtain ⟨hx, -, t2⟩ := h.point_data hT hξ
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨-, -, -, e1, -, e2⟩ := hT.const.sigma_shift hx hu
  have hs := P.sf_pos
  obtain ⟨c0, c1, c2, c3, c4⟩ := Uop_section (ℓ'.norm_vel ξ') P.a_pos.le hs b1 b2 b3 b4 hu
  refine ⟨(e2 i v).2 hy, (state_flow0 hy ((e2 i v).2 hy) e1 0 0).1, ?_, c2, ?_, c3, c4, ?_⟩
  · show T.tau1 (flow0 u _) ≤ _
    rw [e1]; linarith [(abs_le.1 hu).1]
  · show Uop u (T.Bf P.sf ℓ'.toStdGraph ξ') (ℓ'.vel ξ') = 0
    have := Uop_apply_add c1 (ℓ'.vel ξ')
    rwa [b2, smul_zero, add_zero] at this
  · show Uop (T.tau1 (flow0 u _)) (Uop u _) = _
    rw [e1]
    exact (Uop_Uop_sub c1 (isUnit_one_add_smul (tau1_nonneg _) c0)).2

/-- **Paper `lem:normal-map`** Let `x = (q,p) = π_♭(𝔾(ξ))`, with `B = B_ℓ(x)`, have its next collision with the
obstacle `(i,v)`, not tangent, at the time `τ`, and `t = τ + s_♭`. For `δp ⊥ p` let
`(δq_t,δp_t) = dΦ_t(0,δp)`. Then `δp_t - B_t δq_t = 𝓝δp`, with `B_t = B_ℓ(𝓕_♭x)`, `‖𝓝δp‖ ≤ λ‖δp‖`,
`λ = (1 + ½ τmin 𝔞)⁻¹`, and `δq_t = w + (a/cos φ) η₊` with `‖w‖ + |a| ≤ C‖δp‖`. The flow near `x` is `flowOne`, the
flow with one collision with the obstacle (`Hit.state_eq_flowOne`). -/
theorem normal_map_pair (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {i : Fin T.k}
    {v : Fin 3 → ℤ}
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    {δp : E3} (hδ : ⟪δp, ℓ.vel ξ⟫ = 0) :
    let x := T.xf P.sf ℓ.toStdGraph ξ
    let B := T.Bf P.sf ℓ.toStdGraph ξ
    let N := normalMap (T.radius i)⁻¹ (hit hk).normal x.2 (T.tau1 x) P.sf B
    let δt := fderiv ℝ (flowOne (T.ctr i v) (T.radius i) (T.tau1 x + P.sf)) x (0, δp)
    δt.2 - Bnext P.sf hk B δt.1 = N δp ∧
    ‖N δp‖ ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ * ‖δp‖ ∧
    ∃ (w : E3) (a : ℝ), δt.1 = w + (a / (-⟪x.2, (hit hk).normal⟫)) • etaOut (hit hk).normal x.2 ∧
      ‖w‖ + |a| ≤ (P.τmax + P.τmin / 4 + (T.radius i)⁻¹ * P.τmin * P.τmax) * ‖δp‖ := by
  intro x B N δt
  obtain ⟨-, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  have hr := T.radius_pos i
  have hin : ⟪x.2, (hit hk).normal⟫ < 0 := by
    show ⟪x.2, (T.radius i)⁻¹ • (x.1 + T.tau1 x • x.2 - T.ctr i v)⟫ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hr) hk.2.2
  obtain ⟨-, -, k1, k2, k3⟩ := (hit hk).normal_map hr (ℓ.norm_vel ξ) hin P.τmin_pos t1 t2 P.a_pos
    b1 b2 b3 hδ
  exact ⟨k1, k2, k3⟩

/-- **Paper `lem:curv-points`** Let `x = π_♭(𝔾(ξ))`, `y = π_♭(𝔾'(ξ'))` and `z = Φ_u y`, `|u| ≤ s_♭/2`, have their next
collision with the same obstacle, with `cos φ ≥ c`, and let `d` bound the gaps of the positions and of the
momenta of `x`, `z`. Then the curvatures `B_t` at `𝓕_♭x` and `B_ℓ'(𝓕_♭y)` satisfy the two bounds of the paper. -/
theorem curv_points_pair (T : Table) (c₀ : TableConst) : ∃ C, 1 ≤ C ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ'.D, ∀ (u c d : ℝ) (i : Fin T.k) (v : Fin 3 → ℤ)
      (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
      (hy : T.IsCol (T.xf P.sf ℓ'.toStdGraph ξ') i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ξ'))),
      |u| ≤ P.sf / 2 → 0 < c → c ≤ -⟪ℓ.vel ξ, (hit hk).normal⟫ → c ≤ -⟪ℓ'.vel ξ', (hit hy).normal⟫ →
      ‖(T.xf P.sf ℓ.toStdGraph ξ).1 - (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')).1‖ ≤ d →
      ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ d →
      let B := T.Bf P.sf ℓ.toStdGraph ξ
      let B' := T.Bf P.sf ℓ'.toStdGraph ξ'
      opN (Bnext P.sf hk B - Bnext P.sf hy B') ≤
        (1 + 1 / 2 * P.τmin * P.a)⁻¹ * opN (B - Uop u B') + C * (d / c) ∧
      ‖(Bnext P.sf hk B - Bnext P.sf hy B') (etaOut (hit hk).normal (ℓ.vel ξ))‖ ≤
        C * (-⟪ℓ.vel ξ, (hit hk).normal⟫ * opN (B - Uop u B') + d / c) := by
  have hT0 : 0 ≤ c₀.τmax + c₀.sf := (add_pos c₀.τmax_pos c₀.sf_pos).le
  obtain ⟨S, hS, H⟩ := exists_uniform (T := T)
    fun i => curv_points (E := E3) (T.radius_pos i) c₀.τmin_pos hT0
  refine ⟨S, hS, ?_⟩
  rintro P ℓ ℓ' rfl hT h h' ξ hξ ξ' hξ' u c d i v hk hy hu hc hk1 hk2 hd1 hd2 B B'
  obtain ⟨C, hC, hCS, H⟩ := H i
  obtain ⟨-, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨hz, e1, t3, c1, c2, c3, c4, e2⟩ := h'.shift_data hT hξ' hy hu
  obtain ⟨k1, k2⟩ := H _ _ _ (hit hk) (hit hz) c d P.a B (Uop u B') (ℓ.norm_vel ξ)
    (ℓ'.norm_vel ξ') t1 (t2.trans (by linarith [P.sf_pos])) t3 hc hk1 (by rw [e1]; exact hk2) hd1
    hd2 P.a_pos b1 b2 b3 b4 c1 c2 c3 c4
  have e3 : Uop (P.τmin / 4) (thetaOp (T.radius i)⁻¹ (hit hz).normal (ℓ'.vel ξ')
      (Uop (hit hz).τ (Uop u B'))) = Bnext P.sf hy B' := by
    rw [hit_τ, e2, e1]; rfl
  have hdc : 0 ≤ d / c := div_nonneg ((norm_nonneg _).trans hd2) hc.le
  have k1' : opN (Bnext P.sf hk B - Bnext P.sf hy B') ≤
      (1 + 1 / 2 * P.τmin * P.a)⁻¹ * opN (B - Uop u B') + C * (d / c) := by rw [← e3]; exact k1
  have k2' : ‖(Bnext P.sf hk B - Bnext P.sf hy B') (etaOut (hit hk).normal (ℓ.vel ξ))‖ ≤
      C * (-⟪ℓ.vel ξ, (hit hk).normal⟫ * opN (B - Uop u B') + d / c) := by rw [← e3]; exact k2
  exact ⟨k1'.trans (by gcongr), k2'.trans (mul_le_mul_of_nonneg_right hCS
    (add_nonneg (mul_nonneg (hc.le.trans hk1) (opN_nonneg _)) hdc))⟩

/-- **Paper `lem:curv-gap`** Let `ξ'` be the partner of `x = π_♭(𝔾(ξ))`, `z = Φ_u x'`, with gaps `𝔢 = ‖p - p'‖`,
`𝔥 = ‖B - B'‖`, and let `x` and `x'` have their next collision with the same obstacle, with `cos φ ≥ c`, and
`C 𝔢 ≤ c` (Paper: `C_♭ 𝔢 ≤ c³`, `def:good-partner`). Then, with `t = τ + s_♭` and `B'_t` the curvature of the front of
`ℓ'` at `Φ_t z`, that is at the time `t - τ' - s_♭` after `𝓕_♭x'`, the two bounds of the paper hold. -/
theorem curv_gap_pair (T : Table) (c₀ : TableConst) : ∃ C, 1 ≤ C ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ ξ ∈ ℓ.D, ∀ (ξ' : E2) (u c : ℝ) (i : Fin T.k) (v : Fin 3 → ℤ)
      (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
      (hy : T.IsCol (T.xf P.sf ℓ'.toStdGraph ξ') i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ξ'))),
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u → 0 < c →
      c ≤ -⟪ℓ.vel ξ, (hit hk).normal⟫ → c ≤ -⟪ℓ'.vel ξ', (hit hy).normal⟫ →
      C * ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ c →
      let B := T.Bf P.sf ℓ.toStdGraph ξ
      let B' := T.Bf P.sf ℓ'.toStdGraph ξ'
      let t := T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) + P.sf
      let τ' := T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ'))
      let Bt' := Uop (t - τ' - P.sf) (Bnext P.sf hy B')
      P.sf / 2 ≤ t - τ' ∧
      opN (Bnext P.sf hk B - Bt') ≤
        (1 + 1 / 2 * P.τmin * P.a)⁻¹ * opN (B - Uop u B') + C * (‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c) ∧
      ‖(Bnext P.sf hk B - Bt') (etaOut (hit hk).normal (ℓ.vel ξ))‖ ≤
        C * (-⟪ℓ.vel ξ, (hit hk).normal⟫ * opN (B - Uop u B') + ‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c) := by
  have hT0 : 0 ≤ c₀.τmax + c₀.sf := (add_pos c₀.τmax_pos c₀.sf_pos).le
  obtain ⟨S, hS, H⟩ := exists_uniform (T := T)
    fun i => curv_gap (E := E3) (T.radius_pos i) c₀.τmin_pos hT0
  refine ⟨S, hS, ?_⟩
  rintro P ℓ ℓ' rfl hT h h' ξ hξ ξ' u c i v hk hy hp hc hk1 hk2 he B B' t τ' Bt'
  obtain ⟨C, hC, hCS, H⟩ := H i
  have hs := P.sf_pos
  obtain ⟨-, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨b1', b2', b3', b4', -⟩ := h'.B_section hT hp.mem
  obtain ⟨s1, s2, -⟩ := Uop_section (ℓ'.norm_vel ξ') P.a_pos.le hs b1' b2' b3' b4' hp.abs_le
  obtain ⟨hz, e1, t3, c1, c2, c3, c4, e2⟩ := h'.shift_data hT hp.mem hy hp.abs_le
  have he0 := norm_nonneg (ℓ.vel ξ - ℓ'.vel ξ')
  obtain ⟨k0, k1, k2⟩ := H _ _ _ (hit hk) (hit hz) c P.a B (Uop u B') (ℓ.norm_vel ξ)
    (ℓ'.norm_vel ξ') hp.pos.symm t1 (t2.trans (by linarith)) t3 hc hk1 (by rw [e1]; exact hk2)
    ((mul_le_mul_of_nonneg_right hCS he0).trans he) P.a_pos b1 b2 b3 b4 c1 c2 c3 c4
  have k0' : P.sf / 2 ≤ t - τ' := k0
  have hn := (hit hy).norm_normal (T.radius_pos i)
  have hneg : ⟪ℓ'.vel ξ', (hit hy).normal⟫ < 0 := by linarith
  have e3 : Uop (t - τ') (thetaOp (T.radius i)⁻¹ (hit hz).normal (ℓ'.vel ξ')
      (Uop (hit hz).τ (Uop u B'))) = Bt' := by
    have := Uop_after (κ := (T.radius i)⁻¹) (s := P.sf) (d := t - τ' - P.sf) s1 s2
      (T.tau1_nonneg (T.xf P.sf ℓ'.toStdGraph ξ')) (ℓ'.norm_vel ξ') hn hneg
      (inv_pos.2 (T.radius_pos i)).le hs.le (by linarith)
    rw [hit_τ, e2, e1]
    rw [(Uop_Uop_sub s2 (isUnit_one_add_smul (T.tau1_nonneg _) s1)).2, add_sub_cancel] at this
    exact this.symm
  have hdc : 0 ≤ ‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c := div_nonneg he0 hc.le
  have k1' : opN (Bnext P.sf hk B - Bt') ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ * opN (B - Uop u B') +
      C * (‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c) := by rw [← e3]; exact k1
  have k2' : ‖(Bnext P.sf hk B - Bt') (etaOut (hit hk).normal (ℓ.vel ξ))‖ ≤
      C * (-⟪ℓ.vel ξ, (hit hk).normal⟫ * opN (B - Uop u B') + ‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c) := by
    rw [← e3]; exact k2
  exact ⟨k0', k1'.trans (by gcongr), k2'.trans (mul_le_mul_of_nonneg_right hCS
    (add_nonneg (mul_nonneg (hc.le.trans hk1) (opN_nonneg _)) hdc))⟩

/-- **Paper `lem:jac-gap`** In the setting of `curv_gap_pair`, with `C 𝔢 ≤ c³`, the factors `J`, `J'` by which the
collision multiplies the areas of the fronts of `ℓ` at `x` and of `ℓ'` at `z` satisfy
`|ln J - ln J'| ≤ C(𝔥 + 𝔢/c²)`. -/
theorem jac_gap_pair (T : Table) (c₀ : TableConst) : ∃ C, 1 ≤ C ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ ξ ∈ ℓ.D, ∀ (ξ' : E2) (u c : ℝ) (i : Fin T.k) (v : Fin 3 → ℤ)
      (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
      (hy : T.IsCol (T.xf P.sf ℓ'.toStdGraph ξ') i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ξ'))),
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u → 0 < c →
      c ≤ -⟪ℓ.vel ξ, (hit hk).normal⟫ → c ≤ -⟪ℓ'.vel ξ', (hit hy).normal⟫ →
      C * ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ c ^ 3 →
      let B := T.Bf P.sf ℓ.toStdGraph ξ
      let B' := Uop u (T.Bf P.sf ℓ'.toStdGraph ξ')
      let J := colJac (T.radius i)⁻¹ (hit hk).normal (ℓ.vel ξ)
        (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) P.sf B
      let J' := colJac (T.radius i)⁻¹ (hit hy).normal (ℓ'.vel ξ')
        (T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ'))) P.sf B'
      0 < J ∧ 0 < J' ∧
        |Real.log J - Real.log J'| ≤ C * (opN (B - B') + ‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c ^ 2) := by
  have hT0 : 0 ≤ c₀.τmax + c₀.sf := (add_pos c₀.τmax_pos c₀.sf_pos).le
  obtain ⟨S, hS, H⟩ := exists_uniform (T := T) fun i => jac_gap (T.radius_pos i) c₀.τmin_pos hT0
  refine ⟨S, hS, ?_⟩
  rintro P ℓ ℓ' rfl hT h h' ξ hξ ξ' u c i v hk hy hp hc hk1 hk2 he B B' J J'
  obtain ⟨C, hC, hCS, H⟩ := H i
  obtain ⟨-, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨hz, e1, t3, c1, c2, c3, c4, -⟩ := h'.shift_data hT hp.mem hy hp.abs_le
  have he0 := norm_nonneg (ℓ.vel ξ - ℓ'.vel ξ')
  have hq : flow0 u (T.xf P.sf ℓ'.toStdGraph ξ') =
      ((T.xf P.sf ℓ.toStdGraph ξ).1, ℓ'.vel ξ') := Prod.ext hp.pos rfl
  obtain ⟨hz', ez⟩ : ∃ h2 : Hit (T.ctr i v) (T.radius i)
      ((T.xf P.sf ℓ.toStdGraph ξ).1, ℓ'.vel ξ'),
      h2.τ = T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) ∧ h2.normal = (hit hy).normal := by
    rw [← e1]; generalize hz = hz; revert hz; rw [hq]; exact fun hz => ⟨hit hz, rfl, rfl⟩
  obtain ⟨k1, k2, k3⟩ := H (T.ctr i v) _ _ _ (hit hk) hz' c P.a B B' (ℓ.norm_vel ξ)
    (ℓ'.norm_vel ξ') t1 (t2.trans (by linarith [P.sf_pos])) (ez.1.trans_le t3) hc hk1
    (hk2.trans_eq (congrArg (fun n => -⟪ℓ'.vel ξ', n⟫) ez.2.symm)) ((mul_le_mul_of_nonneg_right hCS he0).trans he) P.a_pos b1 b2 b3 b4
    c1 c2 c3 c4
  have eJ : colJac (T.radius i)⁻¹ hz'.normal (ℓ'.vel ξ') hz'.τ P.sf B' = J' :=
    congrArg₂ (fun n t => colJac (T.radius i)⁻¹ n (ℓ'.vel ξ') t P.sf B') ez.2 ez.1
  have k2 : 0 < J' := eJ ▸ k2
  have k3 : |Real.log J - Real.log J'| ≤ C * (opN (B - B') + ‖ℓ.vel ξ - ℓ'.vel ξ'‖ / c ^ 2) :=
    eJ ▸ k3
  refine ⟨k1, k2, le_trans k3 (mul_le_mul_of_nonneg_right hCS ?_)⟩
  exact add_nonneg (opN_nonneg _) (by positivity)

end Table

end Billiard3D
