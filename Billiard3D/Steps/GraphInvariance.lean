module

public import Billiard3D.Steps.CollisionPoint
public import Billiard3D.Steps.ImageGraph
public import Billiard3D.Steps.RefChart
public import Billiard3D.Coupling.CurvatureGap

/-!
# Graph invariance (Paper `sec:graph-inv`)

`sublem:tauYreg` is `Table.tauY_reg` in `CollisionPoint.lean`. Here:

* `Gamma_facts`: Paper `eq:Gamma-facts`;
* `Table.curvX`, `Table.curvT0`, `Table.curvT`: the operators `X`, `Θ₀`, `Θ` of the paper at `ξ ∈ D_c`;
* `Table.BG_contr`, `Table.Omega0_reg`, `Table.key_eta`, `Table.image_curvature`: Paper `eq:BG-contr`,
  `eq:key-eta`, `eq:sXO` and the bound for `Θ₀` in the proof of `lem:two-fronts`;
* `Table.graph_regularity`: Paper `lem:graph_regularity`, with `Z_♭ = T.Zflat c a b γ`.

The difference `𝐔_s(Θ) - 𝐔_s'(Θ')` is estimated with the bilinear forms of `CurvatureCore.lean`
(`curv_core`), where `eq:key-eta` enters in the dual form `|⟪η₊,(Id+σΘ)⁻¹u⟫| ≤ C cos φ ‖u‖`.

Differences with the paper. (1) `‖B_{G_1}‖ ≤ 4/τmin` follows from `𝐔_s(Θ) ≤ s⁻¹`, `s ≥ τmin/4`, so the cone
condition for the image, hence the hypothesis that `ℓ` is a descendant of a ready pair, is not needed.
(2) `D_1` is any subset of `𝓕^u_G(D_*)`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology

noncomputable section

namespace Billiard3D

/-! ## The operators `𝐔_σ(Y)` -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma id_add_apply (σ : ℝ) (Y : E →ₗ[ℝ] E) (w : E) : (1 + σ • Y) w = w + σ • Y w := rfl

/-- `w = (Id+σY)⁻¹ u` solves `w + σ Y w = u`. -/
lemma resolvent_eq {σ : ℝ} {Y : E →ₗ[ℝ] E} (h : IsUnit (1 + σ • Y)) (u : E) :
    Ring.inverse (1 + σ • Y) u + σ • Y (Ring.inverse (1 + σ • Y) u) = u := by
  rw [← id_add_apply, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h, one_apply_eq_self]

/-- First formula of Paper `eq:Gamma-facts`. -/
lemma Uop_sub {σ : ℝ} {Y Y' : E →ₗ[ℝ] E} (h : IsUnit (1 + σ • Y)) (h' : IsUnit (1 + σ • Y')) :
    Uop σ Y - Uop σ Y' =
      Ring.inverse (1 + σ • Y) * (Y - Y') * Ring.inverse (1 + σ • Y') := by
  have hc : Y' * (1 + σ • Y') = (1 + σ • Y') * Y' := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  have e1 : Uop σ Y' = Y' * Ring.inverse (1 + σ • Y') := by
    have := congrArg (fun A => Ring.inverse (1 + σ • Y') * A * Ring.inverse (1 + σ • Y')) hc
    simp only [mul_assoc] at this
    rw [Ring.mul_inverse_cancel _ h', mul_one, ← mul_assoc (Ring.inverse (1 + σ • Y')) (1 + σ • Y'),
      Ring.inverse_mul_cancel _ h', one_mul] at this
    exact this
  have e2 : Y - Y' = Y * (1 + σ • Y') - (1 + σ • Y) * Y' := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; abel
  rw [e2, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ h, one_mul,
    mul_assoc, Ring.mul_inverse_cancel _ h', mul_one, e1, Uop]

/-- `𝐔_σ(Y) - 𝐔_σ'(Y) = (σ'-σ) 𝐔_σ'(Y) 𝐔_σ(Y)`. -/
lemma Uop_sub_time {σ σ' : ℝ} {Y : E →ₗ[ℝ] E} (h : IsUnit (1 + σ • Y)) (h' : IsUnit (1 + σ' • Y))
    (v : E) : Uop σ Y v - Uop σ' Y v = (σ' - σ) • Uop σ' Y (Uop σ Y v) := by
  obtain ⟨w, rfl⟩ := exists_resolvent h v
  have e : w + σ • Y w = (w + σ' • Y w) - (σ' - σ) • Y w := by module
  rw [Uop_apply_add h]
  conv_lhs => rw [e, map_sub, Uop_apply_add h', map_smul]
  abel

/-- `‖(Id+σY)⁻¹ u‖ ≤ ‖u‖` and `σ ‖𝐔_σ(Y) u‖ ≤ ‖u‖`, for `Y ≥ 0`. -/
lemma resolvent_le [FiniteDimensional ℝ E] {σ : ℝ} (hσ : 0 ≤ σ) {Y : E →ₗ[ℝ] E}
    (hY : ∀ w, 0 ≤ ⟪w, Y w⟫) (u : E) :
    ‖Ring.inverse (1 + σ • Y) u‖ ≤ ‖u‖ ∧ σ * ‖Uop σ Y u‖ ≤ ‖u‖ := by
  have h := isUnit_one_add_smul hσ hY
  obtain ⟨w, hw⟩ : ∃ w, w = Ring.inverse (1 + σ • Y) u := ⟨_, rfl⟩
  have e := resolvent_eq h u
  rw [← hw] at e ⊢
  have h1 := resolvent_bounds hσ (hY w)
  rw [e] at h1
  refine ⟨h1.1, ?_⟩
  conv_lhs => rw [← e, Uop_apply_add h]
  exact h1.2

/-- **Paper `eq:Gamma-facts`** For `Y, Y' ≥ 0` and `σ > 0`,
`𝐔_σ(Y) - 𝐔_σ(Y') = (Id+σY)⁻¹ (Y-Y') (Id+σY')⁻¹` and `∂_σ 𝐔_σ(Y) = -𝐔_σ(Y)²` (as the derivative of
`σ ↦ 𝐔_σ(Y) v`, for every `v`). The symmetry of `Y, Y'` is not needed. -/
theorem Gamma_facts [FiniteDimensional ℝ E] {σ : ℝ} (hσ : 0 < σ) {Y Y' : E →ₗ[ℝ] E}
    (hY : ∀ w, 0 ≤ ⟪w, Y w⟫) (hY' : ∀ w, 0 ≤ ⟪w, Y' w⟫) :
    Uop σ Y - Uop σ Y' =
      Ring.inverse (1 + σ • Y) * (Y - Y') * Ring.inverse (1 + σ • Y') ∧
    ∀ v, HasDerivAt (fun s => Uop s Y v) (-Uop σ Y (Uop σ Y v)) σ := by
  refine ⟨Uop_sub (isUnit_one_add_smul hσ.le hY) (isUnit_one_add_smul hσ.le hY'), fun v => ?_⟩
  have hu : ∀ s : ℝ, 0 < s → IsUnit (1 + s • Y) := fun s hs => isUnit_one_add_smul hs.le hY
  -- continuity of `s ↦ 𝐔_s(Y) w` at `σ`
  have hcont : ∀ w, Tendsto (fun s => Uop s Y w) (𝓝 σ) (𝓝 (Uop σ Y w)) := fun w => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun s : ℝ => |σ - s| * ((σ / 2)⁻¹ * ‖Uop σ Y w‖)) (𝓝 σ) (𝓝 0) := by
      have h3 : Tendsto (fun s : ℝ => |σ - s|) (𝓝 σ) (𝓝 0) := by
        have := (continuous_const.sub continuous_id : Continuous fun s : ℝ => σ - s).abs.tendsto σ
        simpa using this
      simpa using h3.mul_const ((σ / 2)⁻¹ * ‖Uop σ Y w‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [lt_mem_nhds (by linarith : σ / 2 < σ)] with s hs
    have hs0 : 0 < s := by linarith
    rw [norm_sub_rev, Uop_sub_time (hu σ hσ) (hu s hs0), norm_smul, Real.norm_eq_abs,
      abs_sub_comm s]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h4 := (resolvent_le hs0.le hY (Uop σ Y w)).2
    rw [le_inv_mul_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)).trans h4
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := ((hcont (Uop σ Y v)).neg).mono_left (nhdsWithin_le_nhds (s := {σ}ᶜ))
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hσ), self_mem_nhdsWithin] with s hs hne
  have hne' : s - σ ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_module, ← neg_sub (Uop σ Y v), Uop_sub_time (hu σ hσ) (hu s hs), smul_neg,
    smul_smul, inv_mul_cancel₀ hne', one_smul]

/-- `‖𝐔_σ(Y) - 𝐔_σ'(Y')‖ ≤ ‖Y - Y'‖ + m² |σ - σ'|` for `0 ≤ Y, Y' ≤ m` symmetric. -/
lemma opN_Uop_sub_le [FiniteDimensional ℝ E] {σ σ' m : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    {Y Y' : E →ₗ[ℝ] E} (hY : ∀ w, 0 ≤ ⟪w, Y w⟫) (hY' : ∀ w, 0 ≤ ⟪w, Y' w⟫)
    (hs : ∀ u v, ⟪Y' u, v⟫ = ⟪u, Y' v⟫) (hm : 0 ≤ m) (hYm : ∀ w, ‖Y w‖ ≤ m * ‖w‖)
    (hY'm : ∀ w, ‖Y' w‖ ≤ m * ‖w‖) :
    opN (Uop σ Y - Uop σ' Y') ≤ opN (Y - Y') + m * m * |σ - σ'| := by
  have h := isUnit_one_add_smul hσ hY
  have h' := isUnit_one_add_smul hσ' hY'
  have hN := opN_nonneg (Y - Y')
  have hC : 0 ≤ opN (Y - Y') + m * m * |σ - σ'| := by positivity
  refine opN_le hC fun u => ?_
  refine norm_le_of_inner_le (by positivity) fun u' => ?_
  obtain ⟨w, rfl⟩ := exists_resolvent h u
  obtain ⟨w', rfl⟩ := exists_resolvent h' u'
  have r1 := (resolvent_bounds hσ (hY w)).1
  have r2 := (resolvent_bounds hσ' (hY' w')).1
  obtain ⟨U, hU⟩ : ∃ U, U = ‖w + σ • Y w‖ := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = ‖w' + σ' • Y' w'‖ := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := hU ▸ norm_nonneg _
  rw [LinearMap.sub_apply, Uop_bil h h' hs, ← hs, ← inner_sub_left, ← hU, ← hU']
  rw [← hU] at r1
  rw [← hU'] at r2
  have a1 : |⟪Y w - Y' w, w'⟫| ≤ opN (Y - Y') * U * U' := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ r2 (norm_nonneg _) (by positivity))
    exact (norm_apply_le_opN (Y - Y') w).trans (mul_le_mul_of_nonneg_left r1 hN)
  have a2 : |(σ' - σ) * ⟪Y w, Y' w'⟫| ≤ |σ - σ'| * (m * U * (m * U')) := by
    rw [abs_mul, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul ((hYm w).trans (mul_le_mul_of_nonneg_left r1 hm))
      ((hY'm w').trans (mul_le_mul_of_nonneg_left r2 hm)) (norm_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The bilinear form of a difference, in terms of the operator norm. -/
lemma abs_bil_sub_le [FiniteDimensional ℝ E] {X X' : E →ₗ[ℝ] E}
    (hs : ∀ u v, ⟪X' u, v⟫ = ⟪u, X' v⟫) (a b : E) :
    |⟪X a, b⟫ - ⟪a, X' b⟫| ≤ opN (X - X') * (‖a‖ * ‖b‖) := by
  rw [← hs, ← inner_sub_left, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_apply_le_opN (X - X') a) (norm_nonneg _))

/-- **Paper `eq:key-eta`** For one collision, `‖(Id+σΘ)⁻¹η₊‖ ≤ K cos φ`, `K = keyK κ σ₀ M`, for `σ ≥ σ₀` and
`0 ≤ X ≤ M` symmetric. See `Table.two_fronts` for the whole Paper `lem:two-fronts`. -/
lemma norm_resolvent_eta_le [FiniteDimensional ℝ E] {n p : E} {κ σ₀ σ M : ℝ} (hκ : 0 < κ)
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hM : 0 ≤ M) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hk : 0 < -⟪p, n⟫)
    {X : E →ₗ[ℝ] E} (hXs : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫) (hX0 : ∀ w, 0 ≤ ⟪w, X w⟫)
    (hX : ∀ v, ‖X v‖ ≤ M * ‖v‖) :
    ‖Ring.inverse (1 + σ • thetaOp κ n p X) (etaOut n p)‖ ≤ keyK κ σ₀ M * (-⟪p, n⟫) := by
  have hσ0 := hσ₀.le.trans hσ
  have hT0 : ∀ w, 0 ≤ ⟪w, thetaOp κ n p X w⟫ := by
    rw [thetaOp_eq_Kop hn hp (by linarith)]
    exact Kop_nonneg hn (by linarith) hκ.le hX0
  have hu := isUnit_one_add_smul hσ0 hT0
  have hK : 0 ≤ keyK κ σ₀ M := by unfold keyK; positivity
  have hw := resolvent_eq hu (etaOut n p)
  generalize Ring.inverse (1 + σ • thetaOp κ n p X) (etaOut n p) = w at hw ⊢
  refine norm_le_of_inner_le (by positivity) fun y => ?_
  obtain ⟨v, rfl⟩ := exists_resolvent hu y
  have e : ⟪w, v + σ • thetaOp κ n p X v⟫ = ⟪etaOut n p, v⟫ := by
    rw [← hw, inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      thetaOp_symm κ hXs]
  rw [e]
  exact key_eta_theta hκ hσ₀ hσ hM hn hp hk hX hT0 v

end Operators

/-! ## Constants -/

/-- The constant of Paper `eq:key-eta`. -/
def Table.Ckey (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  ∑ i, keyK (T.radius i)⁻¹ (c.τmin / 4) b⁻¹

/-- The constant of the bound for `Θ₀` in the proof of Paper `lem:two-fronts`, see `Omega0_reg`. -/
def Table.Creg (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  (b⁻¹ * b⁻¹ + (8 * b⁻¹ + 8 * T.rmin⁻¹)) * T.Cgap c b

/-- The constant `C` of the last step of the proof of Paper `lem:graph_regularity`:
`‖B_{G_1}(ζ)-B_{G_1}(ζ')‖ ≤ ‖B_G(ξ)-B_G(ξ')‖ + C d`. -/
def Table.Ccurv (T : Table) (c : TableConst) (b : ℝ) : ℝ :=
  (b⁻¹ * b⁻¹ + ∑ i, coreC (T.radius i)⁻¹ (c.τmin / 4) b⁻¹ + (c.τmin / 4)⁻¹ * (c.τmin / 4)⁻¹) *
    T.Cgap c b

/-- The constant `Z_♭ = (4/τmin + C)(1-ν_*^γ)⁻¹` of Paper `lem:graph_regularity`. It depends only on
the table, on `a`, `b` and on `γ`. -/
def Table.Zflat (T : Table) (c : TableConst) (a b γ : ℝ) : ℝ :=
  ((c.τmin / 4)⁻¹ + T.Ccurv c b) / (1 - c.νs a ^ γ)

section Const

variable {T : Table} {c : TableConst} {a b γ : ℝ}

lemma keyK_nonneg {κ σ₀ M : ℝ} (hκ : 0 < κ) (hσ₀ : 0 < σ₀) (hM : 0 ≤ M) : 0 ≤ keyK κ σ₀ M := by
  unfold keyK; positivity

lemma coreC_nonneg {κ σ₀ M : ℝ} (hκ : 0 < κ) (hσ₀ : 0 < σ₀) (hM : 0 ≤ M) : 0 ≤ coreC κ σ₀ M := by
  have := keyK_nonneg hκ hσ₀ hM
  unfold coreC; positivity

lemma Table.keyK_le (hb : 0 < b) (i : Fin T.k) :
    keyK (T.radius i)⁻¹ (c.τmin / 4) b⁻¹ ≤ T.Ckey c b :=
  Finset.single_le_sum (f := fun i => keyK (T.radius i)⁻¹ (c.τmin / 4) b⁻¹)
    (fun j _ => keyK_nonneg (inv_pos.2 (T.radius_pos j)) (by linarith [c.τmin_pos])
      (inv_pos.2 hb).le) (Finset.mem_univ i)

lemma Table.coreC_le (hb : 0 < b) (i : Fin T.k) :
    coreC (T.radius i)⁻¹ (c.τmin / 4) b⁻¹ ≤ ∑ i, coreC (T.radius i)⁻¹ (c.τmin / 4) b⁻¹ :=
  Finset.single_le_sum (f := fun i => coreC (T.radius i)⁻¹ (c.τmin / 4) b⁻¹)
    (fun j _ => coreC_nonneg (inv_pos.2 (T.radius_pos j)) (by linarith [c.τmin_pos])
      (inv_pos.2 hb).le) (Finset.mem_univ i)

lemma Table.sum_coreC_nonneg (T : Table) {c : TableConst} {b : ℝ} (hb : 0 < b) :
    0 ≤ ∑ i, coreC (T.radius i)⁻¹ (c.τmin / 4) b⁻¹ :=
  Finset.sum_nonneg fun j _ => coreC_nonneg (inv_pos.2 (T.radius_pos j))
    (by linarith [c.τmin_pos]) (inv_pos.2 hb).le

lemma Table.Creg_nonneg (hb : 0 < b) : 0 ≤ T.Creg c b := by
  have := T.rmin_pos
  have := T.Cgap_nonneg (c := c) hb
  unfold Creg; positivity

lemma Table.Ccurv_nonneg (hb : 0 < b) : 0 ≤ T.Ccurv c b := by
  have := c.τmin_pos
  have := T.Cgap_nonneg (c := c) hb
  have := T.sum_coreC_nonneg (c := c) hb
  unfold Ccurv; positivity

lemma TableConst.νs_rpow_lt_one (ha : 0 < a) (hγ : 0 < γ) : c.νs a ^ γ < 1 :=
  Real.rpow_lt_one (c.νs_pos ha).le (c.νs_lt_one ha) hγ

lemma Table.Zflat_pos (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) : 0 < T.Zflat c a b γ := by
  have h1 := c.τmin_pos
  have h2 := T.Ccurv_nonneg (c := c) hb
  have h3 := c.νs_rpow_lt_one ha hγ
  exact div_pos (by positivity) (by linarith)

/-- What `Z ≥ Z_♭` gives. -/
lemma Table.Zflat_spec (ha : 0 < a) (hγ : 0 < γ) {Z : ℝ} (hZ : T.Zflat c a b γ ≤ Z) :
    (c.τmin / 4)⁻¹ + (c.νs a ^ γ * Z + T.Ccurv c b) ≤ Z := by
  rw [Zflat, div_le_iff₀ (by linarith [c.νs_rpow_lt_one ha hγ])] at hZ
  linarith

end Const

namespace Table

/-! ## The operators `X`, `Θ₀`, `Θ` at a point of `D_c` -/

section Defs

variable (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (ξ : E2)

/-- `X = 𝐔_τ(B_G(ξ))`, the curvature just before the collision. -/
def curvX : E3 →ₗ[ℝ] E3 := Uop (T.tauAt W i z ξ) (W.B ξ : E3 →ₗ[ℝ] E3)

/-- `Θ₀ = 𝓡X𝓡 + 2κ cos φ (Id - p₊⊗p₊)`. -/
def curvT0 : E3 →ₗ[ℝ] E3 :=
  thetaZero (T.radius i)⁻¹ (T.nAt W i z ξ) (W.vel ξ) (T.curvX W i z ξ)

/-- `Θ = Θ₀ + (2κ/cos φ) η₊⊗η₊ = 𝐊(X)`, the curvature just after the collision. -/
def curvT : E3 →ₗ[ℝ] E3 :=
  thetaOp (T.radius i)⁻¹ (T.nAt W i z ξ) (W.vel ξ) (T.curvX W i z ξ)

/-- `η₊ = n - cos φ p₊`. -/
def etaAt : E3 := etaOut (T.nAt W i z ξ) (W.vel ξ)

end Defs

section Step

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2}

section Curv

variable {α : ℝ} {W : StdGraph} (hα : 0 ≤ α) (hW : P.IsGraph α W)
  (h : T.ColPt P.toTableConst W t i z ξ)
include hα hW h

/-- `0 ≤ X ≤ b⁻¹`, `X` symmetric. -/
lemma ColPt.curvX_props : (∀ u v, ⟪T.curvX W i z ξ u, v⟫ = ⟪u, T.curvX W i z ξ v⟫) ∧
    (∀ w, 0 ≤ ⟪w, T.curvX W i z ξ w⟫) ∧ ∀ w, ‖T.curvX W i z ξ w‖ ≤ P.b⁻¹ * ‖w‖ := by
  have h0 := hW.B_nonneg' hα h.mem
  have hu := isUnit_one_add_smul (B := (W.B ξ : E3 →ₗ[ℝ] E3)) h.tau_nonneg h0
  exact ⟨Uop_symm hu (StdGraph.B_symm (hW.contDiffAt_of_mem h.mem)),
    Uop_nonneg h.tau_nonneg hu h0, norm_Uop_le h.tau_nonneg hu h0 (inv_pos.2 P.b_pos).le
      (hW.norm_B_apply_le hα h.mem)⟩

/-- `Θ ≥ 0`, `Θ` symmetric. -/
lemma ColPt.curvT_props : (∀ u v, ⟪T.curvT W i z ξ u, v⟫ = ⟪u, T.curvT W i z ξ v⟫) ∧
    ∀ w, 0 ≤ ⟪w, T.curvT W i z ξ w⟫ := by
  obtain ⟨h1, h2, -⟩ := h.curvX_props hα hW
  refine ⟨thetaOp_symm _ h1, ?_⟩
  rw [curvT, thetaOp_eq_Kop h.norm_n (W.norm_vel ξ) h.inner_neg.ne]
  exact Kop_nonneg h.norm_n h.inner_neg (inv_pos.2 (T.radius_pos i)).le h2

/-- Paper `eq:key-eta` in the setting of `lem:graph_regularity`: for `ξ ∈ D_c` and `σ ≥ τmin/4`, `‖(Id+σΘ)⁻¹η₊‖ ≤ C cos φ`, with
`C = T.Ckey c b` depending only on the table and on `b`. -/
theorem key_eta {σ : ℝ} (hσ : P.τmin / 4 ≤ σ) :
    ‖Ring.inverse (1 + σ • T.curvT W i z ξ) (T.etaAt W i z ξ)‖ ≤
      T.Ckey P.toTableConst P.b * T.cosAt W i z ξ := by
  obtain ⟨h1, h2, h3⟩ := h.curvX_props hα hW
  have k := norm_resolvent_eta_le (inv_pos.2 (T.radius_pos i)) (by linarith [P.τmin_pos]) hσ
    (inv_pos.2 P.b_pos).le h.norm_n (W.norm_vel ξ) (by rw [h.cos_eq]; exact h.cos_pos) h1 h2 h3
  rw [h.cos_eq] at k
  exact k.trans (mul_le_mul_of_nonneg_right (keyK_le P.b_pos i) h.cos_pos.le)

variable (hP : T.IsConst P.toTableConst) (h' : T.ColPt P.toTableConst W t i z ξ') {d : ℝ}
  (hd : ‖T.imPos W t ξ - T.imPos W t ξ'‖ = d) (hsep : ‖W.pos ξ - W.pos ξ'‖ ≤ d)
include hP h' hd hsep

/-- Paper, proof of `lem:two-fronts`: `‖X-X'‖ ≤ ‖B_G(ξ)-B_G(ξ')‖ + b⁻² |τ-τ'|`. -/
lemma ColPt.opN_curvX_sub_le : opN (T.curvX W i z ξ - T.curvX W i z ξ') ≤
    ‖W.B ξ - W.B ξ'‖ + P.b⁻¹ * P.b⁻¹ * (T.Cgap P.toTableConst P.b * d) := by
  have hb := inv_pos.2 P.b_pos
  have k := opN_Uop_sub_le (Y := (W.B ξ : E3 →ₗ[ℝ] E3)) (Y' := (W.B ξ' : E3 →ₗ[ℝ] E3))
    h.tau_nonneg h'.tau_nonneg (hW.B_nonneg' hα h.mem) (hW.B_nonneg' hα h'.mem)
    (StdGraph.B_symm (hW.contDiffAt_of_mem h'.mem)) hb.le (hW.norm_B_apply_le hα h.mem)
    (hW.norm_B_apply_le hα h'.mem)
  have g := (h.gaps hP hα hW h' hd hsep).1
  have e : opN ((W.B ξ : E3 →ₗ[ℝ] E3) - (W.B ξ' : E3 →ₗ[ℝ] E3)) ≤ ‖W.B ξ - W.B ξ'‖ :=
    opN_le (norm_nonneg _) fun v => (W.B ξ - W.B ξ').le_opNorm v
  exact k.trans (add_le_add e (mul_le_mul_of_nonneg_left g (by positivity)))

/-- `‖Θ₀-Θ₀'‖ ≤ ‖B_G(ξ)-B_G(ξ')‖ + C d`. -/
lemma ColPt.opN_curvT0_sub_le : opN (T.curvT0 W i z ξ - T.curvT0 W i z ξ') ≤
    opN (T.curvX W i z ξ - T.curvX W i z ξ') +
      (8 * P.b⁻¹ + 8 * T.rmin⁻¹) * (T.Cgap P.toTableConst P.b * d) := by
  have hb := inv_pos.2 P.b_pos
  have hr := inv_pos.2 (T.radius_pos i)
  have hm := T.rmin_pos
  obtain ⟨g1, g2, g3, g4, -⟩ := h.gaps hP hα hW h' hd hsep
  obtain ⟨g, hg⟩ : ∃ g, g = T.Cgap P.toTableConst P.b * d := ⟨_, rfl⟩
  rw [← hg] at g1 g2 g3 g4 ⊢
  have hg0 : 0 ≤ g := (abs_nonneg _).trans g1
  have hN := opN_nonneg (T.curvX W i z ξ - T.curvX W i z ξ')
  rw [← h.cos_eq, ← h'.cos_eq] at g2
  rw [h.imVel_eq, h'.imVel_eq] at g4
  obtain ⟨x1', -, x3'⟩ := h'.curvX_props hα hW
  have key := thetaZero_bil (X := T.curvX W i z ξ) hr.le h.norm_n (W.norm_vel ξ) h'.norm_n (W.norm_vel ξ') hb.le x1' x3'
    (abs_bil_sub_le x1') g2 g3 g4
  refine opN_le (by positivity) fun u => norm_le_of_inner_le (by positivity) fun v => ?_
  rw [LinearMap.sub_apply, inner_sub_left,
    show ⟪T.curvT0 W i z ξ' u, v⟫ = ⟪u, T.curvT0 W i z ξ' v⟫ from thetaZero_symm _ x1' u v,
    mul_assoc _ ‖u‖]
  refine (key u v).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have := mul_le_mul_of_nonneg_right (inv_anti₀ hm (T.rmin_le i)) hg0
  linarith

/-- The gap of the curvature after the step, `‖𝐔_s(Θ) - 𝐔_s'(Θ')‖ ≤ ‖B_G(ξ)-B_G(ξ')‖ + C d`. -/
lemma ColPt.norm_curv_sub_le (u : E3) :
    ‖Uop (t - T.tauAt W i z ξ) (T.curvT W i z ξ) u -
        Uop (t - T.tauAt W i z ξ') (T.curvT W i z ξ') u‖ ≤
      (‖W.B ξ - W.B ξ'‖ + T.Ccurv P.toTableConst P.b * d) * ‖u‖ := by
  have hb := inv_pos.2 P.b_pos
  have hr := inv_pos.2 (T.radius_pos i)
  have hτ := P.τmin_pos
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.gaps hP hα hW h' hd hsep
  have hL := h.opN_curvX_sub_le hα hW hP h' hd hsep
  obtain ⟨g, hg⟩ : ∃ g, g = T.Cgap P.toTableConst P.b * d := ⟨_, rfl⟩
  have eC : T.Ccurv P.toTableConst P.b * d = P.b⁻¹ * P.b⁻¹ * g +
      (∑ i, coreC (T.radius i)⁻¹ (P.τmin / 4) P.b⁻¹) * g +
      (P.τmin / 4)⁻¹ * (P.τmin / 4)⁻¹ * g := by rw [hg, Ccurv]; ring
  rw [← hg] at g1 g2 g3 g4 g5 hL
  have hg0 : 0 ≤ g := (abs_nonneg _).trans g1
  rw [← h.cos_eq, ← h'.cos_eq] at g2
  rw [h.imVel_eq, h'.imVel_eq] at g4
  obtain ⟨x1, x2, x3⟩ := h.curvX_props hα hW
  obtain ⟨x1', x2', x3'⟩ := h'.curvX_props hα hW
  have key := (curv_core hr (by linarith : 0 < P.τmin / 4) h.le_s h'.le_s hb.le
    (opN_nonneg (T.curvX W i z ξ - T.curvX W i z ξ')) h.norm_n (W.norm_vel ξ) h'.norm_n
    (W.norm_vel ξ') (by rw [h.cos_eq]; exact h.cos_pos) (by rw [h'.cos_eq]; exact h'.cos_pos) x1 x1'
    x2 x2' x3 x3' (abs_bil_sub_le x1') g2 g3 g4 g5).1 u
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have e1 : |t - T.tauAt W i z ξ' - (t - T.tauAt W i z ξ)| ≤ g := by
    rw [sub_sub_sub_cancel_left]; exact g1
  have e2 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ (P.τmin / 4)⁻¹ * (P.τmin / 4)⁻¹)
  have e3 := mul_le_mul_of_nonneg_right (coreC_le (T := T) (c := P.toTableConst) P.b_pos i) hg0
  rw [eC]
  linarith

end Curv

/-! ## The curvature of the image -/

/-- If `D𝐏 = A D𝐆` at `ζ` and `A 𝐏 = 0`, then `B_G(ζ) = A`. -/
lemma _root_.Billiard3D.StdGraph.B_eq_of_transport {W : StdGraph} {ζ : E2} {A : E3 →ₗ[ℝ] E3}
    (h1 : A (W.vel ζ) = 0) (h2 : ∀ w, W.dvel ζ w = A (W.dpos ζ w)) (u : E3) : W.B ζ u = A u := by
  have hp := W.norm_vel ζ
  have hw : ⟪u - ⟪u, W.vel ζ⟫ • W.vel ζ, W.vel ζ⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]; ring
  have e1 : W.B ζ u = W.B ζ (u - ⟪u, W.vel ζ⟫ • W.vel ζ) := by
    rw [map_sub, map_smul, W.B_vel, smul_zero, sub_zero]
  have e2 : A u = A (u - ⟪u, W.vel ζ⟫ • W.vel ζ) := by
    rw [map_sub, map_smul, h1, smul_zero, sub_zero]
  rw [e1, e2, ← StdGraph.dpos_projE hw, W.B_dpos, h2]

namespace StarStep

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ : E2} (h : T.StarStep P ℓ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
  (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)

include h in
/-- If a point of `D_*` collides then all its points collide, and they are as in `ColPt`. -/
lemma colPt_all (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) :
    ∀ ξ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ξ := by
  obtain ⟨ζ₀, hζ₀, hcb⟩ := hcb
  have hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t := ⟨ζ₀, h.subset hζ₀, hcb⟩
  rcases (h.star.dichotomy h.const h.gen h.small₀ h.step).2 with k | k
  · exact absurd hcb (k ζ₀ hζ₀)
  · refine fun ξ hξ => colPt h.const h.gen h.small₀ h.step hcol ?_
    rw [(one_obstacle_b h.const h.gen h.small₀ h.step hcol).1]
    exact ⟨h.subset hξ, k ξ hξ⟩

end StarStep

variable {K : ℝ}

namespace ChartStep

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ : E2} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
include h

/-- The differential of `𝔾_1 = Φ_t ∘ 𝔾 ∘ Υ` at `ζ ∈ D_1`, in terms of that of `Φ_t ∘ 𝔾`. -/
lemma imGraph_dphase (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) {L : E2 →L[ℝ] E3 × E3}
    (hL : HasFDerivAt (fun ξ => T.flow t (ℓ.phase ξ)) L (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))
    (w : E2) :
    ((T.imGraph ℓ.toStdGraph t R ξ₀ Ds).dpos ζ w, (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).dvel ζ w) =
      L (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ w) := by
  obtain ⟨-, hopen, hY⟩ := h.diffeo
  have h1 := StdGraph.hasFDerivAt_phase (h.contDiffAt_imGraph hζ)
  have h2 := hL.comp ζ ((hY ζ hζ).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := h1.congr_of_eventuallyEq
    (f₁ := (fun ξ => T.flow t (ℓ.phase ξ)) ∘ T.Ups ℓ.toStdGraph t R ξ₀ Ds) (by
      filter_upwards [hopen.mem_nhds hζ] with x hx using (h.imGraph_phase hx).symm)
  exact congrArg (fun A : E2 →L[ℝ] E3 × E3 => A w) (h3.unique h2)

end ChartStep

/-- `image_curvature`, in the charts of `ChartStep`. -/
theorem ChartStep.image_curvature {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ : E2}
    (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) {ξ : E2}
    (hξ : ξ = T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) :
    ((∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) → ∀ u, (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ u =
      Uop (t - T.tauAt ℓ.toStdGraph i z ξ) (T.curvT ℓ.toStdGraph i z ξ) u) ∧
    ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) → ∀ u, (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ u =
      Uop t (ℓ.B ξ : E3 →ₗ[ℝ] E3) u) := by
  have hmem : ξ ∈ Ds := by rw [hξ]; exact StarStep.Ups_mem hζ
  have hG := h.st.gen.graph.contDiffAt_of_mem (h.st.subset hmem)
  have hv := h.imGraph_vel hζ
  rw [← hξ] at hv
  have ht := h.st.t_nonneg
  constructor
  · intro hcb
    have hcol := h.st.colPt_all hcb
    have hc := hcol ξ hmem
    obtain ⟨L, hL, hLv⟩ := ColPt.hasFDerivAt_im h.st.isOpen hmem hcol hG
    have hK : T.curvT ℓ.toStdGraph i z ξ = Kop (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)
        (Uop (T.tauAt ℓ.toStdGraph i z ξ) (ℓ.B ξ : E3 →ₗ[ℝ] E3)) :=
      thetaOp_eq_Kop hc.norm_n (ℓ.norm_vel ξ) hc.inner_neg.ne _ _
    have hτt : T.tauAt ℓ.toStdGraph i z ξ ≤ t := by linarith [hc.s_nonneg]
    have hev := fun v => B_evol_of_nonneg (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) hc.norm_n hc.inner_neg
      (inv_pos.2 (T.radius_pos i)).le hc.tau_nonneg hτt
      (h.st.gen.graph.B_nonneg' P.a_pos.le hc.mem) v
    refine StdGraph.B_eq_of_transport ?_ fun w => ?_
    · rw [hv, hc.imVel_eq, hK]
      exact Uop_apply_of_eq_zero (Kop_apply_pout hc.norm_n hc.inner_neg.ne _
        (Uop_apply_of_eq_zero (ℓ.B_vel ξ)))
    · have e := h.imGraph_dphase hζ (hξ ▸ hL) w
      rw [hLv] at e
      rw [show (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).dpos ζ w = _ from congrArg Prod.fst e,
        show (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).dvel ζ w = _ from congrArg Prod.snd e, hK]
      have k := hev (ℓ.dpos ξ (fderiv ℝ (T.Ups ℓ.toStdGraph t R ξ₀ Ds) ζ w))
      rw [ContinuousLinearMap.coe_coe] at k
      exact k
  · intro hno
    have hfl : ∀ ξ ∈ Ds, T.flow t (ℓ.phase ξ) = flow0 t (ℓ.phase ξ) := fun ξ hξ =>
      flow_eq_flow0 (hno ξ hξ)
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_im_free h.st.isOpen hmem hfl hG
    have hu := isUnit_one_add_smul (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) ht
      (h.st.gen.graph.B_nonneg' P.a_pos.le (h.st.subset hmem))
    refine StdGraph.B_eq_of_transport ?_ fun w => ?_
    · have : T.imVel ℓ.toStdGraph t ξ = ℓ.vel ξ := by rw [imVel, hfl ξ hmem]; rfl
      rw [hv, this]
      exact Uop_apply_of_eq_zero (ℓ.B_vel ξ)
    · have e := h.imGraph_dphase hζ (hξ ▸ hL) w
      rw [hLv] at e
      rw [show (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).dpos ζ w = _ from congrArg Prod.fst e,
        show (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).dvel ζ w = _ from congrArg Prod.snd e]
      exact (Uop_apply_add hu _).symm

/-- **Paper `eq:sXO`** The curvature of the image. Let `ζ ∈ D_1 = 𝓕^u_G(D_*)` and `ξ = Υ(ζ)`. If the
points of `D_*` collide (which is the case as soon as one point of `D_*` does),
`B_{G_1}(ζ) = 𝐔_s(Θ)`, `s = t - τ(ξ)`, with `Θ = 𝐊(𝐔_τ(B_G(ξ)))` (`Table.curvT`, see
`thetaOp_eq_Kop`). If they do not collide, `B_{G_1}(ζ) = 𝐔_t(B_G(ξ))`. -/
theorem image_curvature {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ : E2}
    (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) {ξ : E2}
    (hξ : ξ = T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ) :
    ((∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) → ∀ u, (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ u =
      Uop (t - T.tauAt ℓ.toStdGraph i z ξ) (T.curvT ℓ.toStdGraph i z ξ) u) ∧
    ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) → ∀ u, (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ u =
      Uop t (ℓ.B ξ : E3 →ₗ[ℝ] E3) u) :=
  h.chartStep.image_curvature hζ hξ

/-! ## Paper `lem:graph_regularity` -/

/-- **Paper `eq:BG-contr`** For `ξ, ξ' ∈ D_*` and `d = ‖q(t,ξ)-q(t,ξ')‖`,
`‖B_G(ξ)-B_G(ξ')‖ ≤ Z ‖q(ξ)-q(ξ')‖^γ ≤ Z ν_*^γ d^γ`. -/
theorem BG_contr (h : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖ℓ.B ξ - ℓ.B ξ'‖ ≤ P.Z * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ ∧
    P.Z * ‖ℓ.pos ξ - ℓ.pos ξ'‖ ^ P.γ ≤ P.Z * P.νs P.a ^ P.γ *
      ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖ ^ P.γ := by
  refine ⟨h.gen.graph.holder_B_le (h.subset hξ) (h.subset hξ'), ?_⟩
  obtain ⟨⟨n0, -⟩, n2⟩ := separation_star h.const h.gen h.small₀ h.step h.star
  rw [mul_assoc, ← Real.mul_rpow n0.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (n2 ξ' hξ' ξ hξ) P.γ_pos.le)
    P.Z_pos.le

lemma StarStep.sep (h : T.StarStep P ℓ t i z Ds) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖ℓ.pos ξ - ℓ.pos ξ'‖ ≤ ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖ := by
  obtain ⟨⟨-, n1⟩, n2⟩ := separation_star h.const h.gen h.small₀ h.step h.star
  exact (n2 ξ' hξ' ξ hξ).trans (mul_le_of_le_one_left (norm_nonneg _) n1.le)

/-- The bound for `Θ₀` in the proof of Paper `lem:two-fronts` (`eq:two-fronts`). If the points of `D_*` collide, then for `ξ, ξ' ∈ D_*` and
`d = ‖q(t,ξ)-q(t,ξ')‖`, `‖Θ₀-Θ₀'‖ ≤ ‖X-X'‖ + C d ≤ Z ν_*^γ d^γ + C d`, with `C = T.Creg c b`
depending only on the table and on `b`. -/
theorem Omega0_reg (h : T.StarStep P ℓ t i z Ds)
    (hcol : ∀ ξ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ξ) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds)
    {d : ℝ} (hd : d = ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ'‖) :
    opN (T.curvT0 ℓ.toStdGraph i z ξ - T.curvT0 ℓ.toStdGraph i z ξ') ≤
      opN (T.curvX ℓ.toStdGraph i z ξ - T.curvX ℓ.toStdGraph i z ξ') +
        T.Creg P.toTableConst P.b * d ∧
    opN (T.curvT0 ℓ.toStdGraph i z ξ - T.curvT0 ℓ.toStdGraph i z ξ') ≤
      P.Z * P.νs P.a ^ P.γ * d ^ P.γ + T.Creg P.toTableConst P.b * d := by
  have hsep := h.sep hξ hξ'
  rw [← hd] at hsep
  have k1 := (hcol ξ hξ).opN_curvX_sub_le P.a_pos.le h.gen.graph h.const (hcol ξ' hξ') hd.symm hsep
  have k2 := (hcol ξ hξ).opN_curvT0_sub_le P.a_pos.le h.gen.graph h.const (hcol ξ' hξ') hd.symm hsep
  obtain ⟨b1, b2⟩ := BG_contr h hξ hξ'
  rw [← hd] at b2
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hg := mul_nonneg (T.Cgap_nonneg (c := P.toTableConst) P.b_pos) hd0
  have hb := inv_pos.2 P.b_pos
  have h1 : 0 ≤ P.b⁻¹ * P.b⁻¹ * (T.Cgap P.toTableConst P.b * d) := by positivity
  have e : T.Creg P.toTableConst P.b * d = P.b⁻¹ * P.b⁻¹ * (T.Cgap P.toTableConst P.b * d) +
      (8 * P.b⁻¹ + 8 * T.rmin⁻¹) * (T.Cgap P.toTableConst P.b * d) := by rw [Creg]; ring
  rw [e]
  constructor <;> linarith

/-- The bounds for the curvature of the image: `‖B_{G_1}‖ ≤ 4/τmin` and
`‖B_{G_1}(ζ)-B_{G_1}(ζ')‖ ≤ ν_*^γ Z d^γ + C d`, on the whole `D_1 = 𝓕^u_G(D_*)`. No smallness of `d`
is needed here. -/
lemma ChartStep.norm_imGraph_B {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ ζ' : E2}
    (h : T.ChartStep P ℓ t i z Ds ξ₀ R K)
    (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) (hζ' : ζ' ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) {d : ℝ}
    (hd : d = ‖(T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ -
      (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ'‖) :
    ‖(T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ‖ ≤ (P.τmin / 4)⁻¹ ∧
    ‖(T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ - (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ'‖ ≤
      P.νs P.a ^ P.γ * P.Z * d ^ P.γ + T.Ccurv P.toTableConst P.b * d := by
  have hτ := P.τmin_pos
  have hα := P.a_pos.le
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ := ⟨_, rfl⟩
  obtain ⟨ξ', hξ'⟩ : ∃ ξ', ξ' = T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ' := ⟨_, rfl⟩
  have hm : ξ ∈ Ds := by rw [hξ]; exact StarStep.Ups_mem hζ
  have hm' : ξ' ∈ Ds := by rw [hξ']; exact StarStep.Ups_mem hζ'
  rw [StarStep.imGraph_pos hζ, StarStep.imGraph_pos hζ', ← hξ, ← hξ'] at hd
  obtain ⟨i1, i2⟩ := h.image_curvature hζ hξ
  obtain ⟨j1, j2⟩ := h.image_curvature hζ' hξ'
  obtain ⟨b1, b2⟩ := BG_contr h.st hm hm'
  have hsep := h.st.sep hm hm'
  rw [← hd] at b2 hsep
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hC := T.Ccurv_nonneg (c := P.toTableConst) P.b_pos
  have hν := Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ
  have hdγ := Real.rpow_nonneg hd0 P.γ
  have hrhs : 0 ≤ P.νs P.a ^ P.γ * P.Z * d ^ P.γ + T.Ccurv P.toTableConst P.b * d := by
    have := P.Z_pos
    positivity
  -- `‖𝐔_σ(Y)‖ ≤ 4/τmin` for `σ ≥ τmin/4`
  have bd : ∀ {σ : ℝ} {Y : E3 →ₗ[ℝ] E3}, P.τmin / 4 ≤ σ → (∀ w, 0 ≤ ⟪w, Y w⟫) →
      ∀ u, ‖Uop σ Y u‖ ≤ (P.τmin / 4)⁻¹ * ‖u‖ := fun {σ Y} hσ hY u => by
    rw [le_inv_mul_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans
      (resolvent_le (by linarith) hY u).2
  by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
  · have hcol := h.st.colPt_all hcb
    have c1 := hcol ξ hm
    have c1' := hcol ξ' hm'
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      rw [i1 hcb]
      exact bd c1.le_s (c1.curvT_props hα h.st.gen.graph).2 u
    · refine ContinuousLinearMap.opNorm_le_bound _ hrhs fun u => ?_
      rw [_root_.sub_apply, i1 hcb, j1 hcb]
      refine (c1.norm_curv_sub_le hα h.st.gen.graph h.st.const c1' hd.symm hsep u).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith
  · have hno : ∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t := fun ξ hξ hc => hcb ⟨ξ, hξ, hc⟩
    have B0 := h.st.gen.graph.B_nonneg' hα (h.st.subset hm)
    have B0' := h.st.gen.graph.B_nonneg' hα (h.st.subset hm')
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      rw [i2 hno]
      exact bd (Y := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) h.st.step.le_t B0 u
    · refine ContinuousLinearMap.opNorm_le_bound _ hrhs fun u => ?_
      rw [_root_.sub_apply, i2 hno, j2 hno]
      have k := opN_Uop_sub_le (Y := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (Y' := (ℓ.B ξ' : E3 →ₗ[ℝ] E3))
        h.st.t_nonneg h.st.t_nonneg B0 B0'
        (StdGraph.B_symm (h.st.gen.graph.contDiffAt_of_mem (h.st.subset hm'))) (inv_pos.2 P.b_pos).le
        (h.st.gen.graph.norm_B_apply_le hα (h.st.subset hm))
        (h.st.gen.graph.norm_B_apply_le hα (h.st.subset hm'))
      rw [sub_self, abs_zero, mul_zero, add_zero] at k
      have e : opN ((ℓ.B ξ : E3 →ₗ[ℝ] E3) - (ℓ.B ξ' : E3 →ₗ[ℝ] E3)) ≤ ‖ℓ.B ξ - ℓ.B ξ'‖ :=
        opN_le (norm_nonneg _) fun v => (ℓ.B ξ - ℓ.B ξ').le_opNorm v
      refine (norm_apply_le_opN (Uop t (ℓ.B ξ : E3 →ₗ[ℝ] E3) - Uop t (ℓ.B ξ' : E3 →ₗ[ℝ] E3))
        u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := mul_nonneg hC hd0
      linarith

/-- `graph_regularity`, in the charts of `ChartStep`. -/
theorem ChartStep.graph_regularity (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) {W₁ : StdGraph} {D₁ : Set E2}
    (hD₁ : D₁ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hW₁ : W₁ = { T.imGraph ℓ.toStdGraph t R ξ₀ Ds with D := D₁ })
    (hsize : ∀ ζ ∈ D₁, ‖W₁.pos ζ - W₁.center‖ < P.δ) :
    0 < T.Zflat P.toTableConst P.a P.b P.γ ∧
      W₁.holderNorm P.γ W₁.B ≤ ENNReal.ofReal P.Z := by
  refine ⟨T.Zflat_pos P.a_pos P.b_pos P.γ_pos, ?_⟩
  have hτ := P.τmin_pos
  have hC := T.Ccurv_nonneg (c := P.toTableConst) P.b_pos
  have hν := Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ
  have hZ0 := P.Z_pos
  subst hW₁
  refine (StdGraph.holderNorm_le_iff P.Z_pos.le).2 ⟨(P.τmin / 4)⁻¹,
    P.νs P.a ^ P.γ * P.Z + T.Ccurv P.toTableConst P.b, by positivity, by positivity,
    Zflat_spec P.a_pos P.γ_pos hZ, fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
  · exact (h.norm_imGraph_B (hD₁ hζ) (hD₁ hζ) rfl).1
  · obtain ⟨d, hd⟩ : ∃ d, d = ‖(T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ -
        (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ'‖ := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
    have hd1 : d ≤ 1 := by
      have e1 : d < P.δ + P.δ := by
        rw [hd, ← sub_sub_sub_cancel_right _ _ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).center]
        exact (norm_sub_le _ _).trans_lt (add_lt_add (hsize ζ hζ) (hsize ζ' hζ'))
      linarith [h.st.const.two_δ_le i]
    have k := (h.norm_imGraph_B (hD₁ hζ) (hD₁ hζ') hd).2
    show ‖(T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ - (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).B ζ'‖ ≤
      _ * ‖(T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ -
        (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).pos ζ'‖ ^ P.γ
    rw [← hd, add_mul]
    refine k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC))
    conv_lhs => rw [← Real.rpow_one d]
    rcases hd0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow one_ne_zero, Real.zero_rpow P.γ_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h0 hd1 (by linarith [P.γ_lt])

/-- **Paper `lem:graph_regularity`** (curvature of the image). Let `Z_♭ = T.Zflat c a b γ > 0`, which
depends only on the table, on the cone parameters `a, b` and on the exponent `γ` (fixed in the paper), and
neither on `Z` nor on `δ`. Let `Z ≥ Z_♭`, `ℓ` a generalized standard pair of the table `T`, `t` an
admissible step for `ℓ`, `D_*` as in Paper `sec:graph`, and `δ ≤ T.δref c a b` (the threshold of the paper
`sec:graph`, which does not depend on `Z`); these hypotheses are in `T.RefStep P ℓ t i z Ds ξ₀ R`, and
`‖B_G‖_{𝒞^γ(D)} ≤ Z` is part of `(D,G) ∈ Γ`. Let `(D_1, G_1)` be the new graph in the chart based at
any `ξ₀ ∈ D`, restricted to a set `D_1 ⊂ 𝓕^u_G(D_*)` on which `‖𝐆_1 - q_{G_1}‖ < δ`. Then
`‖B_{G_1}‖_{𝒞^γ(D_1)} ≤ Z`.

The paper assumes also that `ℓ` is a descendant of a ready initial-standard pair, that `D_1` is open and
that `0 ∈ D_1`: this is not needed. -/
theorem graph_regularity (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (h : T.RefStep P ℓ t i z Ds ξ₀ R) {W₁ : StdGraph} {D₁ : Set E2}
    (hD₁ : D₁ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hW₁ : W₁ = { T.imGraph ℓ.toStdGraph t R ξ₀ Ds with D := D₁ })
    (hsize : ∀ ζ ∈ D₁, ‖W₁.pos ζ - W₁.center‖ < P.δ) :
    0 < T.Zflat P.toTableConst P.a P.b P.γ ∧
      W₁.holderNorm P.γ W₁.B ≤ ENNReal.ofReal P.Z :=
  h.chartStep.graph_regularity hZ hD₁ hW₁ hsize

end Step

end Table

end Billiard3D

end
