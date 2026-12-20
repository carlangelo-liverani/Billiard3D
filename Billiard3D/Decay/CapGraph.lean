module

public import Billiard3D.Coupling.FlatPairsCore
public import Billiard3D.Decay.SourceMeasure

/-!
# Pieces of spheres (proof of Paper `lem:sources`)

* `capGraph s z R D`: the piece of the sphere of radius `s` centred at `z`, with the outgoing
  normals, as a graph over `D ⊂ ℝ²`, with the chart based at the point with momentum `R e₃`;
* `Cap.pos_eq`, `Cap.B_eq`: `𝐆 = z + s 𝐏`, `B_G = s⁻¹ (Id - 𝐏⊗𝐏)`;
* `Cap.isGraph`: if `s = τmin/4`, `Z ≥ 2/s` and `D` is small, the graph is in `Γ₊`;
* `Cap.isReady`: it is ready if `z` is at distance `d` from an obstacle and the velocities are in
  `srcDir`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal Gradient

noncomputable section

namespace Billiard3D

variable {s : ℝ} {z : E3} {R : E3 ≃ₗᵢ[ℝ] E3} {D : Set E2} {ξ ξ' : E2}

/-- The piece of the sphere of radius `s` centred at `z`, over `D`. -/
def capGraph (s : ℝ) (z : E3) (R : E3 ≃ₗᵢ[ℝ] E3) (D : Set E2) : StdGraph where
  D := D
  G := fun ξ => √(s ^ 2 - ‖ξ‖ ^ 2) - s
  center := z + s • R e3
  rot := R

namespace Cap

/-- `√(s² - ‖ξ‖²)`. -/
def ht (s : ℝ) (ξ : E2) : ℝ := √(s ^ 2 - ‖ξ‖ ^ 2)

lemma disc_pos (h : ‖ξ‖ < s) : 0 < s ^ 2 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]

lemma ht_pos (h : ‖ξ‖ < s) : 0 < ht s ξ := Real.sqrt_pos.2 (disc_pos h)

lemma ht_sq (h : ‖ξ‖ < s) : ht s ξ ^ 2 = s ^ 2 - ‖ξ‖ ^ 2 := Real.sq_sqrt (disc_pos h).le

lemma contDiffAt_G (h : ‖ξ‖ < s) : ContDiffAt ℝ 2 (capGraph s z R D).G ξ :=
  ((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt (disc_pos h).ne').sub contDiffAt_const

lemma grad_eq (h : ‖ξ‖ < s) : ∇ (capGraph s z R D).G ξ = -((ht s ξ)⁻¹ • ξ) := by
  have h1 : HasFDerivAt (fun x : E2 => ‖x‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have h2 := ((h1.const_sub (s ^ 2)).sqrt (disc_pos h).ne').sub_const s
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (h2.congr_fderiv ?_))
  have h3 : √(s ^ 2 - ‖ξ‖ ^ 2) ≠ 0 := (ht_pos h).ne'
  ext δ
  simp only [ht, InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_smul_left,
    smul_apply, neg_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat]
  field_simp

lemma N_eq (h : ‖ξ‖ < s) : s * (capGraph s z R D).N ξ = ht s ξ := by
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h
  have h0 := ht_pos h
  have h1 := (capGraph s z R D).N_sq ξ
  have h2 := (capGraph s z R D).N_pos ξ
  have h3 : ‖∇ (capGraph s z R D).G ξ‖ ^ 2 + 1 = s ^ 2 / ht s ξ ^ 2 := by
    rw [grad_eq h, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]
    have := ht_sq h
    field_simp
    linarith
  rw [h3] at h1
  have h4 : (s * (capGraph s z R D).N ξ) ^ 2 = ht s ξ ^ 2 := by
    field_simp at h1
    linarith
  exact (pow_left_inj₀ (by positivity) h0.le two_ne_zero).1 h4

/-- `𝐏(ξ) = s⁻¹ R (ξ, √(s²-‖ξ‖²))`. -/
lemma smul_vel (h : ‖ξ‖ < s) : s • (capGraph s z R D).vel ξ = R (inclE ξ + ht s ξ • e3) := by
  have h1 : s • (capGraph s z R D).varpi ξ = inclE ξ + ht s ξ • e3 := by
    rw [StdGraph.varpi, smul_smul, N_eq h, grad_eq h, neg_neg, map_smul, smul_add, smul_smul,
      mul_inv_cancel₀ (ht_pos h).ne', one_smul, one_smul]
  rw [← h1, map_smul]; rfl

/-- `𝐆 = z + s 𝐏`. -/
lemma pos_eq (h : ‖ξ‖ < s) :
    (capGraph s z R D).pos ξ = z + s • (capGraph s z R D).vel ξ := by
  rw [smul_vel h]
  change z + s • R e3 + R (inclE ξ + (ht s ξ - s) • e3) = _
  simp only [map_add, map_smul]
  module

lemma pos_sub (h : ‖ξ‖ < s) (h' : ‖ξ'‖ < s) :
    (capGraph s z R D).pos ξ' - (capGraph s z R D).pos ξ =
      s • ((capGraph s z R D).vel ξ' - (capGraph s z R D).vel ξ) := by
  rw [pos_eq h, pos_eq h', smul_sub]; abel

lemma dpos_eq (h : ‖ξ‖ < s) : (capGraph s z R D).dpos ξ = s • (capGraph s z R D).dvel ξ := by
  have h1 := StdGraph.hasFDerivAt_pos (contDiffAt_G (z := z) (R := R) (D := D) h)
  have h2 := ((StdGraph.hasFDerivAt_vel
    (contDiffAt_G (z := z) (R := R) (D := D) h)).const_smul s).const_add z
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have ho : IsOpen {x : E2 | ‖x‖ < s} := isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds h] with x hx using pos_eq hx

/-- `B_G = s⁻¹ (Id - 𝐏⊗𝐏)`. -/
lemma B_eq (h : ‖ξ‖ < s) (v : E3) :
    (capGraph s z R D).B ξ v = s⁻¹ • perp ((capGraph s z R D).vel ξ) v := by
  obtain ⟨W, hW⟩ : ∃ W, W = capGraph s z R D := ⟨_, rfl⟩
  have hd : W.dpos ξ = s • W.dvel ξ := hW ▸ dpos_eq h
  rw [← hW]
  have hs : s ≠ 0 := ((norm_nonneg ξ).trans_lt h).ne'
  have h1 : W.B ξ v = W.B ξ (perp (W.vel ξ) v) := by
    rw [perp_apply, map_sub, map_smul, W.B_vel, smul_zero, sub_zero]
  obtain ⟨u, hu⟩ : ∃ u, u = perp (W.vel ξ) v := ⟨_, rfl⟩
  have h2 : ⟪u, W.vel ξ⟫ = 0 := hu ▸ inner_perp_left_self (W.norm_vel ξ) v
  -- `u` is in the range of `D𝐆`
  obtain ⟨x, t, hxt⟩ : ∃ (x : E2) (t : ℝ), u = W.rot (inclE x + t • e3) := by
    refine ⟨projE (W.rot.symm u), W.rot.symm u 2, ?_⟩
    rw [← LinearIsometryEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [e3, inclE]
  have h3 : u = W.dpos ξ x := by
    rw [hxt, W.inner_rot_vel] at h2
    have h4 := (mul_eq_zero.1 h2).resolve_left (W.N_pos ξ).ne'
    rw [hxt, W.dpos_apply, sub_eq_zero.1 h4]
  rw [h1, ← hu, h3, W.B_dpos, hd, smul_apply, smul_smul, inv_mul_cancel₀ hs, one_smul]

lemma norm_perp_sub_le {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : E3) :
    ‖perp p v - perp q v‖ ≤ 2 * ‖p - q‖ * ‖v‖ := by
  have e : perp p v - perp q v = ⟪q - p, v⟫ • p + ⟪q, v⟫ • (q - p) := by
    rw [perp_apply, perp_apply, inner_sub_left]; module
  have h1 := abs_real_inner_le_norm (q - p) v
  have h2 := abs_real_inner_le_norm q v
  rw [hq, one_mul] at h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev p q]
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (q - p))]

lemma norm_B_le (h : ‖ξ‖ < s) : ‖(capGraph s z R D).B ξ‖ ≤ s⁻¹ := by
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hs).le fun v => ?_
  rw [B_eq h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  exact mul_le_mul_of_nonneg_left (norm_perp_le (StdGraph.norm_vel _ ξ) v) (inv_pos.2 hs).le

lemma norm_B_sub_le (h : ‖ξ‖ < s) (h' : ‖ξ'‖ < s) :
    ‖(capGraph s z R D).B ξ - (capGraph s z R D).B ξ'‖ ≤
      2 * s⁻¹ ^ 2 * ‖(capGraph s z R D).pos ξ - (capGraph s z R D).pos ξ'‖ := by
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [sub_apply, B_eq h, B_eq h', ← smul_sub, pos_sub h' h, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), abs_of_pos hs]
  have k := norm_perp_sub_le (StdGraph.norm_vel (capGraph s z R D) ξ)
    (StdGraph.norm_vel (capGraph s z R D) ξ') v
  calc _ ≤ s⁻¹ * (2 * ‖(capGraph s z R D).vel ξ - (capGraph s z R D).vel ξ'‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left k (inv_pos.2 hs).le
    _ = _ := by field_simp

/-- The graph is close to its tangent plane. -/
lemma norm_pos_sub_center_le (h : ‖ξ‖ < s) :
    ‖(capGraph s z R D).pos ξ - (capGraph s z R D).center‖ ≤ 2 * ‖ξ‖ := by
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h
  have h0 := ht_pos h
  have h1 := ht_sq h
  have e : (capGraph s z R D).pos ξ - (capGraph s z R D).center =
      R (inclE ξ + (ht s ξ - s) • e3) := by
    rw [StdGraph.pos, add_sub_cancel_left]; rfl
  have h2 : s - ht s ξ ≤ ‖ξ‖ := by nlinarith [norm_nonneg ξ]
  have h3 : 0 ≤ s - ht s ξ := by nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [e, LinearIsometryEquiv.norm_map, norm_sq_inclE_add]
  nlinarith [norm_nonneg ξ]

lemma localCone {a b : ℝ} (hs : 0 < s) (hab : a * s ^ 2 + b ≤ s) (hD : ∀ ξ ∈ D, ‖ξ‖ < s) :
    LocalCone a b (capGraph s z R D).leaf := by
  have key : ∀ x ∈ (capGraph s z R D).leaf, ∀ x' ∈ (capGraph s z R D).leaf,
      x'.1 - x.1 = s • (x'.2 - x.2) ∧ ‖x.2‖ = 1 ∧ ‖x'.2‖ = 1 := by
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨ξ', hξ', rfl⟩
    exact ⟨pos_sub (hD ξ hξ) (hD ξ' hξ'), StdGraph.norm_vel _ _, StdGraph.norm_vel _ _⟩
  have hm : ∀ x ∈ (capGraph s z R D).leaf, ∀ x' ∈ (capGraph s z R D).leaf,
      fm x x' = s * ‖x'.2 - x.2‖ ^ 2 := fun x hx x' hx' => by
    rw [fm, (key x hx x' hx').1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · intro x hx x' hx'
    obtain ⟨h1, h2, h3⟩ := key x hx x' hx'
    have h4 : fl x x' = 0 := by
      rw [fl, h1, real_inner_smul_left, inner_add_right, inner_sub_left, inner_sub_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h2, h3, real_inner_comm x.2 x'.2]
      ring
    rw [h4, hm x hx x' hx', abs_zero]
    positivity
  · intro x hx x' hx'
    rw [hm x hx x' hx', (key x hx x' hx').1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hab (sq_nonneg ‖x'.2 - x.2‖)]

/-- The pieces of the sphere of radius `s_♭` are in `Γ₊`. -/
theorem isGraph {P : Params} (hZ : 2 * P.sf⁻¹ ≤ P.Z) (h1 : Admissible D)
    (h2 : IsSimplyConnected D) (h3 : NoSlits D) (h4 : 0 ∈ D) {ρ : ℝ} (hρδ : 2 * ρ < P.δ)
    (hρs : ρ < P.sf) (hρ : ∀ ξ ∈ D, ‖ξ‖ ≤ ρ) (hδ : (2 * P.δ) ^ (1 - P.γ) ≤ P.sf / 2) :
    P.IsGraph P.a₀ (capGraph P.sf z R D) := by
  obtain ⟨s, hsf⟩ : ∃ s, s = P.sf := ⟨_, rfl⟩
  have hs : 0 < s := hsf ▸ P.sf_pos
  have hs4 : 4 * s = P.τmin := by rw [hsf, TableConst.sf]; ring
  rw [← hsf] at hZ hρs hδ ⊢
  have hD : ∀ ξ ∈ D, ‖ξ‖ < s := fun ξ hξ => (hρ ξ hξ).trans_lt hρs
  have hρ0 : 0 ≤ ρ := by simpa using hρ 0 h4
  have hdist : ∀ ξ ∈ D, ‖(capGraph s z R D).pos ξ - (capGraph s z R D).center‖ ≤ 2 * ρ :=
    fun ξ hξ => (norm_pos_sub_center_le (hD ξ hξ)).trans (by linarith [hρ ξ hξ])
  refine ⟨h1, h2, h3, h4, fun ξ hξ => ?_, ?_, ?_, ⟨2 * ρ, hρδ, hdist⟩, ?_, localCone hs ?_ hD⟩
  · refine contDiffAt_G (lt_of_le_of_lt ?_ hρs)
    exact closure_minimal (t := {ξ : E2 | ‖ξ‖ ≤ ρ}) hρ
      (isClosed_le continuous_norm continuous_const) hξ
  · change √(s ^ 2 - ‖(0 : E2)‖ ^ 2) - s = 0
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hs.le, sub_self]
  · rw [grad_eq (by rwa [norm_zero]), smul_zero, neg_zero]
  · refine (StdGraph.holderNorm_le_iff P.Z_pos.le).2 ⟨s⁻¹, s⁻¹, (inv_pos.2 hs).le,
      (inv_pos.2 hs).le, by linarith, fun ξ hξ => norm_B_le (hD ξ hξ), fun ξ hξ ξ' hξ' => ?_⟩
    refine (norm_B_sub_le (hD ξ hξ) (hD ξ' hξ')).trans ?_
    obtain ⟨r, hr⟩ : ∃ r, r = ‖(capGraph s z R D).pos ξ - (capGraph s z R D).pos ξ'‖ := ⟨_, rfl⟩
    rw [← hr]
    have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
    have hrδ : r ≤ 2 * P.δ := by
      have := norm_sub_le_norm_sub_add_norm_sub ((capGraph s z R D).pos ξ)
        (capGraph s z R D).center ((capGraph s z R D).pos ξ')
      rw [← hr, norm_sub_rev (capGraph s z R D).center] at this
      linarith [hdist ξ hξ, hdist ξ' hξ']
    have hγ := P.γ_lt
    have k1 : r = r ^ (1 - P.γ) * r ^ P.γ := by
      rw [← Real.rpow_add_of_nonneg hr0 (by linarith) P.γ_pos.le, sub_add_cancel, Real.rpow_one]
    have k2 : r ^ (1 - P.γ) ≤ s / 2 :=
      (Real.rpow_le_rpow hr0 hrδ (by linarith)).trans hδ
    calc 2 * s⁻¹ ^ 2 * r = 2 * s⁻¹ ^ 2 * (r ^ (1 - P.γ) * r ^ P.γ) := by rw [← k1]
      _ ≤ 2 * s⁻¹ ^ 2 * (s / 2 * r ^ P.γ) := by
          have := Real.rpow_nonneg hr0 P.γ
          gcongr
      _ = s⁻¹ * r ^ P.γ := by field_simp
  · have k1 := P.a₀_le
    have k2 := P.b_le
    have k3 := P.τmin_le
    have k4 := P.χ_mul
    have k5 := P.χ_pos
    have k6 : P.a₀ * s ≤ 1 / 32 := by
      have : P.χ * (8 * s) ≤ 1 := by nlinarith
      nlinarith
    nlinarith

end Cap

/-! ## The source fronts are ready -/

namespace Table

/-- `π_♭(x)`, if the last collision of `x` took place a time at least `s` before. -/
lemma PastAt.piFlat_eq {T : Table} {x w : E3 × E3} {B Θ : E3 →ₗ[ℝ] E3} {s u : ℝ} (hs : 0 < s)
    (h : T.PastAt x B s w u Θ) : T.piFlat s x = flow0 s w := by
  rw [piFlat, h.back_eq hs]
  conv_lhs => rw [h.eq]
  rw [flow0_flow0, add_sub_cancel]

variable {T : Table} {P : Params} {d : ℝ} {i : Fin T.k} {n p : E3}

/-- The line through the source `z = c_i + (r_i+d) n` with direction `p ∈ 𝒪(z)` leaves the obstacle
at a time `t ≤ s` before `z`. -/
lemma exists_src_past {s : ℝ} (hd : 0 < d) (hds : 2 * T.radius i * d + d ^ 2 ≤ s ^ 2) (hs : 0 < s)
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (h : p ∈ T.srcDir d i n) :
    ∃ y ∈ T.MPos, ∃ t, 0 < t ∧ t ≤ s ∧ (T.ctr i 0 + (T.radius i + d) • n, p) = flow0 t y ∧
      y = exitAt (T.ctr i 0) (T.radius i) (T.ctr i 0 + (T.radius i + d) • n, p) := by
  obtain ⟨h1, h2⟩ := h
  have hr := T.radius_pos i
  obtain ⟨x, hx⟩ : ∃ x : E3 × E3, x = (T.ctr i 0 + (T.radius i + d) • n, p) := ⟨_, rfl⟩
  rw [← hx] at h2 ⊢
  have hxp : ‖x.2‖ = 1 := by rw [hx]; exact hp
  have hq : x.1 - T.ctr i 0 = (T.radius i + d) • n := by rw [hx]; simp
  have hS : tanS (T.ctr i 0) x = (T.radius i + d) * ⟪p, n⟫ := by
    rw [tanS, hq, hx, real_inner_smul_left, real_inner_comm]
  have hS0 : 0 < tanS (T.ctr i 0) x := by rw [hS]; positivity
  have hH : tanH (T.ctr i 0) (T.radius i) x =
      2 * T.radius i * d + d ^ 2 - tanS (T.ctr i 0) x ^ 2 := by
    rw [tanH_eq hxp, hq, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hH0 : 0 < -tanH (T.ctr i 0) (T.radius i) x := neg_pos.2 h2
  obtain ⟨v, hv⟩ : ∃ v, v = √(-tanH (T.ctr i 0) (T.radius i) x) := ⟨_, rfl⟩
  obtain ⟨S, hS'⟩ : ∃ S, S = tanS (T.ctr i 0) x := ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ Real.sqrt_pos.2 hH0
  have hv2 : v ^ 2 = S ^ 2 - (2 * T.radius i * d + d ^ 2) := by
    rw [hv, Real.sq_sqrt hH0.le, hH, hS']; ring
  rw [← hS'] at hS0
  have hc : 0 < 2 * T.radius i * d + d ^ 2 := by positivity
  have hvS : v < S := by nlinarith
  obtain ⟨e1, e2⟩ := exitAt_spec hr hxp h2
  refine ⟨exitAt (T.ctr i 0) (T.radius i) x, ⟨hxp, i, 0, e1, e2⟩, S - v, by linarith, ?_, ?_, rfl⟩
  · nlinarith [mul_pos hv0 (sub_pos.2 hvS)]
  · refine Prod.ext ?_ rfl
    change x.1 = x.1 + (-tanS (T.ctr i 0) x + √(-tanH (T.ctr i 0) (T.radius i) x)) • x.2 +
      (S - v) • x.2
    rw [← hv, ← hS']; module

/-- The source fronts are ready, and contained in the configuration space. -/
theorem Cap.isReady (hT : T.IsConst P.toTableConst) (hd : 0 < d)
    (hds : 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2) (hn : ‖n‖ = 1) {R : E3 ≃ₗᵢ[ℝ] E3} {D : Set E2}
    (hD : ∀ ξ ∈ D, ‖ξ‖ < P.sf)
    (hS : ∀ ξ ∈ D, (capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R D).vel ξ ∈ T.srcDir d i n) :
    T.IsReady P.toTableConst (capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R D) ∧
    (capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R D).InConfig T ∧
    ∀ ξ ∈ D, T.xf P.sf (capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R D) ξ =
      T.srcPt P.sf d i n ((capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R D).vel ξ) := by
  obtain ⟨W, hW⟩ : ∃ W, W = capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R D := ⟨_, rfl⟩
  have hs := P.sf_pos
  have hs4 : 4 * P.sf = P.τmin := by rw [TableConst.sf]; ring
  have key : ∀ ξ ∈ D, ∃ y ∈ T.MPos, ∃ t, 0 < t ∧ t ≤ P.sf ∧ W.phase ξ = flow0 (t + P.sf) y ∧
      (∀ u < P.τmin, ¬ T.ColBy y u) ∧
      y = exitAt (T.ctr i 0) (T.radius i) (T.ctr i 0 + (T.radius i + d) • n, W.vel ξ) := by
    intro ξ hξ
    obtain ⟨y, hy, t, h1, h2, h3, h4⟩ := exists_src_past hd hds hs hn (W.norm_vel ξ)
      (hW ▸ hS ξ hξ)
    refine ⟨y, hy, t, h1, h2, ?_, fun u hu hc => ?_, h4⟩
    · rw [← flow0_flow0, ← h3]
      refine Prod.ext ?_ rfl
      change W.pos ξ = _
      rw [hW]
      exact Cap.pos_eq (hD ξ hξ)
    · exact absurd (hT.tau1_mem_Icc (MPos_subset_M hy)).1 (not_le.2 (hc.2.trans_lt hu))
  rw [← hW]
  have hq : 0 ≤ P.τmin / 4 := by linarith
  have hWD : W.D = D := by rw [hW]; rfl
  have hmem : ∀ y ∈ T.MPos, y ∈ T.Omega := fun y hy => M_subset_Omega (MPos_subset_M hy)
  refine ⟨⟨fun ξ hξ => ?_, fun ξ hξ j w r hc => ?_, fun ξ hξ => ?_⟩, fun ξ hξ => ?_,
    fun ξ hξ => ?_⟩
  iterate 3
    rw [hWD] at hξ
    obtain ⟨y, hy, t, h1, h2, h3, h4, -⟩ := key ξ hξ
    obtain ⟨r1, r2, r3⟩ := ready_point (hmem y hy) (by linarith : 0 < t + P.sf) hq
      (h4 _ (by linarith))
    rw [← h3] at r1 r2 r3
    first
      | exact r1
      | exact r3
      | exact (by linarith : P.τmin / 4 ≤ t + P.sf).trans (r2 j w r hc)
  · rw [hWD] at hξ
    obtain ⟨y, hy, t, h1, h2, h3, h4, -⟩ := key ξ hξ
    have := (flow0_mem_Omega (hmem y hy) (by linarith : 0 ≤ t + P.sf) (h4 _ (by linarith))).1
    rw [← h3] at this
    exact this
  · obtain ⟨y, hy, t, h1, h2, h3, h4, h5⟩ := key ξ hξ
    change T.piFlat P.sf (W.phase ξ) = _
    have hy' : T.PastAt (flow0 (t + P.sf) y) (Uop (t + P.sf) 0) P.sf y (t + P.sf) 0 :=
      ⟨hy, by linarith, h4 _ (by linarith), rfl, by simp, by simp, by simp, rfl⟩
    rw [srcPt, ← h5, h3, hy'.piFlat_eq hs]

end Table

/-! ## The pairs of a source -/

/-- The piece of sphere with the constant density. -/
def capPair (s : ℝ) (z : E3) (R : E3 ≃ₗᵢ[ℝ] E3) (D : Set E2) : StdPair where
  toStdGraph := capGraph s z R D
  ρ := fun _ => (volume.real D)⁻¹

lemma capPair_density {P : Params} (hD : 0 < volume.real D) :
    (capPair s z R D).ρ ∈ P.densities (capGraph s z R D) := by
  refine ⟨continuousOn_const, fun _ _ => inv_pos.2 hD, fun ξ _ ζ _ => ?_, ?_⟩
  · change (volume.real D)⁻¹ / (volume.real D)⁻¹ ≤ _
    rw [div_self (inv_pos.2 hD).ne']
    exact Real.one_le_exp (mul_nonneg P.c_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  · change ∫ _ in D, (volume.real D)⁻¹ = 1
    rw [setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hD.ne']

end Billiard3D
