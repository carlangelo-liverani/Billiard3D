module

public import Billiard3D.Persistence.MismatchTube
public import Billiard3D.Persistence.MismatchBounds
public import Billiard3D.Steps.DensityInvariance
public import Billiard3D.Coupling.GrowChain

/-!
# The last collision of the points of a pair (for Paper `prop:persistence`)

The points of a pair had their last collision with the same obstacle. The curvature just after it is
`Θ = Θ₀ + (2κ/cos φ) η₊⊗η₊`, with `Θ₀` Hölder (`IsPair.pastReg`). The derivative of the time `b` elapsed
since the last collision is `⟪D𝐆 v, 𝐏 + 𝔱⟫`, `𝔱 = (Id + bΘ₀)⁻¹η₊ / (cos φ + 2κb⟪η₊, (Id + bΘ₀)⁻¹η₊⟫)`,
see `ColAt.back_deriv`. The denominator is `tangFac`: it is bounded below also near the tangencies.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-! ## Linear algebra -/

section Algebra

variable {κ s s' : ℝ} {n p n' p' : E3} {X X' : E3 →ₗ[ℝ] E3}

/-- The vector `𝔱 = (Id + sΘ₀)⁻¹η₊ / (cos φ + 2κs⟪η₊, (Id + sΘ₀)⁻¹η₊⟫)`. -/
def tangVec (κ : ℝ) (n p : E3) (s : ℝ) (X : E3 →ₗ[ℝ] E3) : E3 :=
  (tangFac κ n p s X)⁻¹ • Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p)

/-- `⟪(Id + sΘ)⁻¹w, η₊⟫ = cos φ ⟪w, 𝔱⟫`. -/
lemma inner_resolvent_eta {u : E3} (hs : 0 ≤ s) (hk : 0 < -⟪p, n⟫) (hF : 0 < tangFac κ n p s X)
    (hX : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫) (hT : ∀ w, 0 ≤ ⟪w, thetaZero κ n p X w⟫) :
    ⟪u, etaOut n p⟫ = -⟪p, n⟫ * ⟪u + s • thetaOp κ n p X u, tangVec κ n p s X⟫ := by
  have hu := isUnit_one_add_smul hs hT
  obtain ⟨v, hv⟩ : ∃ v, v = Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p) := ⟨_, rfl⟩
  have e : v + s • thetaZero κ n p X v = etaOut n p := by
    rw [show v + s • thetaZero κ n p X v = (1 + s • thetaZero κ n p X) v from rfl, hv,
      ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hFe : tangFac κ n p s X = -⟪p, n⟫ + 2 * κ * s * ⟪etaOut n p, v⟫ := by rw [tangFac, hv]
  rw [tangVec, ← hv, real_inner_smul_right]
  have k1 : ⟪u, etaOut n p⟫ = ⟪u, v⟫ + s * ⟪thetaZero κ n p X u, v⟫ := by
    conv_lhs => rw [← e]
    rw [inner_add_right, real_inner_smul_right, thetaZero_symm κ hX]
  have k2 : ⟪u + s • thetaOp κ n p X u, v⟫ = ⟪u, v⟫ + s * ⟪thetaZero κ n p X u, v⟫ +
      s * (2 * κ / (-⟪p, n⟫)) * (⟪etaOut n p, u⟫ * ⟪etaOut n p, v⟫) := by
    rw [thetaOp_apply]
    simp only [inner_add_left, real_inner_smul_left]; ring
  rw [k2, ← k1, real_inner_comm u (etaOut n p)]
  generalize ⟪u, etaOut n p⟫ = x at *
  generalize ⟪etaOut n p, v⟫ = y at *
  generalize -⟪p, n⟫ = k at *
  have h1 : x + s * (2 * κ / k) * (x * y) = x * tangFac κ n p s X / k := by
    rw [hFe]; field_simp
  rw [h1]
  field_simp

/-- `𝔱` is bounded. -/
lemma norm_tangVec_le {μ : ℝ} (hμ : 0 < μ) (hμF : μ ≤ tangFac κ n p s X) (hs : 0 ≤ s)
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hT : ∀ w, 0 ≤ ⟪w, thetaZero κ n p X w⟫) :
    ‖Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p)‖ ≤ 1 ∧
      ‖tangVec κ n p s X‖ ≤ μ⁻¹ := by
  have hu := isUnit_one_add_smul hs hT
  obtain ⟨v, hv⟩ := exists_resolvent hu (etaOut n p)
  have ev : Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p) = v := by
    rw [← hv, show v + s • thetaZero κ n p X v = (1 + s • thetaZero κ n p X) v from rfl,
      ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  have r := (resolvent_bounds hs (hT v)).1
  rw [hv] at r
  have r1 := r.trans (norm_etaOut_le hn hp)
  rw [tangVec, ev]
  refine ⟨r1, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hμ.trans_le hμF))]
  exact (mul_le_of_le_one_right (inv_pos.2 (hμ.trans_le hμF)).le r1).trans (inv_anti₀ hμ hμF)

/-- The variation of `𝔱`. -/
lemma norm_tangVec_sub_le {e S Λ μ : ℝ} (hμ : 0 < μ) (hμF : μ ≤ tangFac κ n p s X)
    (hμF' : μ ≤ tangFac κ n' p' s' X') (hΛ0 : 0 ≤ Λ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hs'S : s' ≤ S) (hsS : s ≤ S) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1)
    (hk : 0 < -⟪p, n⟫) (hk' : 0 < -⟪p', n'⟫) (hX0 : ∀ w, 0 ≤ ⟪w, X w⟫)
    (hX'0 : ∀ w, 0 ≤ ⟪w, X' w⟫) (hΛ : ∀ w, ‖thetaZero κ n' p' X' w‖ ≤ Λ * ‖w‖)
    (hkk : |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ e) (hss : |s - s'| ≤ e)
    (hηη : ‖etaOut n p - etaOut n' p'‖ ≤ e)
    (hTT : ∀ w, ‖thetaZero κ n p X w - thetaZero κ n' p' X' w‖ ≤ e * ‖w‖) :
    ‖tangVec κ n p s X - tangVec κ n' p' s' X'‖ ≤
      (μ⁻¹ * (1 + S + Λ) + μ⁻¹ * μ⁻¹ * (1 + 2 * κ * (1 + S * (2 + S + Λ)))) * e := by
  have hF := abs_tangFac_sub_le hΛ0 hκ hs hs' hs'S hsS hn hp hn' hp' hk hk' hX0 hX'0 hΛ hkk hss hηη hTT
  have he : 0 ≤ e := (abs_nonneg _).trans hss
  have hS : 0 ≤ S := hs.trans hsS
  have hT := thetaZero_nonneg hn hp hκ hk hX0
  have hT' := thetaZero_nonneg hn' hp' hκ hk' hX'0
  have v1' := (norm_tangVec_le hμ hμF' hs' hn' hp' hT').1
  have hu := isUnit_one_add_smul hs hT
  have hu' := isUnit_one_add_smul hs' hT'
  rw [tangVec, tangVec]
  obtain ⟨F, hFd⟩ : ∃ F, F = tangFac κ n p s X := ⟨_, rfl⟩
  obtain ⟨F', hFd'⟩ : ∃ F', F' = tangFac κ n' p' s' X' := ⟨_, rfl⟩
  rw [← hFd] at hF hμF ⊢
  rw [← hFd'] at hF hμF' ⊢
  have hF0 := hμ.trans_le hμF
  have hF0' := hμ.trans_le hμF'
  obtain ⟨v, hv⟩ : ∃ v, v = Ring.inverse (1 + s • thetaZero κ n p X) (etaOut n p) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = Ring.inverse (1 + s' • thetaZero κ n' p' X') (etaOut n' p') :=
    ⟨_, rfl⟩
  have ev : v + s • thetaZero κ n p X v = etaOut n p := by
    rw [show v + s • thetaZero κ n p X v = (1 + s • thetaZero κ n p X) v from rfl, hv,
      ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have ev' : v' + s' • thetaZero κ n' p' X' v' = etaOut n' p' := by
    rw [show v' + s' • thetaZero κ n' p' X' v' = (1 + s' • thetaZero κ n' p' X') v' from rfl, hv',
      ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu', one_apply_eq_self]
  rw [← hv, ← hv']
  rw [← hv'] at v1'
  have hvv : ‖v - v'‖ ≤ (1 + S + Λ) * e := by
    have r2 := (resolvent_bounds hs (hT (v - v'))).1
    have e1 : (v - v') + s • thetaZero κ n p X (v - v') = (etaOut n p - etaOut n' p') -
        s • (thetaZero κ n p X v' - thetaZero κ n' p' X' v') -
        (s - s') • thetaZero κ n' p' X' v' := by
      rw [← ev, ← ev', map_sub]; module
    rw [e1] at r2
    refine r2.trans ((norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
    have a1 := mul_le_mul hsS ((hTT v').trans (mul_le_of_le_one_right he v1')) (norm_nonneg _) hS
    have hΛv : ‖thetaZero κ n' p' X' v'‖ ≤ Λ := (hΛ v').trans (mul_le_of_le_one_right hΛ0 v1')
    have a2 := mul_le_mul hss hΛv (norm_nonneg _) he
    linarith
  have hi : F⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ hμF
  have hi' : F'⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ hμF'
  have hi0 := (inv_pos.2 hF0).le
  have hi0' := (inv_pos.2 hF0').le
  have hμ0 := (inv_pos.2 hμ).le
  have e2 : F⁻¹ • v - F'⁻¹ • v' = F⁻¹ • (v - v') + (F⁻¹ * F'⁻¹ * (F' - F)) • v' := by
    have : F⁻¹ * F'⁻¹ * (F' - F) = F⁻¹ - F'⁻¹ := by field_simp
    rw [this]; module
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hi0, abs_mul,
    abs_of_nonneg (mul_nonneg hi0 hi0'), abs_sub_comm F' F, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul hi hvv (norm_nonneg _) hμ0
  · refine (mul_le_of_le_one_right (by positivity) v1').trans ?_
    rw [mul_assoc (μ⁻¹ * μ⁻¹)]
    exact mul_le_mul (mul_le_mul hi hi' hi0' hμ0) hF (abs_nonneg _) (by positivity)

end Algebra

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ ζ : E2}

/-- The state just after the last collision of the point `ξ` of a pair. -/
def lastCol (T : Table) (ℓ : StdPair) (ξ : E2) : E3 × E3 :=
  flow0 (-T.back (ℓ.phase ξ)) (ℓ.phase ξ)

lemma lastCol_fst (ξ : E2) : (T.lastCol ℓ ξ).1 = ℓ.tube (ξ, -T.back (ℓ.phase ξ)) := rfl

/-- The last collision of the point `ξ` of `ℓ`: it was with the obstacle `(i,z)`, with normal `n` and
incoming momentum `p`, and `X` is the curvature of the front just before it. -/
structure ColAt (T : Table) (P : Params) (ℓ : StdPair) (i : Fin T.k) (z : Fin 3 → ℤ) (n p : E3)
    (X : E3 →ₗ[ℝ] E3) (ξ : E2) : Prop where
  norm_n : ‖n‖ = 1
  norm_p : ‖p‖ = 1
  cos_pos : 0 < -⟪p, n⟫
  symm : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫
  nonneg : ∀ w, 0 ≤ ⟪w, X w⟫
  bound : ∀ w, ‖X w‖ ≤ P.b⁻¹ * ‖w‖
  vel : ℓ.vel ξ = reflOp n p
  point : (T.lastCol ℓ ξ).1 - T.ctr i z = T.radius i • n
  curv : (ℓ.B ξ : E3 →ₗ[ℝ] E3) = Uop (T.back (ℓ.phase ξ)) (thetaOp (T.radius i)⁻¹ n p X)

/-- All the points of `ℓ` had their last collision with the same obstacle, and the operator `Θ₀` of
that collision is Hölder. -/
def PastReg (T : Table) (P : Params) (ℓ : StdPair) : Prop :=
  ∃ (i : Fin T.k) (z : Fin 3 → ℤ) (n p : E2 → E3) (X : E2 → E3 →ₗ[ℝ] E3),
    (∀ ξ ∈ ℓ.D, T.ColAt P ℓ i z (n ξ) (p ξ) (X ξ) ξ) ∧ ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D,
      opN (thetaZero (T.radius i)⁻¹ (n ξ) (p ξ) (X ξ) - thetaZero (T.radius i)⁻¹ (n ζ) (p ζ) (X ζ)) ≤
        P.Z * P.νs P.a ^ P.γ * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ +
          T.Creg P.toTableConst P.b * ‖ℓ.pos ξ - ℓ.pos ζ‖

namespace ColAt

variable {i : Fin T.k} {z : Fin 3 → ℤ} {n p : E3} {X : E3 →ₗ[ℝ] E3}
  (h : T.ColAt P ℓ i z n p X ξ)
include h

lemma theta_nonneg (w : E3) : 0 ≤ ⟪w, thetaOp (T.radius i)⁻¹ n p X w⟫ := by
  have hpn : ⟪p, n⟫ < 0 := by linarith [h.cos_pos]
  rw [thetaOp_eq_Kop h.norm_n h.norm_p hpn.ne]
  exact Kop_nonneg h.norm_n hpn (inv_pos.2 (T.radius_pos i)).le h.nonneg w

lemma theta0_nonneg (w : E3) : 0 ≤ ⟪w, thetaZero (T.radius i)⁻¹ n p X w⟫ :=
  thetaZero_nonneg h.norm_n h.norm_p (inv_pos.2 (T.radius_pos i)).le h.cos_pos h.nonneg w

lemma norm_theta0_le (w : E3) :
    ‖thetaZero (T.radius i)⁻¹ n p X w‖ ≤ T.Lth P.b * ‖w‖ := by
  have hr := inv_pos.2 (T.radius_pos i)
  have hrr : (T.radius i)⁻¹ ≤ T.rmin⁻¹ := inv_anti₀ T.rmin_pos (T.rmin_le i)
  exact (norm_thetaZero_le h.norm_n h.norm_p hr.le h.bound w).trans
    (mul_le_mul_of_nonneg_right (by rw [Lth]; linarith) (norm_nonneg _))

/-- The cosine of the angle of the last collision. -/
lemma cos_eq : -⟪p, n⟫ = ⟪ℓ.vel ξ, n⟫ := by rw [h.vel, inner_reflOp_normal h.norm_n]

lemma etaOut_eq : etaOut n p = n - ⟪ℓ.vel ξ, n⟫ • ℓ.vel ξ := by
  rw [etaOut, h.cos_eq, ← h.vel]

/-- The denominator in `𝔱` is bounded below. -/
lemma le_tangFac (hT : T.Adm P) {s : ℝ} (hs : P.τmin / 4 ≤ s) (hsS : s ≤ P.τmax) :
    T.mtan P.toTableConst P.b ≤ tangFac (T.radius i)⁻¹ n p s X := by
  have hrk : P.κ ≤ (T.radius i)⁻¹ := by
    have := inv_anti₀ (T.radius_pos i) (hT.const.radius_le i)
    rwa [inv_inv] at this
  exact tangFac_ge P.κ_pos hrk (by linarith [P.τmin_pos]) hs hsS h.norm_n h.norm_p h.cos_pos
    h.nonneg (T.Lth_nonneg P.b_pos) h.norm_theta0_le

/-- A free flight of the pair. -/
lemma free_flight {t : ℝ} {ζ : E2} (ht : 0 ≤ t) (hb : 0 ≤ T.back (ℓ.phase ξ))
    (he : ℓ'.phase ζ = flow0 t (ℓ.phase ξ)) (hbe : T.back (ℓ'.phase ζ) = T.back (ℓ.phase ξ) + t)
    (hB : (ℓ'.B ζ : E3 →ₗ[ℝ] E3) = Uop t (ℓ.B ξ : E3 →ₗ[ℝ] E3)) :
    T.ColAt P ℓ' i z n p X ζ := by
  have e1 : T.lastCol ℓ' ζ = T.lastCol ℓ ξ := by
    rw [lastCol, lastCol, hbe, he, flow0_flow0]
    congr 1; ring
  refine ⟨h.norm_n, h.norm_p, h.cos_pos, h.symm, h.nonneg, h.bound, ?_, by rw [e1]; exact h.point,
    ?_⟩
  · rw [← h.vel]; exact congrArg Prod.snd he
  · have hu := fun {r : ℝ} (hr : 0 ≤ r) => isUnit_one_add_smul hr h.theta_nonneg
    have k := (Uop_Uop_sub (hu hb) (hu (add_nonneg hb ht))).2
    rw [add_sub_cancel_left, ← h.curv] at k
    rw [hB, hbe, k]

end ColAt

/-- Just after a collision. -/
lemma StarStep.child_colAt {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
    (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hζ : ζ ∈ ℓ'.D)
    (hξ : ξ ∈ Ds) (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hcb : T.ColBy (ℓ.phase ξ) t) :
    T.ColAt P ℓ' i z (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ) (T.curvX ℓ.toStdGraph i z ξ) ζ := by
  obtain ⟨hc, hw⟩ := h.child_col hℓ' hsub hζ hξ he hcb
  obtain ⟨x1, x2, x3⟩ := hc.curvX_props P.a_pos.le h.gen.graph
  have hb := hw.back_eq P.sf_pos
  refine ⟨hc.norm_n, ℓ.norm_vel ξ, by rw [hc.cos_eq]; exact hc.cos_pos, x1, x2, x3, ?_, ?_, ?_⟩
  · rw [← hc.imVel_eq]; exact congrArg Prod.snd he
  · have e1 : T.lastCol ℓ' ζ = T.F (ℓ.phase ξ) := by
      rw [lastCol, hb]
      conv_lhs => rw [hw.eq, flow0_flow0, add_neg_cancel, flow0_zero']
    have e2 : (T.F (ℓ.phase ξ)).1 = T.qAt ℓ.toStdGraph i z ξ := by
      rw [show (T.F (ℓ.phase ξ)).1 = _ from post_fst hcb.1, hc.tau1_eq]; rfl
    rw [e1, e2, nAt, smul_inv_smul₀ (T.radius_pos i).ne']
  · rw [hb]; exact hw.curv

/-- One step. -/
lemma StarStep.pastReg {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
    (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) :
    (T.HasPast P ℓ' ∧ T.PastReg P ℓ') ∨ ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧
      (T.HasPast P ℓ ∧ T.PastReg P ℓ → T.HasPast P ℓ' ∧ T.PastReg P ℓ')) := by
  have hs := P.sf_pos
  choose! ψ hψ hψe using hsub
  have hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) := fun ζ hζ =>
    ⟨ψ ζ, hψ ζ hζ, hψe ζ hζ⟩
  have hpos : ∀ ζ ∈ ℓ'.D, ℓ'.pos ζ = T.imPos ℓ.toStdGraph t (ψ ζ) := fun ζ hζ =>
    congrArg Prod.fst (hψe ζ hζ)
  have hCr := T.Creg_nonneg (c := P.toTableConst) P.b_pos
  have hν := Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ
  have hZ := P.Z_pos
  rcases (h.star.dichotomy h.const h.gen h.small₀ h.step).2 with hno | hcb
  · refine .inr ⟨hno, fun ⟨hp, i', z', n, p, X, h1, h2⟩ => ⟨?_, i', z', n ∘ ψ, p ∘ ψ, X ∘ ψ,
      fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩⟩
    · rcases h.hasPast hℓ' hsub with k | ⟨-, k⟩
      exacts [k, k hp]
    · have hm := h.subset (hψ ζ hζ)
      obtain ⟨w, Θ, hw⟩ := hp.past _ hm
      have hfl := (hψe ζ hζ).trans (flow_eq_flow0 (hno _ (hψ ζ hζ)))
      have k := (hw.free_flight hs.le h.t_nonneg (hno _ (hψ ζ hζ))).back_eq hs
      rw [← hfl] at k
      exact (h1 _ hm).free_flight h.t_nonneg (hs.le.trans hw.le) hfl k
        (h.child_free hℓ' hsub hζ (hψ ζ hζ) (hψe ζ hζ) hno)
    · have k := h.sep (hψ ζ hζ) (hψ ζ' hζ')
      rw [← hpos ζ hζ, ← hpos ζ' hζ'] at k
      refine (h2 _ (h.subset (hψ ζ hζ)) _ (h.subset (hψ ζ' hζ'))).trans (add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) k P.γ_pos.le) (by positivity))
        (mul_le_mul_of_nonneg_left k hCr))
  · refine .inl ⟨?_, i, z, fun ζ => T.nAt ℓ.toStdGraph i z (ψ ζ), fun ζ => ℓ.vel (ψ ζ),
      fun ζ => T.curvX ℓ.toStdGraph i z (ψ ζ), fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
    · rcases h.hasPast hℓ' hsub with k | ⟨k, -⟩
      · exact k
      · exact ⟨fun ζ hζ => absurd (hcb _ (hψ ζ hζ)) (k _ (hψ ζ hζ)),
          fun ζ hζ => absurd (hcb _ (hψ ζ hζ)) (k _ (hψ ζ hζ))⟩
    · exact h.child_colAt hℓ' hsub hζ (hψ ζ hζ) (hψe ζ hζ) (hcb _ (hψ ζ hζ))
    · exact (Omega0_reg h (h.colPt_all ⟨_, hψ ζ hζ, hcb _ (hψ ζ hζ)⟩) (hψ ζ hζ) (hψ ζ' hζ')
        (by rw [hpos ζ hζ, hpos ζ' hζ'])).2

/-- The points of a pair had their last collision with the same obstacle, and the operator `Θ₀` of
that collision is Hölder. -/
theorem IsPair.pastReg (hT : T.Adm P) (h : T.IsPair P ℓ) : T.PastReg P ℓ :=
  (h.last hT (Q := fun ℓ => T.HasPast P ℓ ∧ T.PastReg P ℓ)
    fun hst hℓ hsub => hst.pastReg hℓ hsub).2

end Table

end Billiard3D
