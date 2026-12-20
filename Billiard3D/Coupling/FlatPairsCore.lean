module

public import Billiard3D.Coupling.Fronts

/-!
# The last collision of the points of a pair (for Paper `eq:B-section`)

* `Uop_Uop_sub`: the semigroup property of `𝐔_t`, also for negative times.
* `Table.PastAt T x B s w u Θ`: the last collision of `x` took place a time `u ≥ s` ago, `w` is the
  state just after it, and `B = 𝐔_u(Θ)`, with `Θ ≥ 0` the curvature just after it.
* `Table.HasPast`: all the points of a leaf are as above, and `Table.back` is Lipschitz on it.
* `Table.IsPair.hasPast`: this holds for the pairs of the paper §9. The proof is by induction on the steps:
  a step with collisions gives `HasPast`, a free flight preserves it.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology Asymptotics

noncomputable section

namespace Billiard3D

/-! ## The operators `𝐔_t` -/

section Op

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `𝐔_{r-u}(𝐔_u(Y)) = 𝐔_r(Y)`, if `Id + uY` and `Id + rY` are invertible. -/
lemma Uop_Uop_sub {u r : ℝ} {Y : E →ₗ[ℝ] E} (hu : IsUnit (1 + u • Y)) (hr : IsUnit (1 + r • Y)) :
    IsUnit (1 + (r - u) • Uop u Y) ∧ Uop (r - u) (Uop u Y) = Uop r Y := by
  have e : 1 + (r - u) • Uop u Y = Ring.inverse (1 + u • Y) * (1 + r • Y) := by
    have h1 : 1 + r • Y = (1 + u • Y) + (r - u) • Y := by module
    rw [h1, mul_add, Ring.inverse_mul_cancel _ hu, mul_smul_comm, Uop]
  have hi : IsUnit (Ring.inverse (1 + u • Y)) := hu.ringInverse
  have hun : IsUnit (1 + (r - u) • Uop u Y) := e ▸ hi.mul hr
  refine ⟨hun, LinearMap.ext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := exists_resolvent hr v
  obtain ⟨z, hz⟩ : ∃ z, z = w + u • Y w := ⟨_, rfl⟩
  have h1 : Uop u Y z = Y w := by rw [hz, Uop_apply_add hu]
  have h2 : w + r • Y w = z + (r - u) • Uop u Y z := by rw [h1, hz]; module
  rw [Uop_apply_add hr, h2, Uop_apply_add hun, h1]

/-- `𝐔_v(Y) ≤ Y`, for `Y ≥ 0` symmetric and `v ≥ 0`. -/
lemma inner_Uop_le_self [FiniteDimensional ℝ E] {v : ℝ} (hv : 0 ≤ v) {Y : E →ₗ[ℝ] E}
    (hs : ∀ a b, ⟪Y a, b⟫ = ⟪a, Y b⟫) (h0 : ∀ w, 0 ≤ ⟪w, Y w⟫) (w : E) :
    ⟪w, Uop v Y w⟫ ≤ ⟪w, Y w⟫ := by
  have hu := isUnit_one_add_smul hv h0
  obtain ⟨z, rfl⟩ := exists_resolvent hu w
  rw [Uop_apply_add hu, map_add, map_smul, inner_add_right, inner_add_left, real_inner_smul_right,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hs z (Y z)]
  have h1 := h0 (Y z)
  have h2 : 0 ≤ ⟪Y z, Y z⟫ := real_inner_self_nonneg
  nlinarith [mul_nonneg hv h2, mul_nonneg hv (mul_nonneg hv h1)]

end Op

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ ℓ' : StdPair}

lemma _root_.Billiard3D.TableConst.sf_lt_τmin (c : TableConst) : c.sf < c.τmin := by
  have := c.τmin_pos
  unfold TableConst.sf; linarith

/-! ## The last collision -/

/-- After a free flight of duration `t` the point cannot be at a time `r < t` after a collision. -/
lemma free_ne_col {x w : E3 × E3} {t r : ℝ} (hx : x ∈ T.Omega) (hn : ¬ T.ColBy x t)
    (hw : w ∈ T.MPos) (hr : r < t) (h0 : 0 ≤ r) : flow0 t x ≠ flow0 r w := by
  intro e
  obtain ⟨-, i, z, h1, h2⟩ := hw
  have e2 : x.2 = w.2 := (Prod.ext_iff.1 e).2
  have e1 : x.1 + t • x.2 = w.1 + r • w.2 := (Prod.ext_iff.1 e).1
  have e3 : x.1 + (t - r) • x.2 = w.1 := by
    rw [sub_smul, ← add_sub_assoc, e1, e2, add_sub_cancel_right]
  have := contact_tangent (u := t - r) hx (by linarith) (fun h => hn (h.mono (by linarith)))
    (by rw [e3]; exact h1)
  rw [e3, e2] at this
  linarith

/-- A point of the orbit of `w ∈ MPos`: the state after its last collision is in `MPos`. -/
lemma exists_last_col (n : ℕ) : ∀ (r : ℝ) (w : E3 × E3), w ∈ T.MPos → 0 ≤ r → T.Settled n r w →
    ∃ w' ∈ T.MPos, ∃ r', 0 ≤ r' ∧ r' ≤ r ∧ T.flow r w = flow0 r' w' := by
  induction n with
  | zero => exact fun r w hw hr hs => ⟨w, hw, r, hr, le_rfl, flow_eq_flow0 hs⟩
  | succ n ih =>
    intro r w hw hr hs
    by_cases hc : T.ColBy w r
    · have hs' := hs hc
      obtain ⟨w', h1, r', h2, h3, h4⟩ := ih (r - T.tau1 w) (T.post w)
        (post_mem_MPos hc.1 hw.1) (sub_nonneg.2 hc.2) hs'
      exact ⟨w', h1, r', h2, by linarith [T.tau1_nonneg w], by rw [flow_of_colBy hc hs', h4]⟩
    · exact ⟨w, hw, r, hr, le_rfl, flow_eq_flow0 hc⟩

/-- The last collision of `x` took place a time `u ≥ s` ago, `w` is the state just after it, `B` is
the curvature at `x` of a front with curvature `Θ ≥ 0` just after that collision. -/
structure PastAt (T : Table) (x : E3 × E3) (B : E3 →ₗ[ℝ] E3) (s : ℝ) (w : E3 × E3) (u : ℝ)
    (Θ : E3 →ₗ[ℝ] E3) : Prop where
  mem : w ∈ T.MPos
  le : s ≤ u
  free : ¬ T.ColBy w u
  eq : x = flow0 u w
  symm : ∀ a b, ⟪Θ a, b⟫ = ⟪a, Θ b⟫
  nonneg : ∀ a, 0 ≤ ⟪a, Θ a⟫
  zero : Θ w.2 = 0
  curv : B = Uop u Θ

namespace PastAt

variable {x w : E3 × E3} {B Θ : E3 →ₗ[ℝ] E3} {s u : ℝ} (h : T.PastAt x B s w u Θ)
include h

lemma snd_eq : w.2 = x.2 := by rw [h.eq]; rfl

/-- The time since the last collision. -/
lemma back_eq (hs : 0 < s) : T.back x = u := by
  have hu := hs.trans_le h.le
  have hΩ := MPos_subset_M.trans M_subset_Omega h.mem
  have hcol : T.colSet (x.1, -x.2) ⊆ Ici u := by
    rintro r ⟨i, z, hr, h1, h2⟩
    by_contra hlt
    have hlt : r < u := not_le.1 hlt
    have e : x.1 + r • -x.2 = w.1 + (u - r) • w.2 := by
      rw [h.eq]; simp only [flow0]; module
    simp only at h1 h2
    rw [e] at h1 h2
    have := contact_tangent (u := u - r) hΩ (by linarith)
      (fun hc => h.free (hc.mono (by linarith))) h1
    rw [inner_neg_left, ← h.snd_eq, this] at h2
    linarith
  obtain ⟨-, i, z, h1, h2⟩ := h.mem
  have e : x.1 + u • -x.2 = w.1 := by rw [h.eq]; simp only [flow0]; module
  have hc : T.IsCol (x.1, -x.2) i z u := by
    refine ⟨hu, ?_, ?_⟩
    · simp only; rw [e]; exact h1
    · simp only; rw [e, inner_neg_left, ← h.snd_eq]; linarith
  exact le_antisymm (tau1_le hc) (hcol (isLeast_tau1 ⟨u, i, z, hc⟩).1)

lemma isUnit {r : ℝ} (hr : 0 ≤ r) : IsUnit (1 + r • Θ) := isUnit_one_add_smul hr h.nonneg

/-- A free flight. -/
lemma free_flight (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) (hn : ¬ T.ColBy x t) :
    T.PastAt (flow0 t x) (Uop t B) s w (u + t) Θ := by
  have hu := hs.trans h.le
  refine ⟨h.mem, by linarith [h.le], ?_, by rw [h.eq, flow0_flow0], h.symm, h.nonneg, h.zero, ?_⟩
  · rw [not_colBy_iff]
    intro i z r hr
    have h1 := not_colBy_iff.1 h.free i z r hr
    have h2 : T.IsCol x i z (r - u) := by
      rw [h.eq, isCol_flow0 hu (by linarith), add_sub_cancel]; exact hr
    linarith [not_colBy_iff.1 hn i z _ h2]
  · have := (Uop_Uop_sub (h.isUnit hu) (h.isUnit (add_nonneg hu ht))).2
    rwa [add_sub_cancel_left, ← h.curv] at this

/-- The curvature carried to the time `r` after the last collision. -/
lemma carry (hs : 0 ≤ s) {r : ℝ} (hr : 0 ≤ r) : Uop (r - u) B = Uop r Θ := by
  rw [h.curv]; exact (Uop_Uop_sub (h.isUnit (hs.trans h.le)) (h.isUnit hr)).2

end PastAt

/-- The points of the leaf of `ℓ` are at a time at least `τmin/4` after their last collision, and
this time is a Lipschitz function of the position. -/
structure HasPast (T : Table) (P : Params) (ℓ : StdPair) : Prop where
  past : ∀ ξ ∈ ℓ.D, ∃ w Θ, T.PastAt (ℓ.phase ξ) (ℓ.B ξ : E3 →ₗ[ℝ] E3) P.sf w
    (T.back (ℓ.phase ξ)) Θ
  lip : ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D, |T.back (ℓ.phase ξ) - T.back (ℓ.phase ξ')| ≤
    P.Cy P.b * ‖ℓ.pos ξ - ℓ.pos ξ'‖

/-! ## One step -/

section Step

variable {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2} {ξ ζ : E2}

/-- The curvature of a graph whose leaf is contained in the image of `𝔾(D_*)`. -/
lemma StarStep.child_B (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hζ : ζ ∈ ℓ'.D)
    (hξ : ξ ∈ Ds) (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) {L : E2 →L[ℝ] E3 × E3}
    (hL : HasFDerivAt (fun ξ => T.flow t (ℓ.phase ξ)) L ξ) {A : E3 →ₗ[ℝ] E3}
    (hA : ∀ v, (L v).2 = A (L v).1) (h0 : A (ℓ'.vel ζ) = 0) : (ℓ'.B ζ : E3 →ₗ[ℝ] E3) = A := by
  have hG := hℓ'.graph.contDiffAt_of_mem hζ
  have hpos := StdGraph.hasFDerivAt_pos hG
  have hvel := StdGraph.hasFDerivAt_vel hG
  choose! ψ hψ hψe using hsub
  have him : ∀ ζ' ∈ ℓ'.D, T.imPos ℓ.toStdGraph t (ψ ζ') = ℓ'.pos ζ' := fun ζ' h' =>
    (congrArg Prod.fst (hψe ζ' h')).symm
  have himξ : T.imPos ℓ.toStdGraph t ξ = ℓ'.pos ζ := (congrArg Prod.fst he).symm
  have hlip : ∀ ζ' ∈ ℓ'.D, ‖ψ ζ' - ξ‖ ≤ ‖ℓ'.pos ζ' - ℓ'.pos ζ‖ := fun ζ' h' => by
    have k := h.sep (hψ ζ' h') hξ
    rw [him ζ' h', himξ] at k
    exact (ℓ.norm_sub_le_norm_pos_sub ξ (ψ ζ')).trans k
  have hψζ : ψ ζ = ξ := by
    have k := hlip ζ hζ
    rw [sub_self, norm_zero] at k
    exact sub_eq_zero.1 (norm_le_zero_iff.1 k)
  have hmem := hℓ'.graph.mem_nhds hζ
  have hO : (fun ζ' => ψ ζ' - ψ ζ) =O[𝓝 ζ] fun ζ' => ζ' - ζ := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) hpos.differentiableAt.isBigO_sub
    filter_upwards [hmem] with ζ' h'
    rw [one_mul, hψζ]; exact hlip ζ' h'
  have hcont : Tendsto ψ (𝓝 ζ) (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have k := (hpos.continuousAt.sub (continuousAt_const (y := ℓ'.pos ζ))).norm.tendsto
    rw [Pi.sub_apply, sub_self, norm_zero] at k
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k
    filter_upwards [hmem] with ζ' h' using hlip ζ' h'
  -- `g = p - A q` along the image
  obtain ⟨A', hA'⟩ : ∃ A' : E3 →L[ℝ] E3, ∀ v, A' v = A v := ⟨LinearMap.toContinuousLinearMap A,
    fun _ => rfl⟩
  have hg : HasFDerivAt (fun ξ => (T.flow t (ℓ.phase ξ)).2 - A' (T.flow t (ℓ.phase ξ)).1)
      (0 : E2 →L[ℝ] E3) ξ := by
    refine (hL.snd.sub (A'.hasFDerivAt.comp ξ hL.fst)).congr_fderiv ?_
    ext1 v
    change (L v).2 - A' (L v).1 = 0
    rw [hA', hA, sub_self]
  have h1 : HasFDerivAt (fun ζ' => ℓ'.vel ζ' - A' (ℓ'.pos ζ')) (0 : E2 →L[ℝ] E3) ζ := by
    have k := hg.isLittleO.comp_tendsto hcont
    refine .of_isLittleO ?_
    refine IsLittleO.congr' (f₁ := _) (k.trans_isBigO ?_) ?_ .rfl
    · simpa only [Function.comp_def, hψζ] using hO
    · filter_upwards [hmem] with ζ' h'
      have e1 : ℓ'.vel ζ' = _ := congrArg Prod.snd (hψe ζ' h')
      have e2 : ℓ'.pos ζ' = _ := congrArg Prod.fst (hψe ζ' h')
      have e3 : ℓ'.vel ζ = _ := congrArg Prod.snd he
      have e4 : ℓ'.pos ζ = _ := congrArg Prod.fst he
      simp only [Function.comp_def, zero_apply, sub_zero, e1, e2, e3, e4]
  have h2 := h1.unique (hvel.sub (A'.hasFDerivAt.comp ζ hpos))
  refine LinearMap.ext fun u => ?_
  refine StdGraph.B_eq_of_transport h0 (fun v => ?_) u
  have := congrArg (fun M : E2 →L[ℝ] E3 => M v) h2
  change (0 : E3) = ℓ'.dvel ζ v - A' (ℓ'.dpos ζ v) at this
  rw [hA'] at this
  exact (sub_eq_zero.1 this.symm)

/-- A point of the child whose orbit collided in the step. -/
lemma StarStep.child_col (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hζ : ζ ∈ ℓ'.D)
    (hξ : ξ ∈ Ds) (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hcb : T.ColBy (ℓ.phase ξ) t) :
    T.ColPt P.toTableConst ℓ.toStdGraph t i z ξ ∧
    T.PastAt (ℓ'.phase ζ) (ℓ'.B ζ : E3 →ₗ[ℝ] E3) P.sf (T.F (ℓ.phase ξ))
      (t - T.tau1 (ℓ.phase ξ)) (T.curvT ℓ.toStdGraph i z ξ) := by
  have hall := h.colPt_all ⟨ξ, hξ, hcb⟩
  have hc := hall ξ hξ
  have hτ := P.τmin_pos
  obtain ⟨p1, p2⟩ := hc.curvT_props P.a_pos.le h.gen.graph
  obtain ⟨s1, -, -, s4⟩ := h.step.col ξ (h.subset hξ) (hcb.mono (by linarith))
  have hno : ¬ T.ColBy (T.F (ℓ.phase ξ)) (t - T.tau1 (ℓ.phase ξ)) := fun k =>
    s4 (k.mono (by linarith))
  have hfl : T.flow t (ℓ.phase ξ) = flow0 (t - T.tau1 (ℓ.phase ξ)) (T.F (ℓ.phase ξ)) := by
    rw [flow_of_colBy (n := 0) hcb hno]; exact flow_eq_flow0 hno
  have hv2 : (T.F (ℓ.phase ξ)).2 = reflOp (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ) := by
    rw [← hc.imVel_eq, imVel, hfl]; rfl
  have hK : T.curvT ℓ.toStdGraph i z ξ = Kop (T.radius i)⁻¹ (T.nAt ℓ.toStdGraph i z ξ) (ℓ.vel ξ)
      (Uop (T.tauAt ℓ.toStdGraph i z ξ) (ℓ.B ξ : E3 →ₗ[ℝ] E3)) :=
    thetaOp_eq_Kop hc.norm_n (ℓ.norm_vel ξ) hc.inner_neg.ne _ _
  have hz : T.curvT ℓ.toStdGraph i z ξ (T.F (ℓ.phase ξ)).2 = 0 := by
    rw [hv2, hK]
    exact Kop_apply_pout hc.norm_n hc.inner_neg.ne _ (Uop_apply_of_eq_zero (ℓ.B_vel ξ))
  refine ⟨hc, post_mem_MPos hcb.1 (ℓ.norm_vel ξ), ?_, hno, by rw [he, hfl], p1, p2, hz, ?_⟩
  · rw [hc.tau1_eq]; exact hc.le_s
  · obtain ⟨L, hL, hLv⟩ := ColPt.hasFDerivAt_im h.isOpen hξ hall
      (h.gen.graph.contDiffAt_of_mem (h.subset hξ))
    rw [hc.tau1_eq]
    refine h.child_B hℓ' hsub hζ hξ he hL (fun v => ?_) ?_
    · have k := B_evol_of_nonneg (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) hc.norm_n hc.inner_neg
        (inv_pos.2 (T.radius_pos i)).le hc.tau_nonneg (by linarith [hc.s_nonneg] : _ ≤ t)
        (h.gen.graph.B_nonneg' P.a_pos.le hc.mem) (ℓ.dpos ξ v)
      rw [ContinuousLinearMap.coe_coe] at k
      rw [hLv, hK]
      exact k
    · have : ℓ'.vel ζ = (T.F (ℓ.phase ξ)).2 := by
        rw [show ℓ'.vel ζ = (T.flow t (ℓ.phase ξ)).2 from congrArg Prod.snd he, hfl]; rfl
      rw [this]
      exact Uop_apply_of_eq_zero hz

/-- The curvature at a point of the child whose orbit did not collide in the step. -/
lemma StarStep.child_free (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hζ : ζ ∈ ℓ'.D)
    (hξ : ξ ∈ Ds) (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ))
    (hno : ∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) :
    (ℓ'.B ζ : E3 →ₗ[ℝ] E3) = Uop t (ℓ.B ξ : E3 →ₗ[ℝ] E3) := by
  have hfl : ∀ ξ ∈ Ds, T.flow t (ℓ.phase ξ) = flow0 t (ℓ.phase ξ) := fun ξ hξ =>
    flow_eq_flow0 (hno ξ hξ)
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_im_free h.isOpen hξ hfl
    (h.gen.graph.contDiffAt_of_mem (h.subset hξ))
  have hu := isUnit_one_add_smul (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) h.t_nonneg
    (h.gen.graph.B_nonneg' P.a_pos.le (h.subset hξ))
  refine h.child_B hℓ' hsub hζ hξ he hL (fun v => ?_) ?_
  · rw [hLv]
    exact (Uop_apply_add hu _).symm
  · have : ℓ'.vel ζ = ℓ.vel ξ := by
      rw [show ℓ'.vel ζ = (T.flow t (ℓ.phase ξ)).2 from congrArg Prod.snd he, hfl ξ hξ]; rfl
    rw [this]
    exact Uop_apply_of_eq_zero (ℓ.B_vel ξ)

/-- One step: either all the points of the child collided in the step, and the child is as in
`HasPast`, or none did, and then the child is as in `HasPast` if `ℓ` is. -/
lemma StarStep.hasPast (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) :
    T.HasPast P ℓ' ∨ ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧ (T.HasPast P ℓ → T.HasPast P ℓ')) := by
  have hs := P.sf_pos
  have hCy := (P.toTableConst.Y_nonneg P.b_pos).2.2.2
  rcases (h.star.dichotomy h.const h.gen h.small₀ h.step).2 with hno | hcb
  · refine .inr ⟨hno, fun hp => ?_⟩
    have key : ∀ ζ ∈ ℓ'.D, ∀ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) → ∃ w Θ,
        T.PastAt (ℓ'.phase ζ) (ℓ'.B ζ : E3 →ₗ[ℝ] E3) P.sf w (T.back (ℓ.phase ξ) + t) Θ := by
      intro ζ hζ ξ hξ he
      obtain ⟨w, Θ, hw⟩ := hp.past ξ (h.subset hξ)
      refine ⟨w, Θ, ?_⟩
      rw [h.child_free hℓ' hsub hζ hξ he hno, he, flow_eq_flow0 (hno ξ hξ)]
      exact hw.free_flight hs.le h.t_nonneg (hno ξ hξ)
    refine ⟨fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
    · obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
      obtain ⟨w, Θ, hw⟩ := key ζ hζ ξ hξ he
      exact ⟨w, Θ, by rw [hw.back_eq hs]; exact hw⟩
    · obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
      obtain ⟨ξ', hξ', he'⟩ := hsub ζ' hζ'
      obtain ⟨w, Θ, hw⟩ := key ζ hζ ξ hξ he
      obtain ⟨w', Θ', hw'⟩ := key ζ' hζ' ξ' hξ' he'
      rw [hw.back_eq hs, hw'.back_eq hs, add_sub_add_right_eq_sub]
      refine (hp.lip ξ (h.subset hξ) ξ' (h.subset hξ')).trans
        (mul_le_mul_of_nonneg_left ((h.sep hξ hξ').trans_eq ?_) hCy)
      rw [show ℓ'.pos ζ = T.imPos ℓ.toStdGraph t ξ from congrArg Prod.fst he,
        show ℓ'.pos ζ' = T.imPos ℓ.toStdGraph t ξ' from congrArg Prod.fst he']
  · refine .inl ⟨fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
    · obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
      have hw := (h.child_col hℓ' hsub hζ hξ he (hcb ξ hξ)).2
      exact ⟨_, _, by rw [hw.back_eq hs]; exact hw⟩
    · obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
      obtain ⟨ξ', hξ', he'⟩ := hsub ζ' hζ'
      obtain ⟨c1, hw⟩ := h.child_col hℓ' hsub hζ hξ he (hcb ξ hξ)
      obtain ⟨c2, hw'⟩ := h.child_col hℓ' hsub hζ' hξ' he' (hcb ξ' hξ')
      have hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t := ⟨ξ, h.subset hξ, hcb ξ hξ⟩
      have hDc : ∀ η ∈ Ds, η ∈ T.Dc ℓ.toStdGraph i z := fun η hη => by
        rw [(one_obstacle_b h.const h.gen h.small₀ h.step hcol).1]
        exact ⟨h.subset hη, hcb η hη⟩
      have k := tauY_reg h.const h.gen h.small₀ h.step hcol (hDc ξ hξ) (hDc ξ' hξ')
      rw [hw.back_eq hs, hw'.back_eq hs, sub_sub_sub_cancel_left, abs_sub_comm,
        show ℓ'.pos ζ = T.imPos ℓ.toStdGraph t ξ from congrArg Prod.fst he,
        show ℓ'.pos ζ' = T.imPos ℓ.toStdGraph t ξ' from congrArg Prod.fst he']
      have a1 := abs_nonneg (T.cosAt ℓ.toStdGraph i z ξ - T.cosAt ℓ.toStdGraph i z ξ')
      have a2 := norm_nonneg (T.qAt ℓ.toStdGraph i z ξ - T.qAt ℓ.toStdGraph i z ξ')
      have a3 := norm_nonneg (T.imVel ℓ.toStdGraph t ξ - T.imVel ℓ.toStdGraph t ξ')
      linarith

/-- In a step the point of the leaf with a given image is unique. -/
lemma StarStep.eq_of_flow_eq (h : T.StarStep P ℓ t i z Ds) {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds)
    (hξ : ξ ∈ ℓ.D) (he : T.flow t (ℓ.phase ξ) = T.flow t (ℓ.phase ξ₀)) : ξ = ξ₀ := by
  have hΩ : ∀ η ∈ ℓ.D, ℓ.phase η ∈ T.Omega := fun η hη => h.gen.mem_Omega h.step.not_colNow hη
  have hτ := P.τmin_pos
  have ht : 0 < t := by linarith [h.step.le_t]
  -- a point that collides and one that does not have different images
  have key : ∀ η ∈ ℓ.D, ∀ η' ∈ ℓ.D, ¬ T.ColBy (ℓ.phase η) t → T.ColBy (ℓ.phase η') t →
      T.flow t (ℓ.phase η) ≠ T.flow t (ℓ.phase η') := by
    intro η hη η' hη' hn hc
    obtain ⟨-, s2, s3, s4⟩ := h.step.col η' hη' (hc.mono (by linarith))
    have hno : ¬ T.ColBy (T.F (ℓ.phase η')) (t - T.tau1 (ℓ.phase η')) := fun k =>
      s4 (k.mono (by linarith))
    have hfl : T.flow t (ℓ.phase η') = flow0 (t - T.tau1 (ℓ.phase η')) (T.F (ℓ.phase η')) := by
      rw [flow_of_colBy (n := 0) hc hno]; exact flow_eq_flow0 hno
    rw [flow_eq_flow0 hn, hfl]
    exact free_ne_col (hΩ η hη) hn (post_mem_MPos hc.1 (ℓ.norm_vel η')) (by linarith) (by linarith)
  have hξ₀' := h.subset hξ₀
  by_cases hc : T.ColBy (ℓ.phase ξ) t <;> by_cases hc₀ : T.ColBy (ℓ.phase ξ₀) t
  · have hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t := ⟨ξ, hξ, hc⟩
    have h' : T.StarStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) :=
      ⟨h.const, h.gen, h.small, h.step, isStar_Dc h.const h.gen h.small₀ h.step hcol⟩
    have hDc := (one_obstacle_b h.const h.gen h.small₀ h.step hcol).1
    have k := h'.sep (ξ := ξ) (ξ' := ξ₀) (by rw [hDc]; exact ⟨hξ, hc⟩)
      (by rw [hDc]; exact ⟨hξ₀', hc₀⟩)
    rw [show T.imPos ℓ.toStdGraph t ξ = T.imPos ℓ.toStdGraph t ξ₀ from congrArg Prod.fst he,
      sub_self, norm_zero] at k
    exact ℓ.pos_injective (sub_eq_zero.1 (norm_le_zero_iff.1 k))
  · exact absurd he.symm (key ξ₀ hξ₀' ξ hξ hc₀ hc)
  · exact absurd he (key ξ hξ ξ₀ hξ₀' hc hc₀)
  · rw [flow_eq_flow0 hc, flow_eq_flow0 hc₀] at he
    have e2 : ℓ.vel ξ = ℓ.vel ξ₀ := congrArg Prod.snd he
    have e1 : ℓ.pos ξ + t • ℓ.vel ξ = ℓ.pos ξ₀ + t • ℓ.vel ξ₀ := congrArg Prod.fst he
    rw [e2] at e1
    exact ℓ.pos_injective (add_right_cancel e1)

end Step

/-! ## The points of a pair -/

lemma Adm.δ_le_gr (hT : T.Adm P) : P.δ ≤ T.δgr P.toTableConst P.a P.b :=
  hT.δ_le.trans ((min_le_left _ _).trans (T.δsq_le_ref.trans (min_le_left _ _)))

/-- The data of a child. -/
lemma IsChild.exists_starStep (hT : T.Adm P) {t : ℝ} (h : T.IsChild P ℓ t ℓ') :
    ∃ i z Ds, T.StarStep P ℓ t i z Ds ∧
      ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) := by
  obtain ⟨i, z, Ds, hs, hD, hsub⟩ := h.sub
  refine ⟨i, z, Ds, ⟨hT.const, h.gen, hT.δ_le_gr, hs, hD⟩, fun ζ hζ => ?_⟩
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, e⟩ := hsub ⟨ζ, hζ, rfl⟩
  exact ⟨ξ, hξ, e.symm⟩

lemma Descends.time_nonneg {s : ℝ} (h : T.Descends P ℓ₀ s ℓ) : 0 ≤ s := by
  induction h with
  | refl => exact le_rfl
  | child _ h' ih =>
    obtain ⟨i, z, Ds, hs, -⟩ := h'.sub
    linarith [hs.le_t, P.τmin_pos]

/-- Let `Q` be a property of pairs which the children with collisions in the last step have, and which
the free flights preserve. A descendant of `ℓ₀` either has the property `Q`, or its points are all
reached from `ℓ₀` without collisions. -/
lemma Descends.last_or (hT : T.Adm P) {Q : StdPair → Prop}
    (hQ : ∀ {ℓ ℓ' : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2},
      T.StarStep P ℓ t i z Ds → P.IsGenStdPairOf T ℓ' →
      (∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) →
      Q ℓ' ∨ ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧ (Q ℓ → Q ℓ')))
    {s : ℝ} (h : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsGenStdPairOf T ℓ) : Q ℓ ∨
      ∀ ξ ∈ ℓ.D, ∃ x ∈ ℓ₀.leaf, ¬ T.ColBy x s ∧ ℓ.phase ξ = flow0 s x := by
  induction h with
  | refl => exact .inr fun ξ hξ => ⟨_, ℓ₀.mem_leaf hξ, not_colBy_zero _, (flow0_zero' _).symm⟩
  | @child s t ℓ ℓ' hd h' ih =>
    obtain ⟨i, z, Ds, hst, hsub⟩ := h'.exists_starStep hT
    have hs0 := hd.time_nonneg
    rcases hQ hst hℓ hsub with k | ⟨hno, k⟩
    · exact .inl k
    rcases ih h'.gen with k' | k'
    · exact .inl (k k')
    refine .inr fun ζ hζ => ?_
    obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
    obtain ⟨x, hx, hn, hxe⟩ := k' ξ (hst.subset hξ)
    refine ⟨x, hx, ?_, by rw [he, flow_eq_flow0 (hno ξ hξ), hxe, flow0_flow0]⟩
    rw [not_colBy_iff]
    intro j v r hr
    have h1 := not_colBy_iff.1 hn j v r hr
    have h2 : T.IsCol (ℓ.phase ξ) j v (r - s) := by
      rw [hxe, isCol_flow0 hs0 (by linarith), add_sub_cancel]; exact hr
    linarith [not_colBy_iff.1 (hno ξ hξ) j v _ h2]

/-- The points of a pair collided at least once, hence the pair has the property `Q` of
`Descends.last_or`. -/
theorem IsPair.last (hT : T.Adm P) (h : T.IsPair P ℓ) {Q : StdPair → Prop}
    (hQ : ∀ {ℓ ℓ' : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2},
      T.StarStep P ℓ t i z Ds → P.IsGenStdPairOf T ℓ' →
      (∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) →
      Q ℓ' ∨ ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧ (Q ℓ → Q ℓ'))) : Q ℓ := by
  obtain ⟨ℓ₀, s, h₀, hr, hd, hc⟩ := h.desc
  rcases hd.last_or hT hQ h.std.isGen with k | k
  · exact k
  have h0 := h.std.isGen.graph.zero_mem
  obtain ⟨x, ⟨η, hη, rfl⟩, hn, hx⟩ := k 0 h0
  obtain ⟨x', ⟨η', hη', rfl⟩, hcb, hx'⟩ := hc _ (ℓ.mem_leaf h0)
  have hΩ := h₀.isStdPairOf.isGen.mem_Omega hr.not_colNow hη
  have hg := hT.const.gapBound
  have hm := post_mem_MPos hcb.1 (ℓ₀.norm_vel η')
  obtain ⟨n, hn'⟩ := exists_nat_gt ((s - T.tau1 (ℓ₀.phase η')) / P.τmin)
  have hset := hg.settled hm.1 ((div_lt_iff₀ P.τmin_pos).1 hn')
  obtain ⟨w, hw, r, r0, r1, e⟩ := exists_last_col n _ _ hm (sub_nonneg.2 hcb.2) hset
  refine absurd ?_ (free_ne_col hΩ hn hw (r := r) (by linarith [tau1_pos hcb.1]) r0)
  rw [← hx, ← hx', flow_of_colBy hcb hset, e]

/-- The points of a descendant of `ℓ₀` either are as in `HasPast`, or are all reached from `ℓ₀`
without collisions. -/
lemma Descends.hasPast_or (hT : T.Adm P) {s : ℝ} (h : T.Descends P ℓ₀ s ℓ)
    (hℓ : P.IsGenStdPairOf T ℓ) : T.HasPast P ℓ ∨
      ∀ ξ ∈ ℓ.D, ∃ x ∈ ℓ₀.leaf, ¬ T.ColBy x s ∧ ℓ.phase ξ = flow0 s x :=
  h.last_or hT (fun hst hℓ hsub => hst.hasPast hℓ hsub) hℓ

/-- The points of a pair are as in `HasPast`. -/
theorem IsPair.hasPast (hT : T.Adm P) (h : T.IsPair P ℓ) : T.HasPast P ℓ :=
  h.last hT fun hst hℓ hsub => hst.hasPast hℓ hsub

end Table

end Billiard3D
