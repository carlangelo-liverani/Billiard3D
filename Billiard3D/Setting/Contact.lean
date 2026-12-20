module

public import Billiard3D.Setting.FlatSection

/-!
# The contact form along the billiard flow (Paper `eq:contact`)

`FlowDerivative.lean` has the linear algebra of one collision (`dPhiOne_contact`). Here the
statement is proved for the flow `Table.flow` itself, over a time with any number of collisions:
if the orbit of `x ∈ Ω` on `[0,t]` has no tangential contact and `Φ_t x` is not on the boundary
of an obstacle, then `Φ_t` is differentiable at `x` (as a map of `E3 × E3`) and its differential
maps `V(x) = {⟪δq,p⟫ = 0, ⟪δp,p⟫ = 0}` into `V(Φ_t x)` (`Table.flow_contact`).

## Steps

* `Table.ClearOff`: on the free flight from `x` up to time `t`, every contact with the obstacles
  outside a set `S` is strictly outgoing. It is an open condition in `(t, x)`
  (`Table.ClearOff.eventually`: a compactness argument on `[0,t]`).
* `Table.eventually_first_col`: a first collision is stable (same obstacle, `tau1 = colTime`).
* `Table.eventually_flow_free`, `Table.eventually_flow_one`: near `x`, `Φ_s` is the free flight,
  or `flowOne` if there is exactly one collision in `(0,s)`.
* `Table.flow_contact_aux`: induction on the number of collisions, cutting the orbit at a time
  between the first and the second collision (`Table.flow_add`).
-/

@[expose] public section

open Metric RealInnerProductSpace Filter Topology
open scoped Classical

noncomputable section

namespace Billiard3D

namespace Table

variable (T : Table)

/-- On the free flight from `x`, during the time `[0,t]`, every contact with an obstacle outside
the set `S` is strictly outgoing (hence it is neither a collision nor a tangency). -/
def ClearOff (S : Set (Fin T.k × (Fin 3 → ℤ))) (x : E3 × E3) (t : ℝ) : Prop :=
  ∀ i z, (i, z) ∉ S → ∀ u, 0 ≤ u → u ≤ t → ‖x.1 + u • x.2 - T.ctr i z‖ = T.radius i →
    0 < ⟪x.2, x.1 + u • x.2 - T.ctr i z⟫

variable {T}

lemma ClearOff.not_colBy {x : E3 × E3} {t : ℝ} (h : T.ClearOff ∅ x t) : ¬ T.ColBy x t := by
  refine not_colBy_iff.2 fun i z s hc => ?_
  by_contra hle
  exact absurd (h i z (Set.notMem_empty _) s hc.1.le (not_lt.1 hle) hc.2.1) (not_lt.2 hc.2.2.le)

/-! ## Openness of `ClearOff` -/

/-- One obstacle: the condition of `ClearOff` is open in `(t, x)`. -/
lemma eventually_clear_one (i : Fin T.k) (z : Fin 3 → ℤ) {x : E3 × E3} {t : ℝ}
    (h : ∀ u, 0 ≤ u → u ≤ t → ‖x.1 + u • x.2 - T.ctr i z‖ = T.radius i →
      0 < ⟪x.2, x.1 + u • x.2 - T.ctr i z⟫) :
    ∀ᶠ a : ℝ × (E3 × E3) in 𝓝 (t, x), ∀ u, 0 ≤ u → u ≤ a.1 →
      ‖a.2.1 + u • a.2.2 - T.ctr i z‖ = T.radius i →
        0 < ⟪a.2.2, a.2.1 + u • a.2.2 - T.ctr i z⟫ := by
  have hcl : IsClosed {w : (ℝ × (E3 × E3)) × ℝ | w.2 ≤ w.1.1 ∧
      ‖w.1.2.1 + w.2 • w.1.2.2 - T.ctr i z‖ = T.radius i ∧
      ⟪w.1.2.2, w.1.2.1 + w.2 • w.1.2.2 - T.ctr i z⟫ ≤ 0} := by
    rw [Set.ofPred_and, Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have h1 := (isCompact_Icc (a := (0 : ℝ)) (b := t + 1)).eventually_forall_of_forall_eventually
    (x₀ := (t, x)) (P := fun (a : ℝ × (E3 × E3)) (u : ℝ) => ¬ (u ≤ a.1 ∧
      ‖a.2.1 + u • a.2.2 - T.ctr i z‖ = T.radius i ∧
      ⟪a.2.2, a.2.1 + u • a.2.2 - T.ctr i z⟫ ≤ 0)) (fun u hu => by
        refine hcl.isOpen_compl.mem_nhds ?_
        rintro ⟨k1, k2, k3⟩
        exact absurd (h u hu.1 k1 k2) (not_lt.2 k3))
  have h2 : ∀ᶠ a : ℝ × (E3 × E3) in 𝓝 (t, x), a.1 < t + 1 :=
    (continuous_fst.tendsto (t, x)).eventually (eventually_lt_nhds (lt_add_one t))
  filter_upwards [h1, h2] with a ha ha' u hu0 hua hsph
  by_contra hneg
  exact ha u ⟨hu0, by linarith⟩ ⟨hua, hsph, not_lt.1 hneg⟩

/-- `ClearOff` is an open condition in `(t, x)`. -/
lemma ClearOff.eventually {S : Set (Fin T.k × (Fin 3 → ℤ))} {x : E3 × E3} {t : ℝ}
    (h : T.ClearOff S x t) : ∀ᶠ a : ℝ × (E3 × E3) in 𝓝 (t, x), T.ClearOff S a.2 a.1 := by
  obtain ⟨R, hR⟩ : ∃ R : Fin T.k → ℝ, R = fun j => T.radius j + 1 + (|t| + 1) * (‖x.2‖ + 1) :=
    ⟨_, rfl⟩
  have hA := T.finite_near x.1 R
  have h1 : ∀ᶠ a : ℝ × (E3 × E3) in 𝓝 (t, x),
      ∀ jw ∈ {jw : Fin T.k × (Fin 3 → ℤ) | ‖x.1 - T.ctr jw.1 jw.2‖ ≤ R jw.1}, jw ∉ S →
        ∀ u, 0 ≤ u → u ≤ a.1 → ‖a.2.1 + u • a.2.2 - T.ctr jw.1 jw.2‖ = T.radius jw.1 →
          0 < ⟪a.2.2, a.2.1 + u • a.2.2 - T.ctr jw.1 jw.2⟫ :=
    (Filter.eventually_all_finite hA).2 fun jw _ => by
      by_cases hjw : jw ∈ S
      · exact Eventually.of_forall fun a h' => absurd hjw h'
      · exact (eventually_clear_one jw.1 jw.2 (h jw.1 jw.2 hjw)).mono fun a ha _ => ha
  have h2 : ∀ᶠ a : ℝ × (E3 × E3) in 𝓝 (t, x), dist a (t, x) < 1 := ball_mem_nhds _ one_pos
  filter_upwards [h1, h2] with a ha hd i z hS u hu0 hua hsph
  refine ha (i, z) ?_ hS u hu0 hua hsph
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm,
    dist_eq_norm] at hd
  obtain ⟨d1, d2, d3⟩ := hd
  have e : x.1 - T.ctr i z = (a.2.1 + u • a.2.2 - T.ctr i z) - (a.2.1 - x.1) - u • a.2.2 := by
    abel
  have n1 : ‖a.2.2‖ ≤ ‖x.2‖ + 1 := by
    have := norm_le_norm_add_norm_sub' a.2.2 x.2
    linarith
  have n2 : u ≤ |t| + 1 := by
    have := (abs_lt.1 d1).2
    have := le_abs_self t
    linarith
  have n3 : u * ‖a.2.2‖ ≤ (|t| + 1) * (‖x.2‖ + 1) :=
    mul_le_mul n2 n1 (norm_nonneg _) (by positivity)
  show ‖x.1 - T.ctr i z‖ ≤ R i
  rw [e, hR]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [hsph, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
  linarith

/-! ## Stability of the first collision -/

lemma IsCol.vel_ne {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} (h : T.IsCol x i z t) :
    x.2 ≠ 0 := by
  intro h0
  have := h.2.2
  rw [h0, inner_zero_left] at this
  exact lt_irrefl _ this

lemma IsCol.inner_normal_neg {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ}
    (h : T.IsCol x i z t) : ⟪x.2, (hit h).normal⟫ < 0 := by
  rw [Hit.normal, real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (T.radius_pos i)) h.2.2

/-- The state just after the first collision, in terms of `colPoint` and `colVel`. -/
lemma post_eq_col {y : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} (hc : T.IsCol y i z (T.tau1 y)) :
    T.post y = (colPoint (T.ctr i z) (T.radius i) y, colVel (T.ctr i z) (T.radius i) y) := by
  have e := isCol_eq_colTime hc
  rw [post_eq hc, (hit hc).state_eq_flowOne (T.radius_pos i) hc.vel_ne, flowOne, ← e, sub_self,
    zero_smul, add_zero]

/-- Continuity of the collision data at a non-tangent collision. -/
lemma IsCol.continuousAt {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ}
    (h : T.IsCol x i z t) :
    ContinuousAt (colTime (T.ctr i z) (T.radius i)) x ∧
      ContinuousAt (colPoint (T.ctr i z) (T.radius i)) x ∧
        ContinuousAt (colVel (T.ctr i z) (T.radius i)) x := by
  have hr := T.radius_pos i
  obtain ⟨hD, hp⟩ := (hit h).colDisc_pos hr h.inner_normal_neg
  have hct : ContinuousAt (colTime (T.ctr i z) (T.radius i)) x :=
    (differentiableAt_colTime hD hp).continuousAt
  have hfo := ((hit h).fderiv_flowOne hr h.inner_normal_neg 0).1.continuousAt
  exact ⟨hct, continuousAt_fst.add (hct.smul continuousAt_snd), hfo.snd⟩

/-- A first collision is stable: if no other obstacle is touched (tangentially) before, the
nearby states have their first collision with the same obstacle, at the time `colTime`. -/
lemma eventually_first_col {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ}
    (hc : T.IsCol x i z (T.tau1 x)) (hoff : T.ClearOff {(i, z)} x (T.tau1 x)) :
    ∀ᶠ y in 𝓝 x, T.IsCol y i z (colTime (T.ctr i z) (T.radius i) y) ∧
      T.tau1 y = colTime (T.ctr i z) (T.radius i) y := by
  have hr := T.radius_pos i
  obtain ⟨hD, hp⟩ := (hit hc).colDisc_pos hr hc.inner_normal_neg
  obtain ⟨hct, hcp, -⟩ := hc.continuousAt
  have hτ := isCol_eq_colTime hc
  have e1 : ∀ᶠ y in 𝓝 x, 0 < colDisc (T.ctr i z) (T.radius i) y ∧ y.2 ≠ 0 :=
    ((differentiableAt_colDisc x).continuousAt.eventually (lt_mem_nhds hD)).and
      (continuous_snd.continuousAt.eventually_ne hp)
  have e2 : ∀ᶠ y in 𝓝 x, 0 < colTime (T.ctr i z) (T.radius i) y :=
    hct.eventually (eventually_gt_nhds (by rw [← hτ]; exact hc.1))
  have hci : ContinuousAt (fun y : E3 × E3 =>
      ⟪y.2, colPoint (T.ctr i z) (T.radius i) y - T.ctr i z⟫) x :=
    continuousAt_snd.inner (hcp.sub continuousAt_const)
  have e3 : ∀ᶠ y in 𝓝 x, ⟪y.2, colPoint (T.ctr i z) (T.radius i) y - T.ctr i z⟫ < 0 := by
    refine hci.eventually (eventually_lt_nhds ?_)
    show ⟪x.2, x.1 + colTime (T.ctr i z) (T.radius i) x • x.2 - T.ctr i z⟫ < 0
    rw [← hτ]
    exact hc.2.2
  have e4 : ∀ᶠ y in 𝓝 x, T.ClearOff {(i, z)} y (colTime (T.ctr i z) (T.radius i) y) := by
    have hg : ContinuousAt (fun y : E3 × E3 => (colTime (T.ctr i z) (T.radius i) y, y)) x :=
      hct.prodMk continuousAt_id
    have := hoff.eventually
    rw [hτ] at this
    exact hg.eventually this
  filter_upwards [e1, e2, e3, e4] with y ⟨y1, y1'⟩ y2 y3 y4
  have hsph : ‖colPoint (T.ctr i z) (T.radius i) y - T.ctr i z‖ = T.radius i :=
    (sq_eq_sq₀ (norm_nonneg _) hr.le).1 (colPoint_on_sphere y1.le y1')
  have hcy : T.IsCol y i z (colTime (T.ctr i z) (T.radius i) y) := ⟨y2, hsph, y3⟩
  refine ⟨hcy, IsLeast.csInf_eq ⟨⟨i, z, hcy⟩, ?_⟩⟩
  rintro u ⟨j, w, hu⟩
  by_cases hjw : (j, w) = (i, z)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjw
    exact (isCol_time_unique hcy hu).le
  · by_contra hlt
    exact absurd (y4 j w hjw u hu.1.le (not_le.1 hlt).le hu.2.1) (not_lt.2 hu.2.2.le)

/-! ## Local form of the flow -/

/-- Near a state whose free flight up to time `t` is clear, `Φ_t` is the free flight. -/
lemma eventually_flow_free {x : E3 × E3} {t : ℝ} (h : T.ClearOff ∅ x t) :
    ∀ᶠ y in 𝓝 x, T.Settled 0 t y ∧ T.flow t y = flow0 t y := by
  have hg : ContinuousAt (fun y : E3 × E3 => (t, y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hg.eventually h.eventually] with y hy
  exact ⟨hy.not_colBy, flow_eq_flow0 hy.not_colBy⟩

/-- Near a state with exactly one collision in `(0,s)`, `Φ_s` is `flowOne`. -/
lemma eventually_flow_one {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {s : ℝ}
    (hc : T.IsCol x i z (T.tau1 x)) (hoff : T.ClearOff {(i, z)} x (T.tau1 x))
    (hs : T.tau1 x < s) (hcl : T.ClearOff ∅ (T.post x) (s - T.tau1 x)) :
    ∀ᶠ y in 𝓝 x, T.Settled 1 s y ∧ T.flow s y = flowOne (T.ctr i z) (T.radius i) s y := by
  have hr := T.radius_pos i
  obtain ⟨hct, hcp, hcv⟩ := hc.continuousAt
  have hτ := isCol_eq_colTime hc
  have hg : ContinuousAt (fun y : E3 × E3 => (s - colTime (T.ctr i z) (T.radius i) y,
      (colPoint (T.ctr i z) (T.radius i) y, colVel (T.ctr i z) (T.radius i) y))) x :=
    (continuousAt_const.sub hct).prodMk (hcp.prodMk hcv)
  have e5 : ∀ᶠ y in 𝓝 x, T.ClearOff ∅
      (colPoint (T.ctr i z) (T.radius i) y, colVel (T.ctr i z) (T.radius i) y)
      (s - colTime (T.ctr i z) (T.radius i) y) := by
    have := hcl.eventually
    rw [post_eq_col hc, hτ] at this
    exact hg.eventually this
  have e6 : ∀ᶠ y in 𝓝 x, colTime (T.ctr i z) (T.radius i) y < s :=
    hct.eventually (eventually_lt_nhds (by rw [← hτ]; exact hs))
  filter_upwards [eventually_first_col hc hoff, e5, e6] with y ⟨y1, y2⟩ y5 y6
  have hcy : T.IsCol y i z (T.tau1 y) := by rw [y2]; exact y1
  have hn : ¬ T.ColBy (T.post y) (s - T.tau1 y) := by
    refine ClearOff.not_colBy ?_
    rw [post_eq_col hcy, y2]
    exact y5
  have ht : T.tau1 y ≤ s := by rw [y2]; exact y6.le
  refine ⟨fun _ => hn, ?_⟩
  rw [flow_eq_hit_state hcy ht hn, (hit hcy).state_eq_flowOne hr hcy.vel_ne]

/-! ## Counting collisions along a cut orbit -/

/-- No collision up to time `s`, then at most `b` collisions: at most `b` collisions. -/
lemma Settled.free_add {b : ℕ} {s u : ℝ} {y : E3 × E3} (hs : 0 ≤ s) (h0 : ¬ T.ColBy y s)
    (hb : T.Settled b u (flow0 s y)) : T.Settled b (s + u) y := by
  have key : T.ColBy y (s + u) → T.ColBy (flow0 s y) u := fun hc =>
    ⟨(hasCol_flow0 hs h0).2 hc.1, by rw [tau1_flow0 hs h0 hc.1]; linarith [hc.2]⟩
  cases b with
  | zero => exact fun hc => hb (key hc)
  | succ b =>
    intro hc
    have := hb (key hc)
    rw [tau1_flow0 hs h0 hc.1, post_flow0 hs h0 hc.1] at this
    have e : s + u - T.tau1 y = u - (T.tau1 y - s) := by ring
    rw [e]
    exact this

/-- At most one collision up to time `s`, then at most `b` collisions. -/
lemma Settled.one_add {b : ℕ} {s u : ℝ} {y : E3 × E3} (hs : 0 ≤ s) (h1 : T.Settled 1 s y)
    (hb : T.Settled b u (T.flowN 1 s y)) : T.Settled (b + 1) (s + u) y := by
  by_cases hc : T.ColBy y s
  · have h0 : ¬ T.ColBy (T.post y) (s - T.tau1 y) := h1 hc
    have e1 : T.flowN 1 s y = flow0 (s - T.tau1 y) (T.post y) := by
      rw [flowN, flowN, ite_eq_left hc]
    rw [e1] at hb
    have := Settled.free_add (sub_nonneg.2 hc.2) h0 hb
    intro _
    have e : s + u - T.tau1 y = s - T.tau1 y + u := by ring
    rw [e]
    exact this
  · have e1 : T.flowN 1 s y = flow0 s y := by rw [flowN, ite_eq_right hc]
    rw [e1] at hb
    exact (Settled.free_add hs hc hb).succ

/-! ## The differential and the contact form -/

lemma hasFDerivAt_flow0 (t : ℝ) (x : E3 × E3) : HasFDerivAt (flow0 (E := E3) t)
    ((ContinuousLinearMap.fst ℝ E3 E3 + t • ContinuousLinearMap.snd ℝ E3 E3).prod
      (ContinuousLinearMap.snd ℝ E3 E3)) x :=
  (hasFDerivAt_fst.add (hasFDerivAt_snd.const_smul t)).prodMk hasFDerivAt_snd

/-- In `Ω`, before the first collision, a contact which is not tangential is strictly
outgoing. -/
lemma pos_of_contact {x : E3 × E3} (hx : x ∈ T.Omega) {u : ℝ} (hu : 0 ≤ u) (hn : ¬ T.ColBy x u)
    (htang : ¬ T.TangState (flow0 u x)) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hsph : ‖x.1 + u • x.2 - T.ctr i z‖ = T.radius i) :
    0 < ⟪x.2, x.1 + u • x.2 - T.ctr i z⟫ :=
  lt_of_le_of_ne ((flow0_mem_Omega hx hu hn).2.2 i z hsph) fun h0 => htang ⟨i, z, hsph, h0.symm⟩

/-- The free case: no collision up to time `t`. -/
lemma flow_contact_free {t : ℝ} {x : E3 × E3} (hx : x ∈ T.Omega)
    (hn : ¬ T.ColBy x t) (htang : ∀ s, 0 ≤ s → s ≤ t → ¬ T.TangState (T.flow s x)) :
    (∀ᶠ y in 𝓝 x, T.Settled 0 t y) ∧ ∃ L : E3 × E3 →L[ℝ] E3 × E3, HasFDerivAt (T.flow t) L x ∧
      ∀ δ : E3 × E3, ⟪δ.1, x.2⟫ = 0 → ⟪δ.2, x.2⟫ = 0 →
        ⟪(L δ).1, (T.flow t x).2⟫ = 0 ∧ ⟪(L δ).2, (T.flow t x).2⟫ = 0 := by
  have hcl : T.ClearOff ∅ x t := by
    intro i z _ u hu0 hut hsph
    have hnu : ¬ T.ColBy x u := fun h => hn (h.mono hut)
    refine pos_of_contact hx hu0 hnu ?_ hsph
    rw [← flow_eq_flow0 hnu]
    exact htang u hu0 hut
  have hev := eventually_flow_free hcl
  refine ⟨hev.mono fun y hy => hy.1, _,
    (hasFDerivAt_flow0 t x).congr_of_eventuallyEq (hev.mono fun y hy => hy.2), fun δ h1 h2 => ?_⟩
  rw [flow_eq_flow0 hn]
  refine ⟨?_, h2⟩
  show ⟪δ.1 + t • δ.2, x.2⟫ = 0
  rw [inner_add_left, real_inner_smul_left, h1, h2, mul_zero, add_zero]

/-- Induction on the number of collisions. -/
lemma flow_contact_aux (n : ℕ) : ∀ {t : ℝ} {x : E3 × E3}, x ∈ T.Omega → 0 ≤ t →
    T.Settled n t x → (∀ s, 0 ≤ s → s ≤ t → ¬ T.TangState (T.flow s x)) →
    (∀ i z, ‖(T.flow t x).1 - T.ctr i z‖ ≠ T.radius i) →
    (∀ᶠ y in 𝓝 x, T.Settled n t y) ∧ ∃ L : E3 × E3 →L[ℝ] E3 × E3, HasFDerivAt (T.flow t) L x ∧
      ∀ δ : E3 × E3, ⟪δ.1, x.2⟫ = 0 → ⟪δ.2, x.2⟫ = 0 →
        ⟪(L δ).1, (T.flow t x).2⟫ = 0 ∧ ⟪(L δ).2, (T.flow t x).2⟫ = 0 := by
  induction n with
  | zero => exact fun hx ht hS htang _ => flow_contact_free hx hS htang
  | succ n ih =>
    intro t x hx ht hS htang hend
    by_cases hc : T.ColBy x t
    swap
    · obtain ⟨h1, h2⟩ := flow_contact_free hx hc htang
      exact ⟨h1.mono fun y hy => (hy.mono (Nat.zero_le _)).1, h2⟩
    have hS' : T.Settled n (t - T.tau1 x) (T.post x) := hS hc
    obtain ⟨i, z, hcol⟩ := isCol_tau1 hc.1
    have hr := T.radius_pos i
    have hτ0 : 0 < T.tau1 x := hcol.1
    have hpO : T.post x ∈ T.Omega := post_mem_Omega hc.1 hx.2.1
    -- the final time is not a collision time
    have hτt : T.tau1 x < t := by
      refine lt_of_le_of_ne hc.2 fun e => ?_
      have e0 : t - T.tau1 x = 0 := by rw [e]; exact sub_self _
      have h1 : T.flow t x = T.post x := by
        rw [flow_of_colBy hc hS', e0, flow_zero]
      obtain ⟨-, j, w, hsph, -⟩ := post_mem_MPos hc.1 hx.2.1
      exact hend j w (by rw [h1]; exact hsph)
    -- a time `s` after the first collision and before the second one
    obtain ⟨s, hτs, hst, hs0⟩ :
        ∃ s, T.tau1 x < s ∧ s ≤ t ∧ ¬ T.ColBy (T.post x) (s - T.tau1 x) := by
      by_cases h2 : T.ColBy (T.post x) (t - T.tau1 x)
      · have := tau1_pos h2.1
        have := h2.2
        exact ⟨T.tau1 x + T.tau1 (T.post x) / 2, by linarith, by linarith,
          fun h => by have := h.2; linarith⟩
      · exact ⟨t, hτt, le_rfl, h2⟩
    have hs : 0 ≤ s := by linarith
    have hflow : ∀ u, T.tau1 x ≤ u → u ≤ s → T.flow u x = flow0 (u - T.tau1 x) (T.post x) := by
      intro u hu hus
      have hnu : ¬ T.ColBy (T.post x) (u - T.tau1 x) := fun h => hs0 (h.mono (by linarith))
      rw [flow_of_colBy (n := 0) ⟨hc.1, hu⟩ hnu, flow_eq_flow0 hnu]
    -- the two free flights are clear
    have hcl : T.ClearOff ∅ (T.post x) (s - T.tau1 x) := by
      intro j w _ u hu0 hus hsph
      have hnu : ¬ T.ColBy (T.post x) u := fun h => hs0 (h.mono hus)
      refine pos_of_contact hpO hu0 hnu ?_ hsph
      have := hflow (T.tau1 x + u) (by linarith) (by linarith)
      rw [add_sub_cancel_left] at this
      rw [← this]
      exact htang _ (by linarith) (by linarith)
    have hoff : T.ClearOff {(i, z)} x (T.tau1 x) := by
      intro j w hjw u hu0 hus hsph
      rcases hus.eq_or_lt with rfl | hlt
      · exact absurd (obstacle_unique hsph hcol.2.1) hjw
      · have hnu : ¬ T.ColBy x u := fun h => absurd h.2 (not_le.2 hlt)
        refine pos_of_contact hx hu0 hnu ?_ hsph
        rw [← flow_eq_flow0 hnu]
        exact htang u hu0 (by linarith)
    -- the flow up to time `s`
    have hev := eventually_flow_one hcol hoff hτs hcl
    have hin := hcol.inner_normal_neg
    obtain ⟨k1, k2⟩ := (hit hcol).fderiv_flowOne hr hin s
    have hL1 : HasFDerivAt (T.flow s) (fderiv ℝ (flowOne (T.ctr i z) (T.radius i) s) x) x :=
      k1.hasFDerivAt.congr_of_eventuallyEq (hev.mono fun y hy => hy.2)
    have hxs : T.flow s x = (hit hcol).state s := flow_eq_hit_state hcol hτs.le hs0
    -- the rest of the orbit
    have hsett : ∀ u, 0 ≤ u → u ≤ t → T.Settled (n + 1) u x := by
      intro u hu0 hut
      have e : t = u + (t - u) := by ring
      rw [e] at hS
      exact (flowN_add (n + 1) hu0 (by linarith) hS).1
    have hadd : ∀ u, 0 ≤ u → u ≤ t - s → T.flow u (T.flow s x) = T.flow (s + u) x :=
      fun u hu0 hu => (flow_add hs hu0 ⟨n + 1, hsett _ (by linarith) (by linarith)⟩).symm
    have hS2 : T.Settled n (t - s) (T.flow s x) := by
      have e : t - T.tau1 x = (s - T.tau1 x) + (t - s) := by ring
      rw [e] at hS'
      have := (flowN_add n (by linarith) (by linarith) hS').2.1
      have h0 : T.Settled 0 (s - T.tau1 x) (T.post x) := hs0
      rw [(h0.mono (Nat.zero_le n)).2] at this
      rw [hflow s hτs.le le_rfl]
      exact this
    have hts : 0 ≤ t - s := by linarith
    obtain ⟨ev2, L2, hL2, hc2⟩ := ih (flow_mem_Omega hx hs) hts hS2
      (fun u hu0 hu => by rw [hadd u hu0 hu]; exact htang _ (by linarith) (by linarith))
      (fun j w => by rw [hadd _ hts le_rfl, add_sub_cancel]; exact hend j w)
    have hevS : ∀ᶠ y in 𝓝 x, T.Settled (n + 1) t y := by
      filter_upwards [hev, hL1.continuousAt.eventually ev2] with y hy hy2
      rw [flow_eq_flowN hy.1] at hy2
      have := Settled.one_add hs hy.1 hy2
      rwa [add_sub_cancel] at this
    refine ⟨hevS, L2.comp (fderiv ℝ (flowOne (T.ctr i z) (T.radius i) s) x), ?_, fun δ h1 h2 => ?_⟩
    · refine (hL2.comp x hL1).congr_of_eventuallyEq ?_
      filter_upwards [hevS] with y hy
      have e : t = s + (t - s) := by ring
      rw [e] at hy
      have := flow_add hs hts ⟨n + 1, hy⟩
      rw [← e] at this
      exact this
    · obtain ⟨c1, c2⟩ := dPhiOne_contact ((hit hcol).norm_normal hr) hin.ne (T.radius i)⁻¹
        (hit hcol).τ s h1 h2
      have hp : (T.flow s x).2 = reflOp (hit hcol).normal x.2 := by rw [hxs]; rfl
      have := hc2 (fderiv ℝ (flowOne (T.ctr i z) (T.radius i) s) x δ)
        (by rw [k2, hp]; exact c1) (by rw [k2, hp]; exact c2)
      rw [hadd _ hts le_rfl, add_sub_cancel] at this
      exact this

/-- **Paper `eq:contact`** The contact form is invariant under the billiard flow. Let `x = (q,p)`
be a state of the phase space `Ω` (so `‖p‖ = 1`) and `t ≥ 0`. Assume that the orbit of `x` has
finitely many collisions up to time `t` (`hS`; automatic under finite horizon, see
`Table.flow_contact_of_finiteHorizon`), that it has no tangential contact with an obstacle
during `[0,t]` (`htang`), and that at time `t` it is not on the boundary of an obstacle, that is,
`t` is not a collision time (`hend`). Then `Φ_t`, as a map of `E3 × E3`, is differentiable at
`x`, and for every tangent vector `δ = (δq, δp)` with `⟪δq, p⟫ = 0` and `⟪δp, p⟫ = 0`, its
image `(δq(t), δp(t)) = dΦ_t δ` satisfies `⟪δq(t), p(t)⟫ = 0` and `⟪δp(t), p(t)⟫ = 0`, where
`p(t)` is the velocity of `Φ_t x`. -/
theorem flow_contact {t : ℝ} {x : E3 × E3} (hx : x ∈ T.Omega) (ht : 0 ≤ t)
    (hS : ∃ n, T.Settled n t x)
    (htang : ∀ s, 0 ≤ s → s ≤ t → ¬ T.TangState (T.flow s x))
    (hend : ∀ i z, ‖(T.flow t x).1 - T.ctr i z‖ ≠ T.radius i) :
    DifferentiableAt ℝ (T.flow t) x ∧ ∀ δ : E3 × E3, ⟪δ.1, x.2⟫ = 0 → ⟪δ.2, x.2⟫ = 0 →
      ⟪(fderiv ℝ (T.flow t) x δ).1, (T.flow t x).2⟫ = 0 ∧
        ⟪(fderiv ℝ (T.flow t) x δ).2, (T.flow t x).2⟫ = 0 := by
  obtain ⟨n, hn⟩ := hS
  obtain ⟨-, L, hL, hc⟩ := flow_contact_aux n hx ht hn htang hend
  refine ⟨hL.differentiableAt, fun δ h1 h2 => ?_⟩
  rw [hL.fderiv]
  exact hc δ h1 h2

/-- **Paper `eq:contact`** The same under finite horizon, where every orbit has finitely many
collisions in finite time: for `x = (q,p) ∈ Ω` and `t ≥ 0`, if the orbit of `x` has no tangential
contact during `[0,t]` and is not on the boundary of an obstacle at time `t`, then `Φ_t` is
differentiable at `x` and `⟪δq, p⟫ = 0`, `⟪δp, p⟫ = 0` imply `⟪δq(t), p(t)⟫ = 0`,
`⟪δp(t), p(t)⟫ = 0` for `(δq(t), δp(t)) = dΦ_t (δq, δp)`. -/
theorem flow_contact_of_finiteHorizon (hT : T.FiniteHorizon) {t : ℝ} {x : E3 × E3}
    (hx : x ∈ T.Omega) (ht : 0 ≤ t)
    (htang : ∀ s, 0 ≤ s → s ≤ t → ¬ T.TangState (T.flow s x))
    (hend : ∀ i z, ‖(T.flow t x).1 - T.ctr i z‖ ≠ T.radius i) :
    DifferentiableAt ℝ (T.flow t) x ∧ ∀ δ : E3 × E3, ⟪δ.1, x.2⟫ = 0 → ⟪δ.2, x.2⟫ = 0 →
      ⟪(fderiv ℝ (T.flow t) x δ).1, (T.flow t x).2⟫ = 0 ∧
        ⟪(fderiv ℝ (T.flow t) x δ).2, (T.flow t x).2⟫ = 0 :=
  flow_contact hx ht (exists_settled hT hx.2.1 t) htang hend

end Table

end Billiard3D

end
