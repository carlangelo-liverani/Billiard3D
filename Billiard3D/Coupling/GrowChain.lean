module

public import Billiard3D.Coupling.GrowOrbit
public import Billiard3D.Coupling.CountsCore

/-!
# Ancestors on `Σ_♭` (auxiliary results for Paper `lem:grow`)

The points of a descendant, the curvatures of its front and the distances of its points, followed
back to the ancestor. In particular, if `ℓ̂` is an ancestor of `ℓ`, `N` collisions before, then the
steps from `ℓ̂` to `ℓ` contain exactly `N` collisions of each point: this is not part of the
definition of `Table.IsAncestor`, and it is proved by showing that the points of a pair are not all
periodic with the same period.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

/-- A Lipschitz constant of the charts of `ℓ^♭`, with respect to the positions. -/
def Params.Kf (P : Params) : ℝ := 1 + P.τmax * P.b⁻¹ + P.b⁻¹ + P.Cy P.b

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ ℓ' : StdPair}

lemma _root_.Billiard3D.Params.one_le_Kf (P : Params) : 1 ≤ P.Kf := by
  have h1 := P.b_pos
  have h2 := P.τmax_pos
  have h3 := (P.Y_nonneg P.b_pos).2.2.2
  have : 0 ≤ P.τmax * P.b⁻¹ + P.b⁻¹ := by positivity
  unfold Params.Kf; linarith

lemma HasPast.back_le (hT : T.Adm P) (h : T.HasPast P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D) :
    T.back (ℓ.phase ξ) ≤ P.τmax := by
  obtain ⟨w, hw, -, -, hn, -⟩ := h.base hξ
  by_contra hlt
  exact hn ⟨hT.hasCol hw, ((hT.const.flight w (M_subset_Omega (MPos_subset_M hw))).2).trans
    (not_le.1 hlt).le⟩

/-- Upper bound of the distances on `Σ_♭`, for a generalized pair. -/
lemma HasPast.norm_xf_sub_le (hT : T.Adm P) (h : T.HasPast P ℓ) (hℓ : P.IsGenStdPairOf T ℓ)
    {ξ ξ' : E2} (hξ : ξ ∈ ℓ.D) (hξ' : ξ' ∈ ℓ.D) :
    ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ P.Kf * ‖ℓ.pos ξ - ℓ.pos ξ'‖ := by
  have hb := P.b_pos
  have hτ := P.τmax_pos
  have hs := P.sf_pos
  have hCy := (P.Y_nonneg P.b_pos).2.2.2
  obtain ⟨d, hd⟩ : ∃ d, d = ‖ℓ.pos ξ - ℓ.pos ξ'‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have v2 : ‖ℓ.vel ξ - ℓ.vel ξ'‖ ≤ P.b⁻¹ * d := by
    have := (ℓ.norm_vel_sub_bounds P.a_pos.le hb.le hℓ.graph.cone hξ' hξ).2
    rw [← hd] at this
    rw [inv_mul_eq_div, le_div_iff₀ hb]; linarith
  have hl := h.lip ξ hξ ξ' hξ'
  rw [← hd] at hl
  have b1 := (h.base hξ).choose_spec.2.2.2.2
  have b2 := h.back_le hT hξ
  have e1 : (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ').1 = (ℓ.pos ξ - ℓ.pos ξ') +
      ((P.sf - T.back (ℓ.phase ξ)) • (ℓ.vel ξ - ℓ.vel ξ') -
        (T.back (ℓ.phase ξ) - T.back (ℓ.phase ξ')) • ℓ.vel ξ') := by
    change (ℓ.pos ξ + (P.sf - T.back (ℓ.phase ξ)) • ℓ.vel ξ) -
      (ℓ.pos ξ' + (P.sf - T.back (ℓ.phase ξ')) • ℓ.vel ξ') = _
    module
  have e2 : (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ').2 = ℓ.vel ξ - ℓ.vel ξ' := rfl
  have q1 : 0 ≤ P.τmax * P.b⁻¹ * d := by positivity
  have q2 : 0 ≤ P.b⁻¹ * d := by positivity
  have q3 : 0 ≤ P.Cy P.b * d := by positivity
  rw [← hd, Params.Kf, add_mul, add_mul, add_mul, one_mul]
  refine (Prod.norm_def _).trans_le (max_le ?_ (by rw [e2]; linarith))
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have n1 := norm_sub_le ((P.sf - T.back (ℓ.phase ξ)) • (ℓ.vel ξ - ℓ.vel ξ'))
    ((T.back (ℓ.phase ξ) - T.back (ℓ.phase ξ')) • ℓ.vel ξ')
  rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at n1
  have n2 : |P.sf - T.back (ℓ.phase ξ)| ≤ P.τmax := abs_le.2 ⟨by linarith, by linarith⟩
  have n3 := mul_le_mul n2 v2 (norm_nonneg _) hτ.le
  linarith

/-- `Table.IsPair.flat_child` for a generalized pair. -/
theorem HasPast.flat_child (hT : T.Adm P) (h : T.HasPast P ℓ) {t : ℝ} (hc : T.IsChild P ℓ t ℓ')
    (hs : P.IsGenStdPairOf T ℓ') {ζ ξ : E2} (hζ : ζ ∈ ℓ'.D) (hξ : ξ ∈ ℓ.D)
    (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) :
    (¬ T.ColBy (ℓ.phase ξ) t ∧ T.xf P.sf ℓ'.toStdGraph ζ = T.xf P.sf ℓ.toStdGraph ξ ∧
      T.Bf P.sf ℓ'.toStdGraph ζ = T.Bf P.sf ℓ.toStdGraph ξ) ∨
    (T.ColBy (ℓ.phase ξ) t ∧
      T.xf P.sf ℓ'.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) ∧
      ∃ i z, ∃ hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)),
        T.Bf P.sf ℓ'.toStdGraph ζ = Bnext P.sf hk (T.Bf P.sf ℓ.toStdGraph ξ)) := by
  have hs0 := P.sf_pos
  have hτ := P.τmin_pos
  obtain ⟨i, z, Ds, hst, hsub⟩ := hc.exists_starStep hT
  obtain ⟨ξ₀, hξ₀, he₀⟩ := hsub ζ hζ
  obtain rfl : ξ = ξ₀ := hst.eq_of_flow_eq hξ₀ hξ (he.symm.trans he₀)
  obtain ⟨w, Θ, hw⟩ := h.past ξ hξ
  have hu := hs0.le.trans hw.le
  obtain ⟨f1, f2⟩ := hw.flat hs0
  rcases (hst.star.dichotomy hst.const hst.gen hst.small₀ hst.step).2 with hno | hcb
  · left
    have hw' := hw.free_flight hs0.le hst.t_nonneg (hno ξ hξ₀)
    rw [← flow_eq_flow0 (hno ξ hξ₀), ← he, ← hst.child_free hs hsub hζ hξ₀ he hno] at hw'
    obtain ⟨g1, g2⟩ := hw'.flat hs0
    exact ⟨hno ξ hξ₀, g1.trans f1.symm, g2.trans f2.symm⟩
  · right
    have hcb := hcb ξ hξ₀
    obtain ⟨hcp, hw'⟩ := hst.child_col hs hsub hζ hξ₀ he hcb
    obtain ⟨g1, g2⟩ := hw'.flat hs0
    have hM := MPos_subset_M hw.mem
    have hwc := hT.hasCol hw.mem
    have hn : ¬ T.ColBy w P.sf := fun k => hw.free (k.mono hw.le)
    have e1 := tau1_flow0 hu hw.free hwc
    have e2 := isCol_tau1_flow0 (i := i) (z := z) hu hw.free hwc
    have e3 := post_flow0 hu hw.free hwc
    rw [← hw.eq] at e1 e2 e3
    have n1 : T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) =
        T.tau1 (ℓ.phase ξ) + (T.back (ℓ.phase ξ) - P.sf) := by
      rw [f1, tau1_flow0 hs0.le hn hwc, e1]; ring
    have n4 : T.F (T.xf P.sf ℓ.toStdGraph ξ) = T.F (ℓ.phase ξ) := by
      rw [f1]; exact (post_flow0 hs0.le hn hwc).trans e3.symm
    have hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) := by
      rw [f1, isCol_tau1_flow0 hs0.le hn hwc, ← e2]
      exact (hst.step.col ξ hξ (hcb.mono (by linarith))).1
    refine ⟨hcb, ?_, i, z, hk, ?_⟩
    · rw [g1, Fb, n4, hT.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M hw'.mem)]
    · have hpt : (hit hk).point = T.qAt ℓ.toStdGraph i z ξ := by
        change (T.xf P.sf ℓ.toStdGraph ξ).1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) •
          (T.xf P.sf ℓ.toStdGraph ξ).2 = ℓ.pos ξ + T.tauAt ℓ.toStdGraph i z ξ • ℓ.vel ξ
        rw [n1, hcp.tau1_eq]
        simp only [xf, piFlat, flow0, StdGraph.phase]
        module
      have hn : (hit hk).normal = T.nAt ℓ.toStdGraph i z ξ := by rw [Hit.normal, hpt]; rfl
      have hX : Uop (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) (T.Bf P.sf ℓ.toStdGraph ξ) =
          T.curvX ℓ.toStdGraph i z ξ := by
        have hr : 0 ≤ T.tauAt ℓ.toStdGraph i z ξ + T.back (ℓ.phase ξ) :=
          add_nonneg hcp.tau_nonneg hu
        have k1 := (Uop_Uop_sub (hw.isUnit hs0.le) (hw.isUnit hr)).2
        have k2 := hw.carry hs0.le hr
        rw [add_sub_cancel_right] at k2
        rw [n1, hcp.tau1_eq, f2, curvX, k2, ← k1, add_sub_assoc]
      rw [g2, Bnext, hn, hX]
      rfl

variable (T P) in
/-- The points of `ℓ`, followed back by `n` collisions to the points `Y ζ` of `ℓ₀`: each point of
`ℓ^♭` is the image under `𝓕_♭^n` of a point of `ℓ₀^♭`, the curvature changes according to
`eq:B-evol`, and, going back, the distances contract by `ν_*` at each collision, up to one constant.
-/
def BackTo (n : ℕ) (Y : E2 → E2) (ℓ₀ ℓ : StdPair) : Prop := ∀ ζ ∈ ℓ.D, Y ζ ∈ ℓ₀.D ∧
  T.xf P.sf ℓ.toStdGraph ζ = (T.Fb P.sf)^[n] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) ∧
  T.CurvN P.sf (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) (T.Bf P.sf ℓ₀.toStdGraph (Y ζ)) n
    (T.Bf P.sf ℓ.toStdGraph ζ) ∧
  ∀ ζ' ∈ ℓ.D, ∀ k ≤ n, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) -
    (T.Fb P.sf)^[k] (T.xf P.sf ℓ₀.toStdGraph (Y ζ'))‖ ≤
      P.Kf * P.νs P.a ^ (n - k) * ‖ℓ.pos ζ - ℓ.pos ζ'‖

/-- The points of a child, followed back in one step. -/
lemma IsChild.exists_back (hT : T.Adm P) (h : T.HasPast P ℓ) {t : ℝ} (hc : T.IsChild P ℓ t ℓ')
    (hℓ : P.IsGenStdPairOf T ℓ') : T.HasPast P ℓ' ∧ 0 ≤ t ∧ ∃ X : E2 → E2, (∀ ζ ∈ ℓ'.D, X ζ ∈ ℓ.D ∧
      ℓ'.phase ζ = T.flow t (ℓ.phase (X ζ))) ∧ ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D,
      ‖ℓ.pos (X ζ) - ℓ.pos (X ζ')‖ ≤ P.νs P.a * ‖ℓ'.pos ζ - ℓ'.pos ζ'‖ := by
  obtain ⟨i, z, Ds, hst, hsub⟩ := hc.exists_starStep hT
  have hp' : T.HasPast P ℓ' := by
    rcases hst.hasPast hℓ hsub with k | ⟨-, k⟩
    exacts [k, k h]
  choose! X hX hXe using hsub
  refine ⟨hp', hst.t_nonneg, X, fun ζ hζ => ⟨hst.subset (hX ζ hζ), hXe ζ hζ⟩, fun ζ hζ ζ' hζ' => ?_⟩
  have := (separation_star hst.const hst.gen hst.small₀ hst.step hst.star).2 _ (hX ζ' hζ') _
    (hX ζ hζ)
  rwa [show T.imPos ℓ.toStdGraph t (X ζ) = ℓ'.pos ζ from (congrArg Prod.fst (hXe ζ hζ)).symm,
    show T.imPos ℓ.toStdGraph t (X ζ') = ℓ'.pos ζ' from
      (congrArg Prod.fst (hXe ζ' hζ')).symm] at this

/-- One more step back. -/
lemma BackTo.child (hT : T.Adm P) (hp : T.HasPast P ℓ) {n : ℕ} {Y X : E2 → E2}
    (hY : T.BackTo P n Y ℓ₀ ℓ) {t : ℝ} (hc : T.IsChild P ℓ t ℓ') (hℓ : P.IsGenStdPairOf T ℓ')
    (hp' : T.HasPast P ℓ') (hX : ∀ ζ ∈ ℓ'.D, X ζ ∈ ℓ.D ∧ ℓ'.phase ζ = T.flow t (ℓ.phase (X ζ)))
    (hsep : ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D,
      ‖ℓ.pos (X ζ) - ℓ.pos (X ζ')‖ ≤ P.νs P.a * ‖ℓ'.pos ζ - ℓ'.pos ζ'‖) :
    ∃ m, T.BackTo P m (fun ζ => Y (X ζ)) ℓ₀ ℓ' := by
  have hK := P.one_le_Kf
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  -- the distances at the collisions of `ℓ`
  have hdist : ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D, ∀ k ≤ n,
      ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓ₀.toStdGraph (Y (X ζ))) -
        (T.Fb P.sf)^[k] (T.xf P.sf ℓ₀.toStdGraph (Y (X ζ')))‖ ≤
        P.Kf * P.νs P.a ^ (n + 1 - k) * ‖ℓ'.pos ζ - ℓ'.pos ζ'‖ := fun ζ hζ ζ' hζ' k hk => by
    have h1 := (hY _ (hX ζ hζ).1).2.2.2 _ (hX ζ' hζ').1 k hk
    have h2 := mul_le_mul_of_nonneg_left (hsep ζ hζ ζ' hζ')
      (by positivity : 0 ≤ P.Kf * P.νs P.a ^ (n - k))
    have e : P.νs P.a ^ (n + 1 - k) = P.νs P.a ^ (n - k) * P.νs P.a := by
      rw [← pow_succ]; congr 1; omega
    rw [e, ← mul_assoc, mul_assoc _ (P.νs P.a)]
    exact h1.trans h2
  rcases hc.cases hT with hno | hco
  · refine ⟨n, fun ζ hζ => ?_⟩
    obtain ⟨y1, y3, y4, -⟩ := hY _ (hX ζ hζ).1
    rcases hp.flat_child hT hc hℓ hζ (hX ζ hζ).1 (hX ζ hζ).2 with ⟨-, k2, k3⟩ | ⟨k1, -⟩
    · refine ⟨y1, k2.trans y3, by rw [k3]; exact y4, fun ζ' hζ' k hk => ?_⟩
      have a1 : P.νs P.a ^ (n + 1 - k) ≤ P.νs P.a ^ (n - k) :=
        pow_le_pow_of_le_one hν.le hν1.le (by omega)
      have a2 := mul_le_mul_of_nonneg_left a1 (zero_le_one.trans hK)
      have a3 := mul_le_mul_of_nonneg_right a2 (norm_nonneg (ℓ'.pos ζ - ℓ'.pos ζ'))
      exact (hdist ζ hζ ζ' hζ' k hk).trans a3
    · exact absurd k1 (hno ζ hζ _ (hX ζ hζ).1 (hX ζ hζ).2)
  · have col : ∀ ζ ∈ ℓ'.D, T.xf P.sf ℓ'.toStdGraph ζ =
        (T.Fb P.sf)^[n + 1] (T.xf P.sf ℓ₀.toStdGraph (Y (X ζ))) ∧
        T.CurvN P.sf (T.xf P.sf ℓ₀.toStdGraph (Y (X ζ))) (T.Bf P.sf ℓ₀.toStdGraph (Y (X ζ)))
          (n + 1) (T.Bf P.sf ℓ'.toStdGraph ζ) := fun ζ hζ => by
      obtain ⟨-, y3, y4, -⟩ := hY _ (hX ζ hζ).1
      rcases hp.flat_child hT hc hℓ hζ (hX ζ hζ).1 (hX ζ hζ).2 with ⟨k1, -⟩ | ⟨-, k2, j, v, hk, k3⟩
      · exact absurd (hco ζ hζ _ (hX ζ hζ).1 (hX ζ hζ).2) k1
      · refine ⟨by rw [Function.iterate_succ_apply', ← y3, k2], ?_⟩
        rw [k3]
        clear k2 k3 hdist
        revert hk
        rw [y3]
        exact fun hk => y4.succ hk
    refine ⟨n + 1, fun ζ hζ => ⟨(hY _ (hX ζ hζ).1).1, (col ζ hζ).1, (col ζ hζ).2,
      fun ζ' hζ' k hk => ?_⟩⟩
    rcases Nat.lt_or_ge n k with hlt | hge
    · obtain rfl : k = n + 1 := by omega
      simp only
      rw [← (col ζ hζ).1, ← (col ζ' hζ').1, Nat.sub_self, pow_zero, mul_one]
      exact hp'.norm_xf_sub_le hT hℓ hζ hζ'
    · exact hdist ζ hζ ζ' hζ' k hge

/-- The points of a descendant `ℓ` of `ℓ₀`, followed back to `ℓ₀`. -/
theorem Descends.chain (hT : T.Adm P) (h₀ : T.HasPast P ℓ₀) {s : ℝ} (hd : T.Descends P ℓ₀ s ℓ)
    (hℓ : P.IsGenStdPairOf T ℓ) : T.HasPast P ℓ ∧ ∃ (n : ℕ) (Y : E2 → E2), T.BackTo P n Y ℓ₀ ℓ ∧
      ∀ ζ ∈ ℓ.D, ℓ.phase ζ = T.flow s (ℓ₀.phase (Y ζ)) := by
  induction hd with
  | refl =>
    refine ⟨h₀, 0, id, fun ζ hζ => ⟨hζ, rfl, .zero, fun ζ' hζ' k hk => ?_⟩,
      fun ζ _ => (flow_zero _).symm⟩
    obtain rfl : k = 0 := by omega
    simpa using h₀.norm_xf_sub_le hT hℓ hζ hζ'
  | @child s t ℓ ℓ' hd hc ih =>
    obtain ⟨hp, n, Y, hY, hph⟩ := ih hc.gen
    obtain ⟨hp', ht, X, hX, hsep⟩ := hc.exists_back hT hp hℓ
    obtain ⟨m, hm⟩ := hY.child hT hp hc hℓ hp' hX hsep
    refine ⟨hp', m, _, hm, fun ζ hζ => ?_⟩
    rw [(hX ζ hζ).2, hph _ (hX ζ hζ).1, flow_add_const hT.const (x := ℓ₀.phase _)
      (ℓ₀.norm_vel _) hd.time_nonneg ht]

/-! ## The points of a pair are not all periodic -/

/-- The points of `ℓ^♭` are not all periodic with the same period. Two points with the same
obstacles and close collision times would have `𝔪` strictly increasing along the period. -/
theorem IsPair.not_periodic (hT : T.Adm P) (h : T.IsPair P ℓ) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ ξ ∈ ℓ.D, (T.Fb P.sf)^[p] (T.xf P.sf ℓ.toStdGraph ξ) = T.xf P.sf ℓ.toStdGraph ξ) :
    False := by
  have hs := P.sf_pos
  have h4 := P.four_sf
  have hτ := P.τmin_pos
  have hG := h.std.isGen.graph
  choose! w hw hxf hph hfree hle using fun ξ (hξ : ξ ∈ ℓ.D) => (h.hasPast hT).base hξ
  have hFp : ∀ ξ ∈ ℓ.D, T.F^[p] (w ξ) = w ξ := fun ξ hξ => by
    have := hper ξ hξ
    rw [hxf ξ hξ, hT.iterate_Fb (hw ξ hξ)] at this
    exact flow0_inj this
  have htau : ∀ y ∈ T.MPos, T.tau1 y ≤ P.τmax := fun y hy =>
    (hT.const.flight y (M_subset_Omega (MPos_subset_M hy))).2
  have hct : ∀ ξ ∈ ℓ.D, ∀ k, T.cTime (w ξ) k ≤ k * P.τmax := fun ξ hξ k => by
    induction k with
    | zero => simp [cTime]
    | succ k ih =>
      have := htau _ (hT.iterate_F_mem (hw ξ hξ) k)
      simp only [cTime]; push_cast; linarith
  have hposk : ∀ ξ ∈ ℓ.D, ∀ k, ‖(T.F^[k] (w ξ)).1 - (w ξ).1‖ ≤ T.cTime (w ξ) k := fun ξ hξ k => by
    induction k with
    | zero => simp [cTime]
    | succ k ih =>
      have hm := hT.iterate_F_mem (hw ξ hξ) k
      rw [Function.iterate_succ_apply', show (T.F (T.F^[k] (w ξ))).1 = _ from post_fst
          (hT.hasCol hm),
        add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hm.1, mul_one, Real.norm_eq_abs, abs_of_nonneg (T.tau1_nonneg _)]
      simp only [cTime]; linarith
  -- the obstacles and the collision times, up to an error
  have hobs : ∀ ξ ∈ ℓ.D, ∀ k : ℕ, ∃ iz : Fin T.k × (Fin 3 → ℤ),
      T.IsCol (T.F^[k] (w ξ)) iz.1 iz.2 (T.tau1 (T.F^[k] (w ξ))) := fun ξ hξ k => by
    obtain ⟨i, z, hk⟩ := isCol_tau1 (hT.hasCol (hT.iterate_F_mem (hw ξ hξ) k))
    exact ⟨(i, z), hk⟩
  have : Nonempty (Fin T.k × (Fin 3 → ℤ)) := ⟨(hobs 0 hG.zero_mem 0).choose⟩
  choose! O hO using hobs
  obtain ⟨f, hf⟩ : ∃ f : E2 → (Fin p → Fin T.k × (Fin 3 → ℤ)) × (Fin (p + 1) → ℤ),
      f = fun ξ => (fun k : Fin p => O ξ k,
        fun k : Fin (p + 1) => ⌊T.cTime (w ξ) k / (P.sf / 4)⌋) := ⟨_, rfl⟩
  have hinf : ℓ.D.Infinite := infinite_of_mem_nhds 0 (hG.mem_nhds hG.zero_mem)
  have hfin := ((Set.Finite.pi fun _ : Fin p => T.finite_near ℓ.center
    fun i => P.δ + P.τmax + (p * P.τmax + P.τmax) + T.radius i).prod
      (Set.Finite.pi fun _ : Fin (p + 1) => Set.finite_Icc (0 : ℤ) ⌊p * P.τmax / (P.sf / 4)⌋))
  obtain ⟨S, hS, hSf⟩ : ∃ S, S = _ ∧ Set.Finite S := ⟨_, rfl, hfin⟩
  have hmaps : MapsTo f ℓ.D S := fun ξ hξ => by
    rw [hf, hS]
    refine mem_prod.2 ⟨fun k _ => ?_, fun k _ => ?_⟩
    · have hm := hT.iterate_F_mem (hw ξ hξ) k
      have a1 : ‖ℓ.center - ℓ.pos ξ‖ ≤ P.δ := by rw [norm_sub_rev]; exact (hG.dist_lt hξ).le
      have a2 : ‖ℓ.pos ξ - (w ξ).1‖ ≤ P.τmax := by
        have e : ℓ.pos ξ - (w ξ).1 = T.back (ℓ.phase ξ) • (w ξ).2 := by
          have := (Prod.ext_iff.1 (hph ξ hξ)).1
          change ℓ.pos ξ = (w ξ).1 + T.back (ℓ.phase ξ) • (w ξ).2 at this
          rw [this, add_sub_cancel_left]
        rw [e, norm_smul, (hw ξ hξ).1, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (hs.le.trans (hle ξ hξ))]
        exact (h.hasPast hT).back_le hT hξ
      have a3 := (hposk ξ hξ k).trans (hct ξ hξ k)
      have a3' : (k : ℝ) * P.τmax ≤ p * P.τmax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.le) P.τmax_pos.le
      have a4 := (hO ξ hξ k).2.1
      have a5 := htau _ hm
      have e : ℓ.center - T.ctr (O ξ k).1 (O ξ k).2 = (ℓ.center - ℓ.pos ξ) + (ℓ.pos ξ - (w ξ).1) -
          ((T.F^[k] (w ξ)).1 - (w ξ).1) - T.tau1 (T.F^[k] (w ξ)) • (T.F^[k] (w ξ)).2 +
          ((T.F^[k] (w ξ)).1 + T.tau1 (T.F^[k] (w ξ)) • (T.F^[k] (w ξ)).2 -
            T.ctr (O ξ k).1 (O ξ k).2) := by abel
      change ‖ℓ.center - T.ctr (O ξ k).1 (O ξ k).2‖ ≤ _
      rw [e]
      have b1 := norm_add_le (ℓ.center - ℓ.pos ξ) (ℓ.pos ξ - (w ξ).1)
      have b2 := norm_sub_le ((ℓ.center - ℓ.pos ξ) + (ℓ.pos ξ - (w ξ).1))
        ((T.F^[k] (w ξ)).1 - (w ξ).1)
      have b3 := norm_sub_le ((ℓ.center - ℓ.pos ξ) + (ℓ.pos ξ - (w ξ).1) -
        ((T.F^[k] (w ξ)).1 - (w ξ).1)) (T.tau1 (T.F^[k] (w ξ)) • (T.F^[k] (w ξ)).2)
      rw [norm_smul, hm.1, mul_one, Real.norm_eq_abs, abs_of_nonneg (T.tau1_nonneg _)] at b3
      refine (norm_add_le _ _).trans ?_
      rw [a4]
      linarith
    · have a1 := T.cTime_nonneg (w ξ) k
      have a2 := hct ξ hξ k
      have a3 : ((k : ℕ) : ℝ) * P.τmax ≤ p * P.τmax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 k.2) P.τmax_pos.le
      exact ⟨Int.floor_nonneg.2 (by positivity), Int.floor_le_floor (by gcongr; linarith)⟩
  obtain ⟨ξ, hξ, ξ', hξ', hne, hff⟩ := hinf.exists_ne_map_eq_of_mapsTo hmaps hSf
  rw [hf] at hff
  obtain ⟨f1, f2⟩ := Prod.mk.inj hff
  have hOO : ∀ k < p, O ξ k = O ξ' k := fun k hk => congrFun f1 ⟨k, hk⟩
  have hcc : ∀ k ≤ p, |T.cTime (w ξ) k - T.cTime (w ξ') k| < P.sf / 4 := fun k hk => by
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun f2 ⟨k, by omega⟩)
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < P.sf / 4),
      div_lt_one (by linarith)] at this
    exact this
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
  have hc1 := hT.le_tau1 (hT.iterate_F_mem (hw ξ hξ) j)
  have hc1' := hT.le_tau1 (hT.iterate_F_mem (hw ξ' hξ') j)
  have hc0 := T.cTime_nonneg (w ξ) j
  have hc2 := hT.le_tau1 (hT.iterate_F_mem (hw ξ hξ) (j + 1))
  have hc2' := hT.le_tau1 (hT.iterate_F_mem (hw ξ' hξ') (j + 1))
  have e1 : T.cTime (w ξ) (j + 1) = T.cTime (w ξ) j + T.tau1 (T.F^[j] (w ξ)) := rfl
  have e2 : T.cTime (w ξ) (j + 1 + 1) = T.cTime (w ξ) (j + 1) + T.tau1 (T.F^[j + 1] (w ξ)) := rfl
  have e2' : T.cTime (w ξ') (j + 1 + 1) = T.cTime (w ξ') (j + 1) + T.tau1 (T.F^[j + 1] (w ξ')) :=
      rfl
  obtain ⟨η1, η2⟩ := abs_lt.1 (hcc (j + 1) le_rfl)
  have n1 := hT.not_colBy (hw ξ hξ) (by linarith : P.sf < P.τmin)
  have n1' := hT.not_colBy (hw ξ' hξ') (by linarith : P.sf < P.τmin)
  have hit := hT.sameItinN (hw ξ hξ) (hw ξ' hξ') (n := j + 1)
      (S := T.cTime (w ξ) (j + 1) - P.sf / 2)
    hs.le hs.le n1 n1'
    (fun k hk => ⟨(O ξ k).1, (O ξ k).2, hO ξ hξ k, by rw [hOO k hk]; exact hO ξ' hξ' k⟩)
    (fun k _ hk => by rw [sub_sub_sub_cancel_right]; linarith [hcc k hk])
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have a1 := hit.1.flow_eq.2
  have a2 := hit.2.1.flow_eq.2
  rw [iterate_F_flow0 hs.le n1 (hT.hasCol (hw ξ hξ)), hFp ξ hξ,
    cTime_flow0 hs.le n1 (hT.hasCol (hw ξ hξ))] at a1
  rw [iterate_F_flow0 hs.le n1' (hT.hasCol (hw ξ' hξ')), hFp ξ' hξ',
    cTime_flow0 hs.le n1' (hT.hasCol (hw ξ' hξ'))] at a2
  have hfm := (SameItin.itinChain (sameItin_iff.2 ⟨_, hit⟩)).fm_le (hw ξ hξ).1 (hw ξ' hξ').1
  rw [a1, a2] at hfm
  obtain ⟨t, ht⟩ : ∃ t, t = T.cTime (w ξ) (j + 1) - P.sf / 2 - (T.cTime (w ξ') (j + 1) - P.sf) :=
    ⟨_, rfl⟩
  have ht' : T.cTime (w ξ) (j + 1) - P.sf / 2 - (T.cTime (w ξ) (j + 1) - P.sf) = P.sf / 2 := by ring
  rw [ht', ← ht, fm_flow0] at hfm
  obtain ⟨q, hq⟩ : ∃ q, q = w ξ := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q, q = w ξ' := ⟨_, rfl⟩
  have u1 := (hw ξ hξ).1
  have u2 := (hw ξ' hξ').1
  have hvel : 0 < ‖(w ξ').2 - (w ξ).2‖ := by
    have v1 : (w ξ).2 = ℓ.vel ξ := (Prod.ext_iff.1 (hph ξ hξ)).2.symm
    have v2 : (w ξ').2 = ℓ.vel ξ' := (Prod.ext_iff.1 (hph ξ' hξ')).2.symm
    rw [v1, v2]
    refine lt_of_lt_of_le ?_ (hG.C2bound P.a_pos hξ' hξ).1.1
    exact mul_pos (inv_pos.2 (StdGraph.Cab_pos _ _)) (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))
  rw [← hq, ← hq'] at hfm hvel
  rw [← hq] at u1
  rw [← hq'] at u2
  have e3 : fm (flow0 (P.sf / 2) q) (flow0 t q') = fm q q' + P.sf / 2 * ‖q'.2 - q.2‖ ^ 2 +
      (t - P.sf / 2) * (‖q'.2 - q.2‖ ^ 2 / 2) := by
    have e4 : ‖q'.2 - q.2‖ ^ 2 / 2 = ⟪q'.2, q'.2 - q.2⟫ := by
      rw [@norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, u1, u2]; ring
    rw [e4, ← fm_flow0]
    simp only [fm, flow0]
    rw [← real_inner_smul_left, ← inner_add_left]
    congr 1
    module
  rw [e3] at hfm
  have hsq : 0 < ‖q'.2 - q.2‖ ^ 2 := by positivity
  nlinarith

/-! ## Ancestors -/

/-- If `ℓ̂` is an ancestor of `ℓ`, `N` collisions before, then the points of `ℓ` are followed back
to `ℓ̂` by exactly `N` collisions. -/
theorem IsAncestor.chain (hT : T.Adm P) {N : ℕ} (h₀ : T.IsPair P ℓ₀) (hℓ : T.IsPair P ℓ)
    (h : T.IsAncestor P N ℓ₀ ℓ) : ∃ Y : E2 → E2, T.BackTo P N Y ℓ₀ ℓ := by
  obtain ⟨s, hd, hor⟩ := h
  obtain ⟨-, n, Y, hY, hph⟩ := hd.chain hT (h₀.hasPast hT) hℓ.std.isGen
  have hΩ : ∀ ξ ∈ ℓ₀.D, ℓ₀.phase ξ ∈ T.Omega := fun ξ hξ => by
    obtain ⟨w, hw, -, e, hn, hle⟩ := (h₀.hasPast hT).base hξ
    rw [e]
    exact flow0_mem_Omega (M_subset_Omega (MPos_subset_M hw)) (P.sf_pos.le.trans hle) hn
  have hN : ∀ ζ ∈ ℓ.D, T.xf P.sf ℓ.toStdGraph ζ =
      (T.Fb P.sf)^[N] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) := fun ζ hζ => by
    obtain ⟨ξ, hξ, e1, e2⟩ := hor ζ hζ
    have := ℓ₀.phase_injective (hT.flow_inj (hΩ ξ hξ) (hΩ _ (hY ζ hζ).1) hd.time_nonneg
      (e1.symm.trans (hph ζ hζ)))
    rw [← this, e2]
  obtain rfl : n = N := by
    rcases lt_trichotomy n N with hlt | heq | hgt
    · refine (hℓ.not_periodic hT (p := N - n) (by omega) fun ζ hζ => ?_).elim
      conv_lhs => rw [(hY ζ hζ).2.1]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hN ζ hζ]
    · exact heq
    · refine (hℓ.not_periodic hT (p := n - N) (by omega) fun ζ hζ => ?_).elim
      conv_lhs => rw [hN ζ hζ]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, (hY ζ hζ).2.1]
  exact ⟨Y, hY⟩

/-- The point of the ancestor is unique. -/
lemma IsPair.eq_of_iterate (hT : T.Adm P) (h : T.IsPair P ℓ) {ξ ξ' : E2} (hξ : ξ ∈ ℓ.D)
    (hξ' : ξ' ∈ ℓ.D) {k : ℕ} (he : (T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ) =
      (T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ')) :
    T.xf P.sf ℓ.toStdGraph ξ = T.xf P.sf ℓ.toStdGraph ξ' := by
  obtain ⟨w, hw, e, -⟩ := (h.hasPast hT).base hξ
  obtain ⟨w', hw', e', -⟩ := (h.hasPast hT).base hξ'
  rw [e, e'] at he ⊢
  rw [hT.iterate_Fb_inj hw hw' he]

end Table

end Billiard3D
