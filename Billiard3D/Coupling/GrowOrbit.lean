module

public import Billiard3D.Coupling.ChildrenDisjoint
public import Billiard3D.Coupling.DiscCollisionCore

/-!
# Orbits on `Σ_♭` (auxiliary results for Paper `lem:grow`)

The points of `ℓ^♭` are `Φ_{s_♭}(w)`, with `w` a state just after a collision. On such points `𝓕_♭`
is injective, the collision times and the previous momentum are Lipschitz functions of the orbit on
`Σ_♭`, and two orbits that stay close have the same itinerary.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-! ## The flow is injective -/

lemma Settled.exists_nCol (n : ℕ) : ∀ (t : ℝ) (x : E3 × E3), x ∈ T.Omega → 0 ≤ t →
    T.Settled n t x → ∃ m, T.NCol x t m := by
  have zero : ∀ (t : ℝ) (x : E3 × E3), 0 ≤ t → ¬ T.ColBy x t → T.NCol x t 0 := fun t x ht h =>
    ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ht, by simpa [cTime] using h⟩
  induction n with
  | zero => exact fun t x _ ht h => ⟨0, zero t x ht h⟩
  | succ n ih =>
    intro t x hx ht h
    by_cases hc : T.ColBy x t
    · obtain ⟨m, h1, h2, h3⟩ := ih _ (T.F x) (post_mem_Omega hc.1 hx.2.1) (sub_nonneg.2 hc.2) (h hc)
      refine ⟨m + 1, fun k hk => ?_, by rw [cTime_succ']; linarith, ?_⟩
      · cases k with
        | zero => exact hc.1
        | succ k => exact h1 k (by omega)
      · rw [cTime_succ', ← sub_sub]; exact h3
    · exact ⟨0, zero t x ht hc⟩

lemma Adm.exists_nCol (hT : T.Adm P) {x : E3 × E3} (hx : x ∈ T.Omega) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m, T.NCol x t m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / P.τmin)
  exact Settled.exists_nCol n t x hx ht
    (hT.const.gapBound.settled hx.2.1 ((div_lt_iff₀ P.τmin_pos).1 hn))

/-- The state just before a collision is determined by the state just after it. -/
lemma incoming_eq {x y : E3 × E3} (hx : T.HasCol x) (hy : T.HasCol y) (h : T.F x = T.F y) :
    flow0 (T.tau1 x) x = flow0 (T.tau1 y) y := by
  have k := star_F hx
  rw [h, star_F hy] at k
  obtain ⟨k1, k2⟩ := Prod.mk.inj k
  exact Prod.ext k1.symm (neg_injective k2).symm

lemma Adm.eq_of_iterate (hT : T.Adm P) (n : ℕ) : ∀ (m : ℕ) (x y : E3 × E3), x ∈ T.Omega →
    y ∈ T.Omega → T.F^[n] x = T.F^[m] y → T.cTime x n = T.cTime y m → x = y := by
  have hc : ∀ x ∈ T.Omega, T.HasCol x := fun x hx => (hT.const.flight x hx).1
  have hmem : ∀ x ∈ T.Omega, ∀ k, T.F^[k + 1] x ∈ T.MPos := fun x hx k =>
    hT.iterate_F_mem (post_mem_MPos (hc x hx) hx.2.1) k
  have hpos : ∀ x ∈ T.Omega, ∀ k, 0 < T.cTime x (k + 1) := fun x hx k => by
    rw [cTime_succ']; linarith [tau1_pos (hc x hx), T.cTime_nonneg (T.F x) k]
  have hom : ∀ x ∈ T.Omega, ∀ k, T.F^[k] x ∈ T.Omega := fun x hx k => by
    cases k with
    | zero => exact hx
    | succ k => exact M_subset_Omega (MPos_subset_M (hmem x hx k))
  -- the first collision of `x` is a later collision of `y`
  have key : ∀ x ∈ T.Omega, ∀ y ∈ T.Omega, ∀ m, T.F x = T.F (T.F^[m + 1] y) →
      T.tau1 x = T.cTime y (m + 1) + T.tau1 (T.F^[m + 1] y) → False := fun x hx y hy m e1 e2 => by
    have e := incoming_eq (hc x hx) (hc _ (hom y hy (m + 1))) e1
    have h1 := hpos y hy m
    have e3 : flow0 (T.cTime y (m + 1)) x = flow0 0 (T.F^[m + 1] y) := by
      refine flow0_inj (u := T.tau1 (T.F^[m + 1] y)) ?_
      rw [flow0_flow0, flow0_flow0, zero_add, ← e2, e]
    exact free_ne_col hx (fun h => by linarith [h.2, tau1_pos (hc _ (hom y hy (m + 1)))])
      (hmem y hy m) h1 le_rfl e3
  induction n with
  | zero =>
    intro m x y hx hy h1 h2
    cases m with
    | zero => exact h1
    | succ m => exact absurd h2 (hpos y hy m).ne
  | succ n ih =>
    intro m x y hx hy h1 h2
    cases m with
    | zero => exact absurd h2 (hpos x hx n).ne'
    | succ m =>
      simp only [Function.iterate_succ_apply', cTime] at h1 h2
      have e := incoming_eq (hc _ (hom x hx n)) (hc _ (hom y hy m)) h1
      cases n with
      | zero =>
        cases m with
        | zero =>
          simp only [cTime, zero_add, Function.iterate_zero, id_eq] at h2 e
          rw [h2] at e; exact flow0_inj e
        | succ m => exact (key x hx y hy m h1 (by simpa [cTime] using h2)).elim
      | succ n =>
        cases m with
        | zero => exact (key y hy x hx n h1.symm (by simpa [cTime] using h2.symm)).elim
        | succ m =>
          have e1 := hT.F_inj (hmem x hx n) (hmem y hy m) h1
          exact ih (m + 1) x y hx hy e1 (by rw [e1] at h2; exact add_right_cancel h2)

/-- `Φ_t` is injective on `Ω`, for `t ≥ 0`. -/
theorem Adm.flow_inj (hT : T.Adm P) {x y : E3 × E3} (hx : x ∈ T.Omega) (hy : y ∈ T.Omega) {t : ℝ}
    (ht : 0 ≤ t) (h : T.flow t x = T.flow t y) : x = y := by
  obtain ⟨n, hn⟩ := hT.exists_nCol hx ht
  obtain ⟨m, hm⟩ := hT.exists_nCol hy ht
  have hmem : ∀ x ∈ T.Omega, ∀ k, T.F^[k + 1] x ∈ T.MPos := fun x hx k =>
    hT.iterate_F_mem (post_mem_MPos (hT.const.flight x hx).1 hx.2.1) k
  have hpos : ∀ x ∈ T.Omega, ∀ k, 0 < T.cTime x (k + 1) := fun x hx k => by
    rw [cTime_succ']; linarith [tau1_pos (hT.const.flight x hx).1, T.cTime_nonneg (T.F x) k]
  have hom : ∀ x ∈ T.Omega, ∀ k, T.F^[k] x ∈ T.Omega := fun x hx k => by
    cases k with
    | zero => exact hx
    | succ k => exact M_subset_Omega (MPos_subset_M (hmem x hx k))
  -- the last collisions are at the same time
  have key : ∀ x ∈ T.Omega, ∀ y ∈ T.Omega, ∀ n m, T.NCol x t n → T.NCol y t m →
      T.flow t x = T.flow t y → T.cTime y m ≤ T.cTime x n := fun x hx y hy n m hn hm h => by
    by_contra hlt
    push Not at hlt
    cases m with
    | zero => exact absurd hlt (not_lt.2 (T.cTime_nonneg x n))
    | succ m =>
      rw [hn.flow_eq.2, hm.flow_eq.2] at h
      exact free_ne_col (hom x hx n) hn.2.2 (hmem y hy m) (by linarith) (by linarith [hm.2.1]) h
  have e := le_antisymm (key y hy x hx m n hm hn h.symm) (key x hx y hy n m hn hm h)
  rw [hn.flow_eq.2, hm.flow_eq.2, e] at h
  exact hT.eq_of_iterate n m x y hx hy (flow0_inj h) e

/-! ## The curvature along an orbit -/

variable (T) in
/-- `B'` is the curvature at `𝓕_♭^n x` of the front that has curvature `B` at `x ∈ Σ_♭`
(Paper `eq:B-evol`). -/
inductive CurvN (s : ℝ) (x : E3 × E3) (B : E3 →ₗ[ℝ] E3) : ℕ → (E3 →ₗ[ℝ] E3) → Prop
  | zero : CurvN s x B 0 B
  | succ {n : ℕ} {B' : E3 →ₗ[ℝ] E3} {i : Fin T.k} {z : Fin 3 → ℤ} (h : CurvN s x B n B')
      (hk : T.IsCol ((T.Fb s)^[n] x) i z (T.tau1 ((T.Fb s)^[n] x))) :
      CurvN s x B (n + 1) (Bnext s hk B')

lemma CurvN.unique {s : ℝ} {x : E3 × E3} {B B₁ : E3 →ₗ[ℝ] E3} {n : ℕ} (h : T.CurvN s x B n B₁) :
    ∀ {B₂}, T.CurvN s x B n B₂ → B₁ = B₂ := by
  induction h with
  | zero => intro B₂ h; cases h; rfl
  | succ _ hk ih =>
    intro B₂ h
    cases h with
    | succ h' hk' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (isCol_obstacle_unique hk hk')
      rw [ih h']

/-! ## Two orbits -/

/-- Two orbits with the same obstacles and close collision times have the same itinerary. -/
lemma Adm.sameItinN (hT : T.Adm P) {w w' : E3 × E3} (hw : w ∈ T.MPos) (hw' : w' ∈ T.MPos) {n : ℕ}
    {v v' S : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') (hn : ¬ T.ColBy w v) (hn' : ¬ T.ColBy w' v')
    (hobs : ∀ k < n, ∃ i z, T.IsCol (T.F^[k] w) i z (T.tau1 (T.F^[k] w)) ∧
      T.IsCol (T.F^[k] w') i z (T.tau1 (T.F^[k] w')))
    (hcl : ∀ k, 1 ≤ k → k ≤ n → |(T.cTime w k - v) - (T.cTime w' k - v')| < P.τmin) (hS : 0 ≤ S)
    (h1 : T.cTime w n - v ≤ S) (h1' : T.cTime w' n - v' ≤ S) (h2 : S < T.cTime w (n + 1) - v)
    (h2' : S < T.cTime w' (n + 1) - v') : T.SameItinN n S (flow0 v w) (flow0 v' w') := by
  have key : ∀ {w : E3 × E3} {v : ℝ}, w ∈ T.MPos → 0 ≤ v → ¬ T.ColBy w v → T.cTime w n - v ≤ S →
      S < T.cTime w (n + 1) - v → T.NCol (flow0 v w) S n := fun {w v} hw hv hn h1 h2 => by
    have k : T.NCol w (S + v) n := ⟨fun k _ => hT.hasCol (hT.iterate_F_mem hw k), by linarith,
      fun h => by have := h.2; simp only [cTime] at h2; linarith⟩
    have := k.flow0 hv hn (by linarith)
    rwa [add_sub_cancel_right] at this
  refine ⟨key hw hv hn h1 h2, key hw' hv' hn' h1' h2', fun k hk => ?_, fun k hk1 hk => ?_⟩
  · obtain ⟨i, z, a, a'⟩ := hobs k hk
    refine ⟨i, z, ?_⟩
    cases k with
    | zero => exact ⟨(isCol_tau1_flow0 hv hn (hT.hasCol hw)).2 a,
        (isCol_tau1_flow0 hv' hn' (hT.hasCol hw')).2 a'⟩
    | succ k =>
      rw [iterate_F_flow0 hv hn (hT.hasCol hw), iterate_F_flow0 hv' hn' (hT.hasCol hw')]
      exact ⟨a, a'⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have a := abs_lt.1 (hcl (j + 1) hk1 hk.le)
    have g := hT.le_tau1 (hT.iterate_F_mem hw (j + 1))
    have g' := hT.le_tau1 (hT.iterate_F_mem hw' (j + 1))
    have hτ := P.τmin_pos
    have e : T.cTime w (j + 1 + 1) = T.cTime w (j + 1) + T.tau1 (T.F^[j + 1] w) := rfl
    have e' : T.cTime w' (j + 1 + 1) = T.cTime w' (j + 1) + T.tau1 (T.F^[j + 1] w') := rfl
    rw [cTime_flow0 hv hn (hT.hasCol hw), cTime_flow0 hv' hn' (hT.hasCol hw'),
      cTime_flow0 hv hn (hT.hasCol hw), cTime_flow0 hv' hn' (hT.hasCol hw')]
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))

lemma norm_flow0_base {s : ℝ} (hs : 0 ≤ s) (w w' : E3 × E3) :
    ‖w.1 - w'.1‖ ≤ (1 + s) * ‖flow0 s w - flow0 s w'‖ ∧ ‖w.2 - w'.2‖ ≤ ‖flow0 s w - flow0 s w'‖ :=
        by
  have h2 : ‖w.2 - w'.2‖ ≤ ‖flow0 s w - flow0 s w'‖ := norm_snd_le (flow0 s w - flow0 s w')
  have h1 : ‖(flow0 s w).1 - (flow0 s w').1‖ ≤ ‖flow0 s w - flow0 s w'‖ :=
    norm_fst_le (flow0 s w - flow0 s w')
  refine ⟨?_, h2⟩
  have e : w.1 - w'.1 = ((flow0 s w).1 - (flow0 s w').1) - s • (w.2 - w'.2) := by
    simp only [flow0]; module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  nlinarith [mul_le_mul_of_nonneg_left h2 hs]

/-- The flight time is a Lipschitz function of the points of `Σ_♭` before and after the collision
(with no condition on the angle of the collision). -/
lemma Adm.tau_sub_le (hT : T.Adm P) {w w' : E3 × E3} (hw : w ∈ T.MPos) (hw' : w' ∈ T.MPos) :
    |T.tau1 w - T.tau1 w'| ≤ (1 + P.sf) * (‖flow0 P.sf w - flow0 P.sf w'‖ +
      ‖flow0 P.sf (T.F w) - flow0 P.sf (T.F w')‖) := by
  have hs := P.sf_pos.le
  have h1 := (norm_flow0_base hs w w').1
  have h2 := (norm_flow0_base hs (T.F w) (T.F w')).1
  have e : (T.F w).1 - (T.F w').1 - (w.1 - w'.1) = T.tau1 w • w.2 - T.tau1 w' • w'.2 := by
    rw [show (T.F w).1 = _ from post_fst (hT.hasCol hw),
      show (T.F w').1 = _ from post_fst (hT.hasCol hw')]
    abel
  have h3 := (abs_norm_sub_norm_le (T.tau1 w • w.2) (T.tau1 w' • w'.2))
  rw [norm_smul, norm_smul, hw.1, hw'.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (T.tau1_nonneg w), abs_of_nonneg (T.tau1_nonneg w'), ← e] at h3
  have := norm_sub_le ((T.F w).1 - (T.F w').1) (w.1 - w'.1)
  linarith

/-- The collision times of two orbits: their difference is bounded by the sum of the distances on
`Σ_♭`. -/
lemma Adm.cTime_sub_le (hT : T.Adm P) {w w' : E3 × E3} (hw : w ∈ T.MPos) (hw' : w' ∈ T.MPos)
    {d : ℕ → ℝ}
    (n : ℕ) (hd : ∀ k ≤ n, ‖(T.Fb P.sf)^[k] (flow0 P.sf w) - (T.Fb P.sf)^[k] (flow0 P.sf w')‖ ≤ d k)
        :
    |T.cTime w n - T.cTime w' n| ≤ 2 * (1 + P.sf) * ∑ k ∈ Finset.range (n + 1), d k := by
  have hs := P.sf_pos
  have key : ∀ m ≤ n, |T.cTime w m - T.cTime w' m| ≤
      2 * (1 + P.sf) * ∑ k ∈ Finset.range (m + 1), d k - (1 + P.sf) * d m := by
    intro m
    induction m with
    | zero =>
      intro h
      have := (norm_nonneg _).trans (hd 0 h)
      simp only [cTime, sub_self, abs_zero, zero_add, Finset.sum_range_one]
      nlinarith
    | succ m ih =>
      intro h
      have a := ih (by omega)
      have b := hT.tau_sub_le (hT.iterate_F_mem hw m) (hT.iterate_F_mem hw' m)
      have c1 := hd m (by omega)
      have c2 := hd (m + 1) h
      rw [hT.iterate_Fb hw, hT.iterate_Fb hw'] at c1 c2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at c2
      have b' := b.trans (mul_le_mul_of_nonneg_left (add_le_add c1 c2) (by linarith))
      rw [Finset.sum_range_succ]
      have e : T.cTime w (m + 1) - T.cTime w' (m + 1) = (T.cTime w m - T.cTime w' m) +
          (T.tau1 (T.F^[m] w) - T.tau1 (T.F^[m] w')) := by simp only [cTime]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add a b').trans (le_of_eq ?_))
      ring
  have h0 := (norm_nonneg _).trans (hd n le_rfl)
  have := key n le_rfl
  nlinarith

/-- The momentum before a collision is a Lipschitz function of the point of `Σ_♭` after it. -/
lemma exists_mom_lipschitz (T : Table) (c : TableConst) : ∃ C d₀, 1 ≤ C ∧ 0 < d₀ ∧
    ∀ P : Params, P.toTableConst = c → T.Adm P → ∀ w ∈ T.MPos, ∀ w' ∈ T.MPos,
      ‖flow0 P.sf (T.F w) - flow0 P.sf (T.F w')‖ ≤ d₀ →
      ‖w.2 - w'.2‖ ≤ C * ‖flow0 P.sf (T.F w) - flow0 P.sf (T.F w')‖ := by
  obtain ⟨m, hm, hr⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hs := c.sf_pos
  have hτ := c.τmin_pos
  refine ⟨3 + 4 * (m⁻¹ * (1 + c.sf)), c.τmin / (2 * (1 + c.sf)),
    by linarith [(by positivity : 0 < m⁻¹ * (1 + c.sf))], by positivity, ?_⟩
  rintro P rfl hT w hw w' hw' hd
  obtain ⟨a1, a2⟩ := norm_flow0_base hs.le (T.F w) (T.F w')
  obtain ⟨e, he⟩ : ∃ e, e = ‖flow0 P.sf (T.F w) - flow0 P.sf (T.F w')‖ := ⟨_, rfl⟩
  rw [← he] at hd a1 a2 ⊢
  obtain ⟨hp, i, z, hi, -⟩ := F_mem_MPos (MPos_subset_M hw) (hT.hasCol hw)
  obtain ⟨hp', j, v, hj, -⟩ := F_mem_MPos (MPos_subset_M hw') (hT.hasCol hw')
  have hlt : ‖(T.F w).1 - (T.F w').1‖ < P.τmin := by
    refine a1.trans_lt ?_
    rw [le_div_iff₀ (by positivity)] at hd
    nlinarith
  obtain ⟨rfl, rfl⟩ : i = j ∧ z = v := by
    by_contra hne
    have h1 := hT.const.sep.far hi (j := j) (w := v) fun h => hne (Prod.mk.inj h)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (T.F w).1 (T.F w').1 (T.ctr j v)
    linarith
  -- the momentum before the collision is the reflection of the momentum after it
  have refl : ∀ {w : E3 × E3}, w ∈ T.MPos → w.2 = (T.F w).2 -
      (2 * ⟪(T.F w).2, T.nrm (T.F w).1⟫) • T.nrm (T.F w).1 := fun {w} hw => by
    have := (Prod.ext_iff.1 (star_F (hT.hasCol hw))).2
    simp only [star] at this
    rw [← neg_sub, this, neg_neg]
  have hn := norm_nrm hi
  have hn' := norm_nrm hj
  have hnn : ‖T.nrm (T.F w).1 - T.nrm (T.F w').1‖ ≤ m⁻¹ * (1 + P.sf) * e := by
    rw [nrm_eq hi, nrm_eq hj, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (T.radius_pos i)), mul_assoc]
    exact mul_le_mul (inv_anti₀ hm (hr i (Finset.mem_univ i))) a1 (norm_nonneg _) (by positivity)
  obtain ⟨n, hne⟩ : ∃ n, n = T.nrm (T.F w).1 := ⟨_, rfl⟩
  obtain ⟨n', hne'⟩ : ∃ n, n = T.nrm (T.F w').1 := ⟨_, rfl⟩
  obtain ⟨p, hpe⟩ : ∃ p, p = (T.F w).2 := ⟨_, rfl⟩
  obtain ⟨p', hpe'⟩ : ∃ p, p = (T.F w').2 := ⟨_, rfl⟩
  rw [refl hw, refl hw', ← hne, ← hne', ← hpe, ← hpe']
  rw [← hne] at hn hnn
  rw [← hne'] at hn' hnn
  rw [← hpe] at a2 hp
  rw [← hpe'] at a2 hp'
  have e1 : p - (2 * ⟪p, n⟫) • n - (p' - (2 * ⟪p', n'⟫) • n') = (p - p') -
      ((2 * ⟪p - p', n⟫) • n + ((2 * ⟪p', n - n'⟫) • n + (2 * ⟪p', n'⟫) • (n - n'))) := by
    rw [inner_sub_left, inner_sub_right]; module
  have b1 : ‖(2 * ⟪p - p', n⟫) • n‖ ≤ 2 * e := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm (p - p') n
    rw [hn, mul_one] at this
    linarith
  have b2 : ‖(2 * ⟪p', n - n'⟫) • n‖ ≤ 2 * (m⁻¹ * (1 + P.sf) * e) := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm p' (n - n')
    rw [hp', one_mul] at this
    linarith
  have b3 : ‖(2 * ⟪p', n'⟫) • (n - n')‖ ≤ 2 * (m⁻¹ * (1 + P.sf) * e) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm p' n'
    rw [hp', hn', one_mul] at this
    nlinarith [norm_nonneg (n - n'), abs_nonneg ⟪p', n'⟫]
  rw [e1]
  have k1 := norm_sub_le (p - p')
    ((2 * ⟪p - p', n⟫) • n + ((2 * ⟪p', n - n'⟫) • n + (2 * ⟪p', n'⟫) • (n - n')))
  have k2 := norm_add_le ((2 * ⟪p - p', n⟫) • n) ((2 * ⟪p', n - n'⟫) • n + (2 * ⟪p', n'⟫) •
      (n - n'))
  have k3 := norm_add_le ((2 * ⟪p', n - n'⟫) • n) ((2 * ⟪p', n'⟫) • (n - n'))
  linarith

/-- The next collision of `Φ_u x`, `|u| ≤ s_♭/2`, is that of `x ∈ Σ_♭`. -/
lemma Adm.isCol_flow0 (hT : T.Adm P) {w : E3 × E3} (hw : w ∈ T.MPos) {u : ℝ} (hu : |u| ≤ P.sf / 2)
    {i : Fin T.k} {z : Fin 3 → ℤ} (h : T.IsCol (flow0 P.sf w) i z (T.tau1 (flow0 P.sf w))) :
    ∃ hk : T.IsCol (flow0 u (flow0 P.sf w)) i z (T.tau1 (flow0 u (flow0 P.sf w))),
      (hit hk).normal = (hit h).normal := by
  have hs := P.sf_pos
  have h4 := P.four_sf
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hc := hT.hasCol hw
  have n1 := hT.not_colBy hw (by linarith : P.sf < P.τmin)
  have n2 := hT.not_colBy hw (by linarith : P.sf + u < P.τmin)
  have p2 : 0 ≤ P.sf + u := by linarith
  have e : flow0 u (flow0 P.sf w) = flow0 (P.sf + u) w := flow0_flow0 ..
  have hk : T.IsCol (flow0 u (flow0 P.sf w)) i z (T.tau1 (flow0 u (flow0 P.sf w))) := by
    rw [e, isCol_tau1_flow0 p2 n2 hc]
    exact (isCol_tau1_flow0 hs.le n1 hc).1 h
  refine ⟨hk, ?_⟩
  have t1 : T.tau1 (flow0 u (flow0 P.sf w)) = T.tau1 w - (P.sf + u) := by
    rw [e, tau1_flow0 p2 n2 hc]
  have t2 := tau1_flow0 hs.le n1 hc
  simp only [Hit.normal, Hit.point, hit_τ]
  rw [t1, t2]
  congr 2
  simp only [flow0]
  module

end Table

end Billiard3D
