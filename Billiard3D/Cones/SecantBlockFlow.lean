module

public import Billiard3D.Cones.SecantBlock
public import Billiard3D.Setting.MildTangency

/-!
# The local cone condition along the billiard flow (Paper, §3.3 `cor:secant-block`, `lem:separation`)

`SecantBlock.lean` proves Paper `cor:secant-block` for an abstract chain of steps `SChain`, with
hypotheses on the steps. Here these hypotheses are proved for the billiard flow of a table with
finite horizon.

* `Table.SameItinN n`: `Table.SameItin` with the number `n` of collisions in `(0,t]` made explicit.
* `Table.SameItinN.step`: the time `t₁ = max {T₁, T₁'}` cuts off the first collision.
* `Table.SameItinN.exists_sChain`: the partition `0 = t₀ < … < t_n = t` of the paper's proof, with
  `t_k = max {T_k, T_k'}` for `1 ≤ k < n`: exactly one collision of each orbit in each step and no
  free step at the end. Steps last at most `2 τmax`; the last lag is `t - (T_n + T_n')/2`.
* `Table.trail_le_of_mild_tangency`: at most `M` steps follow the last good collision.
* `Table.secant_block_flow_of`: the proposition, for given constants `τmax, κ, c₀, M`.
* `Table.secant_block_flow`: the proposition, with constants depending only on the table.
* `Table.separation_pair`, `Table.separation`: Paper `lem:separation`.

## Conventions

The paper writes `[0,t)` and `[δ₀,t)` for the intervals of the collision times. With the convention that
the state at a collision time is the outgoing one (Paper, §2, and `Flow.lean`) the intervals are
`(0,t]` (in `Table.SameItin`) and `(δ₀,t]` (in `Table.NoColAfter`).
-/

@[expose] public section

open Metric RealInnerProductSpace

noncomputable section

namespace Billiard3D

/-- The last lag of a chain does not depend on the steps before the last one. -/
lemma Step.lastLag_cons (e : Step) {l : List Step} (hl : l ≠ []) :
    Step.lastLag (e :: l) = Step.lastLag l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => rfl

namespace Table

variable {T : Table}

variable (T) in
/-- `Table.SameItin` with the number `n` of collisions in `(0,t]` made explicit. -/
def SameItinN (n : ℕ) (t : ℝ) (x x' : E3 × E3) : Prop :=
  T.NCol x t n ∧ T.NCol x' t n ∧
    (∀ k < n, ∃ i z, T.IsCol (T.F^[k] x) i z (T.tau1 (T.F^[k] x)) ∧
      T.IsCol (T.F^[k] x') i z (T.tau1 (T.F^[k] x'))) ∧
    ∀ k, 1 ≤ k → k < n →
      max (T.cTime x k) (T.cTime x' k) < min (T.cTime x (k + 1)) (T.cTime x' (k + 1))

lemma sameItin_iff {t : ℝ} {x x' : E3 × E3} : T.SameItin t x x' ↔ ∃ n, T.SameItinN n t x x' :=
  Iff.rfl

variable (T) in
/-- No collision of the orbit of `x` happens in `(δ₀, t]` (`cTime x (k+1)` is the time of the
`(k+1)`-th collision). This is "no collision in `[δ₀,t)`" of Paper `cor:secant-block`, in the
convention in which the state at a collision time is the outgoing one. -/
def NoColAfter (δ₀ t : ℝ) (x : E3 × E3) : Prop :=
  ∀ k, T.cTime x (k + 1) ≤ t → T.cTime x (k + 1) ≤ δ₀

variable (T) in
/-- `y` is a state just after a collision with `cos φ = ⟪p₊, n⟫ ≥ c₀`. -/
def GoodCol (c₀ : ℝ) (y : E3 × E3) : Prop :=
  ∃ i z, ‖y.1 - T.ctr i z‖ = T.radius i ∧ c₀ ≤ ⟪y.2, (T.radius i)⁻¹ • (y.1 - T.ctr i z)⟫

variable (T) in
/-- The property of `c₀ = cos φ₀` and `M` in Paper `def:mild-tangency`: among any `M + 1` consecutive
collisions at least one has `cos φ ≥ c₀`. -/
def MildTangency (c₀ : ℝ) (M : ℕ) : Prop :=
  ∀ x ∈ T.Omega, ∀ k : ℕ, ∃ j, k < j ∧ j ≤ k + M + 1 ∧ T.GoodCol c₀ (T.F^[j] x)

lemma MildTangency.mono {c₀ : ℝ} {M N : ℕ} (h : T.MildTangency c₀ M) (hMN : M ≤ N) :
    T.MildTangency c₀ N := fun x hx k => by
  obtain ⟨j, h1, h2, h3⟩ := h x hx k
  exact ⟨j, h1, by omega, h3⟩

/-! ## The first collision -/

/-- `⟪p₊, n⟫ = -⟪p, n⟫`: if the first collision of `x` is good, then `cos φ = -⟪p, n⟫ ≥ c₀`. -/
lemma GoodCol.le_cos {c₀ : ℝ} {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ}
    (hc : T.IsCol x i z (T.tau1 x)) (h : T.GoodCol c₀ (T.F x)) :
    c₀ ≤ -⟪x.2, (hit hc).normal⟫ := by
  obtain ⟨j, w, hs, hg⟩ := h
  have hx : T.HasCol x := ⟨_, i, z, hc⟩
  change ‖(T.post x).1 - _‖ = _ at hs
  change _ ≤ ⟪(T.post x).2, _ • ((T.post x).1 - _)⟫ at hg
  rw [post_fst hx] at hs hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique hc.2.1 hs)
  have hn := (hit hc).norm_normal (T.radius_pos _)
  have e2 : (T.post x).2 = x.2 - (2 * ⟪x.2, (hit hc).normal⟫) • (hit hc).normal := by
    rw [post_eq hc]; rfl
  have en : (T.radius _)⁻¹ • (x.1 + T.tau1 x • x.2 - T.ctr _ _) = (hit hc).normal := rfl
  rw [en, e2, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at hg
  linarith

/-- The state at a time `s` between the first and the second collision. -/
lemma hit_state_eq {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ}
    (hc : T.IsCol x i z (T.tau1 x)) (s : ℝ) :
    (hit hc).state s = flow0 (s - T.tau1 x) (T.F x) := by
  rw [F, post_eq hc]
  simp [Hit.state, flow0]

/-- If both orbits have at least two collisions, the time `s = max {T₁, T₁'}` separates the first
collisions from the others: after it the two orbits have the same itinerary, with one collision
less. -/
lemma SameItinN.step {n : ℕ} {t : ℝ} {x x' : E3 × E3} (h : T.SameItinN (n + 2) t x x')
    {i : Fin T.k} {z : Fin 3 → ℤ} (hc : T.IsCol x i z (T.tau1 x))
    (hc' : T.IsCol x' i z (T.tau1 x')) {s : ℝ} (hs : s = max (T.tau1 x) (T.tau1 x')) :
    (¬ T.ColBy (T.F x) (s - T.tau1 x) ∧ ¬ T.ColBy (T.F x') (s - T.tau1 x')) ∧
    T.SameItinN (n + 1) (t - s) ((hit hc).state s) ((hit hc').state s) ∧
    T.flow t x = T.flow (t - s) ((hit hc).state s) ∧
    T.flow t x' = T.flow (t - s) ((hit hc').state s) := by
  obtain ⟨hx, hx', hobs, hint⟩ := h
  obtain ⟨hcb, hw⟩ := hx.step
  obtain ⟨hcb', hw'⟩ := hx'.step
  have hsτ : T.tau1 x ≤ s := hs ▸ le_max_left _ _
  have hsτ' : T.tau1 x' ≤ s := hs ▸ le_max_right _ _
  have hst : s ≤ t := by rw [hs]; exact max_le hcb.2 hcb'.2
  have hs0 : 0 ≤ s := (T.tau1_nonneg x).trans hsτ
  have hno : ¬ T.ColBy (T.F x) (s - T.tau1 x) ∧ ¬ T.ColBy (T.F x') (s - T.tau1 x') := by
    have hi := hint 1 le_rfl (by omega)
    have c1 : T.cTime x 1 = T.tau1 x := by simp [cTime]
    have c1' : T.cTime x' 1 = T.tau1 x' := by simp [cTime]
    have c2 : T.cTime x (1 + 1) = T.tau1 x + T.tau1 (T.F x) := by simp [cTime]
    have c2' : T.cTime x' (1 + 1) = T.tau1 x' + T.tau1 (T.F x') := by simp [cTime]
    rw [c1, c1', c2, c2', ← hs] at hi
    obtain ⟨hi1, hi2⟩ := lt_min_iff.1 hi
    exact ⟨fun hcc => by have := hcc.2; linarith, fun hcc => by have := hcc.2; linarith⟩
  have hu : 0 ≤ s - T.tau1 x := sub_nonneg.2 hsτ
  have hu' : 0 ≤ s - T.tau1 x' := sub_nonneg.2 hsτ'
  have hW : T.HasCol (T.F x) := hw.1 0 (by omega)
  have hW' : T.HasCol (T.F x') := hw'.1 0 (by omega)
  have ey : T.flow s x = flow0 (s - T.tau1 x) (T.F x) :=
    (flow_of_colBy (n := 0) ⟨hcb.1, hsτ⟩ hno.1).trans (flow_eq_flow0 hno.1)
  have ey' : T.flow s x' = flow0 (s - T.tau1 x') (T.F x') :=
    (flow_of_colBy (n := 0) ⟨hcb'.1, hsτ'⟩ hno.2).trans (flow_eq_flow0 hno.2)
  rw [hit_state_eq hc, hit_state_eq hc']
  refine ⟨hno, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := hw.flow0 hu hno.1 (by linarith)
    rwa [sub_sub_sub_cancel_right] at this
  · have := hw'.flow0 hu' hno.2 (by linarith)
    rwa [sub_sub_sub_cancel_right] at this
  · intro k hk
    cases k with
    | zero =>
      obtain ⟨j, w, a, a'⟩ := hobs 1 (by omega)
      exact ⟨j, w, (isCol_tau1_flow0 hu hno.1 hW).2 a, (isCol_tau1_flow0 hu' hno.2 hW').2 a'⟩
    | succ k =>
      obtain ⟨j, w, a, a'⟩ := hobs (k + 1 + 1) (by omega)
      refine ⟨j, w, ?_, ?_⟩
      · rw [iterate_F_flow0 hu hno.1 hW]
        exact a
      · rw [iterate_F_flow0 hu' hno.2 hW']
        exact a'
  · intro k hk1 hkn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hi := hint (j + 1 + 1) (by omega) (by omega)
    rw [cTime_succ' x (j + 1), cTime_succ' x' (j + 1), cTime_succ' x (j + 1 + 1),
      cTime_succ' x' (j + 1 + 1)] at hi
    rw [cTime_flow0 hu hno.1 hW, cTime_flow0 hu' hno.2 hW', cTime_flow0 hu hno.1 hW,
      cTime_flow0 hu' hno.2 hW']
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hi
    obtain ⟨h11, h12⟩ := max_lt_iff.1 h1
    obtain ⟨h21, h22⟩ := max_lt_iff.1 h2
    exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
  · have := flow_add (t := s) (s := t - s) (x := x) hs0 (by linarith)
      ⟨n + 2, by rw [add_sub_cancel]; exact hx.flow_eq.1⟩
    rw [add_sub_cancel, ey] at this
    exact this
  · have := flow_add (t := s) (s := t - s) (x := x') hs0 (by linarith)
      ⟨n + 2, by rw [add_sub_cancel]; exact hx'.flow_eq.1⟩
    rw [add_sub_cancel, ey'] at this
    exact this

/-! ## The partition of the paper's proof -/

/-- The partition in the proof of Paper `cor:secant-block`, when there are `n + 1 ≥ 1` collisions:
a chain of `n + 1` collision steps, one for each collision (`t_k = max {T_k, T_k'}` for `k ≤ n`,
`t_{n+1} = t`). Each step lasts at most `2 τmax`, the curvatures are at least `κ`, the last lag is
`t - (T_{n+1} + T_{n+1}')/2`, and the `k`-th step is good if the `k`-th collision of `x` is. -/
theorem SameItinN.exists_sChain {τmax κ : ℝ}
    (hτ : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax) (hκ : ∀ i, κ ≤ (T.radius i)⁻¹) (c₀ : ℝ)
    (n : ℕ) : ∀ {t : ℝ} {x x' : E3 × E3}, x ∈ T.Omega → x' ∈ T.Omega →
    T.SameItinN (n + 1) t x x' →
    ∃ l, SChain l x x' (T.flow t x) (T.flow t x') ∧ l.length = n + 1 ∧
      (∀ e ∈ l, e.dur ≤ 2 * τmax) ∧ (∀ e ∈ l, e.CurvGE κ) ∧
      Step.lastLag l = t - (T.cTime x (n + 1) + T.cTime x' (n + 1)) / 2 ∧
      ∀ (k : ℕ) (hk : k < l.length), T.GoodCol c₀ (T.F^[k + 1] x) → (l[k]).Good c₀ := by
  induction n with
  | zero =>
    intro t x x' hxΩ hxΩ' h
    obtain ⟨hx, hx', hobs, -⟩ := h
    obtain ⟨i, z, hc, hc'⟩ := hobs 0 one_pos
    change T.IsCol x i z (T.tau1 x) at hc
    change T.IsCol x' i z (T.tau1 x') at hc'
    obtain ⟨hcb, hw⟩ := hx.step
    obtain ⟨hcb', hw'⟩ := hx'.step
    have a := hw.2.2
    have a' := hw'.2.2
    simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at a a'
    have ht : t ≤ 2 * τmax := by
      obtain ⟨b1, b2⟩ := hτ _ (post_mem_Omega hcb.1 hxΩ.2.1)
      have b3 := (hτ x hxΩ).2
      have b4 : t - T.tau1 x < T.tau1 (T.F x) := by
        by_contra hle
        exact a ⟨b1, not_lt.1 hle⟩
      change T.tau1 (T.F x) ≤ τmax at b2
      linarith
    refine ⟨[Step.hit t (T.radius i)⁻¹ (hit hc).τ (hit hc').τ (-⟪x.2, (hit hc).normal⟫)
      (-⟪x'.2, (hit hc').normal⟫)], ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [flow_eq_hit_state hc hcb.2 a, flow_eq_hit_state hc' hcb'.2 a']
      exact SChain.hit _ _ (T.radius_pos i) (hit hc) (hit hc') t hcb.2 hcb'.2 (SChain.nil _ _)
    · intro e he
      rw [List.mem_singleton.1 he]
      exact ht
    · intro e he
      rw [List.mem_singleton.1 he]
      exact hκ i
    · simp [Step.lastLag, Step.lastLagFrom, Step.lag, cTime]
    · intro k hk hg
      obtain rfl : k = 0 := by simpa using hk
      exact hg.le_cos hc
  | succ n ih =>
    intro t x x' hxΩ hxΩ' h
    obtain ⟨i, z, hc, hc'⟩ := h.2.2.1 0 (by omega)
    change T.IsCol x i z (T.tau1 x) at hc
    change T.IsCol x' i z (T.tau1 x') at hc'
    obtain ⟨s, hs⟩ : ∃ s, s = max (T.tau1 x) (T.tau1 x') := ⟨_, rfl⟩
    obtain ⟨hno, hrest, e, e'⟩ := h.step hc hc' hs
    have hsτ : T.tau1 x ≤ s := hs ▸ le_max_left _ _
    have hsτ' : T.tau1 x' ≤ s := hs ▸ le_max_right _ _
    have hsm : s ≤ 2 * τmax := by
      have b1 := (hτ x hxΩ).2
      have b2 := (hτ x' hxΩ').2
      have b3 := T.tau1_nonneg x
      rw [hs]
      exact max_le (by linarith) (by linarith)
    have hu : 0 ≤ s - T.tau1 x := sub_nonneg.2 hsτ
    have hu' : 0 ≤ s - T.tau1 x' := sub_nonneg.2 hsτ'
    have hFΩ : T.F x ∈ T.Omega := post_mem_Omega ⟨_, i, z, hc⟩ hxΩ.2.1
    have hFΩ' : T.F x' ∈ T.Omega := post_mem_Omega ⟨_, i, z, hc'⟩ hxΩ'.2.1
    have hW := (hτ _ hFΩ).1
    have hW' := (hτ _ hFΩ').1
    have hyΩ : (hit hc).state s ∈ T.Omega := by
      rw [hit_state_eq hc]; exact flow0_mem_Omega hFΩ hu hno.1
    have hyΩ' : (hit hc').state s ∈ T.Omega := by
      rw [hit_state_eq hc']; exact flow0_mem_Omega hFΩ' hu' hno.2
    obtain ⟨l, hl, hlen, hdur, hcurv, hlag, hgood⟩ := ih hyΩ hyΩ' hrest
    rw [← e, ← e'] at hl
    refine ⟨_, SChain.hit _ _ (T.radius_pos i) (hit hc) (hit hc') s hsτ hsτ' hl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, hlen]
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hsm
      · exact hdur a ha
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hκ i
      · exact hcurv a ha
    · rw [Step.lastLag_cons _ (by rintro rfl; simp at hlen), hlag, hit_state_eq hc,
        hit_state_eq hc', cTime_flow0 hu hno.1 hW, cTime_flow0 hu' hno.2 hW',
        cTime_succ' x (n + 1), cTime_succ' x' (n + 1)]
      ring
    · intro k hk hg
      cases k with
      | zero => exact hg.le_cos hc
      | succ k =>
        have hk' : k < l.length := by simpa using hk
        have := hgood k hk' (by
          rw [hit_state_eq hc, iterate_F_flow0 hu hno.1 hW]
          exact hg)
        simpa using this

/-- Paper `def:mild-tangency` bounds the number of steps after the last good collision, when each
step contains exactly one collision. -/
lemma trail_le_of_mild_tangency {c₀ : ℝ} {M : ℕ} (hM : T.MildTangency c₀ M) {x : E3 × E3}
    (hx : x ∈ T.Omega) {l : List Step}
    (hgood : ∀ (k : ℕ) (hk : k < l.length), T.GoodCol c₀ (T.F^[k + 1] x) → (l[k]).Good c₀) :
    Step.trail c₀ l ≤ M := by
  refine Step.trail_le fun l₁ l₂ e hbad => ?_
  by_contra hlt
  push Not at hlt
  have hlen : l.length = l₁.length + l₂.length := by rw [e, List.length_append]
  obtain ⟨j, hj1, hj2, hj⟩ := hM x hx (l.length - (M + 1))
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : k < l.length := by omega
  refine hbad _ ?_ (hgood k hk hj)
  subst e
  rw [List.getElem_append_right (by omega)]
  exact List.getElem_mem _

/-- Two points of `Ω` with the same itinerary up to time `t` and no collision in `(δ₀,t]` are
related by an `SChain` satisfying all the hypotheses of `SChain.secant_block`. If there is no
collision the chain is a single free step, which counts in `Step.trail`: hence `1 ≤ M`. -/
theorem SameItin.exists_sChain {τmax κ c₀ : ℝ} {M : ℕ}
    (hτ : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax) (hκ : ∀ i, κ ≤ (T.radius i)⁻¹)
    (hM : T.MildTangency c₀ M) (hM1 : 1 ≤ M) {t δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) {x x' : E3 × E3}
    (hx : x ∈ T.Omega) (hx' : x' ∈ T.Omega) (h : T.SameItin t x x')
    (hδ : T.NoColAfter δ₀ t x) (hδ' : T.NoColAfter δ₀ t x') :
    ∃ l, SChain l x x' (T.flow t x) (T.flow t x') ∧
      (∀ e ∈ l, e.dur ≤ 2 * τmax) ∧ (∀ e ∈ l, e.CurvGE κ) ∧
      Step.trail c₀ l ≤ M ∧ t - δ₀ ≤ Step.lastLag l := by
  obtain ⟨n, h⟩ := sameItin_iff.1 h
  cases n with
  | zero =>
    have e := h.1.flow_eq.2
    have e' := h.2.1.flow_eq.2
    have ht : 0 ≤ t := h.1.2.1
    have a := h.1.2.2
    simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at e e' a
    obtain ⟨b1, b2⟩ := hτ x hx
    have b3 : t < T.tau1 x := by
      by_contra hle
      exact a ⟨b1, not_lt.1 hle⟩
    refine ⟨[Step.free t], ?_, ?_, ?_, ?_, ?_⟩
    · rw [e, e']
      exact SChain.free t ht (SChain.nil _ _)
    · intro a ha
      rw [List.mem_singleton.1 ha]
      show t ≤ _
      linarith
    · intro a ha
      rw [List.mem_singleton.1 ha]
      trivial
    · exact (Step.trail_concat_free c₀ t []).trans_le hM1
    · show t - δ₀ ≤ t
      linarith
  | succ n =>
    obtain ⟨l, hl, -, hdur, hcurv, hlag, hgood⟩ := h.exists_sChain hτ hκ c₀ n hx hx'
    refine ⟨l, hl, hdur, hcurv, trail_le_of_mild_tangency hM hx hgood, ?_⟩
    have h1 := hδ n h.1.2.1
    have h2 := hδ' n h.2.1.2.1
    rw [hlag]
    linarith

/-! ## The proposition for the flow -/

/-- Paper `cor:secant-block` for the billiard flow, for given constants: `τmax` bounds the first
collision time on `Ω`, `κ ≥ 0` the curvatures from below, `c₀ = cos φ₀` and `M ≥ 1` are as in
Paper `def:mild-tangency`. See `Table.secant_block_flow`. -/
theorem secant_block_flow_of {τmax κ c₀ : ℝ} {M : ℕ} (hτ0 : 0 ≤ τmax)
    (hτ : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax) (hκ0 : 0 ≤ κ)
    (hκ : ∀ i, κ ≤ (T.radius i)⁻¹) (hc₀ : 0 ≤ c₀) (hM : T.MildTangency c₀ M) (hM1 : 1 ≤ M)
    {W : Set (E3 × E3)} (hWΩ : W ⊆ T.Omega) {a b t δ₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : LocalCone a b W) (hδ₀ : 0 ≤ δ₀) (hitin : ∀ x ∈ W, ∀ x' ∈ W, T.SameItin t x x')
    (hδ : ∀ x ∈ W, T.NoColAfter δ₀ t x) :
    LocalCone ((1 + 2 * τmax)⁻¹ ^ M * min ((1 + 2 * τmax)⁻¹ * min (κ / 2 * c₀) (1 / 4)) a)
      (3 / 4 * (t - δ₀)) (T.flow t '' W) :=
  secant_block hτ0 hκ0 hc₀ ha hb hW (fun _ hx => (hWΩ hx).2.1) fun _ hx _ hx' =>
    (hitin _ hx _ hx').exists_sChain hτ hκ hM hM1 hδ₀ (hWΩ hx) (hWΩ hx') (hδ _ hx) (hδ _ hx')

/-- **Paper `cor:secant-block` (last claim)** If the points of `W` have at least `M + 1` collisions up to
time `t`, the first cone parameter at time `t` is `χ^M a₀`, whatever `a > 0` is. (The paper has
`a ≥ 0`; only `a > 0` is used.) -/
theorem secant_block_flow_good {τmax κ c₀ : ℝ} {M : ℕ} (hτ0 : 0 < τmax)
    (hτ : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax) (hκ0 : 0 ≤ κ)
    (hκ : ∀ i, κ ≤ (T.radius i)⁻¹) (hc₀ : 0 ≤ c₀) (hM : T.MildTangency c₀ M)
    {W : Set (E3 × E3)} (hWΩ : W ⊆ T.Omega) {a b t δ₀ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hW : LocalCone a b W) (hitin : ∀ x ∈ W, ∀ x' ∈ W, ∃ n, M ≤ n ∧ T.SameItinN (n + 1) t x x')
    (hδ : ∀ x ∈ W, T.NoColAfter δ₀ t x) :
    LocalCone ((1 + 2 * τmax)⁻¹ ^ M * ((1 + 2 * τmax)⁻¹ * min (κ / 2 * c₀) (1 / 4)))
      (3 / 4 * (t - δ₀)) (T.flow t '' W) := by
  have key : ∀ x ∈ W, ∀ x' ∈ W, |fl (T.flow t x) (T.flow t x')| ≤ fm (T.flow t x) (T.flow t x') ∧
      (1 + 2 * τmax)⁻¹ ^ M * ((1 + 2 * τmax)⁻¹ * min (κ / 2 * c₀) (1 / 4))
          * ‖(T.flow t x').1 - (T.flow t x).1‖ ^ 2
        + 3 / 4 * (t - δ₀) * ‖(T.flow t x').2 - (T.flow t x).2‖ ^ 2 ≤
        fm (T.flow t x) (T.flow t x') := by
    intro x hx x' hx'
    obtain ⟨n, hn, h⟩ := hitin x hx x' hx'
    obtain ⟨l, hl, hlen, hdur, hcurv, hlag, hgood⟩ :=
      h.exists_sChain hτ hκ c₀ n (hWΩ hx) (hWΩ hx')
    have hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x' := by
      have := hW.2 x hx x' hx'
      nlinarith [mul_nonneg hb (sq_nonneg ‖x'.2 - x.2‖)]
    refine hl.secant_block_good hτ0 hκ0 hc₀ (hWΩ hx).2.1 (hWΩ hx').2.1 (hW.1 x hx x' hx') ha hcone
      hdur hcurv (trail_le_of_mild_tangency hM (hWΩ hx) hgood) ?_ ?_
    · have h1 := hδ x hx n h.1.2.1
      have h2 := hδ x' hx' n h.2.1.2.1
      rw [hlag]
      linarith
    · obtain ⟨j, hj1, hj2, hj⟩ := hM x (hWΩ hx) 0
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact ⟨_, List.getElem_mem (by omega : k < l.length), hgood k (by omega) hj⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact (key x hx x' hx').1
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact (key x hx x' hx').2

/-- **Paper `cor:secant-block`** For a table with finite horizon there are constants
* `τmax ≥ 0`, which bounds the time of the first collision of every point of `Ω`;
* `κ > 0`, which bounds from below the curvatures of the obstacles;
* `c₀ = cos φ₀ ∈ (0,1)` and `M ≥ 1` as in Paper `def:mild-tangency`,

such that, with `χ = (1 + 2 τmax)⁻¹` and `a₀ = χ min {κ c₀/2, 1/4}`: if `W ⊂ Ω` satisfies the local
cone condition with parameters `(a, b)`, any two points of `W` have the same itinerary up to time
`t`, and no point of `W` has a collision in `(δ₀, t]`, `δ₀ ≥ 0`, then `Φ_t(W)` satisfies the local
cone condition (in particular it is monotone) with parameters `χ^M min {a₀, a}` and
`(3/4)(t - δ₀)`.

`W` is an arbitrary subset of `Ω`: that `Φ_t(W)` is a submanifold if `W` is one (used, but not
proved, in the paper) is not part of this statement. -/
theorem secant_block_flow (hT : T.FiniteHorizon) :
    ∃ (τmax κ c₀ : ℝ) (M : ℕ),
      (0 ≤ τmax ∧ ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax) ∧
      (0 < κ ∧ ∀ i, κ ≤ (T.radius i)⁻¹) ∧
      (0 < c₀ ∧ c₀ < 1 ∧ 1 ≤ M ∧ T.MildTangency c₀ M) ∧
      ∀ χ a₀ : ℝ, χ = (1 + 2 * τmax)⁻¹ → a₀ = χ * min (κ / 2 * c₀) (1 / 4) →
      ∀ W ⊆ T.Omega, ∀ a b t δ₀ : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ δ₀ → LocalCone a b W →
        (∀ x ∈ W, ∀ x' ∈ W, T.SameItin t x x') → (∀ x ∈ W, T.NoColAfter δ₀ t x) →
        LocalCone (χ ^ M * min a₀ a) (3 / 4 * (t - δ₀)) (T.flow t '' W) := by
  obtain ⟨τ, hτ⟩ := exists_tau1_le hT
  obtain ⟨κ, hκ0, hκ⟩ := exists_pos_le_of_finset Finset.univ (fun i => (T.radius i)⁻¹)
    fun i _ => inv_pos.2 (T.radius_pos i)
  obtain ⟨c₀, hc₀, hc₁, M, hM⟩ := mild_tangency hT
  have hM' : T.MildTangency c₀ (max M 1) :=
    MildTangency.mono (M := M) hM (le_max_left _ _)
  have hτ' : ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ max τ 0 := fun x hx =>
    ⟨(hτ x hx).1, (hτ x hx).2.trans (le_max_left _ _)⟩
  refine ⟨max τ 0, κ, c₀, max M 1, ⟨le_max_right _ _, hτ'⟩, ⟨hκ0, fun i => hκ i (Finset.mem_univ i)⟩,
    ⟨hc₀, hc₁, le_max_right _ _, hM'⟩, ?_⟩
  rintro χ a₀ rfl rfl W hWΩ a b t δ₀ ha hb hδ₀ hW hitin hδ
  exact secant_block_flow_of (le_max_right _ _) hτ' hκ0.le (fun i => hκ i (Finset.mem_univ i))
    hc₀.le hM' (le_max_right _ _) hWΩ ha hb hW hδ₀ hitin hδ

/-! ## Separation -/

/-- Paper `lem:separation` for two points `x, x'` of `Ω` with the same itinerary up to time
`t ≥ τmin/4` and `𝔪(x,x') ≥ a‖q'-q‖²`, `a ≥ 0`:
`‖q'-q‖ ≤ ν⋆ ‖q'(t)-q(t)‖`, `ν⋆ = (1 + ½ τmin a)^{-1/2}`. -/
theorem separation_pair {τmin a t : ℝ} (hτ : 0 ≤ τmin) (ha : 0 ≤ a) (ht : τmin / 4 ≤ t)
    {x x' : E3 × E3} (hx : ‖x.2‖ = 1) (hx' : ‖x'.2‖ = 1) (h : T.SameItin t x x')
    (hcone : a * ‖x'.1 - x.1‖ ^ 2 ≤ fm x x') :
    ‖x'.1 - x.1‖ ≤ (√(1 + 1 / 2 * τmin * a))⁻¹ * ‖(T.flow t x').1 - (T.flow t x).1‖ := by
  have hd := h.itinChain.distances hx hx'
  have hpos : 0 < 1 + 1 / 2 * τmin * a := by positivity
  have hs := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  rw [le_inv_mul_iff₀ hs]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, hsq]
  have h1 : 2 * (τmin / 4) * (a * ‖x'.1 - x.1‖ ^ 2) ≤ 2 * t * fm x x' := by
    have h0 : 0 ≤ a * ‖x'.1 - x.1‖ ^ 2 := by positivity
    have := mul_le_mul ht hcone h0 (by linarith)
    linarith
  nlinarith

/-- **Paper `lem:separation` (partial: stated for a set `W ⊂ Ω` with the local cone condition whose
points have pairwise the same itinerary; that the points of `D_*` of a standard graph and an
admissible step are such a set is not formalised)** There is `τmin > 0`, depending only on the
table (a lower bound for the time between two collisions), such that, for `a > 0`,
`ν⋆ = (1 + ½ τmin a)^{-1/2} ∈ (0,1)` and `‖q'-q‖ ≤ ν⋆ ‖q'(t)-q(t)‖` for all `t ≥ τmin/4` and all
points `x = (q,p)`, `x' = (q',p')` of `W`. -/
theorem separation (hT : T.FiniteHorizon) :
    ∃ τmin, T.GapBound τmin ∧ ∀ a > 0, ∃ ν, ν = (√(1 + 1 / 2 * τmin * a))⁻¹ ∧ 0 < ν ∧ ν < 1 ∧
      ∀ W ⊆ T.Omega, ∀ b t : ℝ, 0 ≤ b → τmin / 4 ≤ t → LocalCone a b W →
        (∀ x ∈ W, ∀ x' ∈ W, T.SameItin t x x') → ∀ x ∈ W, ∀ x' ∈ W,
          ‖x'.1 - x.1‖ ≤ ν * ‖(T.flow t x').1 - (T.flow t x).1‖ := by
  obtain ⟨τmin, hg⟩ := T.exists_gapBound hT
  refine ⟨τmin, hg, fun a ha => ⟨_, rfl, ?_, ?_, ?_⟩⟩
  · have := hg.1
    positivity
  · have h1 : 1 < 1 + 1 / 2 * τmin * a := by
      have := mul_pos hg.1 ha
      linarith
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; linarith)
  · intro W hWΩ b t hb ht hW hitin x hx x' hx'
    refine separation_pair hg.1.le ha.le ht (hWΩ hx).2.1 (hWΩ hx').2.1 (hitin x hx x' hx') ?_
    have := hW.2 x hx x' hx'
    nlinarith [mul_nonneg hb (sq_nonneg ‖x'.2 - x.2‖)]

end Table

end Billiard3D

end
