module

public import Billiard3D.Coupling.FlatPairs
public import Billiard3D.Coupling.GraphFront
public import Billiard3D.WStep.SideDefs

/-!
# Existence and uniqueness of the partners (Paper `lem:partner-exists`, `def:partners`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- **Paper `lem:partner-exists`** There are `C ≥ 1` and `d₀ > 0`, depending only on the table and
on `a, b, Z, γ`, such that: if the point `y = π_♭(𝔾'(ξ₀))` of `ℓ'^♭` is at distance at most
`d ≤ d₀` from the state `x`, and the disc of radius `C d` about `ξ₀` is in the domain of `ℓ'`, then
`x` has a partner in `ℓ'^♭`, at distance at most `C d` from `y` in the chart, with gap of the
momenta at most `C d`. -/
theorem partner_exists (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C d₀, 1 ≤ C ∧ 0 < d₀ ∧
    ∀ (P : Params) (ℓ' : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
      T.Adm P → T.IsPair P ℓ' → ∀ (x : E3 × E3) (ξ₀ : E2) (d : ℝ), 0 < d → d ≤ d₀ →
      ‖x - T.xf P.sf ℓ'.toStdGraph ξ₀‖ ≤ d → Metric.ball ξ₀ (C * d) ⊆ ℓ'.D →
      ∃ ξ' u, T.IsPartner P.sf ℓ'.toStdGraph x ξ' u ∧ ‖ξ' - ξ₀‖ ≤ C * d ∧ |u| ≤ C * d ∧
        ‖x.2 - ℓ'.vel ξ'‖ ≤ C * d := by
  have hs := c.sf_pos
  have hτ := c.τmax_pos
  obtain ⟨C₁, hC₁, hchart⟩ := T.flat_chart c ha hb
  obtain ⟨C₂, r₀, hC₂, hr₀, hfront⟩ :=
    graph_front hb hZ hγ (σ₀ := c.sf / 2) (U := c.τmax) (by linarith) hτ.le
  have hC₁₂ : 0 < C₁ * C₂ := by positivity
  have hbC : 0 < 2 * b⁻¹ * C₂ := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * C₂ + C₁ * C₂ + 2 * b⁻¹ * C₂ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  refine ⟨C, min (min (r₀ / (2 * C₂)) (c.sf / (4 * (C₁ * C₂)))) (c.sf / (2 * C)), by linarith,
    by positivity, ?_⟩
  intro P ℓ' hPc hPa hPb hPZ hPγ hT h x ξ₀ d hd hd₀ hx hD
  subst hPc
  have hd1 : d * (2 * C₂) ≤ r₀ :=
    (le_div_iff₀ (by positivity)).1 (hd₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hd2 : d * (4 * (C₁ * C₂)) ≤ P.sf :=
    (le_div_iff₀ (by positivity)).1 (hd₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hd3 : d * (2 * C) ≤ P.sf := (le_div_iff₀ (by positivity)).1 (hd₀.trans (min_le_right _ _))
  have hCd : 0 < C * d := by positivity
  have hdC₂ : 0 < C₂ * d := by positivity
  have hdC₁₂ : 0 < C₁ * C₂ * d := by positivity
  have hdb : 0 < 2 * b⁻¹ * C₂ * d := by positivity
  have hCde : C * d = 3 * (C₂ * d) + C₁ * C₂ * d + 2 * b⁻¹ * C₂ * d + d := by rw [hC]; ring
  have hξ₀ : ξ₀ ∈ ℓ'.D := hD (Metric.mem_ball_self hCd)
  have hG := h.std.isGen.graph
  have hball : Metric.ball ξ₀ (2 * (C₂ * d)) ⊆ ℓ'.D :=
    (Metric.ball_subset_ball (by linarith)).trans hD
  obtain ⟨b1, b2, -, -⟩ := h.flat_point hT hξ₀
  have hback : ∀ ξ ∈ ℓ'.D, |T.back (ℓ'.phase ξ) - T.back (ℓ'.phase ξ₀)| ≤ C₁ * ‖ξ - ξ₀‖ :=
    fun ξ hξ => (hchart P ℓ' rfl hPa hPb hT h ξ hξ ξ₀ hξ₀).1
  obtain ⟨Q, -, -, -, hQ⟩ := hfront P P.a ℓ'.toStdGraph hPb hPZ hPγ P.a_pos hG ξ₀ (2 * (C₂ * d))
    (T.back (ℓ'.phase ξ₀) - P.sf / 2) (P.sf - T.back (ℓ'.phase ξ₀)) (by positivity)
    (by linarith) hball (by linarith) (fun ξ hξ v => by
      have hξD := hball hξ
      have k1 := hback ξ hξD
      have k2 : C₁ * ‖ξ - ξ₀‖ ≤ C₁ * (2 * (C₂ * d)) :=
        mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hξ).le (by linarith)
      refine ((h.flat_point hT hξD).2.2.2 v).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) ?_) (norm_nonneg _))
      linarith [(abs_le.1 k1).1])
    (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hq : ‖x.1 - (ℓ'.pos ξ₀ + (P.sf - T.back (ℓ'.phase ξ₀)) • ℓ'.vel ξ₀)‖ ≤ d :=
    (norm_fst_le (x - T.xf P.sf ℓ'.toStdGraph ξ₀)).trans hx
  have hp : ‖x.2 - ℓ'.vel ξ₀‖ ≤ d := (norm_snd_le (x - T.xf P.sf ℓ'.toStdGraph ξ₀)).trans hx
  obtain ⟨ξ', hξ', u, k1, k2, k3, -⟩ := hQ x.1 (mem_ball_iff_norm.2 (hq.trans_lt (by
    rw [lt_div_iff₀ (by linarith)]; linarith)))
  have hξD := hball hξ'
  have e1 : ‖ξ' - ξ₀‖ ≤ C₂ * d := k1.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  have e2 := k2.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  have e3 : |T.back (ℓ'.phase ξ') - T.back (ℓ'.phase ξ₀)| ≤ C₁ * C₂ * d := by
    rw [mul_assoc]
    exact (hback ξ' hξD).trans (mul_le_mul_of_nonneg_left e1 (by linarith))
  have hu : |u - (P.sf - T.back (ℓ'.phase ξ'))| ≤ C₂ * d + C₁ * C₂ * d := by
    have e : u - (P.sf - T.back (ℓ'.phase ξ')) = (u - (P.sf - T.back (ℓ'.phase ξ₀))) +
      (T.back (ℓ'.phase ξ') - T.back (ℓ'.phase ξ₀)) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add e2 e3)
  refine ⟨ξ', u - (P.sf - T.back (ℓ'.phase ξ')), ⟨hξD, by linarith, ?_⟩, by linarith,
    by linarith, ?_⟩
  · rw [Table.xf, Table.piFlat, flow0_flow0, add_sub_cancel, k3]
  · have k4 := (hG.smallLeaf P.a_pos.le).norm_vel_sub_le hξD hξ₀
    rw [hPb, norm_sub_rev ξ₀ ξ'] at k4
    have k5 : 2 * b⁻¹ * ‖ξ' - ξ₀‖ ≤ 2 * b⁻¹ * C₂ * d := by
      rw [mul_assoc _ C₂ d]
      exact mul_le_mul_of_nonneg_left e1 (by positivity)
    have k6 := norm_sub_le_norm_sub_add_norm_sub x.2 (ℓ'.vel ξ₀) (ℓ'.vel ξ')
    linarith

/-- The time elapsed since the `n`-th collision, `n ≥ 1`, if it is the last one, and the point of
`Σ_♭` on the same free flight. -/
lemma Table.back_flow_eq {T : Table} {x : E3 × E3} {s : ℝ} {n : ℕ} (hx : ‖x.2‖ = 1) (hn : 1 ≤ n)
    (h : T.NCol x s n) (hs : T.cTime x n < s) :
    T.back (T.flow s x) = s - T.cTime x n ∧
      ∀ r, T.piFlat r (T.flow s x) = flow0 r (T.F^[n] x) := by
  have hm : T.F^[n] x ∈ T.MPos := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact Table.post_mem_MPos (h.1 k k.lt_succ_self) (Table.norm_iterate_F_snd hx k)
  have hp : T.PastAt (T.flow s x) (Uop (s - T.cTime x n) 0) (s - T.cTime x n) (T.F^[n] x)
      (s - T.cTime x n) 0 :=
    ⟨hm, le_rfl, h.2.2, h.flow_eq.2, fun _ _ => by simp, fun _ => by simp, by simp, rfl⟩
  have hb := hp.back_eq (sub_pos.2 hs)
  refine ⟨hb, fun r => ?_⟩
  rw [Table.piFlat, hb, h.flow_eq.2, flow0_flow0, add_sub_cancel]

/-- Two states with `𝔪 ≥ a‖q'-q‖²`, `a > 0`, whose lines pass through the same point in the future
(one of them strictly) coincide. -/
lemma eq_of_lines_meet {x y : E3 × E3} {a s t : ℝ} (ha : 0 < a) (hx : ‖x.2‖ = 1) (hy : ‖y.2‖ = 1)
    (hc : a * ‖y.1 - x.1‖ ^ 2 ≤ fm x y) (hst : 0 < s + t)
    (he : (flow0 s x).1 = (flow0 t y).1) : x = y := by
  have e : y.1 - x.1 = s • x.2 - t • y.2 := by
    have he : x.1 + s • x.2 = y.1 + t • y.2 := he
    rw [sub_eq_sub_iff_add_eq_add, ← he]; abel
  have k1 : fm x y = -((s + t) / 2 * ‖y.2 - x.2‖ ^ 2) := by
    rw [fm, e, @norm_sub_sq_real, hx, hy]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hx, hy, real_inner_comm x.2 y.2]
    ring
  have k2 : 0 ≤ a * ‖y.1 - x.1‖ ^ 2 := by positivity
  have k3 : 0 ≤ (s + t) / 2 * ‖y.2 - x.2‖ ^ 2 := by positivity
  have k4 : a * ‖y.1 - x.1‖ ^ 2 = 0 := by linarith
  have k5 : (s + t) / 2 * ‖y.2 - x.2‖ ^ 2 = 0 := by linarith
  have z1 : y.1 = x.1 := by
    simpa [ha.ne', sub_eq_zero] using k4
  have z2 : y.2 = x.2 := by
    have : (s + t) / 2 ≠ 0 := by positivity
    simpa [this, hst.ne', sub_eq_zero] using k5
  exact (Prod.ext z1 z2).symm

/-- The orbits of two points of the leaf of a ready initial pair with the same itinerary do not
cross each other between the last collision and the next one (Paper, after `def:partners` and end of
the proof of `lem:grow`): if `n ≥ 1` collisions took place, the last two at times that differ by at
most `s_♭/2`, and the same position is reached within `s_♭/2` of `Σ_♭`, then the two
points coincide.

The hypotheses `hs₁`, `hs₂` (`s` is not the time of the last collision) are implicit in
Paper: `T.back` is the time since the last collision only strictly after it. At the collision
time `(q,-p)` points into the obstacle, `T.back` is the time of a collision beyond the obstacle, and
`T.piFlat` goes back through the obstacle, where the lines of two states that collide at the same
time `s`, near a tangency, may cross. -/
theorem no_crossing {T : Table} {P : Params} (hT : T.Adm P) {ℓ₀ : StdPair}
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph) {x₁ x₂ : E3 × E3}
    (h1 : x₁ ∈ ℓ₀.leaf) (h2 : x₂ ∈ ℓ₀.leaf) {n : ℕ} {s u₁ u₂ : ℝ} (hn : 1 ≤ n)
    (hi : T.SameItinN n s x₁ x₂) (hs₁ : T.cTime x₁ n < s) (hs₂ : T.cTime x₂ n < s)
    (hb : |T.back (T.flow s x₁) - T.back (T.flow s x₂)| ≤ P.sf / 2)
    (hu₁ : |u₁| ≤ P.sf / 2) (hu₂ : |u₂| ≤ P.sf / 2)
    (hq : (flow0 u₁ (T.piFlat P.sf (T.flow s x₁))).1 =
      (flow0 u₂ (T.piFlat P.sf (T.flow s x₂))).1) : x₁ = x₂ := by
  have hsf := P.sf_pos
  have hΩ : ∀ x ∈ ℓ₀.leaf, x ∈ T.Omega := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact h₀.isStdPairOf.isGen.mem_Omega hr₀.not_colNow hξ
  have n1 := (hΩ _ h1).2.1
  have n2 := (hΩ _ h2).2.1
  obtain ⟨c1, c2, hobs, hint⟩ := hi
  obtain ⟨b1, f1⟩ := Table.back_flow_eq n1 hn c1 hs₁
  obtain ⟨b2, f2⟩ := Table.back_flow_eq n2 hn c2 hs₂
  rw [b1, b2] at hb
  rw [f1, f2, flow0_flow0, flow0_flow0] at hq
  -- the common time `t`, just after the last of the two collisions
  obtain ⟨t, ht⟩ : ∃ t, t = max (T.cTime x₁ n) (T.cTime x₂ n) := ⟨_, rfl⟩
  have t1 : T.cTime x₁ n ≤ t := ht ▸ le_max_left _ _
  have t2 : T.cTime x₂ n ≤ t := ht ▸ le_max_right _ _
  have ts : t ≤ s := ht ▸ max_le hs₁.le hs₂.le
  have t0 : 0 ≤ t := (Table.cTime_nonneg x₁ n).trans t1
  have d1 : T.NCol x₁ t n := ⟨c1.1, t1, fun h => c1.2.2 (h.mono (by linarith))⟩
  have d2 : T.NCol x₂ t n := ⟨c2.1, t2, fun h => c2.2.2 (h.mono (by linarith))⟩
  have hit : T.SameItin t x₁ x₂ := ⟨n, d1, d2, hobs, hint⟩
  have hself : ∀ {x}, T.NCol x t n →
      (∀ k < n, ∃ i z, T.IsCol (T.F^[k] x) i z (T.tau1 (T.F^[k] x))) → T.SameItin t x x :=
    fun {x} d ho => ⟨n, d, d, fun k hk => by
        obtain ⟨i, z, h⟩ := ho k hk
        exact ⟨i, z, h, h⟩, fun k _ hk => by
        rw [max_self, min_self, Table.cTime]
        linarith [Table.tau1_pos (d.1 k hk)]⟩
  have hit' : T.SameItin t x₂ x₁ := ⟨n, d2, d1, fun k hk => by
    obtain ⟨i, z, h, h'⟩ := hobs k hk
    exact ⟨i, z, h', h⟩, fun k hk hk' => by rw [max_comm, min_comm]; exact hint k hk hk'⟩
  have hsub : ({x₁, x₂} : Set (E3 × E3)) ⊆ ℓ₀.leaf := by
    rintro x (rfl | rfl) <;> assumption
  have hcone : LocalCone P.aplus P.b ({x₁, x₂} : Set (E3 × E3)) :=
    ⟨fun x hx y hy => h₀.graph.cone.1 x (hsub hx) y (hsub hy),
      fun x hx y hy => h₀.graph.cone.2 x (hsub hx) y (hsub hy)⟩
  have hcone' := hT.const.secant_block (fun x hx => hΩ x (hsub hx)) P.aplus_pos.le P.b_pos.le hcone
    (t := t) (δ₀ := t) t0 (by
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact hself d1 fun k hk => by obtain ⟨i, z, h, -⟩ := hobs k hk; exact ⟨i, z, h⟩
      · exact hit
      · exact hit'
      · exact hself d2 fun k hk => by obtain ⟨i, z, -, h⟩ := hobs k hk; exact ⟨i, z, h⟩)
    (fun x _ k hk => hk)
  have hc := hcone'.2 _ ⟨x₁, .inl rfl, rfl⟩ _ ⟨x₂, .inr rfl, rfl⟩
  rw [sub_self, mul_zero, zero_mul, add_zero, min_eq_right P.aplus_le] at hc
  have hX : T.flow t x₁ = T.flow t x₂ := by
    have hst : 0 < (P.sf + u₁ - (t - T.cTime x₁ n)) + (P.sf + u₂ - (t - T.cTime x₂ n)) := by
      have := (abs_le.1 hb).1
      have := (abs_le.1 hb).2
      have := (abs_le.1 hu₁).1
      have := (abs_le.1 hu₂).1
      rcases max_choice (T.cTime x₁ n) (T.cTime x₂ n) with h | h <;> rw [h] at ht <;> linarith
    refine eq_of_lines_meet (mul_pos (pow_pos P.χ_pos _) P.aplus_pos) ?_ ?_ hc hst ?_
    · rw [d1.flow_eq.2]; exact Table.norm_iterate_F_snd n1 n
    · rw [d2.flow_eq.2]; exact Table.norm_iterate_F_snd n2 n
    · rw [d1.flow_eq.2, d2.flow_eq.2, flow0_flow0, flow0_flow0, add_sub_cancel,
        add_sub_cancel]
      exact hq
  have hsep := Table.separation_pair (τmin := 0) (a := 0) le_rfl le_rfl (by simpa using t0) n1 n2
    hit (by
      have := h₀.graph.cone.1 _ h1 _ h2
      rw [zero_mul]
      exact (abs_nonneg _).trans this)
  rw [hX, sub_self, norm_zero, mul_zero] at hsep
  have hpos : x₂.1 = x₁.1 := sub_eq_zero.1 (norm_le_zero_iff.1 hsep)
  obtain ⟨ξ₁, -, rfl⟩ := h1
  obtain ⟨ξ₂, -, rfl⟩ := h2
  rw [ℓ₀.pos_injective hpos]

/-- The points of a pair are the images of points of the leaf of a ready initial pair, with the same
itinerary, at least one collision, and no collision in the last `s_♭`. -/
lemma Table.IsPair.exists_origin {T : Table} {P : Params} (hT : T.Adm P) {ℓ : StdPair}
    (h : T.IsPair P ℓ) : ∃ ℓ₀ s, P.IsInitialPairOf T ℓ₀ ∧ T.IsReady P.toTableConst ℓ₀.toStdGraph ∧
      ∃ W₀ ⊆ ℓ₀.leaf, ℓ.leaf ⊆ T.flow s '' W₀ ∧ ∀ x ∈ W₀, ∀ x' ∈ W₀, T.flow s x ∈ ℓ.leaf →
        ∃ n, 1 ≤ n ∧ T.SameItinN n s x x' ∧ T.cTime x n < s ∧ T.cTime x' n < s := by
  obtain ⟨ℓ₀, s, h₀, hr, hd, hc⟩ := h.desc
  have hτ := P.τmin_pos
  have hΩ : ℓ₀.leaf ⊆ T.Omega := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact h₀.isStdPairOf.isGen.mem_Omega hr.not_colNow hξ
  obtain ⟨W₀, hsub, hleaf, hitin, hlast⟩ :=
    hd.exists_origin hT.const (hT.δ_le_gr.trans (min_le_left _ _)) hΩ
  refine ⟨ℓ₀, s, h₀, hr, W₀, hsub, hleaf, fun x hx x' hx' hy => ?_⟩
  obtain ⟨n, hn⟩ := Table.sameItin_iff.1 (hitin x hx x' hx')
  have hn1 : 1 ≤ n := by
    -- otherwise a point that collides and one that does not have the same image
    by_contra h0
    obtain rfl : n = 0 := by omega
    have hno : ¬ T.ColBy x s := by simpa [Table.cTime] using hn.1.2.2
    obtain ⟨_, ⟨η, hη, rfl⟩, hcb, e⟩ := hc _ hy
    have hm := Table.post_mem_MPos hcb.1 (ℓ₀.norm_vel η)
    obtain ⟨m, hm'⟩ := exists_nat_gt ((s - T.tau1 (ℓ₀.phase η)) / P.τmin)
    have hset := hT.const.gapBound.settled hm.1 ((div_lt_iff₀ P.τmin_pos).1 hm')
    obtain ⟨w, hw, r, r0, r1, e'⟩ := Table.exists_last_col m _ _ hm (sub_nonneg.2 hcb.2) hset
    refine Table.free_ne_col (hΩ (hsub hx)) hno hw (r := r)
      (by linarith [Table.tau1_pos hcb.1]) r0 ?_
    rw [← Table.flow_eq_flow0 hno, ← e, Table.flow_of_colBy hcb hset, e']
  have key : ∀ y ∈ W₀, T.NCol y s n → T.cTime y n < s := fun y hy hN => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases hlast with rfl | ⟨-, hno⟩
    · have := hN.2.1
      rw [Table.cTime] at this
      linarith [Table.cTime_nonneg (T := T) y k, Table.tau1_pos (hN.1 k k.lt_succ_self)]
    · linarith [hno y hy k hN.2.1]
  exact ⟨n, hn1, hn, key x hx hn.1, key x' hx' hn.2.1⟩

/-- **Paper `def:partners` (partial: the uniqueness of the partner)** For `δ` small enough a point has
at most one partner in a pair. -/
theorem partner_unique (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ →
    T.Adm P → ∀ ℓ', T.IsPair P ℓ' → ∀ x ξ₁ ξ₂ u₁ u₂, T.IsPartner P.sf ℓ'.toStdGraph x ξ₁ u₁ →
    T.IsPartner P.sf ℓ'.toStdGraph x ξ₂ u₂ → ξ₁ = ξ₂ ∧ u₁ = u₂ := by
  obtain ⟨C, hC, hchart⟩ := T.flat_chart P₀.toTableConst P₀.a_pos P₀.b_pos
  have hs := P₀.toTableConst.sf_pos
  refine ⟨P₀.sf / (4 * C), by positivity, ?_⟩
  intro P hP hδ hT ℓ' h x ξ₁ ξ₂ u₁ u₂ p₁ p₂
  obtain ⟨hPc, hPa, hPb, -⟩ := hP
  have hG := h.std.isGen.graph
  have hδ' : P.δ * (4 * C) ≤ P.sf := by
    rw [hPc]; exact (le_div_iff₀ (by positivity)).1 hδ
  have hD : ∀ ξ ∈ ℓ'.D, ‖ξ‖ ≤ P.δ := fun ξ hξ => by
    have hl := hG.smallLeaf P.a_pos.le
    have k := ℓ'.norm_sub_le_norm_pos_sub 0 ξ
    rw [sub_zero, hl.pos_zero] at k
    exact k.trans (hl.dist_lt ξ hξ).le
  have hb : |T.back (ℓ'.phase ξ₁) - T.back (ℓ'.phase ξ₂)| ≤ P.sf / 2 := by
    refine (hchart P ℓ' hPc hPa hPb hT h ξ₁ p₁.mem ξ₂ p₂.mem).1.trans ?_
    have k := (norm_sub_le ξ₁ ξ₂).trans (add_le_add (hD ξ₁ p₁.mem) (hD ξ₂ p₂.mem))
    have := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ C)
    linarith
  obtain ⟨ℓ₀, s, h₀, hr, W₀, hsub, hleaf, key⟩ := h.exists_origin hT
  obtain ⟨x₁, hx₁, e₁⟩ := hleaf (ℓ'.mem_leaf p₁.mem)
  obtain ⟨x₂, hx₂, e₂⟩ := hleaf (ℓ'.mem_leaf p₂.mem)
  obtain ⟨n, hn, hi, s₁, s₂⟩ := key x₁ hx₁ x₂ hx₂ (e₁ ▸ ℓ'.mem_leaf p₁.mem)
  have hx : x₁ = x₂ := no_crossing hT h₀ hr (hsub hx₁) (hsub hx₂) hn hi s₁ s₂
    (by rw [e₁, e₂]; exact hb) p₁.abs_le p₂.abs_le
    (by rw [e₁, e₂]; exact p₁.pos.trans p₂.pos.symm)
  have hξ : ξ₁ = ξ₂ := ℓ'.phase_injective (by rw [← e₁, ← e₂, hx])
  subst hξ
  refine ⟨rfl, ?_⟩
  have k : (T.xf P.sf ℓ'.toStdGraph ξ₁).1 + u₁ • ℓ'.vel ξ₁ =
    (T.xf P.sf ℓ'.toStdGraph ξ₁).1 + u₂ • ℓ'.vel ξ₁ := p₁.pos.trans p₂.pos.symm
  refine smul_left_injective ℝ (fun h0 : ℓ'.vel ξ₁ = 0 => ?_) (add_left_cancel k)
  have := ℓ'.norm_vel ξ₁
  rw [h0, norm_zero] at this
  exact zero_ne_one this

end Billiard3D
