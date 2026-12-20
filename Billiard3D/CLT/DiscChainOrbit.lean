module

public import Billiard3D.CLT.Defs
public import Billiard3D.CLT.RegularBalls

/-!
# Neighbourhoods of a nonsingular periodic orbit (for Paper `lem:CLT-tube`)

* `Table.IsTrack`: an orbit `O` of `𝓕_♭` with uniform neighbourhoods on which the next collision is
  with a fixed obstacle, far from the tangencies, and `𝓕_♭` is Lipschitz;
* `Table.IsPer.exists_track`: the orbit of a nonsingular periodic point `z`, started one collision
  before `z`, is a track; near `z` the inverse of `𝓕_♭` is continuous.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {τmin s : ℝ}

/-- An orbit of `𝓕_♭` that stays far from the singular set: the points of `Σ_♭` at distance at most
`ρ` from (a translate of) a point of the orbit have the same next obstacle and the same last
obstacle, the cosines are at least `c`, and `𝓕_♭` is `Λ`-Lipschitz on them. -/
structure IsTrack (T : Table) (s : ℝ) (O : ℕ → E3 × E3) (ρ c Λ : ℝ) : Prop where
  mem : ∀ j, O j ∈ T.Sigma s
  succ : ∀ j, O (j + 1) = T.Fb s (O j)
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1 / 4
  c_pos : 0 < c
  one_le : 1 ≤ Λ
  near : ∀ j v, ∃ i u, ∀ y ∈ T.Sigma s, ‖y - tshift v (O j)‖ ≤ ρ →
    T.NoTang y ∧ T.IsCol y i u (T.tau1 y) ∧ c ≤ T.cp s y
  cm_ge : ∀ j v, ∀ y ∈ T.Sigma s, ‖y - tshift v (O j)‖ ≤ ρ → c ≤ T.cm s y
  lip : ∀ j v, ∀ y ∈ T.Sigma s, ∀ y' ∈ T.Sigma s, ‖y - tshift v (O j)‖ ≤ ρ →
    ‖y' - tshift v (O j)‖ ≤ ρ → ‖T.Fb s y - T.Fb s y'‖ ≤ Λ * ‖y - y'‖
  last : ∀ j v v', ∀ y ∈ T.Sigma s, ∀ y' ∈ T.Sigma s, ‖y - tshift v (O j)‖ ≤ ρ →
    ‖y' - tshift v' (O j)‖ ≤ ρ → (∃ i w, T.LastObs s y i w ∧ T.LastObs s y' i w) → v = v'

lemma norm_lattice_ge {v : Fin 3 → ℤ} (hv : v ≠ 0) : 1 ≤ ‖lattice v‖ := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have h1 : (lattice v) j = (v j : ℝ) := by simp [lattice]
  have h2 := PiLp.norm_apply_le (lattice v) j
  rw [h1, Real.norm_eq_abs] at h2
  exact le_trans (by exact_mod_cast Int.one_le_abs hj) h2

/-- Two translates of a point at distance less than one coincide. -/
lemma shift_eq_of_norm_lt {v v' : Fin 3 → ℤ} {x : E3 × E3}
    (h : ‖tshift v x - tshift v' x‖ < 1) : v = v' := by
  by_contra hne
  have h1 := norm_lattice_ge (sub_ne_zero.2 hne)
  have h2 : (tshift v x - tshift v' x).1 = lattice (v - v') := by
    have : lattice v = lattice (v - v') + lattice v' := by rw [← lattice_add, sub_add_cancel]
    simp only [tshift, Prod.fst_sub, this]
    abel
  have h3 := norm_fst_le (tshift v x - tshift v' x)
  rw [h2] at h3
  linarith

/-- The lattice vectors along an orbit that stays near a track are the same. -/
lemma IsTrack.shift_eq {O : ℕ → E3 × E3} {ρ c Λ : ℝ} (h : T.IsTrack s O ρ c Λ) {j : ℕ}
    {v v' : Fin 3 → ℤ} {y : E3 × E3} (hy : y ∈ T.Sigma s) {η η' : ℝ}
    (hyj : ‖y - tshift v (O j)‖ ≤ η) (hη : η ≤ ρ)
    (hyj' : ‖T.Fb s y - tshift v' (O (j + 1))‖ ≤ η') (hs : Λ * η + η' < 1)
    (hmem : tshift v (O j) ∈ T.Sigma s) : v' = v := by
  have k := h.lip j v y hy _ hmem (hyj.trans hη) (by rw [sub_self, norm_zero]; exact h.ρ_pos.le)
  rw [Fb_tshift, ← h.succ] at k
  have k1 := mul_le_mul_of_nonneg_left hyj (by linarith [h.one_le] : 0 ≤ Λ)
  refine shift_eq_of_norm_lt (x := O (j + 1)) (lt_of_le_of_lt ?_ hs)
  have k2 := norm_sub_le_norm_sub_add_norm_sub (tshift v' (O (j + 1))) (T.Fb s y)
    (tshift v (O (j + 1)))
  rw [norm_sub_rev (tshift v' (O (j + 1))) (T.Fb s y)] at k2
  linarith

section Orbit

variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hT hg h0 hs

/-- The points of the orbit of `z` are not in `𝔖_s`. -/
private lemma isPer_notMem' {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) {i : ℕ} (hi : i < q) :
    (T.Fb s)^[i] z ∉ T.SingS s := by
  obtain ⟨hzS, hfw⟩ := (mem_regF_iff hT hg h0 hs).1 hz.mem
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hzS
  rw [fwd_flow0 hT hg h0 hs hx] at hfw
  have hcm : ∀ j, 1 ≤ j → 0 < T.cm s ((T.Fb s)^[j] (flow0 s x)) := by
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [Fb_iterate hT hg h0 hs hx, cm, flow0_neg_flow0]
    have : T.F^[j + 1] x ∈ T.MPos := by
      rw [Function.iterate_succ_apply']
      exact F_mem_MPos' hT (M_subset_Omega (iterate_mem_M hx j))
    exact (mem_MPos_iff.1 this).2
  have hcmi : 0 < T.cm s ((T.Fb s)^[i] (flow0 s x)) := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · obtain ⟨w, hw⟩ := hz.per
      have := hcm q hz.one_le
      rw [hw, cm_tshift hg hs hzS] at this
      exact this
    · exact hcm i h
  rintro (h | h)
  · refine ((mem_sing_neg_one hT hg h0 hs).1 h).2 ?_
    have hM := iterate_mem_M hx i
    rw [Fb_iterate hT hg h0 hs hx, hg.noTang_flow0 h0 hs hM (hasCol_M hT hM)]
    exact hfw i hi
  · exact hcmi.ne' h.2

omit hT hg h0 hs in
private lemma isPer_mul' {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) (j : ℕ) :
    ∃ w, (T.Fb s)^[q * j] z = tshift w z := by
  obtain ⟨w, hw⟩ := hz.per
  induction j with
  | zero => exact ⟨0, by rw [tshift_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨w + u, by rw [Nat.mul_succ, Function.iterate_add_apply, hw, iterate_Fb_tshift, hu,
      tshift_tshift, add_comm]⟩

/-- The orbit of `z` is at a positive distance from `𝔖_s`. -/
private lemma isPer_infDist' {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) :
    ∃ d > 0, ∀ i, d ≤ infDist ((T.Fb s)^[i] z) (T.SingS s) := by
  have hne : (T.SingS s).Nonempty := (sing_neg_one_nonempty hT hg h0 hs).mono subset_union_left
  obtain ⟨d, hd, h⟩ := exists_pos_le_of_finset (Finset.range q)
    (fun i => infDist ((T.Fb s)^[i] z) (T.SingS s)) fun i hi =>
      ((singS_closed hT hg h0 hs).notMem_iff_infDist_pos hne).1
        (isPer_notMem' hT hg h0 hs hz (Finset.mem_range.1 hi))
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨w, hw⟩ := isPer_mul' hz (i / q)
  have e : (T.Fb s)^[i] z = tshift w ((T.Fb s)^[i % q] z) := by
    conv_lhs => rw [← Nat.mod_add_div i q, Function.iterate_add_apply, hw, iterate_Fb_tshift]
  rw [e, infDist_tshift_singS hT hg h0 hs]
  exact h _ (Finset.mem_range.2 (Nat.mod_lt _ hz.one_le))

/-- An orbit at a positive distance from `𝔖_s` is a track. -/
private lemma isTrack_of_infDist {O : ℕ → E3 × E3} (hO : ∀ j, O j ∈ T.Sigma s)
    (hO1 : ∀ j, O (j + 1) = T.Fb s (O j)) {d : ℝ} (hd : 0 < d)
    (hdO : ∀ j, d ≤ infDist (O j) (T.SingS s)) :
    ∃ ρ c Λ, T.IsTrack s O ρ c Λ := by
  obtain ⟨cr, hcr0, hcr1, hRB⟩ := reg_balls hT hg h0 hs
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = cr * d := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ mul_pos hcr0 hd
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (c₀ / 2) (1 / 4) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρc : ρ < c₀ := by
    have : ρ ≤ c₀ / 2 := hρ ▸ min_le_left _ _
    linarith
  have key : ∀ j v, tshift v (O j) ∈ T.Sigma s ∧ 0 < infDist (tshift v (O j)) (T.SingS s) ∧
      c₀ ≤ cr * infDist (tshift v (O j)) (T.SingS s) := fun j v => by
    have e := infDist_tshift_singS hT hg h0 hs v (O j)
    refine ⟨hg.sigma_tshift hs (hO j), ?_, ?_⟩
    · rw [e]; exact hd.trans_le (hdO j)
    · rw [e, hc₀]; exact mul_le_mul_of_nonneg_left (hdO j) hcr0.le
  have hRB' := fun j v => hRB _ (key j v).1 (key j v).2.1
  have hlt : ∀ j v (y : E3 × E3), ‖y - tshift v (O j)‖ ≤ ρ →
      dist y (tshift v (O j)) < cr * infDist (tshift v (O j)) (T.SingS s) := fun j v y hy => by
    rw [dist_eq_norm]; exact hy.trans_lt (hρc.trans_le (key j v).2.2)
  have hself : ∀ j v, ‖tshift v (O j) - tshift v (O j)‖ ≤ ρ := fun j v => by
    rw [sub_self, norm_zero]; exact hρ0.le
  refine ⟨ρ, c₀, max 1 (1 / (cr * √c₀)), hO, hO1, hρ0, hρ ▸ min_le_right _ _, hc₀0,
    le_max_left _ _, fun j v => ?_, fun j v y hy hyj => ?_, fun j v y hy y' hy' hyj hyj' => ?_,
    fun j v v' y hy y' hy' hyj hyj' h => ?_⟩
  · obtain ⟨-, ⟨i, u, hca, -⟩, -⟩ := hRB' j v _ (key j v).1 _ (key j v).1
      (hlt j v _ (hself j v)) (hlt j v _ (hself j v))
    refine ⟨i, u, fun y hy hyj => ?_⟩
    obtain ⟨-, ⟨i', u', hca', hcy⟩, hcp, -⟩ := hRB' j v y hy y hy (hlt j v y hyj) (hlt j v y hyj)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (isCol_obstacle_unique hca hca')
    refine ⟨?_, hcy, ?_⟩
    · by_contra hnt
      have h1 : y ∈ T.SingS s := Or.inl ((mem_sing_neg_one hT hg h0 hs).2 ⟨hy, hnt⟩)
      have hne : (T.SingS s).Nonempty := ⟨y, h1⟩
      have h2 := infDist_le_dist_of_mem (x := tshift v (O j)) h1
      rw [dist_comm, dist_eq_norm] at h2
      have h3 : d ≤ infDist (tshift v (O j)) (T.SingS s) := by
        rw [infDist_tshift_singS hT hg h0 hs]; exact hdO j
      have h4 : c₀ ≤ d := by
        rw [hc₀]
        exact mul_le_of_le_one_left hd.le hcr1
      linarith
    · have hFy : T.Fb s y ∈ T.Sigma s := by simpa using Fb_iterate_mem hT hg h0 hs hy 1
      have hcp0 : 0 ≤ T.cp s y := cm_nonneg hg hs hFy
      have hcp1 : T.cp s y ≤ 1 := cm_le_one hg hs hFy
      have := (key j v).2.2
      nlinarith
  · exact (key j v).2.2.trans (hRB' j v y hy y hy (hlt j v y hyj) (hlt j v y hyj)).1.2
  · have k := (hRB' j v y hy y' hy' (hlt j v y hyj) (hlt j v y' hyj')).2.2.2.2
    rw [dist_eq_norm, dist_eq_norm] at k
    have h1 : ‖T.Fb s y - T.Fb s y'‖ ≤
        ‖y - y'‖ / (cr * √(cr * infDist (tshift v (O j)) (T.SingS s))) := by
      linarith [abs_nonneg (T.tau1 y - T.tau1 y')]
    refine h1.trans ?_
    have h2 : 0 < cr * √c₀ := by positivity
    have h3 := (key j v).2.2
    calc ‖y - y'‖ / (cr * √(cr * infDist (tshift v (O j)) (T.SingS s))) ≤
          ‖y - y'‖ / (cr * √c₀) := by gcongr
      _ = 1 / (cr * √c₀) * ‖y - y'‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · obtain ⟨i, w, hy1, hy2⟩ := h
    obtain ⟨⟨⟨i₁, w₁, a1, a2⟩, -⟩, -⟩ := hRB' j v y hy y hy (hlt j v y hyj) (hlt j v y hyj)
    obtain ⟨⟨⟨i₂, w₂, b1, b2⟩, -⟩, -⟩ := hRB' j v' y' hy' y' hy' (hlt j v' y' hyj')
      (hlt j v' y' hyj')
    have hu : ∀ {x : E3 × E3} {i j : Fin T.k} {w v : Fin 3 → ℤ}, T.LastObs s x i w →
        T.LastObs s x j v → (i, w) = (j, v) := fun h h' =>
      lastObs_eq_of_dist hg h0 h h' (by rw [dist_self]; have := h0.trans hs; positivity)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu hy1 a2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu hy2 b2)
    -- the last obstacles of the two translates
    have e : ∀ (v v' : Fin 3 → ℤ) (x : E3 × E3) {i : Fin T.k} {w : Fin 3 → ℤ},
        T.LastObs s (tshift v x) i w → T.LastObs s (tshift v' x) i (w - v + v') := by
      intro v v' x i w hl
      rw [LastObs, flow0_tshift] at hl ⊢
      simp only [tshift] at hl ⊢
      rw [tshift_sub_ctr]
      rwa [show w = w - v + v by abel, tshift_sub_ctr] at hl
    have k := (Prod.mk.inj (hu (e v v' _ a1) b1)).2
    have : v' - v = (w - v + v') - w := by abel
    rw [k, sub_self] at this
    exact (sub_eq_zero.1 this).symm

/-- The orbit of a nonsingular periodic point, started one collision before. -/
theorem IsPer.exists_track {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) :
    ∃ (O : ℕ → E3 × E3) (ρ c Λ : ℝ), T.IsTrack s O ρ c Λ ∧ (∀ j, O (j + 1) = (T.Fb s)^[j] z) ∧
      ∀ η > 0, ∃ ε > 0, ∀ x ∈ T.Sigma s, ∀ v, ‖T.Fb s x - tshift v (O 1)‖ ≤ ε →
        ‖x - tshift v (O 0)‖ ≤ η := by
  have hzS := ((mem_regF_iff hT hg h0 hs).1 hz.mem).1
  obtain ⟨d, hd, hdi⟩ := isPer_infDist' hT hg h0 hs hz
  obtain ⟨w, hw⟩ := hz.per
  obtain ⟨O, hO⟩ : ∃ O : ℕ → E3 × E3, O = fun j => Nat.casesOn j
    (tshift (-w) ((T.Fb s)^[q - 1] z)) fun j => (T.Fb s)^[j] z := ⟨_, rfl⟩
  have e0 : O 0 = tshift (-w) ((T.Fb s)^[q - 1] z) := by subst hO; rfl
  have e1 : ∀ j, O (j + 1) = (T.Fb s)^[j] z := fun j => by subst hO; rfl
  have hmem : ∀ j, O j ∈ T.Sigma s := by
    rintro (_ | j)
    · rw [e0]; exact hg.sigma_tshift hs (Fb_iterate_mem hT hg h0 hs hzS _)
    · rw [e1]; exact Fb_iterate_mem hT hg h0 hs hzS _
  have hsucc : ∀ j, O (j + 1) = T.Fb s (O j) := by
    rintro (_ | j)
    · rw [e1, e0, Fb_tshift, ← Function.iterate_succ_apply' (T.Fb s), show (q - 1).succ = q by
        have := hz.one_le; omega, hw, tshift_neg_self]
      rfl
    · rw [e1, e1, Function.iterate_succ_apply']
  have hdO : ∀ j, d ≤ infDist (O j) (T.SingS s) := by
    rintro (_ | j)
    · rw [e0, infDist_tshift_singS hT hg h0 hs]; exact hdi _
    · rw [e1]; exact hdi _
  obtain ⟨ρ, c, Λ, hTr⟩ := isTrack_of_infDist hT hg h0 hs hmem hsucc hd hdO
  refine ⟨O, ρ, c, Λ, hTr, e1, fun η hη => ?_⟩
  -- `O 1` is regular backward in time
  have hself : ‖O 0 - tshift 0 (O 0)‖ ≤ ρ := by
    rw [tshift_zero, sub_self, norm_zero]; exact hTr.ρ_pos.le
  obtain ⟨i, u, hn⟩ := hTr.near 0 0
  have hnt := (hn _ (hmem 0) hself).1
  have hcm := hTr.c_pos.trans_le (hTr.cm_ge 0 0 _ (hmem 0) hself)
  obtain ⟨x, hx, hx0⟩ := hg.exists_base hs (hmem 0)
  have hxp : x ∈ T.MPos := by
    refine mem_MPos_iff.2 ⟨hx, ?_⟩
    rw [hx0, cm, flow0_neg_flow0] at hcm
    exact hcm
  have hxn : T.NoTang x := (hg.noTang_flow0 h0 hs hx (hasCol_M hT hx)).1 (hx0 ▸ hnt)
  have hreg : O 1 ∈ T.RegB s 1 := by
    rw [hsucc 0, hx0, hg.Fb_flow0 h0.le hs hx (hasCol_M hT hx)]
    have h1 := rev_orbit hT hxp (n := 1) (fwd_succ.2 ⟨hxn, fwd_zero _⟩)
    exact (flow0_mem_regB_iff hT hg h0 hs (MPos_subset_M (F_mem_MPos' hT (M_subset_Omega hx)))).2
      ⟨F_mem_MPos' hT (M_subset_Omega hx), h1.1⟩
  obtain ⟨c1, c2⟩ := regB_continuous hT hg h0 hs hreg
  have c3 := c2 1 le_rfl
  have e2 : T.Fbinv s 1 (O 1) = O 0 :=
    ((regB_preimage hT hg h0 hs hreg le_rfl).2.2 _ (hmem 0) (hsucc 0).symm).symm
  have c4 := c3.eventually (Metric.closedBall_mem_nhds _ hη)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (c1.and c4)
  refine ⟨ε / 2, by positivity, fun x hx v hv => ?_⟩
  have hx' : tshift (-v) x ∈ T.Sigma s := hg.sigma_tshift hs hx
  have hFx : T.Fb s (tshift (-v) x) ∈ T.Sigma s := by
    simpa using Fb_iterate_mem hT hg h0 hs hx' 1
  have hd' : ‖T.Fb s (tshift (-v) x) - O 1‖ ≤ ε / 2 := by
    rw [← norm_tshift_sub v, ← Fb_tshift, tshift_self_neg]; exact hv
  obtain ⟨k1, k2⟩ := hb ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hFx⟩
  rw [e2, ← (regB_preimage hT hg h0 hs k1 le_rfl).2.2 _ hx' rfl, dist_eq_norm,
    ← norm_tshift_sub v, tshift_self_neg] at k2
  exact k2

end Orbit

end Table

end Billiard3D
