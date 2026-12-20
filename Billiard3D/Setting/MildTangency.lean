module

public import Billiard3D.Setting.Flow

/-!
# Mild tangency (Paper, §2, Lemma `def:mild-tangency`)

There are `c₀ ∈ (0,1)` (`c₀ = cos φ₀`) and `M : ℕ` such that among any `M + 1` consecutive
collisions of an orbit at least one has `cos φ = ⟪p₊, n⟫ ≥ c₀`: `Table.mild_tangency`.

The orbit is described by the collision map: `𝓕^[j] x`, `j ≥ 1`, is the state just after the
`j`-th collision of `x ∈ Ω` (outgoing velocity), which happens at time `cTime x j`.

## Proof (direct and quantitative; no sequence of orbits, no limit)

* `Table.exists_deep_horizon`: by compactness of `𝕋³ × 𝕊²`, there are `L` and `d > 0` such that
  every segment of length `2L` enters some obstacle to depth `d`.
* `Table.norm_post_snd_sub`: a collision changes the velocity by `2 cos φ`.
* `Table.shadow`: if the first `m` collisions of `x` have `cos φ ≤ c₀`, then every point
  `q + t p`, `0 ≤ t ≤ T_m`, of the straight line from `x = (q,p)` is within `2 c₀ m t` of a point
  of the orbit, hence of a point of `𝒟`.
* Take `M` with `M τ_min ≥ 2L` and `c₀` with `4 c₀ (M+1) L < d`: if `M + 1` consecutive collisions
  had `cos φ < c₀`, the straight line from the state before them would stay `d`-close to `𝒟` for a
  time `T_{M+1} ≥ M τ_min ≥ 2L`, against `exists_deep_horizon`.
-/

@[expose] public section

open Metric RealInnerProductSpace
open scoped Classical

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table}

lemma ctr_add (i : Fin T.k) (z w : Fin 3 → ℤ) : T.ctr i (z + w) = T.ctr i z + lattice w := by
  simp only [ctr, lattice_add, add_assoc]

/-- Quantitative uniform finite horizon: by compactness (of `𝕋³ × 𝕊²`) there are `L` and `d > 0`
such that every segment of length `2L` enters some obstacle to depth at least `d`. -/
theorem exists_deep_horizon (hT : T.FiniteHorizon) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ d : ℝ, 0 < d ∧ ∀ q p : E3, ‖p‖ = 1 →
      ∃ t : ℝ, |t| ≤ L ∧ ∃ i z, ‖q + t • p - T.ctr i z‖ + d ≤ T.radius i := by
  let V : ℕ → Set (E3 × E3) := fun n => ⋃ t ∈ Set.Icc (-(n : ℝ)) n, ⋃ i : Fin T.k,
    ⋃ z : Fin 3 → ℤ,
      {x : E3 × E3 | ‖x.1 + t • x.2 - T.ctr i z‖ < T.radius i - 1 / ((n : ℝ) + 1)}
  have hVo : ∀ n, IsOpen (V n) := fun n =>
    isOpen_biUnion fun t _ => isOpen_iUnion fun i => isOpen_iUnion fun z =>
      isOpen_lt (by fun_prop) continuous_const
  have hK : IsCompact (closedBall (0 : E3) 2 ×ˢ sphere (0 : E3) 1) :=
    (isCompact_closedBall 0 2).prod (isCompact_sphere 0 1)
  have hcov : closedBall (0 : E3) 2 ×ˢ sphere (0 : E3) 1 ⊆ ⋃ n, V n := by
    rintro ⟨q, p⟩ ⟨-, hp⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    obtain ⟨t, ht⟩ := hT q p hp0
    have hnc : ¬ (q + t • p ∈ T.config) := fun h => h ht
    rw [mem_config_iff] at hnc
    push Not at hnc
    obtain ⟨i, z, hlt⟩ := hnc
    have hgap : 0 < T.radius i - ‖q + t • p - T.ctr i z‖ := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (max |t| (1 / (T.radius i - ‖q + t • p - T.ctr i z‖)))
    have h1 : |t| < n := (le_max_left _ _).trans_lt hn
    have h2 : 1 / (T.radius i - ‖q + t • p - T.ctr i z‖) < n := (le_max_right _ _).trans_lt hn
    have h3 : 1 / ((n : ℝ) + 1) < T.radius i - ‖q + t • p - T.ctr i z‖ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hgap] at h2
      nlinarith
    refine Set.mem_iUnion.2 ⟨n, Set.mem_biUnion (abs_le.1 h1.le)
      (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨z, ?_⟩⟩)⟩
    show ‖q + t • p - T.ctr i z‖ < T.radius i - 1 / ((n : ℝ) + 1)
    linarith
  have hmono : Directed (· ⊆ ·) V := by
    apply Monotone.directed_le
    intro a b hab x hx
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    obtain ⟨t, ht, hm⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨i, hm⟩ := Set.mem_iUnion.1 hm
    obtain ⟨z, hm⟩ := Set.mem_iUnion.1 hm
    have hm' : ‖x.1 + t • x.2 - T.ctr i z‖ < T.radius i - 1 / ((a : ℝ) + 1) := hm
    have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine Set.mem_biUnion (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t ∈ Set.Icc (-(b : ℝ)) b)
      (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨z, ?_⟩⟩)
    show ‖x.1 + t • x.2 - T.ctr i z‖ < T.radius i - 1 / ((b : ℝ) + 1)
    linarith
  obtain ⟨n, hn⟩ := hK.elim_directed_cover V hVo hcov hmono
  refine ⟨n, n.cast_nonneg, 1 / ((n : ℝ) + 1), by positivity, fun q p hp => ?_⟩
  obtain ⟨z', hz'⟩ := exists_lattice_near q
  have hmemV : (q - lattice z', p) ∈ V n := hn ⟨by simpa using hz', by simpa using hp⟩
  obtain ⟨t, ht, hm⟩ := Set.mem_iUnion₂.1 hmemV
  obtain ⟨i, hm⟩ := Set.mem_iUnion.1 hm
  obtain ⟨z, hm⟩ := Set.mem_iUnion.1 hm
  have hm' : ‖q - lattice z' + t • p - T.ctr i z‖ < T.radius i - 1 / ((n : ℝ) + 1) := hm
  refine ⟨t, abs_le.2 ht, i, z + z', ?_⟩
  have e : q + t • p - T.ctr i (z + z') = q - lattice z' + t • p - T.ctr i z := by
    rw [ctr_add]; abel
  rw [e]
  linarith

/-- A collision changes the velocity by `2 cos φ`, `cos φ = ⟪p₊, n⟫` being the cosine of the
angle between the outgoing velocity and the normal. -/
lemma norm_post_snd_sub {x : E3 × E3} (h : T.HasCol x) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hs : ‖(T.post x).1 - T.ctr i z‖ = T.radius i) :
    ‖(T.post x).2 - x.2‖
      = 2 * ⟪(T.post x).2, (T.radius i)⁻¹ • ((T.post x).1 - T.ctr i z)⟫ := by
  obtain ⟨i', z', hc⟩ := isCol_tau1 h
  rw [post_fst h] at hs ⊢
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique hc.2.1 hs)
  have hn := (hit hc).norm_normal (T.radius_pos _)
  have ha := (hit hc).inner_normal_nonpos
  have e2 : (T.post x).2 = x.2 - (2 * ⟪x.2, (hit hc).normal⟫) • (hit hc).normal := by
    rw [post_eq hc]; rfl
  have en : (T.radius _)⁻¹ • (x.1 + T.tau1 x • x.2 - T.ctr _ _) = (hit hc).normal := rfl
  rw [en, e2, sub_sub_cancel_left, norm_neg, norm_smul, hn, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hn, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

/-- One step of the comparison between a broken line and a straight line. -/
lemma shadow_step {a v q p : E3} {A S u : ℝ} (h1 : ‖a - (q + S • p)‖ ≤ A * S)
    (h2 : ‖v - p‖ ≤ A) (hu : 0 ≤ u) : ‖a + u • v - (q + (S + u) • p)‖ ≤ A * (S + u) := by
  have e : a + u • v - (q + (S + u) • p) = (a - (q + S • p)) + u • (v - p) := by
    rw [add_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
  nlinarith [mul_le_mul_of_nonneg_left h2 hu]

/-- Under finite horizon, the iterates of the collision map stay in `Ω` (and each has a next
collision, `Table.hasCol_of_finiteHorizon`). -/
lemma iterate_F_mem_Omega (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.Omega) (n : ℕ) :
    T.F^[n] x ∈ T.Omega := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact post_mem_Omega (hasCol_of_finiteHorizon hT ih) ih.2.1

/-- Deviation from the free flight: if the first `m` collisions of `x = (q,p)` have
`cos φ ≤ c₀`, then for `j ≤ m` the velocity after `j` collisions is within `2 c₀ j` of `p`, the
`j`-th collision point is within `2 c₀ j T_j` of `q + T_j p`, and every point `q + t p`,
`0 ≤ t ≤ T_j`, is within `2 c₀ j t` of a point of `𝒟` (a point of the orbit). -/
theorem shadow (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.Omega) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {m : ℕ}
    (H : ∀ j, 1 ≤ j → j ≤ m → ∀ i z, ‖(T.F^[j] x).1 - T.ctr i z‖ = T.radius i →
      ⟪(T.F^[j] x).2, (T.radius i)⁻¹ • ((T.F^[j] x).1 - T.ctr i z)⟫ ≤ c₀) :
    ∀ j ≤ m, ‖(T.F^[j] x).2 - x.2‖ ≤ 2 * c₀ * j ∧
      ‖(T.F^[j] x).1 - (x.1 + T.cTime x j • x.2)‖ ≤ 2 * c₀ * j * T.cTime x j ∧
      ∀ t, 0 ≤ t → t ≤ T.cTime x j →
        ∃ w ∈ T.config, ‖w - (x.1 + t • x.2)‖ ≤ 2 * c₀ * j * t := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp, by simp [cTime], fun t ht0 ht => ⟨x.1, hx.1, ?_⟩⟩
    have : t = 0 := le_antisymm ht ht0
    simp [this]
  | succ j ih =>
    intro hj
    obtain ⟨ha, hb, hc⟩ := ih (Nat.le_of_succ_le hj)
    have hF : T.F^[j + 1] x = T.post (T.F^[j] x) := Function.iterate_succ_apply' _ _ _
    have hcT : T.cTime x (j + 1) = T.cTime x j + T.tau1 (T.F^[j] x) := rfl
    have hS := T.cTime_nonneg x j
    have Hj := H (j + 1) (by omega) hj
    rw [hF] at Hj
    rw [hF, hcT]
    obtain ⟨y, hy⟩ : ∃ y, y = T.F^[j] x := ⟨_, rfl⟩
    rw [← hy] at ha hb Hj ⊢
    have hyΩ : y ∈ T.Omega := hy ▸ iterate_F_mem_Omega hT hx j
    have hcol : T.HasCol y := hasCol_of_finiteHorizon hT hyΩ
    have hτ := T.tau1_nonneg y
    have hjR : (0 : ℝ) ≤ j := j.cast_nonneg
    have seg : ∀ u, 0 ≤ u → ‖y.1 + u • y.2 - (x.1 + (T.cTime x j + u) • x.2)‖
        ≤ 2 * c₀ * j * (T.cTime x j + u) := fun u hu => shadow_step hb ha hu
    obtain ⟨i, z, hs, -⟩ := (post_mem_MPos hcol hyΩ.2.1).2
    have hjump : ‖(T.post y).2 - y.2‖ ≤ 2 * c₀ := by
      rw [norm_post_snd_sub hcol hs]
      linarith [Hj i z hs]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · have : (T.post y).2 - x.2 = ((T.post y).2 - y.2) + (y.2 - x.2) := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      linarith
    · rw [post_fst hcol]
      have := seg _ hτ
      nlinarith [mul_nonneg hc₀ (add_nonneg hS hτ)]
    · intro t ht0 ht
      rcases le_or_gt t (T.cTime x j) with h | h
      · obtain ⟨w, hw, hwb⟩ := hc t ht0 h
        exact ⟨w, hw, hwb.trans (by nlinarith [mul_nonneg hc₀ ht0])⟩
      · have hmem : y.1 + (t - T.cTime x j) • y.2 ∈ T.config := by
          rcases ht.eq_or_lt with e | e
          · have : t - T.cTime x j = T.tau1 y := by linarith
            rw [this, ← post_fst hcol]
            exact (post_mem_Omega hcol hyΩ.2.1).1
          · exact (flow0_mem_Omega hyΩ (by linarith : 0 ≤ t - T.cTime x j)
              (fun hcb => by have := hcb.2; linarith)).1
        refine ⟨_, hmem, ?_⟩
        have := seg (t - T.cTime x j) (by linarith)
        rw [add_sub_cancel] at this
        exact this.trans (by nlinarith [mul_nonneg hc₀ ht0])

/-- **Paper `def:mild-tangency`** Mild tangency. There are `c₀ ∈ (0,1)` (`c₀ = cos φ₀`,
`φ₀ ∈ (0,π/2)`) and `M` such that no orbit has more than `M` consecutive near-tangent collisions:
for every `x ∈ Ω` and every `k`, among the `M + 1` consecutive collisions `k+1, …, k+M+1` of the
orbit of `x` (`𝓕^[j] x` is the state just after the `j`-th one, with the outgoing velocity) at
least one has `cos φ = ⟪p₊, n⟫ ≥ c₀`, where `n` is the unit normal of the obstacle `(i,z)` at
the collision point. -/
theorem mild_tangency (hT : T.FiniteHorizon) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∃ M : ℕ, ∀ x ∈ T.Omega, ∀ k : ℕ,
      ∃ j, k < j ∧ j ≤ k + M + 1 ∧ ∃ i z, ‖(T.F^[j] x).1 - T.ctr i z‖ = T.radius i ∧
        c₀ ≤ ⟪(T.F^[j] x).2, (T.radius i)⁻¹ • ((T.F^[j] x).1 - T.ctr i z)⟫ := by
  obtain ⟨L, hL0, d, hd, hL⟩ := exists_deep_horizon hT
  obtain ⟨τmin, hg⟩ := T.exists_gapBound hT
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * L / τmin)
  have hM' : 2 * L ≤ M * τmin := (div_le_iff₀ hg.1).1 hM
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀, c₀ = min (1 / 2) (d / (4 * ((M : ℝ) + 1) * (L + 1))) := ⟨_, rfl⟩
  have hden : 0 < 4 * ((M : ℝ) + 1) * (L + 1) := by positivity
  have hc₀ : 0 < c₀ := by rw [hc₀def]; exact lt_min (by norm_num) (by positivity)
  have hc₁ : c₀ ≤ 1 / 2 := by rw [hc₀def]; exact min_le_left _ _
  have hc₂ : c₀ * (4 * ((M : ℝ) + 1) * (L + 1)) ≤ d := by
    have : c₀ ≤ d / (4 * ((M : ℝ) + 1) * (L + 1)) := by rw [hc₀def]; exact min_le_right _ _
    exact (le_div_iff₀ hden).1 this
  refine ⟨c₀, hc₀, by linarith, M, fun x hx k => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨y, hy⟩ : ∃ y, y = T.F^[k] x := ⟨_, rfl⟩
  have hyΩ : y ∈ T.Omega := hy ▸ iterate_F_mem_Omega hT hx k
  have H : ∀ j, 1 ≤ j → j ≤ M + 1 → ∀ i z, ‖(T.F^[j] y).1 - T.ctr i z‖ = T.radius i →
      ⟪(T.F^[j] y).2, (T.radius i)⁻¹ • ((T.F^[j] y).1 - T.ctr i z)⟫ ≤ c₀ := by
    intro j hj1 hjM i z hs
    have e : T.F^[j] y = T.F^[j + k] x := by rw [hy, Function.iterate_add_apply]
    rw [e] at hs ⊢
    exact (hno (j + k) (by omega) (by omega) i z hs).le
  obtain ⟨-, -, hc⟩ := shadow hT hyΩ hc₀.le H (M + 1) le_rfl
  have hcT : 2 * L ≤ T.cTime y (M + 1) :=
    hM'.trans (hg.le_cTime hyΩ.2.1 M fun n _ =>
      hasCol_of_finiteHorizon hT (iterate_F_mem_Omega hT hyΩ n))
  obtain ⟨s, hs, i, z, hdeep⟩ := hL (y.1 + L • y.2) y.2 hyΩ.2.1
  have hLs : L + s ≤ 2 * L := by linarith [(abs_le.1 hs).2]
  obtain ⟨w, hw, hwb⟩ := hc (L + s) (by linarith [(abs_le.1 hs).1]) (by linarith)
  have hr := mem_config_iff.1 hw i z
  have e : y.1 + L • y.2 + s • y.2 = y.1 + (L + s) • y.2 := by rw [add_smul, add_assoc]
  rw [e] at hdeep
  have tri : ‖w - T.ctr i z‖
      ≤ ‖w - (y.1 + (L + s) • y.2)‖ + ‖y.1 + (L + s) • y.2 - T.ctr i z‖ := by
    have : w - T.ctr i z
        = (w - (y.1 + (L + s) • y.2)) + (y.1 + (L + s) • y.2 - T.ctr i z) := by abel
    rw [this]
    exact norm_add_le _ _
  have hpos : 0 < c₀ * ((M : ℝ) + 1) := by positivity
  have hsmall : 2 * c₀ * ((M + 1 : ℕ) : ℝ) * (L + s) < d := by
    push_cast
    have h1 : 2 * (c₀ * ((M : ℝ) + 1)) * (L + s) ≤ 2 * (c₀ * ((M : ℝ) + 1)) * (2 * L) :=
      mul_le_mul_of_nonneg_left hLs (by positivity)
    nlinarith
  linarith

end Table

end Billiard3D

end
