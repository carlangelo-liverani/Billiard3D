module

public import Billiard3D.StandardPairs.TableParams

/-!
# Steps (Paper `sec:steps`), and the tangency of a standard pair (Paper `sec:tang`)

`T` is a table, `P : Params` with `T.IsConst P.toTableConst`, `W` the graph of a pair `ℓ`, `(i,z)`
an obstacle of the periodic lift ("same obstacle" means the same `(i,z)`).

## Definitions
* `Table.hAt T W i z`: the paper's `h` (`eq:hdef`) with the origin at the centre of `(i,z)`; `Table.Dc`,
  `Table.S₀`, `Table.Dm`, `Table.Strata`: `D_c = {h<0}`, `𝒮₀ = {h=0}`, `D_f = {h>0}`, `𝒮_b = {h=b}`.
* `Table.ColNow x`: `x` is at a collision (at time `0`), in the ingoing or outgoing representation.
* `Table.IsStepOn c W t i z`: `t` is an (admissible) step, with obstacle `(i,z)`; `Table.IsStep`.
* `Table.IsReady c W`.
* `Table.TypeF`, `Table.TypeT`, `Table.TypeN`; `Table.NearTangent`.

## Time intervals
A collision at time `t > 0` is an inward crossing (`Table.IsCol`), and the collisions up to time `t`
are those in `(0,t]`. The closed interval `[0,t+τmin/4]` in the definition of step, and the interval
`(-τmin/4, τmin/4]` in that of ready pair, contain the time `0`: no point of the leaf is at a
collision (`¬ ColNow`). Grazing contacts are allowed everywhere.

## Constants
All the constants are explicit functions of `c : TableConst` and `b`: `c.R₀`, `c.Clip b` (the
constant `C` of `eq:h-lip`), `c.Cg b` (`C_g`), `c.Cτ b`, `c.C' b` (`eq:lines-close`) and the
threshold `c.δ₀ b > 0`. "`δ` small enough" is `P.δ ≤ P.δ₀ P.b`.
-/

@[expose] public section

open Metric RealInnerProductSpace Set

noncomputable section

namespace Billiard3D

/-! ## Constants -/

namespace TableConst

variable (c : TableConst) (b : ℝ)

/-- `κ⁻¹ + τmax + 1`, a bound for `‖q‖` on `D`, with the origin at the centre of an obstacle that
some point of the pair reaches within time `τmax`. -/
def R₀ : ℝ := c.κ⁻¹ + c.τmax + 1

/-- The constant `C` of Paper `eq:h-lip`. -/
def Clip : ℝ := lipH b⁻¹ c.R₀ + lipS b⁻¹ c.R₀

/-- The constant `C_g = 1 + 2C` of the paper. -/
def Cg : ℝ := 1 + 2 * c.Clip b

/-- The constant `C_τ` of Paper `eq:tauO`. -/
def Cτ : ℝ := √2 * (lipS b⁻¹ c.R₀ + √(lipH b⁻¹ c.R₀))

/-- The constant `C' = 2 + 2 τmax b⁻¹` of Paper `eq:lines-close`. -/
def C' : ℝ := 2 + 2 * c.τmax * b⁻¹

/-- The threshold for `δ`. -/
def δ₀ : ℝ := min ((c.τmin / (8 * (c.Cτ b + 1))) ^ 2) (c.τmin / (8 * (c.C' b + 1)))

variable {c b}

lemma R₀_pos : 0 < c.R₀ := by
  have := inv_pos.2 c.κ_pos
  have := c.τmax_pos
  unfold R₀; linarith

lemma lipS_nonneg (hb : 0 < b) : 0 ≤ lipS b⁻¹ c.R₀ := by
  have := c.R₀_pos
  unfold lipS; positivity

lemma lipH_nonneg (hb : 0 < b) : 0 ≤ lipH b⁻¹ c.R₀ := by
  have := c.R₀_pos
  have := c.lipS_nonneg hb
  unfold lipH; positivity

lemma Clip_nonneg (hb : 0 < b) : 0 ≤ c.Clip b := add_nonneg (c.lipH_nonneg hb) (c.lipS_nonneg hb)

lemma one_le_Cg (hb : 0 < b) : 1 ≤ c.Cg b := by
  have := c.Clip_nonneg hb
  unfold Cg; linarith

lemma Cτ_nonneg (hb : 0 < b) : 0 ≤ c.Cτ b := by
  have := c.lipS_nonneg hb
  unfold Cτ; positivity

lemma C'_nonneg (hb : 0 < b) : 0 ≤ c.C' b := by
  have := c.τmax_pos
  unfold C'; positivity

lemma δ₀_pos (hb : 0 < b) : 0 < c.δ₀ b := by
  have h1 := c.Cτ_nonneg hb
  have h2 := c.C'_nonneg hb
  have h3 := c.τmin_pos
  exact lt_min (by positivity) (by positivity)

/-- What `δ ≤ δ₀` gives. -/
lemma small (hb : 0 < b) {δ : ℝ} (hδ : δ ≤ c.δ₀ b) :
    c.Cτ b * √δ < c.τmin / 8 ∧ c.C' b * δ < c.τmin / 8 := by
  have h1 := c.Cτ_nonneg hb
  have h2 := c.C'_nonneg hb
  have h3 := c.τmin_pos
  constructor
  · have k : √δ ≤ c.τmin / (8 * (c.Cτ b + 1)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, hδ.trans (min_le_left _ _)⟩
    rw [le_div_iff₀ (by positivity)] at k
    rcases (Real.sqrt_nonneg δ).eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · linarith
  · have k : δ ≤ c.τmin / (8 * (c.C' b + 1)) := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at k
    rcases le_or_gt δ 0 with h0 | h0
    · nlinarith [mul_nonneg h2 (neg_nonneg.2 h0)]
    · linarith

end TableConst

namespace Table

/-! ## Definitions -/

section Defs

variable (T : Table) (c : TableConst) (W : StdGraph)

/-- The paper's `h(ξ) = ‖q_⊥(ξ)‖² - κ⁻²` (`eq:hdef`), with the origin at the centre of the obstacle
`(i,z)`, whose radius is `κ⁻¹`. -/
def hAt (i : Fin T.k) (z : Fin 3 → ℤ) (ξ : E2) : ℝ := tanH (T.ctr i z) (T.radius i) (W.phase ξ)

/-- **Paper `txt:5.1` (part 1 of 4: the strata)** The stratum `𝒮_b = {h = b}`. -/
def Strata (i : Fin T.k) (z : Fin 3 → ℤ) (b : ℝ) : Set E2 := {ξ ∈ W.D | T.hAt W i z ξ = b}

/-- **Paper `txt:5.1` (part 2 of 4: the colliding part)** The colliding part `D_c = {h < 0}`. -/
def Dc (i : Fin T.k) (z : Fin 3 → ℤ) : Set E2 := {ξ ∈ W.D | T.hAt W i z ξ < 0}

/-- **Paper `txt:5.1` (part 3 of 4: the free part)** The free part `D_f = {h > 0}`. -/
def Dm (i : Fin T.k) (z : Fin 3 → ℤ) : Set E2 := {ξ ∈ W.D | 0 < T.hAt W i z ξ}

/-- The tangency set `𝒮₀ = {h = 0}`. -/
def S₀ (i : Fin T.k) (z : Fin 3 → ℤ) : Set E2 := T.Strata W i z 0

/-- The state `x` is at a collision, at time `0`: `q` is on an obstacle and `p` is not tangent to
it. Both representatives of the collision, ingoing and outgoing, are included. -/
def ColNow (x : E3 × E3) : Prop :=
  ∃ i z, ‖x.1 - T.ctr i z‖ = T.radius i ∧ ⟪x.2, x.1 - T.ctr i z⟫ ≠ 0

/-- **Paper `def:step`** **Paper `txt:5.2` (part 1 of 7: the definition of step)** `t` is an admissible step for the pair with
graph `W`, with the obstacle `(i,z)`: `t ∈ [τmin/4, τmax]`, each point of the leaf has at most one
collision in `[0, t+τmin/4]`, always with `(i,z)`, and the collisions in this interval occur in
`[τmin/4, t-τmin/4]`. (A collision at time `0` is excluded by `not_colNow`; if the first collision
is at a time `≤ t+τmin/4`, then it is with `(i,z)`, its time is in `[τmin/4, t-τmin/4]` and there
is no second one up to time `t+τmin/4`.) If no point collides, `(i,z)` is arbitrary. -/
structure IsStepOn (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) : Prop where
  le_t : c.τmin / 4 ≤ t
  t_le : t ≤ c.τmax
  not_colNow : ∀ ξ ∈ W.D, ¬ T.ColNow (W.phase ξ)
  col : ∀ ξ ∈ W.D, T.ColBy (W.phase ξ) (t + c.τmin / 4) →
    T.IsCol (W.phase ξ) i z (T.tau1 (W.phase ξ)) ∧
      c.τmin / 4 ≤ T.tau1 (W.phase ξ) ∧ T.tau1 (W.phase ξ) ≤ t - c.τmin / 4 ∧
      ¬ T.ColBy (T.F (W.phase ξ)) (t + c.τmin / 4 - T.tau1 (W.phase ξ))

/-- `t` is an (admissible) step for the pair with graph `W`. -/
def IsStep (t : ℝ) : Prop := ∃ i z, T.IsStepOn c W t i z

/-- **Paper `def:ready`** **Paper `txt:5.2` (part 2 of 7: the definition of ready pair)** The pair with graph `W` is ready: no
point of the leaf collides in the time interval `(-τmin/4, τmin/4]`. Past collisions of `(q,p)`
are the future collisions of `(q,-p)`. -/
structure IsReady : Prop where
  not_colNow : ∀ ξ ∈ W.D, ¬ T.ColNow (W.phase ξ)
  past : ∀ ξ ∈ W.D, ∀ i z s, T.IsCol (W.pos ξ, -W.vel ξ) i z s → c.τmin / 4 ≤ s
  future : ∀ ξ ∈ W.D, ¬ T.ColBy (W.phase ξ) (c.τmin / 4)

/-- **Paper `def:types` (part 1 of 3: type F)** **Paper `txt:5.2` (part 3 of 7: type F)** Type F (free flight): no point of the leaf collides in `[0,t]`. (For a step no collision is at
time `0`.) -/
def TypeF (t : ℝ) : Prop := ∀ ξ ∈ W.D, ¬ T.ColBy (W.phase ξ) t

/-- **Paper `def:types` (part 2 of 3: type T)** **Paper `txt:5.2` (part 4 of 7: type T)** Type T (transversal): some point collides and `sup_D h < -δ`. -/
def TypeT (δ t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) : Prop :=
  (∃ ξ ∈ W.D, T.ColBy (W.phase ξ) t) ∧ sSup (T.hAt W i z '' W.D) < -δ

/-- **Paper `def:types` (part 3 of 3: type N)** **Paper `txt:5.2` (part 5 of 7: type N)** Type N (near tangent): some point collides and `sup_D h ≥ -δ`. -/
def TypeN (δ t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) : Prop :=
  (∃ ξ ∈ W.D, T.ColBy (W.phase ξ) t) ∧ -δ ≤ sSup (T.hAt W i z '' W.D)

/-- **Paper `txt:5.1` (part 4 of 4: the definition of near tangency)** The pair with graph `W` is near
tangency, with the obstacle `(i,z)`: this is the first obstacle hit by some point of the pair (the
obstacle `B_{j_*}` of Paper `sec:tang`), and on `D` we have `|h| ≤ C_g δ` and `⟪q,p⟫ ≤ 0`. Here
`C_g = 1 + 2C`, with `C` the constant of `Table.h_lip_pair`. -/
structure NearTangent (b δ : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) : Prop where
  first : ∃ ξ ∈ W.D, T.IsCol (W.phase ξ) i z (T.tau1 (W.phase ξ)) ∧ T.tau1 (W.phase ξ) ≤ c.τmax
  abs_h_le : ∀ ξ ∈ W.D, |T.hAt W i z ξ| ≤ c.Cg b * δ
  inner_nonpos : ∀ ξ ∈ W.D, tanS (T.ctr i z) (W.phase ξ) ≤ 0

/-- The infimum `τ_G` of the first collision times of the points of the leaf. -/
def tauG : ℝ := sInf ((fun ξ => T.tau1 (W.phase ξ)) '' W.D)

/-- The line `q + s p` of some point of the leaf meets the obstacle `(i,z)` at a time
`s ∈ [0, τmax]`. -/
def Meets (i : Fin T.k) (z : Fin 3 → ℤ) : Prop :=
  ∃ ξ ∈ W.D, ∃ s, 0 ≤ s ∧ s ≤ c.τmax ∧ ‖W.pos ξ + s • W.vel ξ - T.ctr i z‖ ≤ T.radius i

end Defs

/-! ## Points and one obstacle -/

section Points

variable {T : Table} {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ}

/-- The line from `x` collides with `(i,z)` at time `s` iff `h < 0` and `s = τ > 0`, with `τ` the
explicit time of Paper `eq:tau-explicit`. -/
lemma isCol_iff_tan (hp : ‖x.2‖ = 1) {s : ℝ} : T.IsCol x i z s ↔
    0 < s ∧ tanH (T.ctr i z) (T.radius i) x < 0 ∧ s = tanTau (T.ctr i z) (T.radius i) x := by
  have hr := T.radius_pos i
  constructor
  · intro hc
    refine ⟨hc.1, ((hit hc).tangent_iff hr hp).2.1 ?_, ((hit hc).tau_explicit hr hp).2.1⟩
    show ⟪x.2, (T.radius i)⁻¹ • (x.1 + s • x.2 - T.ctr i z)⟫ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hr) hc.2.2
  · rintro ⟨h0, h1, rfl⟩
    refine ⟨h0, (entry_time hr hp h1).2.1, ?_⟩
    have h2 : 0 < √(-tanH (T.ctr i z) (T.radius i) x) := Real.sqrt_pos.2 (by linarith)
    rw [line_inner hp, real_inner_comm, ← tanS, tanTau, mul_tanCos hr]
    linarith

/-- A point of the phase space which is not at a collision is in `Ω`. -/
lemma mem_Omega_of_not_colNow (hq : x.1 ∈ T.config) (hp : ‖x.2‖ = 1) (hn : ¬ T.ColNow x) :
    x ∈ T.Omega :=
  ⟨hq, hp, fun i z hs => by
    by_contra h
    exact hn ⟨i, z, hs, fun h0 => h h0.ge⟩⟩

/-- If `x ∈ Ω` has no collision up to time `u + v`, then its state at time `u > 0` is not at a
collision, had no collision in the last time `u` and has none in the next time `v`. -/
lemma ready_point (hx : x ∈ T.Omega) {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hn : ¬ T.ColBy x (u + v)) : ¬ T.ColNow (flow0 u x) ∧
    (∀ i z s, T.IsCol ((flow0 u x).1, -(flow0 u x).2) i z s → u ≤ s) ∧
    ¬ T.ColBy (flow0 u x) v := by
  have h1 : ¬ T.ColBy x u := fun h => hn (h.mono (by linarith))
  refine ⟨?_, ?_, (flow0_add_aux hu.le hv hn).2.1⟩
  · rintro ⟨i, z, hs, h0⟩
    exact h0 (contact_tangent hx hu h1 hs)
  · intro i z s hc
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, hs, hneg⟩ := hc
    have e : (flow0 u x).1 + s • -(flow0 u x).2 = x.1 + (u - s) • x.2 := by
      simp only [flow0]; module
    simp only [e] at hs hneg
    have := contact_tangent hx (sub_pos.2 hlt) (fun h => h1 (h.mono (by linarith))) hs
    simp only [flow0, inner_neg_left, this] at hneg
    simp at hneg

/-- Two consecutive collisions are at most `τmax` apart: if the last collision of `x` was at a time
`≤ -s₀` and `x` is not at a collision, then the next one is at a time `≤ τmax - s₀`. -/
lemma IsConst.tau1_le_sub {c : TableConst} (h : T.IsConst c) (hq : x.1 ∈ T.config)
    (hp : ‖x.2‖ = 1) (hn : ¬ T.ColNow x) {s₀ : ℝ}
    (hpast : ∀ i z s, T.IsCol (x.1, -x.2) i z s → s₀ ≤ s) : T.tau1 x ≤ c.τmax - s₀ := by
  have hn' : ¬ T.ColNow (x.1, -x.2) := by
    rintro ⟨i, z, hs, h0⟩
    exact hn ⟨i, z, hs, fun h => h0 (by simp [h])⟩
  have hp' : ‖-x.2‖ = 1 := by rw [norm_neg, hp]
  have hrΩ : (x.1, -x.2) ∈ T.Omega := mem_Omega_of_not_colNow hq hp' hn'
  have hxΩ := mem_Omega_of_not_colNow hq hp hn
  have hrc := (h.flight _ hrΩ).1
  obtain ⟨s, hs⟩ : ∃ s, s = T.tau1 (x.1, -x.2) := ⟨_, rfl⟩
  obtain ⟨i, z, hc⟩ := isCol_tau1 hrc
  rw [← hs] at hc
  have hs0 := hc.1
  -- the state just after the last collision
  obtain ⟨y, hy⟩ : ∃ y, y = flow0 (-s) x := ⟨_, rfl⟩
  have hyx : flow0 s y = x := by
    rw [hy, flow0_flow0]; simp [flow0]
  have hy1 : y.1 = x.1 + s • -x.2 := by rw [hy]; simp only [flow0]; module
  have hy2 : y.2 = x.2 := by rw [hy]; rfl
  have hyM : y ∈ T.MPos := by
    refine ⟨by rw [hy2, hp], i, z, by rw [hy1]; exact hc.2.1, ?_⟩
    have := hc.2.2
    simp only [inner_neg_left] at this
    rw [hy1, hy2]
    linarith
  have hyn : ¬ T.ColBy y s := not_colBy_iff.2 fun j w u hcu => by
    by_contra hle
    push Not at hle
    have e : y.1 + u • y.2 = x.1 + (s - u) • -x.2 := by rw [hy1, hy2]; module
    obtain ⟨a1, a2, a3⟩ := hcu
    rw [e] at a2 a3
    rw [hy2] at a3
    rcases hle.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_smul, add_zero] at a2 a3
      exact hn ⟨j, w, a2, a3.ne⟩
    · have hnb : ¬ T.ColBy (x.1, -x.2) (s - u) := fun hb => by
        have := hb.2
        rw [← hs] at this
        linarith
      have := contact_tangent hrΩ (sub_pos.2 hlt) hnb a2
      simp only [inner_neg_left] at this
      linarith
  obtain ⟨b1, b2⟩ := h.flight y (M_subset_Omega (MPos_subset_M hyM))
  have b3 := tau1_flow0 hs0.le hyn b1
  rw [hyx] at b3
  have := hpast i z s hc
  linarith

end Points

/-! ## Standard graphs and one obstacle -/

section Graph

variable {T : Table} {P : Params} (hP : T.IsConst P.toTableConst) {α : ℝ} {W : StdGraph}
  (hα : 0 ≤ α) (hW : P.IsGraph α W) {i j : Fin T.k} {z w : Fin 3 → ℤ} {ξ ξ' : E2}

include hP in
/-- `2δ ≤ 1` for the pairs of a table. -/
lemma IsConst.two_δ_le (i : Fin T.k) : 2 * P.δ ≤ 1 := by
  have := hP.τmin_lt_one i
  linarith [P.δ_le, P.b_le]

include hα hW in
/-- `‖𝐏(ξ) - 𝐏(ξ')‖ ≤ b⁻¹ ‖𝐆(ξ) - 𝐆(ξ')‖`. -/
lemma norm_vel_sub_le_inv (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    ‖W.vel ξ - W.vel ξ'‖ ≤ P.b⁻¹ * ‖W.pos ξ - W.pos ξ'‖ := by
  rw [le_inv_mul_iff₀ P.b_pos]
  exact (W.norm_vel_sub_bounds hα P.b_pos.le hW.cone hξ' hξ).2

include hα hW in
/-- **Paper `eq:lines-close`** `‖q(ξ) + s p(ξ) - q(ξ') - s p(ξ')‖ < C' δ` for `s ∈ [0,τmax]`, with
`C' = 2 + 2 τmax b⁻¹`. -/
theorem lines_close (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ P.τmax) :
    ‖(W.pos ξ + s • W.vel ξ) - (W.pos ξ' + s • W.vel ξ')‖ < P.C' P.b * P.δ := by
  have e : (W.pos ξ + s • W.vel ξ) - (W.pos ξ' + s • W.vel ξ') =
      (W.pos ξ - W.pos ξ') + s • (W.vel ξ - W.vel ξ') := by module
  have h1 := hW.norm_pos_sub_lt hξ hξ'
  have h2 := norm_vel_sub_le_inv hα hW hξ hξ'
  have hb := inv_pos.2 P.b_pos
  have h3 : s * ‖W.vel ξ - W.vel ξ'‖ ≤ P.τmax * (P.b⁻¹ * (2 * P.δ)) :=
    mul_le_mul hs (h2.trans (mul_le_mul_of_nonneg_left h1.le hb.le)) (norm_nonneg _)
      P.τmax_pos.le
  have h4 := norm_add_le (W.pos ξ - W.pos ξ') (s • (W.vel ξ - W.vel ξ'))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at h4
  rw [e, TableConst.C']
  linarith

include hP hW in
/-- `‖q‖ ≤ κ⁻¹ + τmax + 2δ ≤ R₀` on `D`, with the origin at the centre of an obstacle that some
point of the pair reaches. -/
lemma Meets.norm_le (hm : T.Meets P.toTableConst W i z) (hξ : ξ ∈ W.D) :
    ‖W.pos ξ - T.ctr i z‖ ≤ P.R₀ := by
  obtain ⟨ζ, hζ, s, h0, hs, hle⟩ := hm
  have e : W.pos ξ - T.ctr i z = (W.pos ξ - W.pos ζ) +
      ((W.pos ζ + s • W.vel ζ - T.ctr i z) - s • W.vel ζ) := by abel
  have h1 := hW.norm_pos_sub_lt hξ hζ
  have h2 := norm_add_le (W.pos ξ - W.pos ζ) ((W.pos ζ + s • W.vel ζ - T.ctr i z) - s • W.vel ζ)
  have h3 := norm_sub_le (W.pos ζ + s • W.vel ζ - T.ctr i z) (s • W.vel ζ)
  rw [norm_smul, W.norm_vel, mul_one, Real.norm_eq_abs, abs_of_nonneg h0] at h3
  have := hP.two_δ_le i
  have := hP.radius_le i
  rw [e, TableConst.R₀]
  linarith

include hP hα hW in
/-- **Paper `eq:h-lip`** For all `ξ, ξ' ∈ D`, and every obstacle that some point of the pair reaches
within time `τmax`, `|h(ξ) - h(ξ')| + |⟪q,p⟫(ξ) - ⟪q,p⟫(ξ')| ≤ C ‖q(ξ) - q(ξ')‖`, with the constant
`C = TableConst.Clip c b` depending only on the table and on `b`. -/
theorem h_lip_pair (hm : T.Meets P.toTableConst W i z) (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    |T.hAt W i z ξ - T.hAt W i z ξ'| +
        |tanS (T.ctr i z) (W.phase ξ) - tanS (T.ctr i z) (W.phase ξ')| ≤
      P.Clip P.b * ‖W.pos ξ - W.pos ξ'‖ :=
  h_lip (y := W.phase ξ) (y' := W.phase ξ') (W.norm_vel ξ) (W.norm_vel ξ')
    (hm.norm_le hP hW hξ) (hm.norm_le hP hW hξ') (norm_vel_sub_le_inv hα hW hξ hξ')

include hP hα hW in
/-- **Paper `lem:two-point`**, **Paper `eq:half-hoelder`** For `ξ, ξ' ∈ D_c`, and every obstacle that
some point of the pair reaches within time `τmax`, with `cos φ`, `τ`, `q₋` as in the paper
`eq:tau-explicit`, `|cos φ - cos φ'| + |τ - τ'| + ‖q₋ - q₋'‖ ≤ C ‖q - q'‖^{1/2}`. The constant
depends only on the table (through `c` and the radius of the obstacle, one of finitely many) and
on `b`. -/
theorem two_point_pair (hm : T.Meets P.toTableConst W i z) (hξ : ξ ∈ T.Dc W i z)
    (hξ' : ξ' ∈ T.Dc W i z) :
    |tanCos (T.ctr i z) (T.radius i) (W.phase ξ) - tanCos (T.ctr i z) (T.radius i) (W.phase ξ')| +
        |tanTau (T.ctr i z) (T.radius i) (W.phase ξ) -
          tanTau (T.ctr i z) (T.radius i) (W.phase ξ')| +
        ‖tanPoint (T.ctr i z) (T.radius i) (W.phase ξ) -
          tanPoint (T.ctr i z) (T.radius i) (W.phase ξ')‖ ≤
      hoelC (T.radius i) P.b⁻¹ P.R₀ * ‖W.pos ξ - W.pos ξ'‖ ^ (1 / 2 : ℝ) :=
  tan_half_hoelder (y := W.phase ξ) (y' := W.phase ξ') (T.radius_pos i) (inv_pos.2 P.b_pos).le
    (W.norm_vel ξ) (W.norm_vel ξ') (hm.norm_le hP hW hξ.1) (hm.norm_le hP hW hξ'.1)
    (norm_vel_sub_le_inv hα hW hξ.1 hξ'.1)
    ((hW.norm_pos_sub_lt hξ.1 hξ'.1).le.trans (hP.two_δ_le i))

include hP hα hW in
/-- `|⟪q,p⟫(ξ) - ⟪q,p⟫(ξ')| ≤ C_τ δ^{1/2}` on `D`. -/
lemma tanS_sub_le (hm : T.Meets P.toTableConst W i z) (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    |tanS (T.ctr i z) (W.phase ξ) - tanS (T.ctr i z) (W.phase ξ')| ≤ P.Cτ P.b * √P.δ := by
  have hS := abs_tanS_sub_le (c := T.ctr i z) (y := W.phase ξ) (y' := W.phase ξ')
    (W.norm_vel ξ) (hm.norm_le hP hW hξ') (norm_vel_sub_le_inv hα hW hξ hξ')
  have hd := (hW.norm_pos_sub_lt hξ hξ').le
  change _ ≤ _ * ‖W.pos ξ - W.pos ξ'‖ at hS
  have h2 := hP.two_δ_le i
  have hδ := P.δ_pos
  have hd' : ‖W.pos ξ - W.pos ξ'‖ ≤ √2 * √P.δ := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact hd.trans (Real.le_sqrt_of_sq_le (by nlinarith))
  have h3 := hS.trans (mul_le_mul_of_nonneg_left hd' (P.lipS_nonneg P.b_pos))
  have h4 : 0 ≤ √2 * √(lipH P.b⁻¹ P.R₀) * √P.δ := by positivity
  rw [TableConst.Cτ]
  linarith

include hP hα hW in
/-- **Paper `eq:tauO`** For every obstacle `O` that the line of some point of the pair meets at a time
in `[0,τmax]`, `|τ_O(ξ) - τ_O(ξ')| ≤ C_τ δ^{1/2}` if `h_O(ξ), h_O(ξ') < 0`; `C_τ` depends only on
the table and on `b`. -/
theorem tauO_sub_le (hm : T.Meets P.toTableConst W i z) (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) :
    |tanTau (T.ctr i z) (T.radius i) (W.phase ξ) -
      tanTau (T.ctr i z) (T.radius i) (W.phase ξ')| ≤ P.Cτ P.b * √P.δ := by
  have hr := T.radius_pos i
  have hR := hm.norm_le hP hW hξ
  have hR' := hm.norm_le hP hW hξ'
  have hpp := norm_vel_sub_le_inv hα hW hξ hξ'
  have hS := abs_tanS_sub_le (c := T.ctr i z) (y := W.phase ξ) (y' := W.phase ξ')
    (W.norm_vel ξ) hR' hpp
  have hH := abs_tanH_sub_le (c := T.ctr i z) (r := T.radius i) (y := W.phase ξ)
    (y' := W.phase ξ') (W.norm_vel ξ) (W.norm_vel ξ') hR hR' hpp
  have hd := (hW.norm_pos_sub_lt hξ hξ').le
  change _ ≤ _ * ‖W.pos ξ - W.pos ξ'‖ at hS hH
  have hL := P.lipS_nonneg P.b_pos
  have hLh := P.lipH_nonneg P.b_pos
  have h2 := hP.two_δ_le i
  have hδ := P.δ_pos
  have e : tanTau (T.ctr i z) (T.radius i) (W.phase ξ) -
      tanTau (T.ctr i z) (T.radius i) (W.phase ξ') =
      -(tanS (T.ctr i z) (W.phase ξ) - tanS (T.ctr i z) (W.phase ξ')) -
        (√(-tanH (T.ctr i z) (T.radius i) (W.phase ξ)) -
          √(-tanH (T.ctr i z) (T.radius i) (W.phase ξ'))) := by
    rw [tanTau, tanTau, mul_tanCos hr, mul_tanCos hr]; ring
  have hA : |√(-tanH (T.ctr i z) (T.radius i) (W.phase ξ)) -
      √(-tanH (T.ctr i z) (T.radius i) (W.phase ξ'))| ≤ √(lipH P.b⁻¹ P.R₀) * √(2 * P.δ) := by
    refine (abs_sqrt_sub_sqrt_le _ _).trans ?_
    rw [← Real.sqrt_mul hLh]
    refine Real.sqrt_le_sqrt ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact hH.trans (mul_le_mul_of_nonneg_left hd hLh)
  have hB : |tanS (T.ctr i z) (W.phase ξ) - tanS (T.ctr i z) (W.phase ξ')| ≤
      lipS P.b⁻¹ P.R₀ * √(2 * P.δ) :=
    hS.trans (mul_le_mul_of_nonneg_left
      (hd.trans (Real.le_sqrt_of_sq_le (by nlinarith))) hL)
  rw [e, TableConst.Cτ]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  rw [Real.sqrt_mul (by norm_num)] at hA hB
  linarith

/-- `isCol_iff_tan` for a point of a graph. -/
lemma isCol_phase_iff {s : ℝ} : T.IsCol (W.phase ξ) i z s ↔ 0 < s ∧ T.hAt W i z ξ < 0 ∧
    s = tanTau (T.ctr i z) (T.radius i) (W.phase ξ) :=
  isCol_iff_tan (x := W.phase ξ) (W.norm_vel ξ)

/-- The first collision of a point of the leaf, at a time `≤ τmax`, gives `Meets`. -/
lemma meets_of_isCol {c : TableConst} {s : ℝ} (hξ : ξ ∈ W.D) (h : T.IsCol (W.phase ξ) i z s)
    (hs : s ≤ c.τmax) : T.Meets c W i z := ⟨ξ, hξ, s, h.1.le, hs, h.2.1.le⟩

include hP hα hW in
/-- Two points of the leaf that collide with different obstacles do it at times that differ by at
least `τmin - C'δ`. -/
lemma isCol_times_ne (hξ : ξ ∈ W.D) (hξ' : ξ' ∈ W.D) {s s' : ℝ} (hc : T.IsCol (W.phase ξ) i z s)
    (hc' : T.IsCol (W.phase ξ') j w s') (hs : s ≤ P.τmax) (hne : (i, z) ≠ (j, w)) :
    P.τmin - P.C' P.b * P.δ < |s - s'| := by
  have h1 := lines_close hα hW hξ hξ' hc.1.le hs
  have h2 := hP.sep.far hc.2.1 hne
  have h3 := hc'.2.1
  change _ ≤ ‖W.pos ξ + s • W.vel ξ - _‖ at h2
  change ‖W.pos ξ' + s' • W.vel ξ' - _‖ = _ at h3
  have e : W.pos ξ + s • W.vel ξ - T.ctr j w =
      ((W.pos ξ + s • W.vel ξ) - (W.pos ξ' + s • W.vel ξ')) + (s - s') • W.vel ξ' +
        (W.pos ξ' + s' • W.vel ξ' - T.ctr j w) := by module
  have h4 := norm_add₃_le (a := (W.pos ξ + s • W.vel ξ) - (W.pos ξ' + s • W.vel ξ'))
    (b := (s - s') • W.vel ξ') (c := W.pos ξ' + s' • W.vel ξ' - T.ctr j w)
  rw [← e, h3, norm_smul, W.norm_vel, mul_one, Real.norm_eq_abs] at h4
  linarith

end Graph

/-! ## Lemma `lem:one-obstacle` -/

section Pair

variable {T : Table} {P : Params} (hP : T.IsConst P.toTableConst) {ℓ : StdPair}
  (hℓ : P.IsGenStdPairOf T ℓ) {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ}

lemma _root_.Billiard3D.Params.IsGenStdPairOf.mem_Omega (hℓ : P.IsGenStdPairOf T ℓ)
    (hn : ∀ ξ ∈ ℓ.D, ¬ T.ColNow (ℓ.phase ξ)) {ξ : E2} (hξ : ξ ∈ ℓ.D) : ℓ.phase ξ ∈ T.Omega :=
  mem_Omega_of_not_colNow (hℓ.inConfig ξ hξ) (ℓ.norm_vel ξ) (hn ξ hξ)

lemma tauG_le (T : Table) {W : StdGraph} {ξ : E2} (hξ : ξ ∈ W.D) :
    T.tauG W ≤ T.tau1 (W.phase ξ) :=
  csInf_le ⟨0, by rintro _ ⟨ζ, -, rfl⟩; exact T.tau1_nonneg _⟩ ⟨ξ, hξ, rfl⟩

lemma exists_lt_tauG (T : Table) {W : StdGraph} (hne : W.D.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ ∈ W.D, T.tau1 (W.phase ξ) < T.tauG W + ε := by
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne.image fun ξ => T.tau1 (W.phase ξ))
    (lt_add_of_pos_right (T.tauG W) hε)
  exact ⟨ξ, hξ, h⟩

include hP hℓ in
/-- Two points of the leaf whose first collisions are with the same obstacle have first collision
times that differ by at most `C_τ δ^{1/2}`. -/
lemma tau1_sub_le {ξ ξ' : E2} (hξ : ξ ∈ ℓ.D) (hξ' : ξ' ∈ ℓ.D)
    (hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)))
    (hc' : T.IsCol (ℓ.phase ξ') i z (T.tau1 (ℓ.phase ξ')))
    (hm : T.tau1 (ℓ.phase ξ) ≤ P.τmax) :
    |T.tau1 (ℓ.phase ξ) - T.tau1 (ℓ.phase ξ')| ≤ P.Cτ P.b * √P.δ := by
  have k := tauO_sub_le hP P.a_pos.le hℓ.graph (meets_of_isCol hξ hc hm) hξ hξ'
  rwa [← (isCol_phase_iff.1 hc).2.2,
    ← (isCol_phase_iff.1 hc').2.2] at k

include hP hℓ in
/-- Paper `lem:one-obstacle` (first statement). -/
theorem one_obstacle_a (hδ : P.δ ≤ P.δ₀ P.b) (hr : T.IsReady P.toTableConst ℓ.toStdGraph) :
    (∀ ξ ∈ ℓ.D, T.HasCol (ℓ.phase ξ) ∧
      T.tau1 (ℓ.phase ξ) ∈ Ioc (P.τmin / 4) (P.τmax - P.τmin / 4)) ∧
    ∃ i z, (∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) < T.tauG ℓ.toStdGraph + P.τmin / 2 →
        T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)) ∧
        T.tau1 (ℓ.phase ξ) ∈
          Icc (T.tauG ℓ.toStdGraph) (T.tauG ℓ.toStdGraph + P.Cτ P.b * √P.δ)) ∧
      ∀ ξ ∈ ℓ.D, T.tauG ℓ.toStdGraph + P.τmin / 2 ≤ T.tau1 (ℓ.phase ξ) →
        T.tauG ℓ.toStdGraph + P.τmin - P.C' P.b * P.δ ≤ T.tau1 (ℓ.phase ξ) := by
  obtain ⟨s1, s2⟩ := P.small P.b_pos hδ
  have hτ := P.τmin_pos
  have hC : 0 ≤ P.Cτ P.b * √P.δ := mul_nonneg (P.Cτ_nonneg P.b_pos) (Real.sqrt_nonneg _)
  have first : ∀ ξ ∈ ℓ.D, T.HasCol (ℓ.phase ξ) ∧
      T.tau1 (ℓ.phase ξ) ∈ Ioc (P.τmin / 4) (P.τmax - P.τmin / 4) := fun ξ hξ => by
    have h1 := (hP.flight _ (hℓ.mem_Omega hr.not_colNow hξ)).1
    exact ⟨h1, not_le.1 fun h => hr.future ξ hξ ⟨h1, h⟩,
      hP.tau1_le_sub (x := ℓ.phase ξ) (hℓ.inConfig ξ hξ) (ℓ.norm_vel ξ) (hr.not_colNow ξ hξ) (hr.past ξ hξ)⟩
  have hne : ℓ.D.Nonempty := ⟨0, hℓ.graph.zero_mem⟩
  have hmax : ∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) ≤ P.τmax := fun ξ hξ => by
    linarith [(first ξ hξ).2.2]
  obtain ⟨ξ₀, hξ₀, h₀⟩ := exists_lt_tauG T hne (by linarith : 0 < P.τmin / 4)
  have g₀ := tauG_le T hξ₀
  obtain ⟨i, z, hc₀⟩ := isCol_tau1 (first ξ₀ hξ₀).1
  have same : ∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) < T.tauG ℓ.toStdGraph + P.τmin / 2 →
      T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)) := fun ξ hξ hlt => by
    obtain ⟨j, w, hc⟩ := isCol_tau1 (first ξ hξ).1
    by_cases e : (i, z) = (j, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hc
    · exfalso
      have h1 := isCol_times_ne hP P.a_pos.le hℓ.graph hξ₀ hξ hc₀ hc (hmax _ hξ₀) e
      have h2 := tauG_le T hξ
      have h3 : |T.tau1 (ℓ.phase ξ₀) - T.tau1 (ℓ.phase ξ)| ≤ P.τmin / 2 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  refine ⟨first, i, z, fun ξ hξ hlt => ⟨same ξ hξ hlt, tauG_le T hξ, ?_⟩, fun ξ hξ hge => ?_⟩
  · have : T.tau1 (ℓ.phase ξ) - P.Cτ P.b * √P.δ ≤ T.tauG ℓ.toStdGraph := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      show _ ≤ T.tau1 (ℓ.phase ζ)
      rcases lt_or_ge (T.tau1 (ℓ.phase ζ)) (T.tauG ℓ.toStdGraph + P.τmin / 2) with h | h
      · have := tau1_sub_le hP hℓ hξ hζ (same ξ hξ hlt) (same ζ hζ h) (hmax ξ hξ)
        linarith [(abs_le.1 this).2]
      · linarith
    linarith
  · obtain ⟨j, w, hc⟩ := isCol_tau1 (first ξ hξ).1
    by_cases e : (i, z) = (j, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have := tau1_sub_le hP hℓ hξ₀ hξ hc₀ hc (hmax _ hξ₀)
      linarith [(abs_le.1 this).1]
    · have h1 := isCol_times_ne hP P.a_pos.le hℓ.graph hξ₀ hξ hc₀ hc (hmax _ hξ₀) e
      rw [abs_of_neg (by linarith)] at h1
      linarith

include hP hℓ in
/-- Paper `lem:one-obstacle` (second statement). -/
theorem one_obstacle_b (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t) :
    T.Dc ℓ.toStdGraph i z = {ξ ∈ ℓ.D | T.ColBy (ℓ.phase ξ) t} ∧
    ∀ ξ ∈ T.Dc ℓ.toStdGraph i z, ∃ hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)),
      -⟪ℓ.vel ξ, (hit hc).normal⟫ = tanCos (T.ctr i z) (T.radius i) (ℓ.phase ξ) ∧
      T.tau1 (ℓ.phase ξ) = tanTau (T.ctr i z) (T.radius i) (ℓ.phase ξ) ∧
      (hit hc).point = tanPoint (T.ctr i z) (T.radius i) (ℓ.phase ξ) := by
  obtain ⟨s1, -⟩ := P.small P.b_pos hδ
  have hτ := P.τmin_pos
  have step : ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t →
      T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)) ∧ P.τmin / 4 ≤ T.tau1 (ℓ.phase ξ) ∧
        T.tau1 (ℓ.phase ξ) ≤ t - P.τmin / 4 := fun ξ hξ h =>
    have k := hs.col ξ hξ (h.mono (by linarith))
    ⟨k.1, k.2.1, k.2.2.1⟩
  obtain ⟨ξ₀, hξ₀, h₀⟩ := hcol
  obtain ⟨a1, a2, a3⟩ := step ξ₀ hξ₀ h₀
  have key : ∀ ξ ∈ T.Dc ℓ.toStdGraph i z, T.ColBy (ℓ.phase ξ) t := by
    rintro ξ ⟨hξ, hh⟩
    have k := tauO_sub_le hP P.a_pos.le hℓ.graph
      (meets_of_isCol hξ₀ a1 (by linarith [hs.t_le])) hξ₀ hξ
    rw [← (isCol_phase_iff.1 a1).2.2] at k
    obtain ⟨k1, k2⟩ := abs_le.1 k
    have hc : T.IsCol (ℓ.phase ξ) i z (tanTau (T.ctr i z) (T.radius i) (ℓ.phase ξ)) :=
      isCol_phase_iff.2 ⟨by linarith, hh, rfl⟩
    exact ⟨⟨_, i, z, hc⟩, (tau1_le hc).trans (by linarith)⟩
  refine ⟨Set.ext fun ξ => ⟨fun h => ⟨h.1, key ξ h⟩, fun h => ⟨h.1, ?_⟩⟩, fun ξ hξ => ?_⟩
  · exact (isCol_phase_iff.1 (step ξ h.1 h.2).1).2.1
  · have hc := (step ξ hξ.1 (key ξ hξ)).1
    exact ⟨hc, (hit hc).tau_explicit (T.radius_pos i) (ℓ.norm_vel ξ)⟩

include hP hℓ in
/-- **Paper `lem:one-obstacle`** Let `ℓ` be a generalized standard pair of `T` and
`δ ≤ c.δ₀ b`, a positive threshold that depends only on the table and on `b`.

If `ℓ` is ready, every point of the leaf has a first collision, at a time in
`(τmin/4, τmax - τmin/4]`. With `τ_G` the infimum of these times, the points that collide in
`[τ_G, τ_G + τmin/2)` collide with the same obstacle, at times in `[τ_G, τ_G + C_τ δ^{1/2}]`, and
the other points do not collide before `τ_G + τmin - C'δ`.

Moreover, if `t` is a step for `ℓ`, with the obstacle `(i,z)`, and some point collides in `[0,t]`, then
`D_c` is the set of the points of `D` that collide in `[0,t]`, and on `D_c` `eq:tau-explicit`
holds: `cos φ = -⟪p,n⟫ = κ√(-h)`, `τ = -⟪q,p⟫ - κ⁻¹ cos φ` is the collision time,
`q₋ = q + τ p`. -/
theorem one_obstacle (hδ : P.δ ≤ P.δ₀ P.b) :
    (T.IsReady P.toTableConst ℓ.toStdGraph →
      (∀ ξ ∈ ℓ.D, T.HasCol (ℓ.phase ξ) ∧
        T.tau1 (ℓ.phase ξ) ∈ Ioc (P.τmin / 4) (P.τmax - P.τmin / 4)) ∧
      ∃ i z, (∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) < T.tauG ℓ.toStdGraph + P.τmin / 2 →
          T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)) ∧
          T.tau1 (ℓ.phase ξ) ∈
            Icc (T.tauG ℓ.toStdGraph) (T.tauG ℓ.toStdGraph + P.Cτ P.b * √P.δ)) ∧
        ∀ ξ ∈ ℓ.D, T.tauG ℓ.toStdGraph + P.τmin / 2 ≤ T.tau1 (ℓ.phase ξ) →
          T.tauG ℓ.toStdGraph + P.τmin - P.C' P.b * P.δ ≤ T.tau1 (ℓ.phase ξ)) ∧
    ∀ t i z, T.IsStepOn P.toTableConst ℓ.toStdGraph t i z →
      (∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t) →
      T.Dc ℓ.toStdGraph i z = {ξ ∈ ℓ.D | T.ColBy (ℓ.phase ξ) t} ∧
      ∀ ξ ∈ T.Dc ℓ.toStdGraph i z, ∃ hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)),
        -⟪ℓ.vel ξ, (hit hc).normal⟫ = tanCos (T.ctr i z) (T.radius i) (ℓ.phase ξ) ∧
        T.tau1 (ℓ.phase ξ) = tanTau (T.ctr i z) (T.radius i) (ℓ.phase ξ) ∧
        (hit hc).point = tanPoint (T.ctr i z) (T.radius i) (ℓ.phase ξ) :=
  ⟨one_obstacle_a hP hℓ hδ, fun _ _ _ => one_obstacle_b hP hℓ hδ⟩

/-! ## Lemma `lem:step-exists` -/

include hℓ in
/-- Second part of Paper `lem:step-exists`, for every step `t` (no smallness of `δ` is needed). -/
theorem IsStep.isReady (hs : T.IsStep P.toTableConst ℓ.toStdGraph t) {W' : StdGraph}
    (hW' : W'.leaf ⊆ T.flow t '' ℓ.leaf) : T.IsReady P.toTableConst W' := by
  obtain ⟨i, z, hs⟩ := hs
  have hτ := P.τmin_pos
  have key : ∀ ξ' ∈ W'.D, ∃ y ∈ T.Omega, ∃ u, P.τmin / 4 ≤ u ∧ W'.phase ξ' = flow0 u y ∧
      ¬ T.ColBy y (u + P.τmin / 4) := by
    intro ξ' hξ'
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, e⟩ := hW' (W'.mem_leaf hξ')
    have hxΩ := hℓ.mem_Omega hs.not_colNow hξ
    by_cases hc : T.ColBy (ℓ.phase ξ) (t + P.τmin / 4)
    · obtain ⟨-, -, k3, k4⟩ := hs.col ξ hξ hc
      refine ⟨T.F (ℓ.phase ξ), post_mem_Omega hc.1 hxΩ.2.1, t - T.tau1 (ℓ.phase ξ), by linarith,
        ?_, fun h => k4 (h.mono (by linarith))⟩
      have k5 : ¬ T.ColBy (T.F (ℓ.phase ξ)) (t - T.tau1 (ℓ.phase ξ)) :=
        fun h => k4 (h.mono (by linarith))
      rw [← e]
      exact (flow_of_colBy (n := 0) ⟨hc.1, by linarith⟩ k5).trans (flow_eq_flow0 k5)
    · refine ⟨ℓ.phase ξ, hxΩ, t, hs.le_t, ?_, hc⟩
      rw [← e]
      exact flow_eq_flow0 fun h => hc (h.mono (by linarith))
  have hq : 0 ≤ P.τmin / 4 := by linarith
  refine ⟨fun ξ' hξ' => ?_, fun ξ' hξ' j w s hc => ?_, fun ξ' hξ' => ?_⟩ <;>
    obtain ⟨y, hy, u, hu, e, hn⟩ := key ξ' hξ' <;>
    obtain ⟨r1, r2, r3⟩ := ready_point hy (by linarith : 0 < u) hq hn <;>
    rw [← e] at r1 r2 r3
  · exact r1
  · exact hu.trans (r2 j w s hc)
  · exact r3

include hP hℓ in
/-- **Paper `lem:step-exists`** If `δ ≤ c.δ₀ b`, a positive threshold that depends only on the table
and on `b`, every ready generalized standard pair `ℓ` admits a step `t`, and every generalized
standard pair whose leaf is contained in `Φ_t(𝔾(D))` is ready. The second part holds for every
step `t` of `ℓ` (`Table.IsStep.isReady`). -/
theorem step_exists (hδ : P.δ ≤ P.δ₀ P.b) (hr : T.IsReady P.toTableConst ℓ.toStdGraph) :
    ∃ t, T.IsStep P.toTableConst ℓ.toStdGraph t ∧
      ∀ ℓ' : StdPair, P.IsGenStdPairOf T ℓ' → ℓ'.leaf ⊆ T.flow t '' ℓ.leaf →
        T.IsReady P.toTableConst ℓ'.toStdGraph := by
  suffices h : ∃ t, T.IsStep P.toTableConst ℓ.toStdGraph t by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, ht, fun ℓ' _ hsub => ht.isReady hℓ hsub⟩
  obtain ⟨s1, s2⟩ := P.small P.b_pos hδ
  have hτ := P.τmin_pos
  obtain ⟨first, i, z, hin, hout⟩ := one_obstacle_a hP hℓ hδ hr
  obtain ⟨G, hG⟩ : ∃ G, G = T.tauG ℓ.toStdGraph := ⟨_, rfl⟩
  rw [← hG] at hin hout
  -- `S` is the set of the collision times in the window, `Ts` its supremum
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {s | ∃ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) = s ∧ s < G + P.τmin / 2} :=
    ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀, h₀⟩ := exists_lt_tauG T (W := ℓ.toStdGraph) ⟨0, hℓ.graph.zero_mem⟩
    (by linarith : 0 < P.τmin / 2)
  rw [← hG] at h₀
  have hS₀ : T.tau1 (ℓ.phase ξ₀) ∈ S := by rw [hS]; exact ⟨ξ₀, hξ₀, rfl, h₀⟩
  have ub1 : ∀ s ∈ S, s ≤ P.τmax - P.τmin / 4 := by
    rw [hS]; rintro _ ⟨ξ, hξ, rfl, -⟩; exact (first ξ hξ).2.2
  have ub2 : ∀ s ∈ S, s ≤ G + P.Cτ P.b * √P.δ := by
    rw [hS]; rintro _ ⟨ξ, hξ, rfl, hlt⟩; exact (hin ξ hξ hlt).2.2
  obtain ⟨Ts, hTs⟩ : ∃ Ts, Ts = sSup S := ⟨_, rfl⟩
  have le1 : Ts ≤ P.τmax - P.τmin / 4 := hTs ▸ csSup_le ⟨_, hS₀⟩ ub1
  have le2 : Ts ≤ G + P.Cτ P.b * √P.δ := hTs ▸ csSup_le ⟨_, hS₀⟩ ub2
  have le3 : ∀ s ∈ S, s ≤ Ts := fun s hs => hTs ▸ le_csSup ⟨_, ub1⟩ hs
  have h₁ := le3 _ hS₀
  have h₂ := (first ξ₀ hξ₀).2.1
  refine ⟨Ts + P.τmin / 4, i, z, by linarith, by linarith, hr.not_colNow, fun ξ hξ hcb => ?_⟩
  have hle := hcb.2
  have hwin : T.tau1 (ℓ.phase ξ) < G + P.τmin / 2 := by
    by_contra h
    have := hout ξ hξ (not_lt.1 h)
    linarith
  obtain ⟨k1, k2, -⟩ := hin ξ hξ hwin
  have k3 := le3 _ (by rw [hS]; exact ⟨ξ, hξ, rfl, hwin⟩)
  refine ⟨k1, (first ξ hξ).2.1.le, by linarith, ?_⟩
  exact hP.sep.not_colBy (MPos_subset_M (post_mem_MPos hcb.1 (ℓ.norm_vel ξ))) (by linarith)

/-! ## Lemma `lem:types` -/

/-- If some point collides in the step, the obstacle of the step is determined. -/
lemma IsStepOn.obstacle_unique {c : TableConst} {W : StdGraph} {j : Fin T.k} {w : Fin 3 → ℤ}
    (h : T.IsStepOn c W t i z) (h' : T.IsStepOn c W t j w)
    (hcol : ∃ ξ ∈ W.D, T.ColBy (W.phase ξ) t) : (i, z) = (j, w) := by
  obtain ⟨ξ, hξ, hc⟩ := hcol
  have := c.τmin_pos
  have hc' := hc.mono (by linarith : t ≤ t + c.τmin / 4)
  exact isCol_obstacle_unique (h.col ξ hξ hc').1 (h'.col ξ hξ hc').1

/-- Every step is of exactly one type. -/
lemma types_cases (T : Table) (W : StdGraph) (δ t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) :
    (T.TypeF W t ∧ ¬ T.TypeT W δ t i z ∧ ¬ T.TypeN W δ t i z) ∨
    (¬ T.TypeF W t ∧ T.TypeT W δ t i z ∧ ¬ T.TypeN W δ t i z) ∨
    (¬ T.TypeF W t ∧ ¬ T.TypeT W δ t i z ∧ T.TypeN W δ t i z) := by
  by_cases h : ∃ ξ ∈ W.D, T.ColBy (W.phase ξ) t
  · have hF : ¬ T.TypeF W t := fun hF => by obtain ⟨ξ, hξ, hc⟩ := h; exact hF ξ hξ hc
    rcases lt_or_ge (sSup (T.hAt W i z '' W.D)) (-δ) with k | k
    · exact .inr (.inl ⟨hF, ⟨h, k⟩, fun hN => absurd hN.2 (not_le.2 k)⟩)
    · exact .inr (.inr ⟨hF, fun hN => absurd hN.2 (not_lt.2 k), ⟨h, k⟩⟩)
  · exact .inl ⟨fun ξ hξ hc => h ⟨ξ, hξ, hc⟩, fun hT => h hT.1, fun hN => h hN.1⟩

include hP hℓ in
/-- On `D` the function `h` varies at most by `2Cδ`. -/
lemma hAt_le_add (hm : T.Meets P.toTableConst ℓ.toStdGraph i z) {ξ ξ' : E2} (hξ : ξ ∈ ℓ.D)
    (hξ' : ξ' ∈ ℓ.D) :
    T.hAt ℓ.toStdGraph i z ξ ≤ T.hAt ℓ.toStdGraph i z ξ' + 2 * P.Clip P.b * P.δ := by
  have h1 := h_lip_pair hP P.a_pos.le hℓ.graph hm hξ hξ'
  have h2 := mul_le_mul_of_nonneg_left (hℓ.graph.norm_pos_sub_lt hξ hξ').le
    (P.Clip_nonneg P.b_pos)
  have h3 := le_abs_self (T.hAt ℓ.toStdGraph i z ξ - T.hAt ℓ.toStdGraph i z ξ')
  have h4 := abs_nonneg (tanS (T.ctr i z) (ℓ.phase ξ) - tanS (T.ctr i z) (ℓ.phase ξ'))
  linarith

/-- **Paper `eq:nablacos`** Near a tangency, `cos φ ≤ κ (C_g δ)^{1/2}` on `D_c`, with `κ` the
curvature of the obstacle. -/
theorem NearTangent.tanCos_le {c : TableConst} {W : StdGraph} {b δ : ℝ}
    (h : T.NearTangent c W b δ i z) {ξ : E2} (hξ : ξ ∈ T.Dc W i z) :
    tanCos (T.ctr i z) (T.radius i) (W.phase ξ) ≤ (T.radius i)⁻¹ * (c.Cg b * δ) ^ (1 / 2 : ℝ) :=
  Billiard3D.tanCos_le (T.radius_pos i) (h.abs_h_le ξ hξ.1)

include hP hℓ in
/-- **Paper `lem:types`** Let `δ ≤ c.δ₀ b`, a positive threshold that depends only on the table and
on `b`, and `t` an admissible step for the generalized standard pair `ℓ`, with the obstacle `(i,z)`
of curvature `κ = (radius i)⁻¹`.

If `t` is of type T, then `D_c = D`, all the points of `D` collide with `(i,z)` and
`cos φ = -⟪p,n⟫ ≥ κ δ^{1/2}`.

If `t` is of type N, then `ℓ` is near tangency: `|h| ≤ C_g δ` and `⟪q,p⟫ < 0` on `D`; and the
points of `D_c` collide with `(i,z)` with `cos φ ≤ κ (C_g δ)^{1/2}`. -/
theorem types (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z) :
    (T.TypeT ℓ.toStdGraph P.δ t i z → T.Dc ℓ.toStdGraph i z = ℓ.D ∧
      ∀ ξ ∈ ℓ.D, ∃ hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)),
        (T.radius i)⁻¹ * P.δ ^ (1 / 2 : ℝ) ≤ -⟪ℓ.vel ξ, (hit hc).normal⟫) ∧
    (T.TypeN ℓ.toStdGraph P.δ t i z →
      T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z ∧
      (∀ ξ ∈ ℓ.D, |T.hAt ℓ.toStdGraph i z ξ| ≤ P.Cg P.b * P.δ ∧
        tanS (T.ctr i z) (ℓ.phase ξ) < 0) ∧
      ∀ ξ ∈ T.Dc ℓ.toStdGraph i z, ∃ hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)),
        -⟪ℓ.vel ξ, (hit hc).normal⟫ ≤ (T.radius i)⁻¹ * (P.Cg P.b * P.δ) ^ (1 / 2 : ℝ)) := by
  have hτ := P.τmin_pos
  have hδ0 := P.δ_pos
  have hC := P.Clip_nonneg P.b_pos
  have hr := T.radius_pos i
  -- what follows from a colliding point
  have pre : (∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t) → ∃ ξ₀ ∈ ℓ.D,
      T.IsCol (ℓ.phase ξ₀) i z (T.tau1 (ℓ.phase ξ₀)) ∧ P.τmin / 4 ≤ T.tau1 (ℓ.phase ξ₀) ∧
        T.tau1 (ℓ.phase ξ₀) ≤ P.τmax := by
    rintro ⟨ξ₀, hξ₀, h₀⟩
    obtain ⟨k1, k2, k3, -⟩ := hs.col ξ₀ hξ₀ (h₀.mono (by linarith))
    exact ⟨ξ₀, hξ₀, k1, k2, by linarith [hs.t_le]⟩
  have bdd : T.Meets P.toTableConst ℓ.toStdGraph i z →
      BddAbove (T.hAt ℓ.toStdGraph i z '' ℓ.D) := fun hm =>
    ⟨_, by rintro _ ⟨ξ, hξ, rfl⟩; exact hAt_le_add hP hℓ hm hξ hℓ.graph.zero_mem⟩
  constructor
  · rintro ⟨hcol, hsup⟩
    obtain ⟨ξ₀, hξ₀, k1, -, k3⟩ := pre hcol
    have hb := bdd (meets_of_isCol hξ₀ k1 k3)
    have hlt : ∀ ξ ∈ ℓ.D, T.hAt ℓ.toStdGraph i z ξ < -P.δ := fun ξ hξ =>
      (le_csSup hb ⟨ξ, hξ, rfl⟩).trans_lt hsup
    have hD : T.Dc ℓ.toStdGraph i z = ℓ.D :=
      Set.ext fun ξ => ⟨fun h => h.1, fun h => ⟨h, by linarith [hlt ξ h]⟩⟩
    refine ⟨hD, fun ξ hξ => ?_⟩
    obtain ⟨hc, e, -⟩ := (one_obstacle_b hP hℓ hδ hs hcol).2 ξ (hD ▸ hξ)
    refine ⟨hc, ?_⟩
    rw [e, tanCos, ← Real.sqrt_eq_rpow]
    have := hlt ξ hξ
    unfold hAt at this
    gcongr
    linarith
  · rintro ⟨hcol, hsup⟩
    obtain ⟨ξ₀, hξ₀, k1, k2, k3⟩ := pre hcol
    have hm := meets_of_isCol (c := P.toTableConst) hξ₀ k1 k3
    obtain ⟨-, h0, e0⟩ := isCol_phase_iff.1 k1
    have hne : (T.hAt ℓ.toStdGraph i z '' ℓ.D).Nonempty := ⟨_, ξ₀, hξ₀, rfl⟩
    have habs : ∀ ξ ∈ ℓ.D, |T.hAt ℓ.toStdGraph i z ξ| ≤ P.Cg P.b * P.δ := fun ξ hξ => by
      have h1 := hAt_le_add hP hℓ hm hξ hξ₀
      have h2 : sSup (T.hAt ℓ.toStdGraph i z '' ℓ.D) ≤
          T.hAt ℓ.toStdGraph i z ξ + 2 * P.Clip P.b * P.δ :=
        csSup_le hne (by rintro _ ⟨ζ, hζ, rfl⟩; exact hAt_le_add hP hℓ hm hζ hξ)
      rw [TableConst.Cg]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hneg : ∀ ξ ∈ ℓ.D, tanS (T.ctr i z) (ℓ.phase ξ) < 0 := fun ξ hξ => by
      have h1 := tanS_sub_le hP P.a_pos.le hℓ.graph hm hξ hξ₀
      have h2 := mul_nonneg hr.le (tanCos_nonneg (c := T.ctr i z) (y := ℓ.phase ξ₀) hr)
      have h3 := (P.small P.b_pos hδ).1
      rw [tanTau] at e0
      linarith [(abs_le.1 h1).2]
    have hnt : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z :=
      ⟨⟨ξ₀, hξ₀, k1, k3⟩, habs, fun ξ hξ => (hneg ξ hξ).le⟩
    refine ⟨hnt, fun ξ hξ => ⟨habs ξ hξ, hneg ξ hξ⟩, fun ξ hξ => ?_⟩
    obtain ⟨hc, e, -⟩ := (one_obstacle_b hP hℓ hδ hs hcol).2 ξ hξ
    exact ⟨hc, e ▸ hnt.tanCos_le hξ⟩

end Pair

end Table

end Billiard3D

end
