module

public import Billiard3D.Setting.Flow
public import Billiard3D.Setting.Tangency

/-!
# The section `Σ_♭ = Φ_{s_♭}(𝓜)` and the map `𝓕_♭` (Paper, `sec:coupling-tools`)

Preparation for `SingularSets.lean` (Paper `def:sing`, `lem:sing`).

* `Table.SepBound τmin`: the obstacles are at distance at least `τmin > 0` from each other (this is
  the paper's `τ_min`); `Table.exists_sepBound`. Everything is done for a time `0 < s < τmin`; the paper has
  `s = s_♭ = τmin / 4`.
* `Table.Sigma s = Φ_s(𝓜)`, `Table.Fb s` the map `𝓕_♭`.
* `Table.TangState`: the state is at a tangential contact. These are not collisions; they are the
  "tangent collisions" of Paper `def:sing`.
* `Table.NoTang x`: no tangential contact strictly before the first collision of `x`.
* `Table.star`: the involution `(x,p) ↦ (x, 2⟪p,n⟫n - p)` of `𝓜`; `Table.F_star_F`: it reverses
  the orbits.
* `Table.continuousWithinAt_F`: `𝓕` is continuous, and `NoTang` is an open condition, at a state
  outside the obstacles with `NoTang` (first step of the proof of Paper `lem:sing` (first statement)).
-/

@[expose] public section

open Metric RealInnerProductSpace Filter Topology
open scoped Classical

noncomputable section

namespace Billiard3D

/-! ## Lines -/

lemma line_sq {q p c : E3} (hp : ‖p‖ = 1) (u : ℝ) :
    ‖q + u • p - c‖ ^ 2 = ‖q - c‖ ^ 2 + 2 * u * ⟪p, q - c⟫ + u ^ 2 := by
  have : q + u • p - c = (q - c) + u • p := by abel
  rw [this, @norm_add_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one,
    sq_abs, real_inner_comm]
  ring

lemma line_inner {q p c : E3} (hp : ‖p‖ = 1) (u : ℝ) :
    ⟪p, q + u • p - c⟫ = ⟪p, q - c⟫ + u := by
  have : q + u • p - c = (q - c) + u • p := by abel
  rw [this, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
  ring

lemma flow0_flow0 (a b : ℝ) (x : E3 × E3) : flow0 a (flow0 b x) = flow0 (b + a) x := by
  simp only [flow0, add_smul, add_assoc]

lemma flow0_zero' (x : E3 × E3) : flow0 0 x = x := by simp [flow0]

lemma continuous_flow0 (u : ℝ) : Continuous (flow0 u : E3 × E3 → E3 × E3) := by
  unfold flow0; fun_prop

/-- The translation by `v ∈ ℤ³`, on states. -/
def tshift (v : Fin 3 → ℤ) (x : E3 × E3) : E3 × E3 := (x.1 + lattice v, x.2)

namespace Table

variable (T : Table)

/-! ## Separation of the obstacles -/

/-- The paper's `τ_min`: the obstacles are at distance at least `τmin > 0` from each other. -/
def SepBound (τmin : ℝ) : Prop :=
  0 < τmin ∧ ∀ (i j : Fin T.k) (z w : Fin 3 → ℤ), (i, z) ≠ (j, w) →
    T.radius i + T.radius j + τmin ≤ ‖T.ctr i z - T.ctr j w‖

theorem exists_sepBound : ∃ τmin, T.SepBound τmin := by
  obtain ⟨δ, hδ, h⟩ := T.exists_gap
  refine ⟨δ, hδ, fun i j z w hne => ?_⟩
  have := h i j z w hne
  rwa [dist_eq_norm] at this

/-- The state is at a tangential contact: the position is on an obstacle and the velocity is
tangent to it. (Paper: "tangent collision", which is not a collision.) -/
def TangState (x : E3 × E3) : Prop :=
  ∃ i z, ‖x.1 - T.ctr i z‖ = T.radius i ∧ ⟪x.2, x.1 - T.ctr i z⟫ = 0

/-- No tangential contact strictly between the time `0` and the first collision of `x`. -/
def NoTang (x : E3 × E3) : Prop := ∀ t, 0 < t → t < T.tau1 x → ¬ T.TangState (flow0 t x)

variable {T}

lemma SepBound.far {τmin : ℝ} (hg : T.SepBound τmin) {y : E3} {i j : Fin T.k} {z w : Fin 3 → ℤ}
    (hy : ‖y - T.ctr i z‖ = T.radius i) (h : (i, z) ≠ (j, w)) :
    T.radius j + τmin ≤ ‖y - T.ctr j w‖ := by
  have h1 := hg.2 i j z w h
  have h2 : ‖T.ctr i z - T.ctr j w‖ ≤ ‖y - T.ctr i z‖ + ‖y - T.ctr j w‖ := by
    have : T.ctr i z - T.ctr j w = (y - T.ctr j w) - (y - T.ctr i z) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by rw [add_comm])
  linarith

/-- For a time less than `τmin` after a state of `𝓜` the orbit is strictly outside all the
obstacles. -/
lemma SepBound.out {τmin : ℝ} (hg : T.SepBound τmin) {x : E3 × E3} (hx : x ∈ T.M) {u : ℝ}
    (h0 : 0 < u) (hu : u < τmin) (j : Fin T.k) (w : Fin 3 → ℤ) :
    T.radius j < ‖x.1 + u • x.2 - T.ctr j w‖ := by
  obtain ⟨hp, i, z, h1, h2⟩ := hx
  by_cases e : (i, z) = (j, w)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [line_sq hp, h1]
    nlinarith [mul_nonneg h0.le h2]
  · have h3 := hg.far h1 e
    have h4 : ‖x.1 - T.ctr j w‖ ≤ ‖x.1 + u • x.2 - T.ctr j w‖ + u := by
      have : x.1 - T.ctr j w = (x.1 + u • x.2 - T.ctr j w) - u • x.2 := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hp, Real.norm_eq_abs, abs_of_pos h0, mul_one]
    linarith

lemma SepBound.not_colBy {τmin : ℝ} (hg : T.SepBound τmin) {x : E3 × E3} (hx : x ∈ T.M) {u : ℝ}
    (hu : u < τmin) : ¬ T.ColBy x u :=
  not_colBy_iff.2 fun i z t hc => by
    by_contra h
    push Not at h
    exact (hg.out hx hc.1 (h.trans_lt hu) i z).ne' hc.2.1

lemma SepBound.le_tau1 {τmin : ℝ} (hg : T.SepBound τmin) {x : E3 × E3} (hx : x ∈ T.M)
    (h : T.HasCol x) : τmin ≤ T.tau1 x := by
  by_contra hlt
  exact hg.not_colBy hx (not_le.1 hlt) ⟨h, le_rfl⟩

/-- A contact before the first collision is tangential. -/
lemma contact_tangent {x : E3 × E3} (hx : x ∈ T.Omega) {u : ℝ} (h0 : 0 < u) (hn : ¬ T.ColBy x u)
    {i : Fin T.k} {z : Fin 3 → ℤ} (hc : ‖x.1 + u • x.2 - T.ctr i z‖ = T.radius i) :
    ⟪x.2, x.1 + u • x.2 - T.ctr i z⟫ = 0 := by
  refine le_antisymm ?_ ((flow0_mem_Omega hx h0.le hn).2.2 i z hc)
  by_contra hpos
  push Not at hpos
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪x.2, x.1 + u • x.2 - T.ctr i z⟫ := ⟨_, rfl⟩
  rw [← ha] at hpos
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min u a := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min h0 hpos
  have hδu : δ ≤ u := hδ ▸ min_le_left _ _
  have hδa : δ ≤ a := hδ ▸ min_le_right _ _
  have h1 := mem_config_iff.1 (flow0_mem_Omega hx (sub_nonneg.2 hδu)
    (fun hb => hn (hb.mono (by linarith)))).1 i z
  have e : (flow0 (u - δ) x).1 - T.ctr i z = (x.1 + u • x.2) + (-δ) • x.2 - T.ctr i z := by
    simp only [flow0]; module
  have h2 := line_sq (q := x.1 + u • x.2) (c := T.ctr i z) hx.2.1 (-δ)
  rw [← e, ← ha, hc] at h2
  have h3 := pow_le_pow_left₀ (T.radius_pos i).le h1 2
  nlinarith

/-- With no tangential contact, the orbit is strictly outside the obstacles before the first
collision. -/
lemma NoTang.out {x : E3 × E3} (hn : T.NoTang x) (hx : x ∈ T.Omega) {u : ℝ} (h0 : 0 < u)
    (hu : u < T.tau1 x) (i : Fin T.k) (z : Fin 3 → ℤ) :
    T.radius i < ‖x.1 + u • x.2 - T.ctr i z‖ := by
  have hc : ¬ T.ColBy x u := fun h => absurd h.2 (not_le.2 hu)
  refine lt_of_le_of_ne (mem_config_iff.1 (flow0_mem_Omega hx h0.le hc).1 i z) fun h => ?_
  exact hn u h0 hu ⟨i, z, h.symm, contact_tangent hx h0 hc h.symm⟩

/-! ## The section -/

variable (T)

/-- `Σ_♭ = Φ_s(𝓜)`, with `s = s_♭ = τmin/4` in the paper. Since `𝓜` contains the states with
`⟪p,n⟫ = 0`, `Σ_♭` contains also the states whose last *contact* was tangential, a time `s` ago. -/
def Sigma (s : ℝ) : Set (E3 × E3) := T.flow s '' T.M

/-- The map `𝓕_♭ : Σ_♭ → Σ_♭`: the state a time `s` after the next collision, that is
`Φ_s ∘ 𝓕 ∘ Φ_s⁻¹` (`Table.Fb_flow`). -/
def Fb (s : ℝ) (z : E3 × E3) : E3 × E3 := T.flow s (T.F z)

/-- The last contact of `z ∈ Σ_♭`, at the time `-s`, is with the obstacle `(i,w)`. -/
def LastObs (s : ℝ) (z : E3 × E3) (i : Fin T.k) (w : Fin 3 → ℤ) : Prop :=
  ‖(flow0 (-s) z).1 - T.ctr i w‖ = T.radius i

variable {T}

section
variable {τmin s : ℝ} (hg : T.SepBound τmin)
include hg

lemma SepBound.flow_eq (hs : s < τmin) {x : E3 × E3} (hx : x ∈ T.M) : T.flow s x = flow0 s x :=
  flow_eq_flow0 (hg.not_colBy hx hs)

lemma SepBound.mem_sigma_iff (hs : s < τmin) {z : E3 × E3} :
    z ∈ T.Sigma s ↔ flow0 (-s) z ∈ T.M := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hg.flow_eq hs hx, flow0_flow0, add_neg_cancel, flow0_zero']
    exact hx
  · intro h
    exact ⟨_, h, by rw [hg.flow_eq hs h, flow0_flow0, neg_add_cancel, flow0_zero']⟩

lemma SepBound.flow0_mem_sigma (hs : s < τmin) {x : E3 × E3} (hx : x ∈ T.M) :
    flow0 s x ∈ T.Sigma s := ⟨x, hx, hg.flow_eq hs hx⟩

/-- `Σ_♭` in terms of the base points in `𝓜`. -/
lemma SepBound.exists_base (hs : s < τmin) {z : E3 × E3} (hz : z ∈ T.Sigma s) :
    ∃ x ∈ T.M, z = flow0 s x := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, hg.flow_eq hs hx⟩

omit hg in
lemma sigma_subset_Omega (h0 : 0 ≤ s) : T.Sigma s ⊆ T.Omega := by
  rintro _ ⟨x, hx, rfl⟩
  exact flow_mem_Omega (M_subset_Omega hx) h0

lemma SepBound.sigma_out (h0 : 0 < s) (hs : s < τmin) {z : E3 × E3} (hz : z ∈ T.Sigma s)
    (i : Fin T.k) (w : Fin 3 → ℤ) : T.radius i < ‖z.1 - T.ctr i w‖ := by
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
  exact hg.out hx h0 hs i w

lemma SepBound.F_flow0 (h0 : 0 ≤ s) (hs : s < τmin) {x : E3 × E3} (hx : x ∈ T.M)
    (hc : T.HasCol x) : T.F (flow0 s x) = T.F x := post_flow0 h0 (hg.not_colBy hx hs) hc

/-- Remark, not used in the proofs. `𝓕_♭ ∘ Φ_s = Φ_s ∘ 𝓕` on `𝓜`. -/
theorem SepBound.Fb_flow (h0 : 0 ≤ s) (hs : s < τmin) {x : E3 × E3} (hx : x ∈ T.M)
    (hc : T.HasCol x) : T.Fb s (T.flow s x) = T.flow s (T.F x) := by
  rw [Fb, hg.flow_eq hs hx, hg.F_flow0 h0 hs hx hc]

lemma SepBound.Fb_flow0 (h0 : 0 ≤ s) (hs : s < τmin) {x : E3 × E3} (hx : x ∈ T.M)
    (hc : T.HasCol x) : T.Fb s (flow0 s x) = flow0 s (T.F x) := by
  rw [Fb, hg.F_flow0 h0 hs hx hc, hg.flow_eq hs (F_mem_M hx)]

lemma SepBound.noTang_flow0 (h0 : 0 < s) (hs : s < τmin) {x : E3 × E3} (hx : x ∈ T.M)
    (hc : T.HasCol x) : T.NoTang (flow0 s x) ↔ T.NoTang x := by
  have hn := hg.not_colBy hx hs
  unfold NoTang
  rw [tau1_flow0 h0.le hn hc]
  constructor
  · intro h t ht htτ ⟨i, w, h1, h2⟩
    rcases lt_or_ge t τmin with hlt | hle
    · exact (hg.out hx ht hlt i w).ne' h1
    · have := h (t - s) (by linarith) (by linarith)
      rw [flow0_flow0, add_sub_cancel] at this
      exact this ⟨i, w, h1, h2⟩
  · intro h t ht htτ
    rw [flow0_flow0]
    exact h _ (by linarith) (by linarith)

end

/-! ## Local constancy of the obstacle -/

lemma SepBound.eventually_obs {τmin : ℝ} (hg : T.SepBound τmin) {x : E3 × E3} {i : Fin T.k}
    {w : Fin 3 → ℤ} (hx : ‖x.1 - T.ctr i w‖ = T.radius i) :
    ∀ᶠ y in 𝓝[T.M] x, ‖y.1 - T.ctr i w‖ = T.radius i := by
  have h1 : ∀ᶠ y : E3 × E3 in 𝓝 x, ‖x.1 - y.1‖ < τmin := by
    have : Continuous fun y : E3 × E3 => ‖x.1 - y.1‖ := by fun_prop
    refine this.continuousAt.eventually_lt_const ?_
    simpa using hg.1
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyM
  obtain ⟨_, j, v, hv, _⟩ := hyM
  by_cases e : (i, w) = (j, v)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hv
  · have h2 := hg.far hx e
    have h3 : ‖x.1 - T.ctr j v‖ ≤ ‖x.1 - y.1‖ + ‖y.1 - T.ctr j v‖ := by
      have : x.1 - T.ctr j v = (x.1 - y.1) + (y.1 - T.ctr j v) := by abel
      rw [this]; exact norm_add_le _ _
    linarith

/-- On `𝓜` the obstacle of the base point is locally constant. -/
lemma SepBound.eventually_obs_iff {τmin : ℝ} (hg : T.SepBound τmin) {x : E3 × E3} (hx : x ∈ T.M) :
    ∀ᶠ y in 𝓝[T.M] x, ∀ i w, ‖y.1 - T.ctr i w‖ = T.radius i ↔
      ‖x.1 - T.ctr i w‖ = T.radius i := by
  obtain ⟨_, i, w, h, _⟩ := hx
  filter_upwards [hg.eventually_obs h] with y hy j v
  constructor
  · intro h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique hy h')
    exact h
  · intro h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique h h')
    exact hy

/-! ## Time reversal -/

variable (T)

/-- The unit normal `n(q)` at a boundary point (`0` elsewhere). -/
def nrm (q : E3) : E3 :=
  if h : ∃ iz : Fin T.k × (Fin 3 → ℤ), ‖q - T.ctr iz.1 iz.2‖ = T.radius iz.1 then
    (T.radius h.choose.1)⁻¹ • (q - T.ctr h.choose.1 h.choose.2) else 0

/-- The involution `(x,p) ↦ (x, 2⟪p,n(x)⟫n(x) - p)` of `𝓜` (proof of Paper `lem:sing`). -/
def star (x : E3 × E3) : E3 × E3 := (x.1, (2 * ⟪x.2, T.nrm x.1⟫) • T.nrm x.1 - x.2)

variable {T}

lemma nrm_eq {q : E3} {i : Fin T.k} {w : Fin 3 → ℤ} (h : ‖q - T.ctr i w‖ = T.radius i) :
    T.nrm q = (T.radius i)⁻¹ • (q - T.ctr i w) := by
  have h' : ∃ iz : Fin T.k × (Fin 3 → ℤ), ‖q - T.ctr iz.1 iz.2‖ = T.radius iz.1 := ⟨(i, w), h⟩
  rw [nrm, dite_eq_left h']
  have e : h'.choose = (i, w) := obstacle_unique h'.choose_spec h
  rw [e]

lemma norm_nrm {q : E3} {i : Fin T.k} {w : Fin 3 → ℤ} (h : ‖q - T.ctr i w‖ = T.radius i) :
    ‖T.nrm q‖ = 1 := by
  have hr := T.radius_pos i
  rw [nrm_eq h, norm_smul, h, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']

lemma inner_eq_nrm {q p : E3} {i : Fin T.k} {w : Fin 3 → ℤ} (h : ‖q - T.ctr i w‖ = T.radius i) :
    ⟪p, q - T.ctr i w⟫ = T.radius i * ⟪p, T.nrm q⟫ := by
  have hr := T.radius_pos i
  rw [nrm_eq h, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma mem_M_iff {x : E3 × E3} : x ∈ T.M ↔ ‖x.2‖ = 1 ∧
    (∃ i w, ‖x.1 - T.ctr i w‖ = T.radius i) ∧ 0 ≤ ⟪x.2, T.nrm x.1⟫ := by
  constructor
  · rintro ⟨hp, i, w, h, h'⟩
    rw [inner_eq_nrm h] at h'
    exact ⟨hp, ⟨i, w, h⟩, nonneg_of_mul_nonneg_right h' (T.radius_pos i)⟩
  · rintro ⟨hp, ⟨i, w, h⟩, h'⟩
    exact ⟨hp, i, w, h, by rw [inner_eq_nrm h]; exact mul_nonneg (T.radius_pos i).le h'⟩

lemma mem_MPos_iff {x : E3 × E3} : x ∈ T.MPos ↔ x ∈ T.M ∧ 0 < ⟪x.2, T.nrm x.1⟫ := by
  constructor
  · intro hx
    refine ⟨MPos_subset_M hx, ?_⟩
    obtain ⟨hp, i, w, h, h'⟩ := hx
    rw [inner_eq_nrm h] at h'
    exact pos_of_mul_pos_right h' (T.radius_pos i).le
  · rintro ⟨⟨hp, i, w, h, _⟩, h'⟩
    exact ⟨hp, i, w, h, by rw [inner_eq_nrm h]; exact mul_pos (T.radius_pos i) h'⟩

/-- For `x ∈ 𝓜`: being in `MPos` means not being at a tangential contact. -/
lemma mem_MPos_iff_not_tang {x : E3 × E3} (hx : x ∈ T.M) : x ∈ T.MPos ↔ ¬ T.TangState x := by
  obtain ⟨hp, i, w, h, h'⟩ := hx
  constructor
  · rintro ⟨_, j, v, k1, k2⟩ ⟨j', v', k1', k2'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique k1 k1')
    exact k2.ne' k2'
  · intro hn
    exact ⟨hp, i, w, h, lt_of_le_of_ne h' fun e => hn ⟨i, w, h, e.symm⟩⟩

lemma inner_star {x : E3 × E3} (hx : x ∈ T.M) :
    ⟪(T.star x).2, T.nrm (T.star x).1⟫ = ⟪x.2, T.nrm x.1⟫ := by
  obtain ⟨_, i, w, h, _⟩ := hx
  simp only [star, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_nrm h]
  ring

lemma star_star {x : E3 × E3} (hx : x ∈ T.M) : T.star (T.star x) = x := by
  have h := inner_star hx
  refine Prod.ext rfl ?_
  show (2 * ⟪(T.star x).2, T.nrm (T.star x).1⟫) • T.nrm (T.star x).1 - (T.star x).2 = x.2
  rw [h]
  simp only [star]
  abel

lemma norm_star {x : E3 × E3} (hx : x ∈ T.M) : ‖(T.star x).2‖ = 1 := by
  obtain ⟨hp, i, w, h, _⟩ := hx
  have : ‖(T.star x).2‖ ^ 2 = 1 := by
    simp only [star]
    rw [@norm_sub_sq_real, norm_smul, norm_nrm h, hp, real_inner_smul_left, Real.norm_eq_abs,
      mul_one, sq_abs, real_inner_comm x.2]
    ring
  nlinarith [norm_nonneg (T.star x).2]

lemma star_mem_M {x : E3 × E3} (hx : x ∈ T.M) : T.star x ∈ T.M := by
  refine mem_M_iff.2 ⟨norm_star hx, (mem_M_iff.1 hx).2.1, ?_⟩
  rw [inner_star hx]
  exact (mem_M_iff.1 hx).2.2

lemma star_mem_MPos {x : E3 × E3} (hx : x ∈ T.MPos) : T.star x ∈ T.MPos := by
  have hM := MPos_subset_M hx
  refine mem_MPos_iff.2 ⟨star_mem_M hM, ?_⟩
  rw [inner_star hM]
  exact (mem_MPos_iff.1 hx).2

/-- The formula for `𝓕`, `(q₊,p₊) = (q + τp, p - 2⟪p,n⟫n)`. -/
lemma F_eq {x : E3 × E3} (hc : T.HasCol x) :
    T.F x = (x.1 + T.tau1 x • x.2, x.2 - (2 * ⟪x.2, T.nrm (x.1 + T.tau1 x • x.2)⟫) •
      T.nrm (x.1 + T.tau1 x • x.2)) := by
  obtain ⟨i, z, hcol⟩ := isCol_tau1 hc
  rw [F, post_eq hcol, nrm_eq hcol.2.1]
  simp only [Hit.state, Hit.pout, Hit.normal, Hit.point, hit_τ, sub_self, zero_smul, add_zero]

/-- `(𝓕 w)^* = (q₋, -p)`: the state just before the collision, with the velocity reversed. -/
lemma star_F {w : E3 × E3} (hc : T.HasCol w) :
    T.star (T.F w) = (w.1 + T.tau1 w • w.2, -w.2) := by
  obtain ⟨i, z, hcol⟩ := isCol_tau1 hc
  have hn := norm_nrm hcol.2.1
  rw [F_eq hc]
  refine Prod.ext rfl ?_
  simp only [star, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  module

/-- Reversed orbits: let `w ∈ 𝓜` not be at a tangential contact. The first collision of `(𝓕 w)^*`
is at the same time `τ(w)`, and the state after it is `w^*`. -/
theorem F_star_F {w : E3 × E3} (hw : w ∈ T.MPos) (hc : T.HasCol w) :
    T.HasCol (T.star (T.F w)) ∧ T.tau1 (T.star (T.F w)) = T.tau1 w ∧
      T.F (T.star (T.F w)) = T.star w := by
  have hwO := M_subset_Omega (MPos_subset_M hw)
  obtain ⟨hp, j, v, hj, hjp⟩ := hw
  have hτ := tau1_pos hc
  rw [star_F hc]
  have hback : ∀ t : ℝ, w.1 + T.tau1 w • w.2 + t • (-w.2) = w.1 + (T.tau1 w - t) • w.2 :=
    fun t => by module
  have hback0 : w.1 + T.tau1 w • w.2 + T.tau1 w • (-w.2) = w.1 := by module
  have hc1 : T.IsCol (w.1 + T.tau1 w • w.2, -w.2) j v (T.tau1 w) := by
    refine ⟨hτ, ?_, ?_⟩
    · simp only [hback0]; exact hj
    · simp only [hback0, inner_neg_left]; linarith
  have hleast : IsLeast (T.colSet (w.1 + T.tau1 w • w.2, -w.2)) (T.tau1 w) := by
    refine ⟨⟨j, v, hc1⟩, ?_⟩
    rintro t ⟨j', v', ht0, ht1, ht2⟩
    by_contra hlt
    push Not at hlt
    simp only [hback, inner_neg_left] at ht1 ht2
    have hncol : ¬ T.ColBy w (T.tau1 w - t) := fun h => by linarith [h.2]
    linarith [contact_tangent hwO (by linarith) hncol ht1]
  have htau : T.tau1 (w.1 + T.tau1 w • w.2, -w.2) = T.tau1 w := hleast.csInf_eq
  have hcol : T.HasCol (w.1 + T.tau1 w • w.2, -w.2) := ⟨_, j, v, hc1⟩
  refine ⟨hcol, htau, ?_⟩
  rw [F_eq hcol, htau]
  simp only [hback0]
  refine Prod.ext rfl ?_
  simp only [star, inner_neg_left]
  module

/-- The reversed flight has no tangential contact iff the flight has none. -/
lemma noTang_star_F {w : E3 × E3} (hw : w ∈ T.MPos) (hc : T.HasCol w) (hn : T.NoTang w) :
    T.NoTang (T.star (T.F w)) := by
  have e1 := star_F hc
  obtain ⟨_, e2, _⟩ := F_star_F hw hc
  intro t ht0 ht1 ⟨i, z, h1, h2⟩
  rw [e2] at ht1
  rw [e1] at h1 h2
  have e : w.1 + T.tau1 w • w.2 + t • (-w.2) = w.1 + (T.tau1 w - t) • w.2 := by module
  simp only [flow0, e, inner_neg_left, neg_eq_zero] at h1 h2
  exact hn (T.tau1 w - t) (by linarith) (by linarith) ⟨i, z, h1, h2⟩

/-- `x ↦ x^*` is continuous on `𝓜`. -/
lemma SepBound.continuousOn_star {τmin : ℝ} (hg : T.SepBound τmin) : ContinuousOn T.star T.M := by
  intro x hx
  obtain ⟨_, i, w, h, _⟩ := id hx
  have hG : Continuous fun y : E3 × E3 =>
      (y.1, (2 * ⟪y.2, (T.radius i)⁻¹ • (y.1 - T.ctr i w)⟫) •
        ((T.radius i)⁻¹ • (y.1 - T.ctr i w)) - y.2) := by fun_prop
  refine hG.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [star, nrm_eq h])
  filter_upwards [hg.eventually_obs h] with y hy
  rw [star, nrm_eq hy]

/-! ## Continuity of `𝓕` -/

/-- The obstacles different from `(i,w)` form a closed set. -/
lemma isClosed_others (i : Fin T.k) (w : Fin 3 → ℤ) :
    IsClosed (⋃ jv : {jv : Fin T.k × (Fin 3 → ℤ) // jv ≠ (i, w)},
      closedBall (T.ctr jv.1.1 jv.1.2) (T.radius jv.1.1)) := by
  refine LocallyFinite.isClosed_iUnion (fun y => ⟨ball y 1, ball_mem_nhds y one_pos, ?_⟩)
    fun _ => isClosed_closedBall
  refine Set.Finite.of_finite_image (f := Subtype.val) ((T.finite_near y fun j => T.radius j + 1).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨jv, ⟨y', hy', hb⟩, rfl⟩
  rw [mem_closedBall, dist_eq_norm] at hy'
  rw [mem_ball, dist_eq_norm] at hb
  have : y - T.ctr jv.1.1 jv.1.2 = (y' - T.ctr jv.1.1 jv.1.2) - (y' - y) := by abel
  show ‖y - T.ctr jv.1.1 jv.1.2‖ ≤ T.radius jv.1.1 + 1
  rw [this]
  exact (norm_sub_le _ _).trans (by linarith)

/-- One step of the proof of Paper `lem:sing` (first statement). Let `x` be strictly outside the
obstacles, with a collision and no tangential contact before it. Then the same holds near `x`
(among unit velocities), the next collision is with the same obstacle, and `𝓕` is continuous
at `x`. -/
theorem continuousWithinAt_F {x : E3 × E3} (hp : ‖x.2‖ = 1)
    (hout : ∀ i w, T.radius i < ‖x.1 - T.ctr i w‖) (hc : T.HasCol x) (hn : T.NoTang x) :
    (∀ᶠ y in 𝓝[{y : E3 × E3 | ‖y.2‖ = 1}] x, T.HasCol y ∧ T.NoTang y) ∧
      ContinuousWithinAt T.F {y : E3 × E3 | ‖y.2‖ = 1} x := by
  have hx : x ∈ T.Omega := ⟨mem_config_iff.2 fun i w => (hout i w).le, hp,
    fun i w h => absurd h (hout i w).ne'⟩
  obtain ⟨i, w, hcol⟩ := isCol_tau1 hc
  obtain ⟨c, hcdef⟩ : ∃ c, c = T.ctr i w := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = T.radius i := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ T.radius_pos i
  have hτ : T.tau1 x = tanTau c r x := by
    rw [hcdef, hrdef]; exact ((hit hcol).tau_explicit (T.radius_pos i) hp).2.1
  have hH : tanH c r x < 0 := by
    rw [hcdef, hrdef]
    refine ((hit hcol).tangent_iff (T.radius_pos i) hp).2.1 ?_
    rw [Hit.normal, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (T.radius_pos i)) hcol.2.2
  have cS : Continuous (tanS c) := by unfold tanS; fun_prop
  have cH : Continuous (tanH c r) := by unfold tanH tanPerp; fun_prop
  have cτ : Continuous (tanTau c r) := by unfold tanTau tanCos; fun_prop
  -- the other obstacles
  obtain ⟨U, hU⟩ : ∃ U : Set E3, U = ⋃ jv : {jv : Fin T.k × (Fin 3 → ℤ) // jv ≠ (i, w)},
      closedBall (T.ctr jv.1.1 jv.1.2) (T.radius jv.1.1) := ⟨_, rfl⟩
  have hUc : IsClosed U := hU ▸ isClosed_others i w
  have hUout : ∀ {q : E3}, q ∉ U → ∀ j v, (j, v) ≠ (i, w) → T.radius j < ‖q - T.ctr j v‖ := by
    intro q hq j v hne
    by_contra hle
    push Not at hle
    refine hq (hU ▸ Set.mem_iUnion.2 ⟨⟨(j, v), hne⟩, ?_⟩)
    rw [mem_closedBall, dist_eq_norm]; exact hle
  have e3 : ∀ᶠ y in 𝓝 x, ∀ θ ∈ Set.Icc (0 : ℝ) 1, y.1 + (θ * tanTau c r y) • y.2 ∉ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have hcont : Continuous fun yθ : (E3 × E3) × ℝ =>
        yθ.1.1 + (yθ.2 * tanTau c r yθ.1) • yθ.1.2 := by fun_prop
    refine hcont.continuousAt.eventually (hUc.isOpen_compl.mem_nhds ?_)
    intro hmem
    rw [hU] at hmem
    obtain ⟨⟨⟨j, v⟩, hne⟩, hmem⟩ := Set.mem_iUnion.1 hmem
    rw [mem_closedBall, dist_eq_norm] at hmem
    simp only [← hτ] at hmem
    have hτ0 := tau1_pos hc
    rcases hθ.1.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_smul, add_zero] at hmem
      exact absurd hmem (not_le.2 (hout j v))
    · rcases hθ.2.eq_or_lt with h' | h'
      · rw [h', one_mul] at hmem
        exact absurd hmem (not_le.2 (sphere_far hcol.2.1 (Ne.symm hne)))
      · exact absurd hmem (not_le.2 (hn.out hx (mul_pos h hτ0)
          (mul_lt_of_lt_one_left hτ0 h') j v))
  have key : ∀ᶠ y in 𝓝[{y : E3 × E3 | ‖y.2‖ = 1}] x,
      T.IsCol y i w (T.tau1 y) ∧ T.tau1 y = tanTau c r y ∧ T.NoTang y := by
    have e1 : ∀ᶠ y in 𝓝 x, tanH c r y < 0 := cH.continuousAt.eventually_lt_const hH
    have e2 : ∀ᶠ y in 𝓝 x, 0 < tanTau c r y :=
      cτ.continuousAt.eventually_const_lt (by rw [← hτ]; exact tau1_pos hc)
    filter_upwards [(e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y ⟨h1, h2, h3⟩ hyp
    obtain ⟨n1, n2, _⟩ := entry_time (c := c) hr hyp h1
    have hcolt : T.IsCol y i w (tanTau c r y) := by
      refine ⟨h2, by rw [← hcdef, ← hrdef]; exact n2, ?_⟩
      rw [← hcdef, line_inner hyp]
      have h5 : 0 < r * tanCos c r y := by
        rw [mul_tanCos hr]; exact Real.sqrt_pos.2 (by linarith)
      have h6 : ⟪y.2, y.1 - c⟫ = tanS c y := by rw [tanS, real_inner_comm]
      rw [h6, tanTau]
      linarith
    have free : ∀ t, 0 < t → t < tanTau c r y → ∀ j v, T.radius j < ‖y.1 + t • y.2 - T.ctr j v‖ := by
      intro t ht0 ht1 j v
      by_cases e : (j, v) = (i, w)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rw [← hcdef, ← hrdef]
        exact n1 t ht1
      · refine hUout ?_ j v e
        have := h3 (t / tanTau c r y) ⟨by positivity, (div_le_one h2).2 ht1.le⟩
        rwa [div_mul_cancel₀ _ h2.ne'] at this
    have hτy : T.tau1 y = tanTau c r y := by
      have hl : IsLeast (T.colSet y) (tanTau c r y) := by
        refine ⟨⟨i, w, hcolt⟩, ?_⟩
        rintro t ⟨j, v, hb⟩
        by_contra hlt
        exact (free t hb.1 (not_le.1 hlt) j v).ne' hb.2.1
      exact hl.csInf_eq
    refine ⟨by rw [hτy]; exact hcolt, hτy, ?_⟩
    rintro t ht0 ht1 ⟨j, v, hb, _⟩
    rw [hτy] at ht1
    exact (free t ht0 ht1 j v).ne' hb
  refine ⟨key.mono fun y hy => ⟨⟨_, i, w, hy.1⟩, hy.2.2⟩, ?_⟩
  have hG : Continuous fun y : E3 × E3 =>
      (y.1 + tanTau c r y • y.2, y.2 - (2 * ⟪y.2, r⁻¹ • (y.1 + tanTau c r y • y.2 - c)⟫) •
        (r⁻¹ • (y.1 + tanTau c r y • y.2 - c))) := by fun_prop
  have hF : ∀ y, T.IsCol y i w (T.tau1 y) → T.tau1 y = tanTau c r y → T.F y =
      (y.1 + tanTau c r y • y.2, y.2 - (2 * ⟪y.2, r⁻¹ • (y.1 + tanTau c r y • y.2 - c)⟫) •
        (r⁻¹ • (y.1 + tanTau c r y • y.2 - c))) := by
    intro y h1 h2
    rw [F, post_eq h1]
    simp only [Hit.state, Hit.pout, Hit.normal, Hit.point, hit_τ, sub_self, zero_smul, add_zero,
      h2, hcdef, hrdef]
  exact hG.continuousWithinAt.congr_of_eventuallyEq (key.mono fun y hy => hF y hy.1 hy.2.1)
    (hF x hcol hτ)

/-! ## Invariance under `ℤ³` -/

lemma ctr_add_lattice (i : Fin T.k) (w v : Fin 3 → ℤ) : T.ctr i (w + v) = T.ctr i w + lattice v := by
  rw [ctr, ctr, lattice_add, add_assoc]

lemma flow0_tshift (t : ℝ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    flow0 t (tshift v x) = tshift v (flow0 t x) := by
  simp only [flow0, tshift, add_right_comm]

lemma tshift_sub_ctr (v : Fin 3 → ℤ) (q : E3) (i : Fin T.k) (w : Fin 3 → ℤ) :
    q + lattice v - T.ctr i (w + v) = q - T.ctr i w := by rw [ctr_add_lattice]; abel

lemma isCol_tshift {v : Fin 3 → ℤ} {x : E3 × E3} {i : Fin T.k} {w : Fin 3 → ℤ} {t : ℝ} :
    T.IsCol (tshift v x) i (w + v) t ↔ T.IsCol x i w t := by
  have e : (tshift v x).1 + t • (tshift v x).2 - T.ctr i (w + v) = x.1 + t • x.2 - T.ctr i w := by
    rw [← tshift_sub_ctr v (x.1 + t • x.2) i w]; simp only [tshift]; abel
  unfold IsCol
  rw [e]
  rfl

lemma colSet_tshift (v : Fin 3 → ℤ) (x : E3 × E3) : T.colSet (tshift v x) = T.colSet x := by
  ext t
  constructor
  · rintro ⟨i, w, h⟩
    refine ⟨i, w - v, isCol_tshift.1 (?_ : T.IsCol (tshift v x) i (w - v + v) t)⟩
    rwa [sub_add_cancel]
  · rintro ⟨i, w, h⟩
    exact ⟨i, w + v, isCol_tshift.2 h⟩

lemma tau1_tshift (v : Fin 3 → ℤ) (x : E3 × E3) : T.tau1 (tshift v x) = T.tau1 x := by
  rw [tau1, tau1, colSet_tshift]

/-- A statement "there is an obstacle such that" is invariant under `ℤ³`. -/
lemma exists_obs_tshift {v : Fin 3 → ℤ} {q : E3} {P : Fin T.k → E3 → Prop} :
    (∃ i w, P i (q + lattice v - T.ctr i w)) ↔ ∃ i w, P i (q - T.ctr i w) := by
  constructor
  · rintro ⟨i, w, h⟩
    refine ⟨i, w - v, ?_⟩
    rwa [← tshift_sub_ctr v, sub_add_cancel]
  · rintro ⟨i, w, h⟩
    exact ⟨i, w + v, by rwa [tshift_sub_ctr]⟩

lemma tangState_tshift {v : Fin 3 → ℤ} {x : E3 × E3} :
    T.TangState (tshift v x) ↔ T.TangState x :=
  exists_obs_tshift (P := fun i a => ‖a‖ = T.radius i ∧ ⟪x.2, a⟫ = 0)

lemma mem_M_tshift {v : Fin 3 → ℤ} {x : E3 × E3} : tshift v x ∈ T.M ↔ x ∈ T.M :=
  and_congr_right fun _ =>
    exists_obs_tshift (P := fun i a => ‖a‖ = T.radius i ∧ 0 ≤ ⟪x.2, a⟫)

lemma mem_MPos_tshift {v : Fin 3 → ℤ} {x : E3 × E3} : tshift v x ∈ T.MPos ↔ x ∈ T.MPos :=
  and_congr_right fun _ =>
    exists_obs_tshift (P := fun i a => ‖a‖ = T.radius i ∧ 0 < ⟪x.2, a⟫)

lemma noTang_tshift {v : Fin 3 → ℤ} {x : E3 × E3} : T.NoTang (tshift v x) ↔ T.NoTang x := by
  unfold NoTang
  simp only [tau1_tshift, flow0_tshift, tangState_tshift]

lemma nrm_add_lattice {q : E3} {i : Fin T.k} {w : Fin 3 → ℤ} (h : ‖q - T.ctr i w‖ = T.radius i)
    (v : Fin 3 → ℤ) : T.nrm (q + lattice v) = T.nrm q := by
  rw [nrm_eq h, nrm_eq (i := i) (w := w + v) (by rw [tshift_sub_ctr]; exact h), tshift_sub_ctr]

/-- `𝓕` commutes with the translations by `ℤ³`. -/
theorem F_tshift (v : Fin 3 → ℤ) (x : E3 × E3) : T.F (tshift v x) = tshift v (T.F x) := by
  have hiff : T.HasCol (tshift v x) ↔ T.HasCol x := by rw [HasCol, HasCol, colSet_tshift]
  by_cases hc : T.HasCol x
  · obtain ⟨i, w, hcol⟩ := isCol_tau1 hc
    have e : (tshift v x).1 + T.tau1 x • (tshift v x).2 = x.1 + T.tau1 x • x.2 + lattice v := by
      simp only [tshift]; abel
    rw [F_eq (hiff.2 hc), F_eq hc, tau1_tshift, e, nrm_add_lattice hcol.2.1]
    rfl
  · rw [F, F, post_of_not hc, post_of_not (mt hiff.1 hc)]

lemma iterate_F_tshift (v : Fin 3 → ℤ) (x : E3 × E3) (j : ℕ) :
    T.F^[j] (tshift v x) = tshift v (T.F^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, F_tshift, Function.iterate_succ_apply']

lemma star_tshift {v : Fin 3 → ℤ} {x : E3 × E3} (hx : x ∈ T.M) :
    T.star (tshift v x) = tshift v (T.star x) := by
  obtain ⟨_, i, w, h, _⟩ := hx
  simp only [star, tshift, nrm_add_lattice h]

lemma SepBound.sigma_tshift {τmin s : ℝ} (hg : T.SepBound τmin) (hs : s < τmin) {v : Fin 3 → ℤ}
    {z : E3 × E3} (hz : z ∈ T.Sigma s) : tshift v z ∈ T.Sigma s := by
  rw [hg.mem_sigma_iff hs, flow0_tshift, mem_M_tshift, ← hg.mem_sigma_iff hs]
  exact hz

/-! ## `Σ_♭` is closed -/

lemma isClosed_M : IsClosed T.M := by
  have e : T.M = ⋃ jv : Fin T.k × (Fin 3 → ℤ), {x : E3 × E3 | ‖x.2‖ = 1 ∧
      ‖x.1 - T.ctr jv.1 jv.2‖ = T.radius jv.1 ∧ 0 ≤ ⟪x.2, x.1 - T.ctr jv.1 jv.2⟫} := by
    ext x
    simp only [M, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
    exact ⟨fun ⟨a, i, w, b⟩ => ⟨i, w, a, b⟩, fun ⟨i, w, a, b⟩ => ⟨a, i, w, b⟩⟩
  rw [e]
  refine LocallyFinite.isClosed_iUnion (fun y => ⟨{x | ‖y.1 - x.1‖ < 1}, ?_, ?_⟩) fun jv => ?_
  · have : Continuous fun x : E3 × E3 => ‖y.1 - x.1‖ := by fun_prop
    exact (isOpen_lt this continuous_const).mem_nhds (by simp)
  · refine (T.finite_near y.1 fun j => T.radius j + 1).subset ?_
    rintro jv ⟨x, ⟨_, h1, _⟩, hx⟩
    have hx' : ‖y.1 - x.1‖ < 1 := hx
    have : y.1 - T.ctr jv.1 jv.2 = (y.1 - x.1) + (x.1 - T.ctr jv.1 jv.2) := by abel
    show ‖y.1 - T.ctr jv.1 jv.2‖ ≤ T.radius jv.1 + 1
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  · have c1 : Continuous fun x : E3 × E3 => ‖x.2‖ := by fun_prop
    have c2 : Continuous fun x : E3 × E3 => ‖x.1 - T.ctr jv.1 jv.2‖ := by fun_prop
    have c3 : Continuous fun x : E3 × E3 => ⟪x.2, x.1 - T.ctr jv.1 jv.2⟫ := by fun_prop
    exact (isClosed_eq c1 continuous_const).inter
      ((isClosed_eq c2 continuous_const).inter (isClosed_le continuous_const c3))

theorem SepBound.isClosed_sigma {τmin s : ℝ} (hg : T.SepBound τmin) (hs : s < τmin) :
    IsClosed (T.Sigma s) := by
  have : T.Sigma s = flow0 (-s) ⁻¹' T.M := Set.ext fun z => hg.mem_sigma_iff hs
  rw [this]
  exact isClosed_M.preimage (continuous_flow0 (-s))

/-! ## `𝓕_♭` is the Poincaré map -/

/-- Remark, not used in the proofs. Let `z ∈ Σ_♭` have a collision and no tangential contact before it. Then `𝓕_♭ z` is the point of
the first return of the orbit to `Σ_♭`, at the time `τ(z) + s`. Without the hypothesis on the
tangential contacts this is false: see `SepBound.early_return`. -/
theorem SepBound.first_return {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
    {z : E3 × E3} (hz : z ∈ T.Sigma s) (hc : T.HasCol z) (hn : T.NoTang z) :
    T.flow (T.tau1 z + s) z = T.Fb s z ∧
      ∀ t, 0 < t → t < T.tau1 z + s → T.flow t z ∉ T.Sigma s := by
  have hzO := sigma_subset_Omega h0.le hz
  have hF := post_mem_MPos hc hzO.2.1
  have hFM := MPos_subset_M hF
  have hadd : ∀ u, u < τmin → 0 ≤ u → T.flow (T.tau1 z + u) z = flow0 u (T.F z) := by
    intro u hu hu0
    have hnc := hg.not_colBy hFM hu
    have := flow_of_colBy (n := 0) (t := T.tau1 z + u) (x := z) ⟨hc, by linarith⟩
      (by rw [add_sub_cancel_left]; exact hnc)
    rw [this, add_sub_cancel_left, flow_eq_flow0 hnc]
    rfl
  refine ⟨by rw [hadd s hs h0.le, Fb, hg.flow_eq hs (x := T.F z) hFM], fun t ht0 ht1 hmem => ?_⟩
  rw [hg.mem_sigma_iff hs] at hmem
  rcases lt_or_ge t (T.tau1 z) with hlt | hge
  · rw [flow_eq_flow0 fun hb => absurd hb.2 (not_le.2 hlt), flow0_flow0] at hmem
    obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
    have hnx := hg.not_colBy hx hs
    have hcx := (hasCol_flow0 h0.le hnx).1 hc
    rw [flow0_flow0] at hmem
    have e : s + (t + -s) = t := by ring
    rw [e] at hmem
    rw [tau1_flow0 h0.le hnx hcx] at hlt
    obtain ⟨_, i, w, h1, _⟩ := hmem
    exact (((hg.noTang_flow0 h0 hs hx hcx).1 hn).out (M_subset_Omega hx) ht0
      (by linarith) i w).ne' h1
  · obtain ⟨u, hu⟩ : ∃ u, u = t - T.tau1 z := ⟨_, rfl⟩
    have e : t = T.tau1 z + u := by rw [hu]; ring
    rw [e, hadd u (by linarith) (by linarith), flow0_flow0] at hmem
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = s - u := ⟨_, rfl⟩
    have e' : u + -s = -δ := by rw [hδ]; ring
    rw [e'] at hmem
    -- the line through `𝓕 z`, followed backward for a time `δ < s`, is inside the obstacle
    obtain ⟨hp, i, w, h1, h2⟩ := hF
    obtain ⟨_, j, v, h3, h4⟩ := hmem
    change ‖(T.F z).1 + (-δ) • (T.F z).2 - T.ctr j v‖ = _ at h3
    change 0 ≤ ⟪(T.F z).2, (T.F z).1 + (-δ) • (T.F z).2 - T.ctr j v⟫ at h4
    change ‖(T.F z).2‖ = 1 at hp
    change ‖(T.F z).1 - T.ctr i w‖ = _ at h1
    change 0 < ⟪(T.F z).2, (T.F z).1 - T.ctr i w⟫ at h2
    by_cases hij : (i, w) = (j, v)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
      have h5 := line_sq (q := (T.F z).1) (c := T.ctr i w) hp (-δ)
      rw [h1, h3] at h5
      rw [line_inner hp] at h4
      nlinarith
    · have h5 := hg.far h1 hij
      have h6 : ‖(T.F z).1 - T.ctr j v‖ ≤
          ‖(T.F z).1 + (-δ) • (T.F z).2 - T.ctr j v‖ + δ := by
        have : (T.F z).1 - T.ctr j v =
            ((T.F z).1 + (-δ) • (T.F z).2 - T.ctr j v) - (-δ) • (T.F z).2 := by abel
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, hp, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), mul_one]
      linarith

/-- Remark, not used in the proofs. If `z ∈ Σ_♭` has a tangential contact before its next collision, then the orbit returns to
`Σ_♭` strictly before the time `τ(z) + s` of `𝓕_♭ z`, because `𝓜` contains the states with
`⟪p,n⟫ = 0`. The point `y` of this return has the same image as `z`: `𝓕_♭` is not injective
on `Σ_♭`. -/
theorem SepBound.early_return {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
    {z : E3 × E3} (hz : z ∈ T.Sigma s) (hc : T.HasCol z) (hn : ¬ T.NoTang z) :
    ∃ t, 0 < t ∧ t < T.tau1 z + s ∧ T.flow t z ∈ T.Sigma s ∧ T.flow t z ≠ z ∧
      T.Fb s (T.flow t z) = T.Fb s z := by
  unfold NoTang at hn
  push Not at hn
  obtain ⟨t, ht0, ht1, i, w, h1, h2⟩ := hn
  have hncol : ¬ T.ColBy z t := fun hb => absurd hb.2 (not_le.2 ht1)
  have hM : flow0 t z ∈ T.M := ⟨(sigma_subset_Omega h0.le hz).2.1, i, w, h1, h2.ge⟩
  have h3 := hg.le_tau1 hM ((hasCol_flow0 ht0.le hncol).2 hc)
  rw [tau1_flow0 ht0.le hncol hc] at h3
  refine ⟨t + s, by linarith, by linarith, ?_⟩
  have hn' : ¬ T.ColBy z (t + s) := fun hb => by linarith [hb.2]
  rw [flow_eq_flow0 hn']
  refine ⟨?_, fun h => ?_, by rw [Fb, Fb, F, post_flow0 (by linarith) hn' hc, F]⟩
  · rw [← flow0_flow0]
    exact hg.flow0_mem_sigma hs hM
  · have h4 : (t + s) • z.2 = 0 := by simpa [flow0] using congrArg Prod.fst h
    have h5 := congrArg norm h4
    rw [norm_smul, (sigma_subset_Omega h0.le hz).2.1, norm_zero, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h5
    linarith

end Table

end Billiard3D

end
