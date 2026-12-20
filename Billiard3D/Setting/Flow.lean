module

public import Billiard3D.Setting.Setting
public import Billiard3D.Setting.FlowDerivative
public import Billiard3D.Cones.Distances

/-!
# The billiard map and the billiard flow (Paper, §2 and beginning of §3)

The table is the one of `Setting.lean`: finitely many disjoint balls in `𝕋³`, modelled by their
`ℤ³`-periodic lift to `ℝ³`. A state is a pair `x = (q, p) : E3 × E3`.

## Conventions (where the paper is imprecise, this file is the reference)

* **No quotient.** the paper identifies incoming and outgoing velocities at a boundary point. Here the
  phase space `Table.Omega` keeps, at a boundary point, only the *outgoing* representative
  (`⟪p, n(q)⟫ ≥ 0`): a state "at a collision" is the state just after it.
* **Collisions.** A collision of `x = (q,p)` with the obstacle `(i,z)` at time `t` (`Table.IsCol`)
  requires `t > 0`, `q + t p` on the sphere and `⟪p, n⟫ < 0` strictly. Tangencies are not
  collisions. The first collision time is `Table.tau1` (it is a minimum, `Table.isLeast_tau1`);
  it differs from `Table.tau` of `Setting.lean`, which also counts tangencies
  (`Table.tau_le_of_isCol`: `tau ≤ tau1`).
* **At the collision time** the flow carries the outgoing velocity: `Φ_{τ} x = (q₊, p₊)`. Hence
  the collisions of the orbits up to the time `t` are those in `(0,t]`.
* **No finite horizon in the definitions.** An orbit with no further collision moves freely for
  ever (and `𝓕 x = x`, `tau1 x = 0`). `FiniteHorizon` is used through `Table.exists_tau_min`
  (which assumes it), to get that collisions do not accumulate (`Table.exists_gapBound`,
  `Table.GapBound.settled`, `Table.exists_settled`), and to get that every orbit in `Ω` has a
  collision, at a time `≤ τ_max` (`Table.exists_tau1_le`).
  If the collisions of `x` accumulated before `t` (impossible for unit speed under `GapBound`),
  `Φ_t x = x` by convention.
* **Same obstacle** means the same ball `(i,z)` of the periodic lift.

## Main declarations

`Table.Omega`, `Table.M`, `Table.IsCol`, `Table.tau1`, `Table.post`, `Table.hit`, `Table.flow`
(`Φ_t`), `Table.F` (`𝓕`), `Table.cTime` (`T_n`), `Table.NCol`, `Table.SameItin`;
`Table.flow_zero`, `Table.flow_eq_flow0`, `Table.flow_eq_hit_state`, `Table.flow_mem_Omega`,
`Table.flow_add`, `Table.NCol.flow_eq`, `Table.GapBound.le_cTime`, `Table.SameItin.itinChain`.
* `Φ_t` is defined on all of `E3 × E3` and for all real `t`; it is meaningful for `x ∈ Omega` and
  `t ≥ 0` (for `t < 0` it is the backward free flight).
-/

@[expose] public section

open Metric RealInnerProductSpace
open scoped Classical

noncomputable section

namespace Billiard3D

/-! ## The lattice is locally finite -/

/-- Only finitely many lattice points in a ball. -/
lemma finite_lattice_near (a : E3) (R : ℝ) : {z : Fin 3 → ℤ | ‖lattice z - a‖ ≤ R}.Finite := by
  refine (Set.Finite.pi (t := fun i => Set.Icc ⌊a i - R⌋ ⌈a i + R⌉)
    (fun i => Set.finite_Icc _ _)).subset ?_
  intro z hz i _
  have key : |(z i : ℝ) - a i| ≤ R := by
    have := PiLp.norm_apply_le (lattice z - a) i
    rw [Real.norm_eq_abs] at this
    exact this.trans hz
  have := abs_le.1 key
  exact ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩

namespace Table

variable (T : Table)

/-- The centre of the obstacle `(i, z)`. -/
def ctr (i : Fin T.k) (z : Fin 3 → ℤ) : E3 := T.center i + lattice z

/-- Only finitely many obstacles near a point. -/
lemma finite_near (a : E3) (R : Fin T.k → ℝ) :
    {jw : Fin T.k × (Fin 3 → ℤ) | ‖a - T.ctr jw.1 jw.2‖ ≤ R jw.1}.Finite := by
  have : {jw : Fin T.k × (Fin 3 → ℤ) | ‖a - T.ctr jw.1 jw.2‖ ≤ R jw.1} ⊆
      ⋃ j : Fin T.k, (fun w => (j, w)) '' {w | ‖lattice w - (a - T.center j)‖ ≤ R j} := by
    rintro ⟨j, w⟩ h
    refine Set.mem_iUnion.2 ⟨j, w, ?_, rfl⟩
    have e : lattice w - (a - T.center j) = -(a - T.ctr j w) := by simp only [ctr]; abel
    simpa only [Set.mem_ofPred_eq, e, norm_neg] using h
  exact (Set.finite_iUnion fun j => (finite_lattice_near _ _).image _).subset this

/-! ## Geometry of the table -/

variable {T}

/-- Distinct obstacles are separated. -/
lemma sep {i j : Fin T.k} {z w : Fin 3 → ℤ} (h : (i, z) ≠ (j, w)) :
    T.radius i + T.radius j < ‖T.ctr i z - T.ctr j w‖ := by
  have := T.disjoint i j z w h
  rwa [dist_eq_norm] at this

/-- A point of the sphere `(i,z)` is strictly outside every other obstacle. -/
lemma sphere_far {y : E3} {i : Fin T.k} {z : Fin 3 → ℤ} (hy : ‖y - T.ctr i z‖ = T.radius i)
    {j : Fin T.k} {w : Fin 3 → ℤ} (h : (i, z) ≠ (j, w)) : T.radius j < ‖y - T.ctr j w‖ := by
  have h1 := T.sep h
  have h2 : ‖T.ctr i z - T.ctr j w‖ ≤ ‖y - T.ctr i z‖ + ‖y - T.ctr j w‖ := by
    have : T.ctr i z - T.ctr j w = (y - T.ctr j w) - (y - T.ctr i z) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by rw [add_comm])
  linarith

/-- A boundary point belongs to exactly one sphere. -/
lemma obstacle_unique {y : E3} {i j : Fin T.k} {z w : Fin 3 → ℤ}
    (hy : ‖y - T.ctr i z‖ = T.radius i) (hy' : ‖y - T.ctr j w‖ = T.radius j) :
    (i, z) = (j, w) := by
  by_contra h
  have := sphere_far hy h
  linarith

/-- The spheres are in the boundary of the scatterers: a point of a sphere is not in the interior
of the union of the obstacles (the union is locally finite). -/
lemma sphere_not_interior {y : E3} {i : Fin T.k} {z : Fin 3 → ℤ}
    (hy : ‖y - T.ctr i z‖ = T.radius i) : y ∉ interior T.scatterers := by
  intro hin
  have hr := T.radius_pos i
  set A : Set (Fin T.k × (Fin 3 → ℤ)) :=
    {jw | ‖y - T.ctr jw.1 jw.2‖ ≤ T.radius jw.1 + T.radius i} \ {(i, z)} with hAdef
  have hA : A.Finite := (T.finite_near y fun j => T.radius j + T.radius i).subset Set.sdiff_subset
  set U : Set E3 := ⋃ jw ∈ A, closedBall (T.ctr jw.1 jw.2) (T.radius jw.1) with hUdef
  have hU : IsClosed U := hA.isClosed_biUnion fun _ _ => isClosed_closedBall
  have hyU : y ∉ U := by
    simp only [hUdef, Set.mem_iUnion, not_exists]
    rintro ⟨j, w⟩ hjw hmem
    have := sphere_far hy (j := j) (w := w) (fun e => hjw.2 e.symm)
    rw [mem_closedBall, dist_eq_norm] at hmem
    linarith
  have hO : IsOpen (interior T.scatterers ∩ Uᶜ) := isOpen_interior.inter hU.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO y ⟨hin, hyU⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ / (2 * T.radius i)) 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_right _ _
  have hεδ : ε * T.radius i < δ := by
    have h1 : ε ≤ δ / (2 * T.radius i) := by rw [hε]; exact min_le_left _ _
    have h2 : δ / (2 * T.radius i) * T.radius i = δ / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  obtain ⟨y', hy'def⟩ : ∃ y', y' = y + ε • (y - T.ctr i z) := ⟨_, rfl⟩
  have hd : ‖y' - y‖ = ε * T.radius i := by
    have : y' - y = ε • (y - T.ctr i z) := by rw [hy'def]; abel
    rw [this, norm_smul, hy, Real.norm_eq_abs, abs_of_pos hε0]
  obtain ⟨hS, hnU⟩ := hball (by rw [mem_ball, dist_eq_norm, hd]; exact hεδ : y' ∈ ball y δ)
  have hS' := interior_subset hS
  simp only [scatterers, obstacle, Set.mem_iUnion, mem_closedBall, dist_eq_norm] at hS'
  obtain ⟨j, w, hjw⟩ := hS'
  change ‖y' - T.ctr j w‖ ≤ _ at hjw
  by_cases e : (j, w) = (i, z)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have : y' - T.ctr j w = (1 + ε) • (y - T.ctr j w) := by
      rw [hy'def, add_smul, one_smul]; abel
    rw [this, norm_smul, hy, Real.norm_eq_abs, abs_of_pos (by linarith)] at hjw
    nlinarith
  · have hnA : (j, w) ∉ A := fun hA' =>
      hnU (Set.mem_biUnion hA' (by rw [mem_closedBall, dist_eq_norm]; exact hjw))
    have h1 : ¬ ‖y - T.ctr j w‖ ≤ T.radius j + T.radius i := fun h => hnA ⟨h, e⟩
    have tri : ‖y - T.ctr j w‖ ≤ ‖y' - y‖ + ‖y' - T.ctr j w‖ := by
      have : y - T.ctr j w = (y' - T.ctr j w) - (y' - y) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by rw [add_comm])
    rw [hd] at tri
    have h2 : ε * T.radius i ≤ T.radius i := by nlinarith
    exact h1 (by linarith)

/-- **Paper `txt:2`** The configuration space is the set of points outside the open balls. -/
lemma mem_config_iff {y : E3} : y ∈ T.config ↔ ∀ i z, T.radius i ≤ ‖y - T.ctr i z‖ := by
  constructor
  · intro hy i z
    by_contra h
    push Not at h
    apply hy
    have hsub : ball (T.ctr i z) (T.radius i) ⊆ T.scatterers := fun u hu =>
      Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨z, ball_subset_closedBall hu⟩⟩
    exact interior_maximal hsub isOpen_ball (by rw [mem_ball, dist_eq_norm]; exact h)
  · intro h hy
    have hS := interior_subset hy
    simp only [scatterers, obstacle, Set.mem_iUnion, mem_closedBall, dist_eq_norm] at hS
    obtain ⟨i, z, hiz⟩ := hS
    exact sphere_not_interior (le_antisymm hiz (h i z)) hy

/-! ## Collisions -/

variable (T)

/-- **Paper `eq:coll` (partial)** The orbit of `x = (q,p)` has a (non-tangent) collision with the
obstacle `(i,z)` at time `t > 0`: `q + t p` is on the sphere and `⟪p, n⟫ < 0`. Free flight up to
time `t` is not required here (it holds for the first collision, `tau1`). -/
def IsCol (x : E3 × E3) (i : Fin T.k) (z : Fin 3 → ℤ) (t : ℝ) : Prop :=
  0 < t ∧ ‖x.1 + t • x.2 - T.ctr i z‖ = T.radius i ∧ ⟪x.2, x.1 + t • x.2 - T.ctr i z⟫ < 0

/-- The times at which the straight line from `x` crosses a sphere inwards. -/
def colSet (x : E3 × E3) : Set ℝ := {t | ∃ i z, T.IsCol x i z t}

/-- The orbit of `x` has a collision (in the future). -/
def HasCol (x : E3 × E3) : Prop := (T.colSet x).Nonempty

/-- **Paper `eq:tau-def-here`** The first collision time `τ(q,p)`: the first `t > 0` at which the
orbit meets an obstacle non-tangentially, with `⟪p, n⟫ < 0` (`0` if there is none). It differs from
`Table.tau`, which counts also the tangencies. -/
def tau1 (x : E3 × E3) : ℝ := sInf (T.colSet x)

variable {T}

/-- The line from `x` crosses a given sphere inwards at most once. -/
lemma isCol_time_unique {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t t' : ℝ}
    (h : T.IsCol x i z t) (h' : T.IsCol x i z t') : t = t' := by
  obtain ⟨_, h1, h2⟩ := h
  obtain ⟨_, h1', h2'⟩ := h'
  obtain ⟨a, ha⟩ : ∃ a, a = x.1 - T.ctr i z := ⟨_, rfl⟩
  have e : ∀ s : ℝ, x.1 + s • x.2 - T.ctr i z = a + s • x.2 := fun s => by rw [ha]; abel
  rw [e] at h1 h2 h1' h2'
  have n1 : ‖a + t • x.2‖ ^ 2 = T.radius i ^ 2 := by rw [h1]
  have n2 : ‖a + t' • x.2‖ ^ 2 = T.radius i ^ 2 := by rw [h1']
  rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at n1 n2
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm] at h2 h2'
  by_contra hne
  have : (t' - t) * (2 * ⟪a, x.2⟫ + (t + t') * ‖x.2‖ ^ 2) = 0 := by linear_combination n2 - n1
  rcases mul_eq_zero.1 this with h | h
  · exact hne (by linarith)
  · linarith

/-- At a given time the orbit collides with at most one obstacle. -/
lemma isCol_obstacle_unique {x : E3 × E3} {i j : Fin T.k} {z w : Fin 3 → ℤ} {t : ℝ}
    (h : T.IsCol x i z t) (h' : T.IsCol x j w t) : (i, z) = (j, w) :=
  obstacle_unique h.2.1 h'.2.1

/-- Finitely many collision times in bounded time. -/
lemma finite_colSet_Iic (x : E3 × E3) (t₀ : ℝ) : (T.colSet x ∩ Set.Iic t₀).Finite := by
  have hA := T.finite_near x.1 (fun j => T.radius j + t₀ * ‖x.2‖)
  refine (hA.biUnion (t := fun jw => {t | T.IsCol x jw.1 jw.2 t}) fun jw _ =>
    Set.Subsingleton.finite fun t ht t' ht' => isCol_time_unique ht ht').subset ?_
  rintro t ⟨⟨i, z, hc⟩, ht⟩
  refine Set.mem_biUnion (x := (i, z)) ?_ hc
  have e : x.1 - T.ctr i z = (x.1 + t • x.2 - T.ctr i z) - t • x.2 := by abel
  show ‖x.1 - T.ctr i z‖ ≤ _
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [hc.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
  have := mul_le_mul_of_nonneg_right (Set.mem_Iic.1 ht) (norm_nonneg x.2)
  linarith

/-- The first collision time is attained. -/
lemma isLeast_tau1 {x : E3 × E3} (h : T.HasCol x) : IsLeast (T.colSet x) (T.tau1 x) := by
  obtain ⟨t₀, ht₀⟩ := h
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id (T.finite_colSet_Iic x t₀) ⟨t₀, ht₀, Set.mem_Iic.2 le_rfl⟩
  have hl : IsLeast (T.colSet x) m := ⟨hm.1, fun b hb => by
    rcases le_or_gt b t₀ with h | h
    · exact hmin b ⟨hb, h⟩
    · exact hm.2.trans h.le⟩
  have : T.tau1 x = m := hl.csInf_eq
  rwa [this]

lemma isCol_tau1 {x : E3 × E3} (h : T.HasCol x) : ∃ i z, T.IsCol x i z (T.tau1 x) :=
  (isLeast_tau1 h).1

lemma tau1_le {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} (hc : T.IsCol x i z t) :
    T.tau1 x ≤ t :=
  (isLeast_tau1 ⟨t, i, z, hc⟩).2 ⟨i, z, hc⟩

lemma tau1_pos {x : E3 × E3} (h : T.HasCol x) : 0 < T.tau1 x := by
  obtain ⟨i, z, hc⟩ := isCol_tau1 h
  exact hc.1

lemma tau1_nonneg (x : E3 × E3) : 0 ≤ T.tau1 x :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h.1.le

/-- **Paper `txt:2`** `Table.tau` (which counts tangencies) is at most the first collision time. -/
lemma tau_le_of_isCol {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ}
    (hc : T.IsCol x i z t) : T.tau x.1 x.2 ≤ t := by
  refine csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨hc.1, ?_, sphere_not_interior hc.2.1⟩
  refine subset_closure (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨z, ?_⟩⟩)
  show _ ∈ closedBall (T.ctr i z) (T.radius i)
  rw [mem_closedBall, dist_eq_norm, hc.2.1]

/-- A collision gives a `Hit` on the sphere of the obstacle. -/
def hit {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} (h : T.IsCol x i z t) :
    Hit (T.ctr i z) (T.radius i) x where
  τ := t
  τ_nonneg := h.1.le
  on_sphere := h.2.1
  incoming := by
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (T.radius_pos i).le) h.2.2.le

@[simp] lemma hit_τ {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} (h : T.IsCol x i z t) :
    (hit h).τ = t := rfl

/-- The collision time with the sphere is the explicit root `colTime` (Paper, proof of `lem:collder-lemma`). -/
lemma isCol_eq_colTime {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ}
    (h : T.IsCol x i z t) : t = colTime (T.ctr i z) (T.radius i) x := by
  have hp : x.2 ≠ 0 := by
    rintro h0
    have := h.2.2
    rw [h0, inner_zero_left] at this
    exact lt_irrefl _ this
  exact (hit h).τ_eq_colTime (T.radius_pos i) hp

variable (T)

/-- **Paper `eq:coll`** The state just after the first collision,
`(q₊, p₊) = (q + τ p, p - 2⟪p,n⟫n)` (`x` itself if the orbit has no collision). -/
def post (x : E3 × E3) : E3 × E3 :=
  if h : T.HasCol x then (hit (isCol_tau1 h).choose_spec.choose_spec).state (T.tau1 x) else x

variable {T}

lemma post_eq {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} (hc : T.IsCol x i z (T.tau1 x)) :
    T.post x = (hit hc).state (T.tau1 x) := by
  have key : ∀ (j : Fin T.k) (w : Fin 3 → ℤ) (hc' : T.IsCol x j w (T.tau1 x)),
      (hit hc').state (T.tau1 x) = (hit hc).state (T.tau1 x) := by
    intro j w hc'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (isCol_obstacle_unique hc hc')
    rfl
  have h : T.HasCol x := ⟨_, i, z, hc⟩
  rw [post, dite_eq_left h]
  exact key _ _ _

lemma post_of_not {x : E3 × E3} (h : ¬ T.HasCol x) : T.post x = x := by
  rw [post, dite_eq_right h]

lemma post_fst {x : E3 × E3} (h : T.HasCol x) : (T.post x).1 = x.1 + T.tau1 x • x.2 := by
  obtain ⟨i, z, hc⟩ := isCol_tau1 h
  rw [post_eq hc]
  simp [Hit.state, Hit.point]

/-- Two states with the same first collision point, obstacle and velocity have the same `post`. -/
lemma post_congr {x y : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} (hx : T.IsCol x i z (T.tau1 x))
    (hy : T.IsCol y i z (T.tau1 y)) (h1 : y.1 + T.tau1 y • y.2 = x.1 + T.tau1 x • x.2)
    (h2 : y.2 = x.2) : T.post y = T.post x := by
  rw [post_eq hx, post_eq hy]
  rw [h2] at h1
  simp only [Hit.state, Hit.pout, Hit.normal, Hit.point, hit_τ, h2, h1, sub_self, zero_smul]

/-! ## Phase space and collision section -/

variable (T)

/-- **Paper `eq:Omega_def`** The phase space `Ω`. Instead of the quotient of the paper, at a boundary
point only the outgoing velocities (`⟪p, n(q)⟫ ≥ 0`) are kept. -/
def Omega : Set (E3 × E3) :=
  {x | x.1 ∈ T.config ∧ ‖x.2‖ = 1 ∧
    ∀ i z, ‖x.1 - T.ctr i z‖ = T.radius i → 0 ≤ ⟪x.2, x.1 - T.ctr i z⟫}

/-- **Paper `txt:2`** The collision section `𝓜`: boundary points with `⟪p, n(q)⟫ ≥ 0` (states just
after a collision, and grazing states). -/
def M : Set (E3 × E3) :=
  {x | ‖x.2‖ = 1 ∧ ∃ i z, ‖x.1 - T.ctr i z‖ = T.radius i ∧ 0 ≤ ⟪x.2, x.1 - T.ctr i z⟫}

/-- The part of `𝓜` with `⟪p, n(q)⟫ > 0`: the states just after a collision. -/
def MPos : Set (E3 × E3) :=
  {x | ‖x.2‖ = 1 ∧ ∃ i z, ‖x.1 - T.ctr i z‖ = T.radius i ∧ 0 < ⟪x.2, x.1 - T.ctr i z⟫}

/-- The first collision of `x` happens at a time `≤ t`. -/
def ColBy (x : E3 × E3) (t : ℝ) : Prop := T.HasCol x ∧ T.tau1 x ≤ t

variable {T}

lemma MPos_subset_M : T.MPos ⊆ T.M := fun _ ⟨hp, i, z, h1, h2⟩ => ⟨hp, i, z, h1, h2.le⟩

lemma M_subset_Omega : T.M ⊆ T.Omega := by
  rintro x ⟨hp, i, z, h1, h2⟩
  refine ⟨mem_config_iff.2 fun j w => ?_, hp, fun j w h => ?_⟩
  · by_cases e : (i, z) = (j, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact h1.ge
    · exact (sphere_far h1 e).le
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique h1 h)
    exact h2

/-- **Paper `txt:2`** The state after a collision is in `𝓜`, with `⟪p₊, n⟫ > 0`. -/
lemma post_mem_MPos {x : E3 × E3} (h : T.HasCol x) (hp : ‖x.2‖ = 1) : T.post x ∈ T.MPos := by
  obtain ⟨i, z, hc⟩ := isCol_tau1 h
  have hr := T.radius_pos i
  refine ⟨?_, i, z, ?_, ?_⟩
  · rw [post_eq hc]
    exact (hit hc).norm_pout hr hp
  · rw [post_fst h]
    exact hc.2.1
  · rw [post_fst h, post_eq hc]
    obtain ⟨w, hw⟩ : ∃ w, w = x.1 + T.tau1 x • x.2 - T.ctr i z := ⟨_, rfl⟩
    have hwn : ‖w‖ = T.radius i := by rw [hw]; exact hc.2.1
    have hneg : ⟪x.2, w⟫ < 0 := by rw [hw]; exact hc.2.2
    simp only [Hit.state, Hit.pout, Hit.normal, Hit.point, hit_τ, ← hw, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hwn]
    have : 2 * ((T.radius i)⁻¹ * ⟪x.2, w⟫) * ((T.radius i)⁻¹ * T.radius i ^ 2) = 2 * ⟪x.2, w⟫ := by
      field_simp
    linarith

lemma not_colBy_iff {x : E3 × E3} {t : ℝ} :
    ¬ T.ColBy x t ↔ ∀ i z s, T.IsCol x i z s → t < s := by
  constructor
  · intro h i z s hc
    by_contra hle
    push Not at hle
    exact h ⟨⟨s, i, z, hc⟩, (tau1_le hc).trans hle⟩
  · rintro h ⟨hc, hle⟩
    obtain ⟨i, z, hc'⟩ := isCol_tau1 hc
    exact absurd (h i z _ hc') (not_lt.2 hle)

/-! ## Free flight before the first collision -/

lemma isCol_flow0 {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 < u) : T.IsCol (flow0 t x) i z u ↔ T.IsCol x i z (t + u) := by
  have e : (flow0 t x).1 + u • (flow0 t x).2 = x.1 + (t + u) • x.2 := by
    simp only [flow0, add_smul]; abel
  have e2 : (flow0 t x).2 = x.2 := rfl
  unfold IsCol
  rw [e, e2]
  exact ⟨fun h => ⟨by linarith, h.2⟩, fun h => ⟨hu, h.2⟩⟩

lemma mem_colSet_flow0 {x : E3 × E3} {t u : ℝ} (ht : 0 ≤ t) (hn : ¬ T.ColBy x t) :
    u ∈ T.colSet (flow0 t x) ↔ t + u ∈ T.colSet x := by
  constructor
  · rintro ⟨i, z, hc⟩
    exact ⟨i, z, (isCol_flow0 ht hc.1).1 hc⟩
  · rintro ⟨i, z, hc⟩
    have := not_colBy_iff.1 hn i z _ hc
    exact ⟨i, z, (isCol_flow0 ht (by linarith)).2 hc⟩

lemma hasCol_flow0 {x : E3 × E3} {t : ℝ} (ht : 0 ≤ t) (hn : ¬ T.ColBy x t) :
    T.HasCol (flow0 t x) ↔ T.HasCol x := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, (mem_colSet_flow0 ht hn).1 hu⟩
  · rintro ⟨s, hs⟩
    exact ⟨s - t, (mem_colSet_flow0 ht hn).2 (by rwa [add_sub_cancel])⟩

lemma tau1_flow0 {x : E3 × E3} {t : ℝ} (ht : 0 ≤ t) (hn : ¬ T.ColBy x t) (h : T.HasCol x) :
    T.tau1 (flow0 t x) = T.tau1 x - t := by
  have hl : IsLeast (T.colSet (flow0 t x)) (T.tau1 x - t) :=
    ⟨(mem_colSet_flow0 ht hn).2 (by rw [add_sub_cancel]; exact (isLeast_tau1 h).1), fun u hu => by
      have := (isLeast_tau1 h).2 ((mem_colSet_flow0 ht hn).1 hu)
      linarith⟩
  exact hl.csInf_eq

lemma isCol_tau1_flow0 {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} (ht : 0 ≤ t)
    (hn : ¬ T.ColBy x t) (h : T.HasCol x) :
    T.IsCol (flow0 t x) i z (T.tau1 (flow0 t x)) ↔ T.IsCol x i z (T.tau1 x) := by
  have hlt : t < T.tau1 x := by
    by_contra hle
    exact hn ⟨h, not_lt.1 hle⟩
  rw [tau1_flow0 ht hn h, isCol_flow0 ht (by linarith), add_sub_cancel]

lemma post_flow0 {x : E3 × E3} {t : ℝ} (ht : 0 ≤ t) (hn : ¬ T.ColBy x t) (h : T.HasCol x) :
    T.post (flow0 t x) = T.post x := by
  obtain ⟨i, z, hc⟩ := isCol_tau1 h
  refine post_congr hc ((isCol_tau1_flow0 ht hn h).2 hc) ?_ rfl
  rw [tau1_flow0 ht hn h]
  simp only [flow0, sub_smul]
  abel

/-- A straight line starting outside an open ball and entering it crosses the sphere inwards
before. -/
lemma enters {q p c : E3} {r t : ℝ} (hp : ‖p‖ = 1) (h0 : r ≤ ‖q - c‖) (hr : 0 < r)
    (ht : 0 ≤ t) (hin : ‖q + t • p - c‖ < r) :
    ∃ s, 0 ≤ s ∧ s < t ∧ ‖q + s • p - c‖ = r ∧ ⟪p, q + s • p - c⟫ < 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪q - c, p⟫ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖q - c‖ ^ 2 - r ^ 2 := ⟨_, rfl⟩
  have hN : ∀ s : ℝ, ‖q + s • p - c‖ ^ 2 = r ^ 2 + b + 2 * s * a + s ^ 2 := fun s => by
    have : q + s • p - c = (q - c) + s • p := by abel
    rw [this, @norm_add_sq_real, real_inner_smul_right, norm_smul, hp, hb, ha, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hI : ∀ s : ℝ, ⟪p, q + s • p - c⟫ = a + s := fun s => by
    have : q + s • p - c = (q - c) + s • p := by abel
    rw [this, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, ha,
      real_inner_comm]
    ring
  have hb0 : 0 ≤ b := by rw [hb]; nlinarith
  have hlt : b + 2 * t * a + t ^ 2 < 0 := by
    have h1 := hN t
    have h2 : ‖q + t • p - c‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (q + t • p - c)]
    linarith
  have ha0 : a < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg ht h]
  obtain ⟨D, hD⟩ : ∃ D, D = a ^ 2 - b := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; nlinarith [sq_nonneg (t + a)]
  have hs := Real.sq_sqrt hDpos.le
  have hs0 := Real.sqrt_pos.2 hDpos
  refine ⟨-a - √D, ?_, ?_, ?_, ?_⟩
  · have : √D ≤ -a := Real.sqrt_le_iff.2 ⟨by linarith, by rw [hD]; nlinarith⟩
    linarith
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(t + a) - √D) (by linarith : 0 ≤ -(t + a) + √D)]
  · have : ‖q + (-a - √D) • p - c‖ ^ 2 = r ^ 2 := by
      rw [hN]
      linear_combination hs + hD
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 this
  · rw [hI]
    linarith

/-- Free flight keeps the state in `Ω` up to the first collision (excluded). -/
lemma flow0_mem_Omega {x : E3 × E3} (hx : x ∈ T.Omega) {t : ℝ} (ht : 0 ≤ t)
    (hn : ¬ T.ColBy x t) : flow0 t x ∈ T.Omega := by
  obtain ⟨hq, hp, hout⟩ := hx
  have key : ∀ i z s, 0 ≤ s → s ≤ t → ‖x.1 + s • x.2 - T.ctr i z‖ = T.radius i →
      0 ≤ ⟪x.2, x.1 + s • x.2 - T.ctr i z⟫ := by
    intro i z s hs0 hst hsph
    by_contra hneg
    push Not at hneg
    rcases hs0.eq_or_lt with rfl | hpos
    · rw [zero_smul, add_zero] at hsph hneg
      linarith [hout i z hsph]
    · exact hn ⟨⟨s, i, z, hpos, hsph, hneg⟩, (tau1_le ⟨hpos, hsph, hneg⟩).trans hst⟩
  refine ⟨mem_config_iff.2 fun i z => ?_, hp, fun i z h => key i z t ht le_rfl h⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs0, hst, hsph, hneg⟩ :=
    enters hp (mem_config_iff.1 hq i z) (T.radius_pos i) ht hlt
  linarith [key i z s hs0 hst.le hsph]

/-! ## The flow -/

variable (T)

/-- The flow with at most `n` collisions taken into account. -/
def flowN : ℕ → ℝ → E3 × E3 → E3 × E3
  | 0, t, x => flow0 t x
  | n + 1, t, x => if T.ColBy x t then flowN n (t - T.tau1 x) (T.post x) else flow0 t x

/-- The orbit of `x` has at most `n` collisions in `(0, t]`. -/
def Settled : ℕ → ℝ → E3 × E3 → Prop
  | 0, t, x => ¬ T.ColBy x t
  | n + 1, t, x => T.ColBy x t → Settled n (t - T.tau1 x) (T.post x)

/-- **Paper `txt:2`** The billiard flow `Φ_t`, `t ≥ 0`: free flight (**Paper `eq:no_collisions`**)
between collisions, reflection (**Paper `eq:coll`**) at each collision; at a collision time the
state carries the outgoing velocity. No finite horizon is needed: after its last collision the
orbit flies freely. (If the collisions accumulated before `t`, which cannot happen under
`GapBound`, the value is `x`.) -/
def flow (t : ℝ) (x : E3 × E3) : E3 × E3 :=
  if h : ∃ n, T.Settled n t x then T.flowN (Nat.find h) t x else x

variable {T}

lemma Settled.succ {n : ℕ} {t : ℝ} {x : E3 × E3} (h : T.Settled n t x) :
    T.Settled (n + 1) t x := by
  induction n generalizing t x with
  | zero => exact fun hc => absurd hc h
  | succ n ih => exact fun hc => ih (h hc)

lemma flowN_succ {n : ℕ} {t : ℝ} {x : E3 × E3} (h : T.Settled n t x) :
    T.flowN (n + 1) t x = T.flowN n t x := by
  induction n generalizing t x with
  | zero =>
    have h' : ¬ T.ColBy x t := h
    simp only [flowN, ite_eq_right h']
  | succ n ih =>
    by_cases hc : T.ColBy x t
    · have := ih (h hc)
      rw [flowN, ite_eq_left hc, this, flowN, ite_eq_left hc]
    · rw [flowN, ite_eq_right hc, flowN, ite_eq_right hc]

lemma Settled.mono {n m : ℕ} {t : ℝ} {x : E3 × E3} (h : T.Settled n t x) (hm : n ≤ m) :
    T.Settled m t x ∧ T.flowN m t x = T.flowN n t x := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ m _ ih => exact ⟨ih.1.succ, (flowN_succ ih.1).trans ih.2⟩

lemma flow_eq_flowN {n : ℕ} {t : ℝ} {x : E3 × E3} (h : T.Settled n t x) :
    T.flow t x = T.flowN n t x := by
  have h' : ∃ n, T.Settled n t x := ⟨n, h⟩
  rw [flow, dite_eq_left h']
  exact ((Nat.find_spec h').mono (Nat.find_min' h' h)).2.symm

lemma not_colBy_zero (x : E3 × E3) : ¬ T.ColBy x 0 := fun ⟨h, hle⟩ =>
  absurd (tau1_pos h) (not_lt.2 hle)

/-- **Paper `txt:2`** `Φ_0 = id`. -/
theorem flow_zero (x : E3 × E3) : T.flow 0 x = x := by
  rw [flow_eq_flowN (n := 0) (not_colBy_zero x)]
  simp [flowN, flow0]

/-- **Paper `eq:no_collisions`** Before the first collision, `Φ_t` is the free flight. -/
theorem flow_eq_flow0 {t : ℝ} {x : E3 × E3} (h : ¬ T.ColBy x t) : T.flow t x = flow0 t x :=
  flow_eq_flowN (n := 0) h

/-- **Paper `eq:q-two` (partial)** After the first collision, restart from the state just after it. -/
theorem flow_of_colBy {n : ℕ} {t : ℝ} {x : E3 × E3} (h : T.ColBy x t)
    (hs : T.Settled n (t - T.tau1 x) (T.post x)) :
    T.flow t x = T.flow (t - T.tau1 x) (T.post x) := by
  have h1 : T.Settled (n + 1) t x := fun _ => hs
  rw [flow_eq_flowN h1, flow_eq_flowN hs, flowN, ite_eq_left h]

/-- **Paper `eq:q-two`** (`eq:flow-one-coll`) The key link with `Hit`: if the first collision of
`x`, with the obstacle `(i,z)`, happens at a time `≤ t` and there is no other collision up to
time `t` (included), then `Φ_t x = h.state t` for the corresponding `Hit`. -/
theorem flow_eq_hit_state {t : ℝ} {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ}
    (hc : T.IsCol x i z (T.tau1 x)) (ht : T.tau1 x ≤ t)
    (hn : ¬ T.ColBy (T.post x) (t - T.tau1 x)) : T.flow t x = (hit hc).state t := by
  have h : T.ColBy x t := ⟨⟨_, i, z, hc⟩, ht⟩
  rw [flow_of_colBy (n := 0) h hn, flow_eq_flow0 hn, post_eq hc]
  simp [Hit.state, flow0]

/-- The same, in existential form. -/
theorem exists_hit_flow_eq {t : ℝ} {x : E3 × E3} (h : T.ColBy x t)
    (hn : ¬ T.ColBy (T.post x) (t - T.tau1 x)) :
    ∃ (i : Fin T.k) (z : Fin 3 → ℤ) (h : Hit (T.ctr i z) (T.radius i) x),
      h.τ = T.tau1 x ∧ T.flow t x = h.state t := by
  obtain ⟨i, z, hc⟩ := isCol_tau1 h.1
  exact ⟨i, z, hit hc, rfl, flow_eq_hit_state hc h.2 hn⟩

/-! ## Invariance of the phase space -/

lemma post_mem_Omega {x : E3 × E3} (h : T.HasCol x) (hp : ‖x.2‖ = 1) : T.post x ∈ T.Omega :=
  M_subset_Omega (MPos_subset_M (post_mem_MPos h hp))

lemma flowN_mem_Omega {n : ℕ} {t : ℝ} {x : E3 × E3} (hx : x ∈ T.Omega) (ht : 0 ≤ t)
    (hs : T.Settled n t x) : T.flowN n t x ∈ T.Omega := by
  induction n generalizing t x with
  | zero => exact flow0_mem_Omega hx ht hs
  | succ n ih =>
    by_cases hc : T.ColBy x t
    · rw [flowN, ite_eq_left hc]
      exact ih (post_mem_Omega hc.1 hx.2.1) (sub_nonneg.2 hc.2) (hs hc)
    · rw [flowN, ite_eq_right hc]
      exact flow0_mem_Omega hx ht hc

/-- **Paper `eq:Omega_def`** `Φ_t` maps the phase space into itself, `t ≥ 0`: the position stays in
`𝒟`, the speed is one, and at boundary points the velocity is outgoing. -/
theorem flow_mem_Omega {t : ℝ} {x : E3 × E3} (hx : x ∈ T.Omega) (ht : 0 ≤ t) :
    T.flow t x ∈ T.Omega := by
  by_cases h : ∃ n, T.Settled n t x
  · obtain ⟨n, hn⟩ := h
    rw [flow_eq_flowN hn]
    exact flowN_mem_Omega hx ht hn
  · rw [flow, dite_eq_right h]
    exact hx

theorem flow_fst_mem_config {t : ℝ} {x : E3 × E3} (hx : x ∈ T.Omega) (ht : 0 ≤ t) :
    (T.flow t x).1 ∈ T.config := (flow_mem_Omega hx ht).1

theorem norm_flow_snd {t : ℝ} {x : E3 × E3} (hx : x ∈ T.Omega) (ht : 0 ≤ t) :
    ‖(T.flow t x).2‖ = 1 := (flow_mem_Omega hx ht).2.1

/-! ## Collisions do not accumulate -/

variable (T)

/-- `τmin > 0` is a lower bound for the flight time after a collision. -/
def GapBound (τmin : ℝ) : Prop := 0 < τmin ∧ ∀ y ∈ T.MPos, ∀ t ∈ T.colSet y, τmin ≤ t

/-- **Paper `txt:2`** `τ ≥ τ_min` after a collision, for the first (non-tangent) collision time.
From `Table.exists_tau_min`; this is the only place where the finite horizon is used. -/
theorem exists_gapBound (hT : T.FiniteHorizon) : ∃ τmin, T.GapBound τmin := by
  obtain ⟨τmin, hpos, h⟩ := T.exists_tau_min hT
  refine ⟨τmin, hpos, ?_⟩
  rintro y ⟨hp, i, z, hsph, hout⟩ t ⟨j, w, hc⟩
  exact (h i z y.1 y.2 (by rw [mem_sphere_iff_norm]; exact hsph) hp hout).trans
    (tau_le_of_isCol hc)

variable {T}

lemma GapBound.le_tau1 {τmin : ℝ} (hg : T.GapBound τmin) {y : E3 × E3} (hy : y ∈ T.MPos)
    (h : T.HasCol y) : τmin ≤ T.tau1 y := hg.2 y hy _ (isLeast_tau1 h).1

lemma GapBound.settled_MPos {τmin : ℝ} (hg : T.GapBound τmin) (n : ℕ) :
    ∀ (t : ℝ) (y : E3 × E3), y ∈ T.MPos → t < (n + 1) * τmin → T.Settled n t y := by
  induction n with
  | zero =>
    intro t y hy ht hc
    have := hg.le_tau1 hy hc.1
    have := hc.2
    simp only [Nat.cast_zero, zero_add, one_mul] at ht
    linarith
  | succ n ih =>
    intro t y hy ht hc
    have := hg.le_tau1 hy hc.1
    push_cast at ht
    exact ih _ _ (post_mem_MPos hc.1 hy.1) (by linarith)

/-- At most `n` collisions in a time `t < n τmin`. -/
theorem GapBound.settled {τmin : ℝ} (hg : T.GapBound τmin) {n : ℕ} {t : ℝ} {x : E3 × E3}
    (hp : ‖x.2‖ = 1) (ht : t < n * τmin) : T.Settled n t x := by
  cases n with
  | zero =>
    intro hc
    have := tau1_pos hc.1
    have := hc.2
    simp only [Nat.cast_zero, zero_mul] at ht
    linarith
  | succ n =>
    intro hc
    have := tau1_pos hc.1
    push_cast at ht
    exact hg.settled_MPos n _ _ (post_mem_MPos hc.1 hp) (by linarith)

/-- **Paper `txt:2`** Under finite horizon, every orbit has finitely many collisions in finite
time: `Φ_t` is defined by finitely many reflections, for all `t`. -/
theorem exists_settled (hT : T.FiniteHorizon) {x : E3 × E3} (hp : ‖x.2‖ = 1) (t : ℝ) :
    ∃ n, T.Settled n t x := by
  obtain ⟨τmin, hg⟩ := T.exists_gapBound hT
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τmin)
  exact ⟨n, hg.settled hp ((div_lt_iff₀ hg.1).1 hn)⟩

/-- **Paper `txt:2`** Under finite horizon every orbit in `Ω` has a (non-tangent) collision, and
`τ ≤ τ_max` for the first collision time `tau1`. -/
theorem exists_tau1_le (hT : T.FiniteHorizon) :
    ∃ τmax : ℝ, ∀ x ∈ T.Omega, T.HasCol x ∧ T.tau1 x ≤ τmax := by
  obtain ⟨L, hL0, hL⟩ := T.exists_uniform_horizon hT
  refine ⟨2 * L, fun x hx => ?_⟩
  obtain ⟨hq, hp, hout⟩ := hx
  obtain ⟨s, hs, hmem⟩ := hL (x.1 + L • x.2) x.2 hp
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = L + s := ⟨_, rfl⟩
  have hmem' : x.1 + t0 • x.2 ∈ interior T.scatterers := by
    rwa [ht0, add_smul, ← add_assoc]
  have h0 : 0 ≤ t0 := by linarith [(abs_le.1 hs).1]
  have hnc : ¬ (x.1 + t0 • x.2 ∈ T.config) := fun h => h hmem'
  rw [mem_config_iff] at hnc
  push Not at hnc
  obtain ⟨i, z, hlt⟩ := hnc
  obtain ⟨s', hs0, hst, hsph, hneg⟩ :=
    enters hp (mem_config_iff.1 hq i z) (T.radius_pos i) h0 hlt
  have hpos : 0 < s' := by
    rcases hs0.eq_or_lt with rfl | h
    · rw [zero_smul, add_zero] at hsph hneg
      linarith [hout i z hsph]
    · exact h
  have hc : T.IsCol x i z s' := ⟨hpos, hsph, hneg⟩
  exact ⟨⟨s', i, z, hc⟩, by linarith [tau1_le hc, (abs_le.1 hs).2]⟩

theorem hasCol_of_finiteHorizon (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.Omega) :
    T.HasCol x := by
  obtain ⟨_, h⟩ := exists_tau1_le hT
  exact (h x hx).1

/-! ## The billiard map and the collision times -/

variable (T)

/-- **Paper `txt:2`** The billiard map `𝓕 : 𝓜 → 𝓜`: the state just after the next collision
(`x` itself if the orbit of `x` has no collision). -/
def F (x : E3 × E3) : E3 × E3 := T.post x

/-- The time `T_n` of the `n`-th collision (`T_0 = 0`); meaningful if the orbit has at least `n`
collisions. -/
def cTime (x : E3 × E3) : ℕ → ℝ
  | 0 => 0
  | n + 1 => cTime x n + T.tau1 (T.F^[n] x)

/-- The orbit of `x` has exactly `n` collisions in `(0, t]`. -/
def NCol (x : E3 × E3) (t : ℝ) (n : ℕ) : Prop :=
  (∀ k < n, T.HasCol (T.F^[k] x)) ∧ T.cTime x n ≤ t ∧ ¬ T.ColBy (T.F^[n] x) (t - T.cTime x n)

variable {T}

/-- **Paper `txt:2`** `𝓕` maps `𝓜` to `𝓜` (indeed into the states with `⟪p, n⟫ > 0`). -/
theorem F_mem_MPos {x : E3 × E3} (hx : x ∈ T.M) (h : T.HasCol x) : T.F x ∈ T.MPos :=
  post_mem_MPos h hx.1

theorem F_mem_M {x : E3 × E3} (hx : x ∈ T.M) : T.F x ∈ T.M := by
  by_cases h : T.HasCol x
  · exact MPos_subset_M (F_mem_MPos hx h)
  · rw [F, post_of_not h]
    exact hx

lemma norm_F_snd {x : E3 × E3} (hp : ‖x.2‖ = 1) : ‖(T.F x).2‖ = 1 := by
  by_cases h : T.HasCol x
  · exact (post_mem_MPos h hp).1
  · rw [F, post_of_not h]
    exact hp

lemma norm_iterate_F_snd {x : E3 × E3} (hp : ‖x.2‖ = 1) (n : ℕ) : ‖(T.F^[n] x).2‖ = 1 := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact norm_F_snd ih

lemma cTime_nonneg (x : E3 × E3) (n : ℕ) : 0 ≤ T.cTime x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [cTime]; linarith [T.tau1_nonneg (T.F^[n] x)]

lemma cTime_succ' (x : E3 × E3) (n : ℕ) :
    T.cTime x (n + 1) = T.tau1 x + T.cTime (T.F x) n := by
  induction n with
  | zero => simp [cTime]
  | succ n ih =>
    rw [cTime, ih, cTime, Function.iterate_succ_apply]
    ring

/-- **Paper `txt:2`** `T_{n+1} ≥ n τmin`: consecutive collisions are at least `τmin` apart. -/
theorem GapBound.le_cTime {τmin : ℝ} (hg : T.GapBound τmin) {x : E3 × E3} (hp : ‖x.2‖ = 1)
    (n : ℕ) (h : ∀ k ≤ n, T.HasCol (T.F^[k] x)) : n * τmin ≤ T.cTime x (n + 1) := by
  induction n with
  | zero => simpa using cTime_nonneg x 1
  | succ n ih =>
    have h1 := ih fun k hk => h k (Nat.le_succ_of_le hk)
    have h2 : T.F^[n + 1] x ∈ T.MPos := by
      rw [Function.iterate_succ_apply']
      exact post_mem_MPos (h n (Nat.le_succ n)) (norm_iterate_F_snd hp n)
    have h3 := hg.le_tau1 h2 (h (n + 1) le_rfl)
    rw [cTime]
    push_cast
    linarith

/-- **Paper `txt:2`** The flow is the suspension of the billiard map: if the orbit of `x` has
exactly `n` collisions in `(0,t]`, then `Φ_t x` is the free flight for time `t - T_n` from
`𝓕ⁿ x`. -/
theorem NCol.flow_eq {x : E3 × E3} {t : ℝ} {n : ℕ} (h : T.NCol x t n) :
    T.Settled n t x ∧ T.flow t x = flow0 (t - T.cTime x n) (T.F^[n] x) := by
  suffices H : T.Settled n t x ∧ T.flowN n t x = flow0 (t - T.cTime x n) (T.F^[n] x) from
    ⟨H.1, (flow_eq_flowN H.1).trans H.2⟩
  induction n generalizing x t with
  | zero =>
    obtain ⟨_, _, h3⟩ := h
    simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at h3 ⊢
    exact ⟨h3, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [cTime_succ'] at h2 h3
    have hc : T.ColBy x t := ⟨h1 0 n.succ_pos, by linarith [T.cTime_nonneg (T.F x) n]⟩
    have e : t - (T.tau1 x + T.cTime (T.F x) n) = t - T.tau1 x - T.cTime (T.F x) n := by ring
    rw [e] at h3
    have h' : T.NCol (T.F x) (t - T.tau1 x) n :=
      ⟨fun k hk => h1 (k + 1) (Nat.succ_lt_succ hk), by linarith, h3⟩
    obtain ⟨i1, i2⟩ := ih h'
    refine ⟨fun _ => i1, ?_⟩
    rw [flowN, ite_eq_left hc, cTime_succ', e]
    exact i2

/-! ## Semigroup property -/

lemma flow0_add_aux {t s : ℝ} {x : E3 × E3} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hn : ¬ T.ColBy x (t + s)) :
    ¬ T.ColBy x t ∧ ¬ T.ColBy (flow0 t x) s ∧ flow0 (t + s) x = flow0 s (flow0 t x) := by
  have h1 : ¬ T.ColBy x t := fun hc => hn ⟨hc.1, by linarith [hc.2]⟩
  refine ⟨h1, fun hc => ?_, ?_⟩
  · have hx := (hasCol_flow0 ht h1).1 hc.1
    have := hc.2
    rw [tau1_flow0 ht h1 hx] at this
    exact hn ⟨hx, by linarith⟩
  · simp only [flow0, add_smul, add_assoc]

lemma flowN_add (n : ℕ) : ∀ {t s : ℝ} {x : E3 × E3}, 0 ≤ t → 0 ≤ s → T.Settled n (t + s) x →
    T.Settled n t x ∧ T.Settled n s (T.flowN n t x) ∧
      T.flowN n (t + s) x = T.flowN n s (T.flowN n t x) := by
  induction n with
  | zero => exact fun ht hs hn => flow0_add_aux ht hs hn
  | succ n ih =>
    intro t s x ht hs hS
    by_cases hc : T.ColBy x (t + s)
    · have hS' := hS hc
      by_cases hct : T.ColBy x t
      · have e : t + s - T.tau1 x = (t - T.tau1 x) + s := by ring
        rw [e] at hS'
        obtain ⟨a1, a2, a3⟩ := ih (sub_nonneg.2 hct.2) hs hS'
        have e1 : T.flowN (n + 1) t x = T.flowN n (t - T.tau1 x) (T.post x) := by
          rw [flowN, ite_eq_left hct]
        have e0 : T.flowN (n + 1) (t + s) x = T.flowN n (t - T.tau1 x + s) (T.post x) := by
          rw [flowN, ite_eq_left hc, e]
        rw [e1, e0]
        exact ⟨fun _ => a1, a2.succ, a3.trans (flowN_succ a2).symm⟩
      · have hy : T.ColBy (flow0 t x) s :=
          ⟨(hasCol_flow0 ht hct).2 hc.1, by rw [tau1_flow0 ht hct hc.1]; linarith [hc.2]⟩
        have e : s - T.tau1 (flow0 t x) = t + s - T.tau1 x := by
          rw [tau1_flow0 ht hct hc.1]; ring
        have e1 : T.flowN (n + 1) t x = flow0 t x := by rw [flowN, ite_eq_right hct]
        have e0 : T.flowN (n + 1) (t + s) x = T.flowN n (t + s - T.tau1 x) (T.post x) := by
          rw [flowN, ite_eq_left hc]
        have e2 : T.flowN (n + 1) s (flow0 t x) = T.flowN n (t + s - T.tau1 x) (T.post x) := by
          rw [flowN, ite_eq_left hy, e, post_flow0 ht hct hc.1]
        rw [e1, e0, e2]
        refine ⟨fun h => absurd h hct, fun _ => ?_, rfl⟩
        rw [e, post_flow0 ht hct hc.1]
        exact hS'
    · obtain ⟨a1, a2, a3⟩ := flow0_add_aux ht hs hc
      have b0 : T.Settled 0 (t + s) x := hc
      have b1 : T.Settled 0 t x := a1
      have b2 : T.Settled 0 s (flow0 t x) := a2
      have c0 := b0.mono (Nat.zero_le (n + 1))
      have c1 := b1.mono (Nat.zero_le (n + 1))
      have c2 := b2.mono (Nat.zero_le (n + 1))
      have e1 : T.flowN (n + 1) t x = flow0 t x := c1.2
      rw [e1]
      exact ⟨c1.1, c2.1, c0.2.trans (a3.trans c2.2.symm)⟩

/-- **Paper `txt:2`** The semigroup property `Φ_{t+s} = Φ_s ∘ Φ_t`, `t, s ≥ 0`, on orbits with
finitely many collisions up to time `t + s`. -/
theorem flow_add {t s : ℝ} {x : E3 × E3} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : ∃ n, T.Settled n (t + s) x) : T.flow (t + s) x = T.flow s (T.flow t x) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨a1, a2, a3⟩ := flowN_add n ht hs hn
  rw [flow_eq_flowN hn, flow_eq_flowN a1, flow_eq_flowN a2, a3]

/-- **Paper `txt:2`** The semigroup property under finite horizon. -/
theorem flow_add_of_finiteHorizon (hT : T.FiniteHorizon) {t s : ℝ} {x : E3 × E3}
    (hp : ‖x.2‖ = 1) (ht : 0 ≤ t) (hs : 0 ≤ s) : T.flow (t + s) x = T.flow s (T.flow t x) :=
  flow_add ht hs (exists_settled hT hp _)

/-! ## Same itinerary -/

lemma ColBy.mono {x : E3 × E3} {t t' : ℝ} (h : T.ColBy x t) (h' : t ≤ t') : T.ColBy x t' :=
  ⟨h.1, h.2.trans h'⟩

lemma NCol.step {x : E3 × E3} {t : ℝ} {n : ℕ} (h : T.NCol x t (n + 1)) :
    T.ColBy x t ∧ T.NCol (T.F x) (t - T.tau1 x) n := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [cTime_succ'] at h2 h3
  have e : t - (T.tau1 x + T.cTime (T.F x) n) = t - T.tau1 x - T.cTime (T.F x) n := by ring
  rw [e] at h3
  exact ⟨⟨h1 0 n.succ_pos, by linarith [T.cTime_nonneg (T.F x) n]⟩,
    fun k hk => h1 (k + 1) (Nat.succ_lt_succ hk), by linarith, h3⟩

lemma iterate_F_flow0 {w : E3 × E3} {u : ℝ} (hu : 0 ≤ u) (hn : ¬ T.ColBy w u) (h : T.HasCol w)
    (k : ℕ) : T.F^[k + 1] (flow0 u w) = T.F^[k + 1] w := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  show T.F^[k] (T.post (flow0 u w)) = T.F^[k] (T.post w)
  rw [post_flow0 hu hn h]

lemma cTime_flow0 {w : E3 × E3} {u : ℝ} (hu : 0 ≤ u) (hn : ¬ T.ColBy w u) (h : T.HasCol w)
    (k : ℕ) : T.cTime (flow0 u w) (k + 1) = T.cTime w (k + 1) - u := by
  have e : T.F (flow0 u w) = T.F w := post_flow0 hu hn h
  rw [cTime_succ', cTime_succ', tau1_flow0 hu hn h, e]
  ring

/-- Starting the clock at a time `u` before the first collision. -/
lemma NCol.flow0 {w : E3 × E3} {t u : ℝ} {n : ℕ} (h : T.NCol w t n) (hu : 0 ≤ u)
    (hn : ¬ T.ColBy w u) (hut : u ≤ t) : T.NCol (flow0 u w) (t - u) n := by
  cases n with
  | zero =>
    obtain ⟨_, _, h3⟩ := h
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_, fun hc => h3 ?_⟩
    · show (0 : ℝ) ≤ t - u
      linarith
    · simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at hc ⊢
      have hw := (hasCol_flow0 hu hn).1 hc.1
      have := hc.2
      rw [tau1_flow0 hu hn hw] at this
      exact ⟨hw, by linarith⟩
  | succ n =>
    obtain ⟨h1, h2, h3⟩ := h
    have hw : T.HasCol w := h1 0 n.succ_pos
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · cases k with
      | zero => exact (hasCol_flow0 hu hn).2 hw
      | succ k =>
        rw [iterate_F_flow0 hu hn hw]
        exact h1 _ hk
    · rw [cTime_flow0 hu hn hw]
      linarith
    · rw [iterate_F_flow0 hu hn hw, cTime_flow0 hu hn hw]
      have e : t - u - (T.cTime w (n + 1) - u) = t - T.cTime w (n + 1) := by ring
      rw [e]
      exact h3

variable (T)

/-- **Paper `lem:monotone-inv` (partial)** The orbits of `x` and `x'` have the *same itinerary* up
to time `t` (definition before Paper `lem:monotone-inv`): the same number `n` of collisions in
`(0,t]`, the `k`-th collisions are with the same obstacle `(i,z)` of the periodic lift, and the
collision times are interlaced, `max{T_k,T_k'} < min{T_{k+1},T_{k+1}'}` for `1 ≤ k ≤ n-1`. -/
def SameItin (t : ℝ) (x x' : E3 × E3) : Prop :=
  ∃ n, T.NCol x t n ∧ T.NCol x' t n ∧
    (∀ k < n, ∃ i z, T.IsCol (T.F^[k] x) i z (T.tau1 (T.F^[k] x)) ∧
      T.IsCol (T.F^[k] x') i z (T.tau1 (T.F^[k] x'))) ∧
    ∀ k, 1 ≤ k → k < n →
      max (T.cTime x k) (T.cTime x' k) < min (T.cTime x (k + 1)) (T.cTime x' (k + 1))

variable {T}

/-- **Paper `lem:monotone-inv` (partial)** Two orbits of the billiard flow with the same itinerary
up to time `t` are related by an `ItinChain` (the "equivalently" in the paper's definition of same
itinerary): hence `ItinChain.monotone_inv`, `ItinChain.distances`, … apply to the true flow. -/
theorem SameItin.itinChain {t : ℝ} {x x' : E3 × E3} (h : T.SameItin t x x') :
    ItinChain t x x' (T.flow t x) (T.flow t x') := by
  obtain ⟨n, hx, hx', hobs, hint⟩ := h
  induction n generalizing t x x' with
  | zero =>
    have e := hx.flow_eq.2
    have e' := hx'.flow_eq.2
    simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at e e'
    have ht : 0 ≤ t := hx.2.1
    have := ItinChain.free (x := x) (x' := x') t ht (ItinChain.nil (flow0 t x) (flow0 t x'))
    rw [add_zero] at this
    rw [e, e']
    exact this
  | succ n ih =>
    obtain ⟨i, z, hc, hc'⟩ := hobs 0 n.succ_pos
    change T.IsCol x i z (T.tau1 x) at hc
    change T.IsCol x' i z (T.tau1 x') at hc'
    obtain ⟨hcb, hw⟩ := hx.step
    obtain ⟨hcb', hw'⟩ := hx'.step
    obtain ⟨s, hs⟩ : ∃ s, s = max (T.tau1 x) (T.tau1 x') := ⟨_, rfl⟩
    have hsτ : T.tau1 x ≤ s := hs ▸ le_max_left _ _
    have hsτ' : T.tau1 x' ≤ s := hs ▸ le_max_right _ _
    have hst : s ≤ t := by rw [hs]; exact max_le hcb.2 hcb'.2
    have hs0 : 0 ≤ s := (T.tau1_nonneg x).trans hsτ
    -- no second collision up to time `s`
    have hno : ¬ T.ColBy (T.F x) (s - T.tau1 x) ∧ ¬ T.ColBy (T.F x') (s - T.tau1 x') := by
      cases n with
      | zero =>
        have a := hw.2.2
        have a' := hw'.2.2
        simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at a a'
        exact ⟨fun hcc => a (hcc.mono (by linarith)), fun hcc => a' (hcc.mono (by linarith))⟩
      | succ n =>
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
    -- the states at time `s`
    have ey : T.flow s x = flow0 (s - T.tau1 x) (T.F x) :=
      (flow_of_colBy (n := 0) ⟨hcb.1, hsτ⟩ hno.1).trans (flow_eq_flow0 hno.1)
    have ey' : T.flow s x' = flow0 (s - T.tau1 x') (T.F x') :=
      (flow_of_colBy (n := 0) ⟨hcb'.1, hsτ'⟩ hno.2).trans (flow_eq_flow0 hno.2)
    have eh : (hit hc).state s = flow0 (s - T.tau1 x) (T.F x) := by
      rw [← ey, flow_eq_hit_state hc hsτ hno.1]
    have eh' : (hit hc').state s = flow0 (s - T.tau1 x') (T.F x') := by
      rw [← ey', flow_eq_hit_state hc' hsτ' hno.2]
    have eΦ : T.flow t x = T.flow (t - s) (flow0 (s - T.tau1 x) (T.F x)) := by
      have := flow_add (t := s) (s := t - s) (x := x) hs0 (by linarith)
        ⟨n + 1, by rw [add_sub_cancel]; exact hx.flow_eq.1⟩
      rw [add_sub_cancel, ey] at this
      exact this
    have eΦ' : T.flow t x' = T.flow (t - s) (flow0 (s - T.tau1 x') (T.F x')) := by
      have := flow_add (t := s) (s := t - s) (x := x') hs0 (by linarith)
        ⟨n + 1, by rw [add_sub_cancel]; exact hx'.flow_eq.1⟩
      rw [add_sub_cancel, ey'] at this
      exact this
    -- the two orbits have the same itinerary after time `s`
    have hy := hw.flow0 hu hno.1 (by linarith)
    have hy' := hw'.flow0 hu' hno.2 (by linarith)
    have e3 : t - T.tau1 x - (s - T.tau1 x) = t - s := by ring
    have e3' : t - T.tau1 x' - (s - T.tau1 x') = t - s := by ring
    rw [e3] at hy
    rw [e3'] at hy'
    have obs : ∀ k < n, ∃ i z,
        T.IsCol (T.F^[k] (flow0 (s - T.tau1 x) (T.F x))) i z
          (T.tau1 (T.F^[k] (flow0 (s - T.tau1 x) (T.F x)))) ∧
        T.IsCol (T.F^[k] (flow0 (s - T.tau1 x') (T.F x'))) i z
          (T.tau1 (T.F^[k] (flow0 (s - T.tau1 x') (T.F x')))) := by
      intro k hk
      have hW : T.HasCol (T.F x) := hw.1 0 (by omega)
      have hW' : T.HasCol (T.F x') := hw'.1 0 (by omega)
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
    have int : ∀ k, 1 ≤ k → k < n →
        max (T.cTime (flow0 (s - T.tau1 x) (T.F x)) k)
            (T.cTime (flow0 (s - T.tau1 x') (T.F x')) k) <
          min (T.cTime (flow0 (s - T.tau1 x) (T.F x)) (k + 1))
            (T.cTime (flow0 (s - T.tau1 x') (T.F x')) (k + 1)) := by
      intro k hk1 hkn
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hW : T.HasCol (T.F x) := hw.1 0 (by omega)
      have hW' : T.HasCol (T.F x') := hw'.1 0 (by omega)
      have hi := hint (j + 1 + 1) (by omega) (by omega)
      rw [cTime_succ' x (j + 1), cTime_succ' x' (j + 1), cTime_succ' x (j + 1 + 1),
        cTime_succ' x' (j + 1 + 1)] at hi
      rw [cTime_flow0 hu hno.1 hW, cTime_flow0 hu' hno.2 hW', cTime_flow0 hu hno.1 hW,
        cTime_flow0 hu' hno.2 hW']
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hi
      obtain ⟨h11, h12⟩ := max_lt_iff.1 h1
      obtain ⟨h21, h22⟩ := max_lt_iff.1 h2
      exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
    have hrest := ih hy hy' obs int
    rw [← eΦ, ← eΦ', ← eh, ← eh'] at hrest
    have := ItinChain.hit (T.ctr i z) (T.radius i) (T.radius_pos i) (hit hc) (hit hc') s hsτ hsτ'
      hrest
    rwa [add_sub_cancel] at this

end Table

end Billiard3D

end
