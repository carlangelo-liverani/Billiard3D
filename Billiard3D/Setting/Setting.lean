module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.TypeStar

/-!
# Setting (Paper, §2)

The torus `𝕋³ = ℝ³/ℤ³` is modelled through its `ℤ³`-periodic lift to `ℝ³`: an obstacle `B_j`
of the paper corresponds to the family of balls `B_j + z`, `z ∈ ℤ³`.
-/

@[expose] public section

open Metric RealInnerProductSpace

noncomputable section

namespace Billiard3D

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The integer translation by `z ∈ ℤ³`. -/
def lattice (z : Fin 3 → ℤ) : E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => (z i : ℝ))

theorem lattice_apply (z : Fin 3 → ℤ) (i : Fin 3) : lattice z i = (z i : ℝ) := rfl

theorem lattice_zero : lattice 0 = 0 := by
  ext i; simp [lattice_apply]

theorem lattice_add (z w : Fin 3 → ℤ) : lattice (z + w) = lattice z + lattice w := by
  ext i; simp [lattice_apply]

theorem lattice_sub (z w : Fin 3 → ℤ) : lattice (z - w) = lattice z - lattice w := by
  ext i; simp [lattice_apply]

theorem abs_le_norm_lattice (u : Fin 3 → ℤ) (i : Fin 3) : |(u i : ℝ)| ≤ ‖lattice u‖ := by
  have := PiLp.norm_apply_le (lattice u) i
  simpa [lattice_apply, Real.norm_eq_abs] using this

/-- Every point of `ℝ³` is within distance `2` of the lattice (fundamental domain). -/
theorem exists_lattice_near (q : E3) : ∃ z : Fin 3 → ℤ, ‖q - lattice z‖ ≤ 2 := by
  refine ⟨fun i => ⌊q i⌋, ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h : ∀ i : Fin 3, ‖(q - lattice (fun i => ⌊q i⌋)) i‖ ^ 2 ≤ 1 := by
    intro i
    have h1 : (q - lattice (fun i => ⌊q i⌋)) i = q i - ⌊q i⌋ := by simp [lattice_apply]
    rw [h1, Real.norm_eq_abs, sq_abs]
    have := Int.floor_le (q i)
    have := Int.lt_floor_add_one (q i)
    nlinarith
  calc _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
    _ ≤ 2 ^ 2 := by simp; norm_num

theorem exists_pos_lt_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ ε < b :=
  ⟨min a b / 2, by positivity, by linarith [min_le_left a b, lt_min ha hb],
    by linarith [min_le_right a b, lt_min ha hb]⟩

/-- Finitely many positive numbers are bounded below by a positive constant. -/
theorem exists_pos_le_of_finset {α : Type*} (F : Finset α) (g : α → ℝ) (h : ∀ x ∈ F, 0 < g x) :
    ∃ m > 0, ∀ x ∈ F, m ≤ g x := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := F.exists_min_image g hne
    exact ⟨g x, h x hx, hmin⟩

/-- **Paper `txt:2`** A billiard table in `𝕋³`: `k` spherical obstacles, pairwise disjoint
(together with their periodic copies). The radii may differ, as in the paper: the curvature of
obstacle `i`, there `κ_i`, is `(radius i)⁻¹`. -/
structure Table where
  k : ℕ
  center : Fin k → E3
  radius : Fin k → ℝ
  radius_pos : ∀ i, 0 < radius i
  disjoint : ∀ (i j : Fin k) (z w : Fin 3 → ℤ), (i, z) ≠ (j, w) →
    radius i + radius j < dist (center i + lattice z) (center j + lattice w)

namespace Table

variable (T : Table)

/-- The obstacle `B_i + z`. -/
def obstacle (i : Fin T.k) (z : Fin 3 → ℤ) : Set E3 :=
  closedBall (T.center i + lattice z) (T.radius i)

/-- The union of all the obstacles. -/
def scatterers : Set E3 := ⋃ i, ⋃ z, T.obstacle i z

/-- **Paper `txt:2`** The configuration space `𝒟`, boundary included (positions outside the
interiors of the obstacles). -/
def config : Set E3 := (interior T.scatterers)ᶜ

/-- **Paper `txt:2`** Finite horizon: every straight line meets the interior of some obstacle. -/
def FiniteHorizon : Prop :=
  ∀ q v : E3, v ≠ 0 → ∃ t : ℝ, q + t • v ∈ interior T.scatterers

/-- **Paper `txt:2`** The free flight time `τ(q,p) = inf {t > 0 : q + t p ∈ ∂𝒟}`. -/
def tau (q p : E3) : ℝ := sInf {t : ℝ | 0 < t ∧ q + t • p ∈ frontier T.scatterers}

/-- **Paper `txt:2`** The obstacles (with their periodic copies) are uniformly separated:
only finitely many lattice translates are within any bounded distance. -/
theorem exists_gap : ∃ δ > 0, ∀ (i j : Fin T.k) (z w : Fin 3 → ℤ), (i, z) ≠ (j, w) →
    T.radius i + T.radius j + δ ≤ dist (T.center i + lattice z) (T.center j + lattice w) := by
  obtain ⟨D, hD⟩ := Finite.bddAbove_range (fun x : Fin T.k × Fin T.k =>
    T.radius x.1 + T.radius x.2 + 1 + ‖T.center x.1 - T.center x.2‖)
  have hD' : ∀ i j, T.radius i + T.radius j + 1 + ‖T.center i - T.center j‖ ≤ D :=
    fun i j => hD ⟨(i, j), rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, D ≤ N := ⟨⌈D⌉, Int.le_ceil D⟩
  let F : Finset (Fin T.k × Fin T.k × (Fin 3 → ℤ)) :=
    (Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-N) N)).filter
      (fun x => (x.1, x.2.2) ≠ (x.2.1, (0 : Fin 3 → ℤ)))
  obtain ⟨m, hm, hmF⟩ := exists_pos_le_of_finset F
    (fun x => dist (T.center x.1 + lattice x.2.2) (T.center x.2.1 + lattice 0)
      - T.radius x.1 - T.radius x.2.1) (by
    intro x hx
    have := T.disjoint x.1 x.2.1 x.2.2 0 (Finset.mem_filter.1 hx).2
    linarith)
  refine ⟨min m 1, lt_min hm one_pos, ?_⟩
  intro i j z w hne
  have hd : dist (T.center i + lattice z) (T.center j + lattice w)
      = dist (T.center i + lattice (z - w)) (T.center j + lattice 0) := by
    rw [lattice_zero, add_zero, lattice_sub, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rw [hd]
  by_cases hbox : (z - w) ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-N) N)
  · have hx : (i, j, z - w) ∈ F := by
      refine Finset.mem_filter.2 ⟨by simp [hbox], ?_⟩
      intro h
      apply hne
      have h1 : i = j := (Prod.mk.inj h).1
      have h2 : z - w = 0 := (Prod.mk.inj h).2
      rw [h1, sub_eq_zero.1 h2]
    have := hmF _ hx
    simp only at this
    linarith [min_le_left m 1]
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hbox
    obtain ⟨a, ha⟩ := hbox
    have h1 : D < |((z - w) a : ℝ)| := by
      rw [not_and_or, not_le, not_le] at ha
      rcases ha with ha | ha
      · have : (((z - w) a : ℤ) : ℝ) < -N := by exact_mod_cast ha
        rw [lt_abs]; right; linarith
      · have : (N : ℝ) < (((z - w) a : ℤ) : ℝ) := by exact_mod_cast ha
        rw [lt_abs]; left; linarith
    have h2 := abs_le_norm_lattice (z - w) a
    have h3 : ‖lattice (z - w)‖ ≤ dist (T.center i + lattice (z - w)) (T.center j + lattice 0)
        + ‖T.center i - T.center j‖ := by
      rw [lattice_zero, add_zero, dist_eq_norm]
      have : lattice (z - w) = (T.center i + lattice (z - w) - T.center j)
          - (T.center i - T.center j) := by abel
      calc ‖lattice (z - w)‖ = ‖(T.center i + lattice (z - w) - T.center j)
          - (T.center i - T.center j)‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    linarith [hD' i j, min_le_right m 1]

/-- Periodicity of the scatterers. -/
theorem scatterers_add_lattice {x : E3} (hx : x ∈ T.scatterers) (z : Fin 3 → ℤ) :
    x + lattice z ∈ T.scatterers := by
  simp only [scatterers, obstacle, Set.mem_iUnion, mem_closedBall] at hx ⊢
  obtain ⟨i, w, h⟩ := hx
  refine ⟨i, w + z, ?_⟩
  rw [lattice_add, ← add_assoc, dist_add_right]
  exact h

/-- Periodicity of the interior of the scatterers. -/
theorem interior_scatterers_add_lattice {x : E3} (hx : x ∈ interior T.scatterers)
    (z : Fin 3 → ℤ) : x + lattice z ∈ interior T.scatterers := by
  have hopen : IsOpen ((fun y : E3 => y - lattice z) ⁻¹' interior T.scatterers) :=
    isOpen_interior.preimage (by fun_prop)
  have hsub : (fun y : E3 => y - lattice z) ⁻¹' interior T.scatterers ⊆ T.scatterers := by
    intro y hy
    have := T.scatterers_add_lattice (interior_subset hy) z
    simpa using this
  exact interior_maximal hsub hopen (by simpa using hx)

/-- **Paper `txt:2`** Finite horizon is uniform: by compactness (of `𝕋³ × 𝕊²`) every segment of
length `2L` meets the interior of some obstacle. -/
theorem exists_uniform_horizon (hT : T.FiniteHorizon) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q p : E3, ‖p‖ = 1 →
      ∃ t : ℝ, |t| ≤ L ∧ q + t • p ∈ interior T.scatterers := by
  let V : ℕ → Set (E3 × E3) := fun n => ⋃ t ∈ Set.Icc (-(n : ℝ)) n,
    (fun x : E3 × E3 => x.1 + t • x.2) ⁻¹' interior T.scatterers
  have hVo : ∀ n, IsOpen (V n) := fun n =>
    isOpen_biUnion (fun t _ => isOpen_interior.preimage (by fun_prop))
  have hK : IsCompact (closedBall (0 : E3) 2 ×ˢ sphere (0 : E3) 1) :=
    (isCompact_closedBall 0 2).prod (isCompact_sphere 0 1)
  have hcov : closedBall (0 : E3) 2 ×ˢ sphere (0 : E3) 1 ⊆ ⋃ n, V n := by
    rintro ⟨q, p⟩ ⟨-, hp⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    obtain ⟨t, ht⟩ := hT q p hp0
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact Set.mem_iUnion.2 ⟨n, Set.mem_biUnion (abs_le.1 hn) ht⟩
  have hmono : Directed (· ⊆ ·) V := by
    apply Monotone.directed_le
    intro a b hab
    apply Set.biUnion_subset_biUnion_left
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact Set.Icc_subset_Icc (by linarith) this
  obtain ⟨n, hn⟩ := hK.elim_directed_cover V hVo hcov hmono
  refine ⟨n, n.cast_nonneg, fun q p hp => ?_⟩
  obtain ⟨z, hz⟩ := exists_lattice_near q
  have hmemV : (q - lattice z, p) ∈ V n := hn ⟨by simpa using hz, by simpa using hp⟩
  obtain ⟨t, ht, hmem⟩ := Set.mem_iUnion₂.1 hmemV
  refine ⟨t, abs_le.2 ht, ?_⟩
  have := T.interior_scatterers_add_lattice hmem z
  have he : q - lattice z + t • p + lattice z = q + t • p := by abel
  simpa only [he] using this

/-- **Paper `txt:2`** The sphere bounding an obstacle lies in the boundary `∂𝒟`. -/
theorem sphere_subset_frontier (i : Fin T.k) (z : Fin 3 → ℤ) :
    sphere (T.center i + lattice z) (T.radius i) ⊆ frontier T.scatterers := by
  intro x hx
  have hxS : x ∈ T.scatterers :=
    Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨z, sphere_subset_closedBall hx⟩⟩
  refine ⟨subset_closure hxS, fun hint => ?_⟩
  obtain ⟨δ, hδ, hgap⟩ := T.exists_gap
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
  have hr := T.radius_pos i
  have hxc : ‖x - (T.center i + lattice z)‖ = T.radius i := by
    rw [← dist_eq_norm]; exact hx
  obtain ⟨η, hη0, hηε, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < δ :=
    ⟨min ε δ / 2, by positivity, by linarith [min_le_left ε δ, lt_min hε hδ],
      by linarith [min_le_right ε δ, lt_min hε hδ]⟩
  obtain ⟨y, hy⟩ : ∃ y : E3, y = x + (η / T.radius i) • (x - (T.center i + lattice z)) :=
    ⟨_, rfl⟩
  have hyx : dist y x = η := by
    rw [dist_eq_norm, hy, add_sub_cancel_left, norm_smul, hxc, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp
  have hyS : y ∈ T.scatterers := interior_subset (hball (by rw [mem_ball, hyx]; exact hηε))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hyS
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hj
  have hw' : dist y (T.center j + lattice w) ≤ T.radius j := hw
  have hyc : dist y (T.center i + lattice z) = T.radius i + η := by
    have : y - (T.center i + lattice z)
        = (1 + η / T.radius i) • (x - (T.center i + lattice z)) := by
      rw [hy, add_smul, one_smul]; abel
    rw [dist_eq_norm, this, norm_smul, hxc, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  by_cases h : (i, z) = (j, w)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    linarith
  · have h1 := hgap i j z w h
    have h2 := dist_triangle_left (T.center i + lattice z) (T.center j + lattice w) y
    linarith

/-- **Paper `txt:2`** Finite horizon: from every point of `𝒟`, in every direction, the boundary is
hit at a positive time bounded by a uniform constant. -/
theorem exists_hit (hT : T.FiniteHorizon) :
    ∃ τ : ℝ, ∀ q ∈ T.config, ∀ p : E3, ‖p‖ = 1 →
      ∃ t : ℝ, 0 < t ∧ t ≤ τ ∧ q + t • p ∈ frontier T.scatterers := by
  obtain ⟨L, hL0, hL⟩ := T.exists_uniform_horizon hT
  obtain ⟨R, hR⟩ := Finite.bddAbove_range T.radius
  refine ⟨2 * L + 2 * R + 1, fun q hq p hp => ?_⟩
  obtain ⟨s, hs, hmem⟩ := hL (q + L • p) p hp
  obtain ⟨t0, ht0def⟩ : ∃ t0 : ℝ, t0 = L + s := ⟨_, rfl⟩
  have hmem' : q + t0 • p ∈ interior T.scatterers := by
    rwa [ht0def, add_smul, ← add_assoc]
  have ht0 : 0 < t0 := by
    rcases (by linarith [(abs_le.1 hs).1] : 0 ≤ t0).eq_or_lt with h | h
    · exfalso
      apply hq
      rw [← h, zero_smul, add_zero] at hmem'
      exact hmem'
    · exact h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (interior_subset hmem')
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hi
  have hz' : dist (q + t0 • p) (T.center i + lattice z) ≤ T.radius i := hz
  have hRi : T.radius i ≤ R := hR ⟨i, rfl⟩
  have hri := T.radius_pos i
  have hf : Continuous (fun t : ℝ => dist (q + t • p) (T.center i + lattice z)) := by fun_prop
  have hf2 : T.radius i
      ≤ dist (q + (t0 + 2 * T.radius i + 1) • p) (T.center i + lattice z) := by
    have h1 : dist (q + (t0 + 2 * T.radius i + 1) • p) (q + t0 • p) = 2 * T.radius i + 1 := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hp, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring
    have h2 := dist_triangle (q + (t0 + 2 * T.radius i + 1) • p) (T.center i + lattice z)
      (q + t0 • p)
    rw [dist_comm (T.center i + lattice z)] at h2
    linarith
  obtain ⟨t1, ht1, hft1⟩ := intermediate_value_Icc
    (by linarith : t0 ≤ t0 + 2 * T.radius i + 1) hf.continuousOn ⟨hz', hf2⟩
  exact ⟨t1, by linarith [ht1.1], by linarith [ht1.2, (abs_le.1 hs).2],
    T.sphere_subset_frontier i z hft1⟩

/-- **Paper `txt:2`** Finite horizon implies a uniform bound `τ ≤ τ_max` (cited in the paper as [CM]). -/
theorem exists_tau_max (hT : T.FiniteHorizon) :
    ∃ τmax : ℝ, ∀ q ∈ T.config, ∀ p : E3, ‖p‖ = 1 → T.tau q p ≤ τmax := by
  obtain ⟨τ, hτ⟩ := T.exists_hit hT
  refine ⟨τ, fun q hq p hp => ?_⟩
  obtain ⟨t, ht0, htτ, hmem⟩ := hτ q hq p hp
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ q + t • p ∈ frontier T.scatterers} :=
    ⟨0, fun s hs => hs.1.le⟩
  exact (csInf_le hbdd ⟨ht0, hmem⟩).trans htτ

/-- **Paper `txt:2`** Disjoint obstacles give `τ ≥ τ_min > 0` after a collision, tangent
departures (`⟪p, n(q)⟫ = 0`) included. -/
theorem exists_tau_min' (hT : T.FiniteHorizon) :
    ∃ τmin > 0, ∀ (i : Fin T.k) (z : Fin 3 → ℤ) (q p : E3),
      q ∈ sphere (T.center i + lattice z) (T.radius i) → ‖p‖ = 1 →
      0 ≤ ⟪p, q - (T.center i + lattice z)⟫ → τmin ≤ T.tau q p := by
  obtain ⟨δ, hδ, hgap⟩ := T.exists_gap
  obtain ⟨τ, hτ⟩ := T.exists_hit hT
  refine ⟨δ, hδ, fun i z q p hq hp hpq => ?_⟩
  have hqc : q ∈ T.config := fun h => (T.sphere_subset_frontier i z hq).2 h
  obtain ⟨t', ht', -, hmem'⟩ := hτ q hqc p hp
  refine le_csInf ⟨t', ht', hmem'⟩ ?_
  rintro t ⟨ht, hmem⟩
  by_contra hlt
  push Not at hlt
  have hqd : dist q (T.center i + lattice z) = T.radius i := hq
  have hqn : ‖q - (T.center i + lattice z)‖ = T.radius i := by
    rw [← dist_eq_norm]; exact hq
  have hri := T.radius_pos i
  have hfar : T.radius i < dist (q + t • p) (T.center i + lattice z) := by
    by_contra hle
    push Not at hle
    have h1 : ‖q + t • p - (T.center i + lattice z)‖ ^ 2
        = T.radius i ^ 2 + 2 * (t * ⟪p, q - (T.center i + lattice z)⟫) + t ^ 2 := by
      have : q + t • p - (T.center i + lattice z)
          = (q - (T.center i + lattice z)) + t • p := by abel
      rw [this, norm_add_sq_real, hqn, norm_smul, hp, real_inner_smul_right, real_inner_comm,
        Real.norm_eq_abs, mul_one, sq_abs]
    rw [dist_eq_norm] at hle
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [mul_pos ht ht, mul_nonneg ht.le hpq]
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε < dist (q + t • p) (T.center i + lattice z) - T.radius i ∧ ε < δ - t := by
    have ha : 0 < dist (q + t • p) (T.center i + lattice z) - T.radius i := by linarith
    have hb : 0 < δ - t := by linarith
    exact exists_pos_lt_lt ha hb
  obtain ⟨y, hyS, hy⟩ := Metric.mem_closure_iff.1 hmem.1 ε hε
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hyS
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hj
  have hw' : dist y (T.center j + lattice w) ≤ T.radius j := hw
  have hqt : dist q (q + t • p) = t := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hp, mul_one, Real.norm_eq_abs,
      abs_of_pos ht]
  by_cases h : (i, z) = (j, w)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := dist_triangle (q + t • p) y (T.center i + lattice z)
    linarith
  · have h1 := hgap i j z w h
    have h2 := dist_triangle (T.center i + lattice z) q (T.center j + lattice w)
    have h3 := dist_triangle q (q + t • p) (T.center j + lattice w)
    have h4 := dist_triangle (q + t • p) y (T.center j + lattice w)
    rw [dist_comm (T.center i + lattice z) q] at h2
    linarith

/-- **Paper `txt:2`** Disjoint obstacles give `τ ≥ τ_min > 0` after a collision. -/
theorem exists_tau_min (hT : T.FiniteHorizon) :
    ∃ τmin > 0, ∀ (i : Fin T.k) (z : Fin 3 → ℤ) (q p : E3),
      q ∈ sphere (T.center i + lattice z) (T.radius i) → ‖p‖ = 1 →
      0 < ⟪p, q - (T.center i + lattice z)⟫ → τmin ≤ T.tau q p := by
  obtain ⟨τmin, h0, h⟩ := T.exists_tau_min' hT
  exact ⟨τmin, h0, fun i z q p hq hp hpq => h i z q p hq hp hpq.le⟩

end Table

end Billiard3D

end
