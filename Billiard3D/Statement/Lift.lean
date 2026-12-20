module

public import Billiard3D.Statement.Defs
public import Billiard3D.Setting.FlatSection

/-!
# The definitions on the torus and those on the lift: geometry and billiard map

`toLib` sends a table of `Challenge.lean` to a table of the library, and `piS : ℝ³ × ℝ³ → 𝕋³ × ℝ³` is the
projection of the states.

* `Table.toLib`, `ofLib`: the tables; `toLib_ofLib`: they are inverse to each other;
* `finiteHorizon_toLib`, `finiteHorizon_ofLib`: finite horizon;
* `piS_mem_collisionSpace`, `entranceTimes_piS`, `freeFlight_piS`, `billiardMap_piS`: the collision space, the free
  flight and the billiard map.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace SinaiBilliard

open Billiard3D (lattice lattice_apply tshift)

/-! ## The projection -/

lemma proj_add (a b : E3) : proj (a + b) = proj a + proj b := by
  ext i; simp [proj]

lemma proj_eq_iff {a b : E3} : proj a = proj b ↔ ∃ z : Fin 3 → ℤ, a = b + lattice z := by
  constructor
  · intro h
    have h1 : ∀ i, ∃ n : ℤ, a i = b i + n := fun i => by
      have h2 : ((a i - b i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]; exact congrFun h i
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
      exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩
    choose z hz using h1
    exact ⟨z, by ext i; simp [lattice_apply, hz i]⟩
  · rintro ⟨z, rfl⟩
    ext i
    simp [proj, lattice_apply]

lemma proj_lattice (a : E3) (z : Fin 3 → ℤ) : proj (a + lattice z) = proj a := proj_eq_iff.2 ⟨z, rfl⟩

lemma measurable_proj : Measurable proj :=
  Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (by fun_prop : Measurable fun q : E3 => q i)

/-- The projection does not increase the distances. -/
lemma dist_proj_le (a b : E3) : dist (proj a) (proj b) ≤ ‖a - b‖ := by
  refine (dist_pi_le_iff (norm_nonneg _)).2 fun i => ?_
  have h1 : proj a i - proj b i = ((a i - b i : ℝ) : UnitAddCircle) := rfl
  rw [dist_eq_norm, h1]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  have := PiLp.norm_apply_le (a - b) i
  simpa using this

/-- A measurable choice of a representative in `[0,1)³`. -/
def sec (q : Torus) : E3 := WithLp.toLp 2 fun i => (AddCircle.measurableEquivIco (1 : ℝ) 0 (q i) : ℝ)

lemma proj_sec (q : Torus) : proj (sec q) = q := by
  ext i
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (q i)

lemma measurable_sec : Measurable sec := by
  unfold sec
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

/-- The projection of the states. -/
def piS (x : E3 × E3) : State := (proj x.1, x.2)

/-- A representative of a state. -/
def secS (x : State) : E3 × E3 := (sec x.1, x.2)

lemma piS_secS (x : State) : piS (secS x) = x := Prod.ext (proj_sec _) rfl

lemma measurable_piS : Measurable piS := (measurable_proj.comp measurable_fst).prodMk measurable_snd

lemma measurable_secS : Measurable secS := (measurable_sec.comp measurable_fst).prodMk measurable_snd

lemma piS_tshift (v : Fin 3 → ℤ) (x : E3 × E3) : piS (tshift v x) = piS x :=
  Prod.ext (proj_lattice _ _) rfl

lemma exists_secS_piS (x : E3 × E3) : ∃ v, secS (piS x) = tshift v x := by
  obtain ⟨z, hz⟩ := proj_eq_iff.1 (proj_sec (proj x.1))
  exact ⟨z, Prod.ext hz rfl⟩

lemma dist_piS_le (x y : E3 × E3) : dist (piS x) (piS y) ≤ ‖x - y‖ := by
  rw [Prod.dist_eq, Prod.norm_def]
  exact max_le_max (dist_proj_le _ _) (dist_eq_norm _ _).le

/-! ## The tables -/

/-- The table of the library with the same centres and radii. -/
def Table.toLib (T : Table) : Billiard3D.Table where
  k := T.k
  center := T.center
  radius := T.radius
  radius_pos := T.radius_pos
  disjoint i j z w hne := by
    by_contra! hle
    have hi := T.radius_pos i
    have hj := T.radius_pos j
    obtain ⟨d, hd⟩ : ∃ d : E3, d = T.center j + lattice w - (T.center i + lattice z) := ⟨_, rfl⟩
    have hdn : ‖d‖ ≤ T.radius i + T.radius j := by rw [hd, ← dist_eq_norm, dist_comm]; exact hle
    have hs : 0 < T.radius i + T.radius j := by positivity
    have e1 : T.radius i / (T.radius i + T.radius j) + T.radius j / (T.radius i + T.radius j) = 1 := by
      field_simp
    have e2 : ∀ r, 0 < r → ‖(r / (T.radius i + T.radius j)) • d‖ ≤ r := fun r hr => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hs]
      exact mul_le_mul_of_nonneg_left hdn hr.le
    have e3 : T.center i + (T.radius i / (T.radius i + T.radius j)) • d + lattice z =
        T.center j + -((T.radius j / (T.radius i + T.radius j)) • d) + lattice w := by
      have : d = (T.radius i / (T.radius i + T.radius j)) • d +
          (T.radius j / (T.radius i + T.radius j)) • d := by rw [← add_smul, e1, one_smul]
      have h2 : T.center j + lattice w = T.center i + lattice z + d := by rw [hd]; abel
      calc _ = T.center i + lattice z + (T.radius i / (T.radius i + T.radius j)) • d := by abel
        _ = T.center i + lattice z + d - (T.radius j / (T.radius i + T.radius j)) • d := by
            nth_rw 2 [this]; abel
        _ = _ := by rw [← h2]; abel
    have e4 := congrArg proj e3
    rw [proj_lattice, proj_lattice] at e4
    obtain ⟨rfl, h5⟩ := T.disjoint i j _ _ (e2 _ hi) (by rw [norm_neg]; exact e2 _ hj) e4
    have h6 : lattice z = lattice w :=
      add_left_cancel (e3.trans (congrArg (fun a => T.center i + a + lattice w) h5.symm))
    refine hne (Prod.ext rfl (funext fun l => ?_))
    have := congrFun (congrArg (fun u : E3 => (u : Fin 3 → ℝ)) h6) l
    simpa [lattice_apply] using this

/-- The table of `Challenge.lean` with the same centres and radii as a table of the library. -/
def ofLib (T : Billiard3D.Table) : Table where
  k := T.k
  center := T.center
  radius := T.radius
  radius_pos := T.radius_pos
  disjoint i j u v hu hv h := by
    obtain ⟨z, hz⟩ := proj_eq_iff.1 h
    have e : T.center i + lattice 0 - (T.center j + lattice z) = v - u := by
      rw [Billiard3D.lattice_zero, add_zero, sub_eq_sub_iff_add_eq_add, hz]; abel
    by_cases h0 : (i, (0 : Fin 3 → ℤ)) = (j, z)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      rw [sub_self] at e
      exact ⟨rfl, (sub_eq_zero.1 e.symm).symm⟩
    · have h1 := T.disjoint i j 0 z h0
      rw [dist_eq_norm, e] at h1
      have := norm_sub_le v u
      linarith

lemma toLib_ofLib (T : Billiard3D.Table) : (ofLib T).toLib = T := rfl

namespace Table

variable {T : Table}

lemma exists_ctr_iff {P : E3 → Prop} {q : E3} {i : Fin T.k} :
    (∃ u, P u ∧ proj q = proj (T.center i + u)) ↔ ∃ z, P (q - T.toLib.ctr i z) := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨z, hz⟩ := proj_eq_iff.1 h
    refine ⟨z, ?_⟩
    have : q - T.toLib.ctr i z = u := by
      rw [hz]; show T.center i + u + lattice z - (T.center i + lattice z) = u; abel
    rwa [this]
  · rintro ⟨z, hz⟩
    refine ⟨_, hz, proj_eq_iff.2 ⟨z, ?_⟩⟩
    show q = T.center i + (q - (T.center i + lattice z)) + lattice z
    abel

theorem finiteHorizon_toLib (hT : T.FiniteHorizon) : T.toLib.FiniteHorizon := by
  intro q p hp
  obtain ⟨t, i, u, hu, h⟩ := hT (proj q) p hp
  rw [← proj_add] at h
  obtain ⟨z, hz⟩ := (exists_ctr_iff (P := fun u => ‖u‖ < T.radius i)).1 ⟨u, hu, h⟩
  refine ⟨t, ?_⟩
  by_contra hn
  exact absurd (Billiard3D.Table.mem_config_iff.1 hn i z) (not_le.2 hz)

theorem finiteHorizon_ofLib {T : Billiard3D.Table} (hT : T.FiniteHorizon) : (ofLib T).FiniteHorizon := by
  intro q p hp
  obtain ⟨t, ht⟩ := hT (sec q) p hp
  have h1 : ¬ (sec q + t • p ∈ T.config) := fun h => h ht
  rw [Billiard3D.Table.mem_config_iff] at h1
  push Not at h1
  obtain ⟨i, z, h2⟩ := h1
  obtain ⟨u, hu, h⟩ := (exists_ctr_iff (T := ofLib T) (i := i)
    (P := fun u => ‖u‖ < T.radius i)).2 ⟨z, h2⟩
  rw [proj_add, proj_sec] at h
  exact ⟨t, i, u, hu, h⟩

/-! ## The collision space and the billiard map -/

lemma piS_mem_collisionSpace {x : E3 × E3} : piS x ∈ T.collisionSpace ↔ x ∈ T.toLib.M := by
  refine and_congr Iff.rfl (exists_congr fun i => ?_)
  refine Iff.trans (exists_congr fun u => ?_)
    (exists_ctr_iff (P := fun u => ‖u‖ = T.radius i ∧ 0 ≤ ⟪x.2, u⟫))
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

lemma enters_piS {x : E3 × E3} {t : ℝ} {i : Fin T.k} {u : E3} : T.Enters (piS x) t i u ↔
    ∃ z, T.toLib.IsCol x i z t ∧ u = x.1 + t • x.2 - T.toLib.ctr i z := by
  have e : (piS x).1 + proj (t • x.2) = proj (x.1 + t • x.2) := (proj_add _ _).symm
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    change (piS x).1 + proj (t • x.2) = _ at h3
    rw [e] at h3
    obtain ⟨z, hz⟩ := (exists_ctr_iff (P := fun v => v = u)).1 ⟨u, rfl, h3⟩
    exact ⟨z, ⟨h1, by rw [hz]; exact h2, by rw [hz]; exact h4⟩, hz.symm⟩
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨h1, h2, ?_, h3⟩
    change (piS x).1 + proj (t • x.2) = _
    rw [e]
    obtain ⟨u, rfl, h⟩ := (exists_ctr_iff (T := T) (i := i) (q := x.1 + t • x.2)
      (P := fun v => v = x.1 + t • x.2 - T.toLib.ctr i z)).2 ⟨z, rfl⟩
    exact h

lemma entranceTimes_piS (x : E3 × E3) : T.entranceTimes (piS x) = T.toLib.colSet x := by
  ext t
  constructor
  · rintro ⟨i, u, h⟩
    obtain ⟨z, hz, -⟩ := enters_piS.1 h
    exact ⟨i, z, hz⟩
  · rintro ⟨i, z, h⟩
    exact ⟨i, _, enters_piS.2 ⟨z, h, rfl⟩⟩

lemma freeFlight_piS (x : E3 × E3) : T.freeFlight (piS x) = T.toLib.tau1 x := by
  rw [freeFlight, entranceTimes_piS]; rfl

/-- The reflection in the plane normal to `u`. -/
lemma reflection_eq {r : ℝ} (hr : 0 < r) {u : E3} (hu : ‖u‖ = r) (p : E3) :
    (ℝ ∙ u)ᗮ.reflection p = p - (2 * ⟪p, r⁻¹ • u⟫) • (r⁻¹ • u) := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu,
    real_inner_smul_right, smul_smul, neg_sub, ← smul_assoc, real_inner_comm]
  congr 2
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul]
  field_simp
  ring

lemma isNext_post {x : E3 × E3} (h : T.toLib.HasCol x) : T.IsNext (piS x) (piS (T.toLib.F x)) := by
  obtain ⟨i, z, hc⟩ := Billiard3D.Table.isCol_tau1 h
  have he := enters_piS.2 ⟨z, hc, rfl⟩
  refine ⟨T.toLib.tau1 x, i, _, ?_, he, Prod.ext ?_ ?_⟩
  · rw [entranceTimes_piS]; exact Billiard3D.Table.isLeast_tau1 h
  · show proj (T.toLib.post x).1 = _
    rw [Billiard3D.Table.post_fst h, proj_add]; exact he.2.2.1
  · show (T.toLib.post x).2 = (ℝ ∙ _)ᗮ.reflection x.2
    rw [reflection_eq (T.radius_pos i) hc.2.1, Billiard3D.Table.post_eq hc]
    rfl

theorem isNext_unique {x y y' : State} (h : T.IsNext x y) (h' : T.IsNext x y') : y = y' := by
  obtain ⟨t, i, u, ht, he, rfl⟩ := h
  obtain ⟨t', i', u', ht', he', rfl⟩ := h'
  obtain rfl := ht.unique ht'
  obtain ⟨rfl, rfl⟩ := T.disjoint i i' u u' he.2.1.le he'.2.1.le (he.2.2.1.symm.trans he'.2.2.1)
  rfl

lemma billiardMap_eq {x y : State} (h : T.IsNext x y) : T.billiardMap x = y := by
  have h0 : ∃ y, T.IsNext x y := ⟨y, h⟩
  rw [billiardMap, dite_eq_left h0]
  exact isNext_unique h0.choose_spec h

/-- The billiard map on the torus is the projection of the one on the lift. -/
theorem billiardMap_piS (x : E3 × E3) : T.billiardMap (piS x) = piS (T.toLib.F x) := by
  by_cases h : T.toLib.HasCol x
  · exact billiardMap_eq (isNext_post h)
  · have h0 : ¬ ∃ y, T.IsNext (piS x) y := by
      rintro ⟨y, t, i, u, ht, -⟩
      exact h ⟨t, by rw [← entranceTimes_piS]; exact ht.1⟩
    rw [billiardMap, dite_eq_right h0]
    exact congrArg piS (Billiard3D.Table.post_of_not h).symm

lemma iterate_billiardMap_piS (n : ℕ) (x : E3 × E3) :
    T.billiardMap^[n] (piS x) = piS (T.toLib.F^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, billiardMap_piS]

/-- With finite horizon every line, also one that starts inside an obstacle, enters an obstacle. -/
lemma hasCol_toLib (hT : T.toLib.FiniteHorizon) {x : E3 × E3} (hp : ‖x.2‖ = 1) : T.toLib.HasCol x := by
  by_cases h : x.1 ∈ T.toLib.config ∧ ∀ i z, ‖x.1 - T.toLib.ctr i z‖ ≠ T.toLib.radius i
  · exact Billiard3D.Table.hasCol_of_finiteHorizon hT ⟨h.1, hp, fun i z e => absurd e (h.2 i z)⟩
  -- otherwise `x` is in a closed obstacle: we start again from the point where the line leaves it
  obtain ⟨i, z, hle⟩ : ∃ i z, ‖x.1 - T.toLib.ctr i z‖ ≤ T.toLib.radius i := by
    by_contra! hn
    exact h ⟨Billiard3D.Table.mem_config_iff.2 fun i z => (hn i z).le, fun i z => (hn i z).ne'⟩
  have hr := T.toLib.radius_pos i
  obtain ⟨w, hw⟩ : ∃ w, w = x.1 - T.toLib.ctr i z := ⟨_, rfl⟩
  rw [← hw] at hle
  have hsq : ‖w‖ ^ 2 ≤ T.toLib.radius i ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪x.2, w⟫ ^ 2 + (T.toLib.radius i ^ 2 - ‖w‖ ^ 2) := ⟨_, rfl⟩
  have hD0 : ⟪x.2, w⟫ ^ 2 ≤ D := by linarith
  have hDs : √D ^ 2 = D := Real.sq_sqrt ((sq_nonneg _).trans hD0)
  have hDa : |⟪x.2, w⟫| ≤ √D := Real.abs_le_sqrt hD0
  obtain ⟨s, hs⟩ : ∃ s, s = √D - ⟪x.2, w⟫ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; linarith [le_abs_self ⟪x.2, w⟫]
  have e : (Billiard3D.flow0 s x).1 - T.toLib.ctr i z = w + s • x.2 := by
    rw [hw]; simp only [Billiard3D.flow0]; abel
  have hM : Billiard3D.flow0 s x ∈ T.toLib.M := by
    refine ⟨hp, i, z, ?_, ?_⟩
    · rw [e]
      have : ‖w + s • x.2‖ ^ 2 = T.toLib.radius i ^ 2 := by
        rw [@norm_add_sq_real, norm_smul, hp, real_inner_smul_right, real_inner_comm, Real.norm_eq_abs,
          mul_one, sq_abs, hs]
        nlinarith
      exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 this
    · rw [e]
      show 0 ≤ ⟪x.2, w + s • x.2⟫
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hs]
      have := Real.sqrt_nonneg D
      linarith
  obtain ⟨t, j, v, hc⟩ := Billiard3D.Table.hasCol_of_finiteHorizon hT (Billiard3D.Table.M_subset_Omega hM)
  exact ⟨s + t, j, v, (Billiard3D.Table.isCol_flow0 hs0 hc.1).1 hc⟩

end Table

end SinaiBilliard
