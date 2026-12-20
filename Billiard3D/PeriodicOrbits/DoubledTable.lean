module

public import Billiard3D.PeriodicOrbits.PeriodicOrbit

/-!
# Paper, App. `app:periodic`. The doubled table

The obstacles of `T` on the torus `(ℝ/2ℤ)³`, rescaled by `1/2`, form a table `T.double` in the sense
of `Setting.lean`, with eight times as many obstacles.

* `Table.double_finiteHorizon`: it has finite horizon, if `T` has;
* `Table.mixingTwo_of_double`: `T.double.Mixing` implies `T.MixingTwo`;
* `Table.exists_periodic_of_double`, `Table.exists_three_periodic_of_double` (Paper `lem:periodic`);
* `Table.diffusion_posDef_of_double`: if `T` has finite horizon and the billiard map of `T.double` is
  mixing, the diffusion matrix of `T` is positive definite;
* `Table.diffusion_posDef_of_forall_mixing`: in particular this holds for every table, if all the
  tables with finite horizon are mixing (Paper, Remark `rem:mixing`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The vector of `ℤ³` with the given digits in `{0,1}`. -/
def bits (ε : Fin 3 → Fin 2) : Fin 3 → ℤ := fun j => ((ε j : ℕ) : ℤ)

lemma bits_inj {ε ε' : Fin 3 → Fin 2} {z z' : Fin 3 → ℤ} (h : bits ε + 2 • z = bits ε' + 2 • z') :
    ε = ε' ∧ z = z' := by
  have h' : ∀ j, ((ε j : ℕ) : ℤ) + 2 * z j = ((ε' j : ℕ) : ℤ) + 2 * z' j := fun j => by
    have := congrFun h j
    simp only [bits, Pi.add_apply, two_nsmul] at this
    linarith
  constructor
  · funext j
    have := h' j
    have := (ε j).isLt
    have := (ε' j).isLt
    exact Fin.ext (by omega)
  · funext j
    have := h' j
    have := (ε j).isLt
    have := (ε' j).isLt
    omega

lemma bits_surj (v : Fin 3 → ℤ) : ∃ ε z, v = bits ε + 2 • z := by
  refine ⟨fun j => ⟨(v j % 2).toNat, by omega⟩, fun j => v j / 2, ?_⟩
  funext j
  simp only [bits, Pi.add_apply, two_nsmul]
  omega

lemma lattice_two (z : Fin 3 → ℤ) : lattice (2 • z) = (2 : ℝ) • lattice z := by
  rw [two_nsmul, lattice_add, two_smul]

/-- From the torus `(ℝ/ℤ)³` to the torus `(ℝ/2ℤ)³`. -/
def up (x : E3 × E3) : E3 × E3 := ((2 : ℝ) • x.1, x.2)

lemma measurable_up : Measurable up := by unfold up; fun_prop

lemma up_tshift (z : Fin 3 → ℤ) (x : E3 × E3) : up (tshift z x) = tshift (2 • z) (up x) := by
  simp only [up, tshift, lattice_two, smul_add]

namespace Table

variable (T : Table)

/-- The numbering of the obstacles of the doubled table. -/
def idx : Fin (Fintype.card (Fin T.k × (Fin 3 → Fin 2))) ≃ Fin T.k × (Fin 3 → Fin 2) :=
  (Fintype.equivFin _).symm

/-- **The doubled table**: the obstacles of `T` on `(ℝ/2ℤ)³`, rescaled by `1/2`. -/
def double : Table where
  k := Fintype.card (Fin T.k × (Fin 3 → Fin 2))
  center j := (2 : ℝ)⁻¹ • T.ctr (T.idx j).1 (bits (T.idx j).2)
  radius j := 2⁻¹ * T.radius (T.idx j).1
  radius_pos j := mul_pos (by norm_num) (T.radius_pos _)
  disjoint i j z w hne := by
    have h1 : ((T.idx i).1, bits (T.idx i).2 + 2 • z) ≠ ((T.idx j).1, bits (T.idx j).2 + 2 • w) := by
      intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨e3, e4⟩ := bits_inj e2
      exact hne (Prod.ext (T.idx.injective (Prod.ext e1 e3)) e4)
    have h2 := T.sep h1
    have e : (2 : ℝ)⁻¹ • T.ctr (T.idx i).1 (bits (T.idx i).2) + lattice z -
        ((2 : ℝ)⁻¹ • T.ctr (T.idx j).1 (bits (T.idx j).2) + lattice w) =
        (2 : ℝ)⁻¹ • (T.ctr (T.idx i).1 (bits (T.idx i).2 + 2 • z) -
          T.ctr (T.idx j).1 (bits (T.idx j).2 + 2 • w)) := by
      rw [ctr_add_lattice, ctr_add_lattice, lattice_two, lattice_two]
      module
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith

variable {T}

/-- The copy of `ℤ³` in the doubled table. -/
lemma ctr_double (j : Fin T.double.k) (z : Fin 3 → ℤ) :
    T.ctr (T.idx j).1 (bits (T.idx j).2 + 2 • z) = (2 : ℝ) • T.double.ctr j z := by
  show _ = (2 : ℝ) • ((2 : ℝ)⁻¹ • T.ctr (T.idx j).1 (bits (T.idx j).2) + lattice z)
  rw [ctr_add_lattice, lattice_two, smul_add, smul_inv_smul₀ (by norm_num)]

lemma radius_double (j : Fin T.double.k) : T.radius (T.idx j).1 = 2 * T.double.radius j := by
  show _ = 2 * (2⁻¹ * T.radius (T.idx j).1)
  ring

lemma double_surj (i : Fin T.k) (v : Fin 3 → ℤ) : ∃ (j : Fin T.double.k) (z : Fin 3 → ℤ),
    (i, v) = ((T.idx j).1, bits (T.idx j).2 + 2 • z) := by
  obtain ⟨ε, z, h⟩ := bits_surj v
  refine ⟨T.idx.symm (i, ε), z, ?_⟩
  rw [Equiv.apply_symm_apply, h]

lemma norm_double (q : E3) (j : Fin T.double.k) (z : Fin 3 → ℤ) :
    ‖(2 : ℝ) • q - T.ctr (T.idx j).1 (bits (T.idx j).2 + 2 • z)‖ =
      2 * ‖q - T.double.ctr j z‖ := by
  rw [ctr_double, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]

lemma isCol_double {x : E3 × E3} {j : Fin T.double.k} {z : Fin 3 → ℤ} {t : ℝ} :
    T.IsCol (up x) (T.idx j).1 (bits (T.idx j).2 + 2 • z) (2 * t) ↔ T.double.IsCol x j z t := by
  have e : (up x).1 + (2 * t) • (up x).2 = (2 : ℝ) • (x.1 + t • x.2) := by
    simp only [up, smul_add, smul_smul]
  unfold IsCol
  rw [e, norm_double, radius_double, ctr_double, ← smul_sub, real_inner_smul_right]
  show _ ∧ _ ∧ 2 * ⟪x.2, _⟫ < 0 ↔ _
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    (and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => by linarith, fun h => by linarith⟩)

lemma hasCol_double {x : E3 × E3} : T.HasCol (up x) ↔ T.double.HasCol x := by
  constructor
  · rintro ⟨t, i, v, h⟩
    obtain ⟨j, z, e⟩ := double_surj i v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨t / 2, j, z, isCol_double.1 (by rwa [mul_div_cancel₀ _ two_ne_zero])⟩
  · rintro ⟨t, j, z, h⟩
    exact ⟨2 * t, _, _, isCol_double.2 h⟩

lemma tau1_double {x : E3 × E3} (h : T.double.HasCol x) : T.tau1 (up x) = 2 * T.double.tau1 x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, z, hc⟩ := isCol_tau1 h
    exact tau1_le (isCol_double.2 hc)
  · obtain ⟨i, v, hc⟩ := isCol_tau1 (hasCol_double.2 h)
    obtain ⟨j, z, e⟩ := double_surj i v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have := tau1_le ((isCol_double (t := T.tau1 (up x) / 2)).1
      (by rwa [mul_div_cancel₀ _ two_ne_zero]))
    linarith

/-- The billiard map of the doubled table is the billiard map of `T`, in the cover `ℝ³`. -/
theorem F_double (x : E3 × E3) : up (T.double.F x) = T.F (up x) := by
  by_cases h : T.double.HasCol x
  · obtain ⟨j, z, hc⟩ := isCol_tau1 h
    have h' := hasCol_double.2 h
    have hc' := isCol_double.2 hc
    have e : (up x).1 + (2 * T.double.tau1 x) • (up x).2 =
        (2 : ℝ) • (x.1 + T.double.tau1 x • x.2) := by
      simp only [up, smul_add, smul_smul]
    have hn : T.nrm ((2 : ℝ) • (x.1 + T.double.tau1 x • x.2)) =
        T.double.nrm (x.1 + T.double.tau1 x • x.2) := by
      have h2 := hc'.2.1
      rw [e] at h2
      rw [nrm_eq h2, nrm_eq hc.2.1, ctr_double, radius_double, ← smul_sub, smul_smul, mul_inv,
        mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]
    rw [F_eq h, F_eq h', tau1_double h, e, hn]
    rfl
  · rw [F, F, post_of_not h, post_of_not (mt hasCol_double.1 h)]

lemma iterate_F_double (n : ℕ) (x : E3 × E3) : up (T.double.F^[n] x) = T.F^[n] (up x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', F_double, ih]

theorem double_finiteHorizon (hT : T.FiniteHorizon) : T.double.FiniteHorizon := by
  intro q v hv
  obtain ⟨t, ht⟩ := hT ((2 : ℝ) • q) v hv
  refine ⟨t / 2, ?_⟩
  have hsub : (fun y : E3 => (2 : ℝ) • y) ⁻¹' interior T.scatterers ⊆ T.double.scatterers := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (interior_subset hy)
    obtain ⟨v, hv⟩ := mem_iUnion.1 hi
    obtain ⟨j, z, e⟩ := double_surj i v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨z, ?_⟩⟩
    have h1 : ‖(2 : ℝ) • y - T.ctr (T.idx j).1 (bits (T.idx j).2 + 2 • z)‖ ≤
        T.radius (T.idx j).1 := by
      rw [← dist_eq_norm]; exact mem_closedBall.1 hv
    rw [norm_double, radius_double] at h1
    refine mem_closedBall.2 ?_
    rw [dist_eq_norm]
    exact le_of_mul_le_mul_left h1 two_pos
  refine interior_maximal hsub (isOpen_interior.preimage (continuous_const_smul _)) ?_
  show (2 : ℝ) • (q + (t / 2) • v) ∈ interior T.scatterers
  rw [smul_add, smul_smul, mul_div_cancel₀ _ two_ne_zero]
  exact ht

/-- The invariant measure of one obstacle scales by `1/4`. -/
lemma outO_double {A : Set (E3 × E3)} (hA : MeasurableSet A) (j : Fin T.double.k) :
    T.double.outO (j, 0) (up ⁻¹' A) =
      ENNReal.ofReal (1 / 4) * T.outO ((T.idx j).1, bits (T.idx j).2) A := by
  have hf : Measurable (A.indicator (1 : E3 × E3 → ℝ≥0∞)) := measurable_one.indicator hA
  have hc := ctr_double (T := T) j 0
  rw [smul_zero, add_zero] at hc
  rw [← lintegral_indicator_one (measurable_up hA), ← lintegral_indicator_one hA,
    lintegral_outMeasure (T.double.radius_pos j) (measurable_one.indicator (measurable_up hA)),
    lintegral_outMeasure (T.radius_pos _) hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  · congr 1
    show T.double.radius j ^ 2 = 1 / 4 * T.radius (T.idx j).1 ^ 2
    rw [radius_double]; ring
  · refine lintegral_congr fun n => ?_
    congr 1
    show A.indicator 1 (up (T.double.ctr j 0 + T.double.radius j • n, p)) =
      A.indicator 1 (T.ctr (T.idx j).1 (bits (T.idx j).2) + T.radius (T.idx j).1 • n, p)
    rw [hc, radius_double]
    simp only [up, smul_add, smul_smul]

/-- The invariant probability measures correspond to each other. -/
lemma mu_double {A : Set (E3 × E3)} (hA : MeasurableSet A) :
    T.double.mu (up ⁻¹' A) = T.muTwo A := by
  have key : ∀ {A : Set (E3 × E3)}, MeasurableSet A →
      T.double.cellMeasure (up ⁻¹' A) = ENNReal.ofReal (1 / 4) * T.cellMeasureTwo A := by
    intro A hA
    rw [cellMeasure, cellMeasureTwo, Measure.sum_apply _ (measurable_up hA),
      Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left, ← T.idx.tsum_eq]
    exact tsum_congr fun j => outO_double hA j
  have h4 : ENNReal.ofReal (1 / 4) ≠ 0 := by simp
  have hu := key MeasurableSet.univ
  rw [preimage_univ] at hu
  rw [mu, muTwo, smul_apply, smul_apply, key hA, hu, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inl h4) (Or.inl ENNReal.ofReal_ne_top), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel h4 ENNReal.ofReal_ne_top, one_mul]

/-- The mixing of the doubled table, in the cover. -/
theorem mixingTwo_of_double (h : T.double.Mixing) : T.MixingTwo := by
  intro A B hA hB hAp hBp
  have hq : ∀ {A : Set (E3 × E3)}, IsPeriodicTwo A → IsPeriodic (up ⁻¹' A) := fun h v x => by
    rw [mem_preimage, mem_preimage, up_tshift]; exact h v _
  have h1 := h _ _ (measurable_up hA) (measurable_up hB) (hq hAp) (hq hBp)
  rw [mu_double hA, mu_double hB] at h1
  refine h1.congr fun n => ?_
  rw [← mu_double (hA.inter ((measurable_F.iterate n) hB))]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, iterate_F_double]

/-- **Paper `lem:periodic` (part 1 of 2)** Periodic orbits, without tangencies, with displacement in
`ν + 2ℤ³`. -/
theorem exists_periodic_of_double (hT : T.FiniteHorizon) (h : T.double.Mixing) (ν : Fin 3 → ℤ) :
    ∃ a ∈ T.MPos, ∃ (k : ℕ) (w : Fin 3 → ℤ), 2 ≤ k ∧ (∃ v, w = ν + 2 • v) ∧
      T.F^[k] a = tshift w a ∧ T.Fwd k a :=
  exists_periodic hT (mixingTwo_of_double h) ν

/-- **Paper `lem:periodic` (part 2 of 2)** Three periodic orbits, without tangencies, with linearly
independent displacements. -/
theorem exists_three_periodic_of_double (hT : T.FiniteHorizon) (h : T.double.Mixing) :
    ∃ (a : Fin 3 → E3 × E3) (k : Fin 3 → ℕ) (w : Fin 3 → Fin 3 → ℤ),
      (∀ j, a j ∈ T.M ∧ 1 ≤ k j ∧ T.F^[k j] (a j) = tshift (w j) (a j) ∧ T.Fwd (k j) (a j)) ∧
      LinearIndependent ℝ (fun j i => (w j i : ℝ)) :=
  exists_three_periodic hT (mixingTwo_of_double h)

/-- The mixing of the doubled table implies the mixing of the table, which is a factor. -/
theorem mixing_of_double (h : T.double.Mixing) : T.Mixing := (mixingTwo_of_double h).mixing

/-- **Paper `cor:lorentz-D` (part 2 of 2)** The diffusion matrix is positive definite, if the doubled
table is mixing. -/
theorem diffusion_posDef_of_double (T : Table) (hT : T.FiniteHorizon) (h : T.double.Mixing) :
    T.diffusion.PosDef :=
  diffusion_posDef_of_mixingTwo T hT (mixingTwo_of_double h)

/-- If all the tables with finite horizon are mixing (the cited Remark `rem:mixing`), then the
diffusion matrix of each of them is positive definite. -/
theorem diffusion_posDef_of_forall_mixing (h : ∀ T : Table, T.FiniteHorizon → T.Mixing) (T : Table)
    (hT : T.FiniteHorizon) : T.diffusion.PosDef :=
  diffusion_posDef_of_double T hT (h _ (double_finiteHorizon hT))

end Table

end Billiard3D
