module

public import Billiard3D.CLT.CLTMap

/-!
# Paper, App. `app:periodic`. The doubled torus, and orbits that almost close with a displacement of given parity

* `Table.MixingTwo`: the billiard map of the same obstacles, on the torus `(ℝ/2ℤ)³`, is mixing;
* `Table.MixingTwo.mixing`: then the billiard map on `(ℝ/ℤ)³` is mixing;
* `Table.recurrence`: orbits that almost close, in the lift, with a displacement in `ν + 2ℤ³`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- A set of states of the torus `(ℝ/2ℤ)³`, as a set of states of the lift. -/
def IsPeriodicTwo (A : Set (E3 × E3)) : Prop := ∀ (v : Fin 3 → ℤ) x, tshift (2 • v) x ∈ A ↔ x ∈ A

namespace Table

variable (T : Table)

/-- The invariant measure `⟪p,n(q)⟫ dA(q) dω(p)` on one copy of `(ℝ/2ℤ)³`, which contains the eight
copies `(i,ε)`, `ε ∈ {0,1}³`, of each obstacle. -/
def cellMeasureTwo : Measure (E3 × E3) :=
  Measure.sum fun a : Fin T.k × (Fin 3 → Fin 2) => T.outO (a.1, fun i => ((a.2 i : ℕ) : ℤ))

/-- The invariant probability measure of the doubled table. -/
def muTwo : Measure (E3 × E3) := (T.cellMeasureTwo univ)⁻¹ • T.cellMeasureTwo

/-- **Mixing on the doubled torus.** The obstacles of `T`, seen on `(ℝ/2ℤ)³`, are again a billiard
table with disjoint spherical obstacles (eight times as many); this is the mixing of its billiard
map. -/
def MixingTwo : Prop := ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B →
  IsPeriodicTwo A → IsPeriodicTwo B →
    Tendsto (fun n : ℕ => T.muTwo (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.muTwo A * T.muTwo B))

variable {T}

lemma cellMeasureTwo_lt_top : T.cellMeasureTwo univ < ∞ := by
  rw [cellMeasureTwo, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun i _ => outO_lt_top _

lemma muTwo_pos {A : Set (E3 × E3)} (i : Fin T.k) (ε : Fin 3 → Fin 2)
    (h : 0 < T.outO (i, fun j => ((ε j : ℕ) : ℤ)) A) : 0 < T.muTwo A := by
  rw [muTwo, smul_apply, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 cellMeasureTwo_lt_top.ne) (ne_of_gt ?_)
  exact h.trans_le (Measure.le_sum (fun a : Fin T.k × (Fin 3 → Fin 2) =>
    T.outO (a.1, fun i => ((a.2 i : ℕ) : ℤ))) (i, ε) A)

/-- On the periodic sets the two invariant measures agree. -/
lemma muTwo_eq {A : Set (E3 × E3)} (hA : MeasurableSet A) (hp : IsPeriodic A) :
    T.muTwo A = T.mu A := by
  have key : ∀ {A : Set (E3 × E3)}, MeasurableSet A → IsPeriodic A →
      T.cellMeasureTwo A = 8 * T.cellMeasure A := by
    intro A hA hp
    classical
    have h1 : ∀ ε : Fin 3 → Fin 2,
        ∑ i, T.outO (i, fun j => ((ε j : ℕ) : ℤ)) A = T.cellMeasure A := by
      intro ε
      have := lintegral_copies (T := T) (f := A.indicator 1) (measurable_one.indicator hA)
        (fun v x => by
          by_cases h : x ∈ A
          · rw [indicator_of_mem h, indicator_of_mem ((hp v x).2 h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hp v x).1 h')])
        fun _ j => ((ε j : ℕ) : ℤ)
      simpa only [lintegral_indicator_one hA, tsum_fintype] using this
    rw [cellMeasureTwo, Measure.sum_apply _ hA, tsum_fintype, Fintype.sum_prod_type_right]
    simp only [h1]
    simp
  have hfin := T.cell_lt_top.ne
  rw [muTwo, mu, smul_apply, smul_apply, key hA hp,
    key MeasurableSet.univ fun _ _ => Iff.rfl, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The table on `(ℝ/ℤ)³` is a factor of the doubled one. -/
theorem MixingTwo.mixing (h : T.MixingTwo) : T.Mixing := by
  intro A B hA hB hAp hBp
  have hq : ∀ {A : Set (E3 × E3)}, IsPeriodic A → IsPeriodicTwo A := fun h v x => h _ x
  have h1 := h A B hA hB (hq hAp) (hq hBp)
  rw [muTwo_eq hA hAp, muTwo_eq hB hBp] at h1
  refine h1.congr fun n => muTwo_eq (hA.inter ((measurable_F.iterate n) hB)) fun v x => ?_
  simp only [mem_inter_iff, mem_preimage, iterate_F_tshift, hAp v, hBp v]

/-- **Paper `txt:C.2` (part 2 of 3: Step 2)** Almost closed orbits. Let `G` be a set of states of positive measure. For every `ν` and
`δ > 0` there is an orbit that starts in `G` and comes back, after `k ≥ 2` collisions, within `δ` of
its starting point translated by some `w ∈ ν + 2ℤ³`, in the (translated) set `G`. -/
theorem recurrence (h : T.MixingTwo) {G : Set (E3 × E3)} (hG : MeasurableSet G)
    (hpos : 0 < T.mu G) (ν : Fin 3 → ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ (k : ℕ) (w : Fin 3 → ℤ), 2 ≤ k ∧ (∃ v, w = ν + 2 • v) ∧
      dist a b ≤ δ ∧ T.F^[k] a = tshift w b := by
  -- one obstacle
  obtain ⟨i, hi⟩ : ∃ i, 0 < T.outO (i, 0) G := by
    by_contra hn
    push Not at hn
    refine hpos.ne' ?_
    rw [mu, smul_apply, cellMeasure, Measure.sum_apply _ hG,
      tsum_eq_zero_iff.2 fun i => le_antisymm (hn i) zero_le, smul_zero]
  -- a small ball
  obtain ⟨c, hc⟩ : ∃ c : E3 × E3, 0 < T.outO (i, 0) (G ∩ closedBall c (δ / 2)) := by
    by_contra hn
    push Not at hn
    obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (E3 × E3)
    have hcov : G ⊆ ⋃ c ∈ D, G ∩ closedBall c (δ / 2) := fun x hx => by
      obtain ⟨c, hcD, hc⟩ := hDd.exists_dist_lt x (half_pos hδ)
      exact mem_iUnion₂.2 ⟨c, hcD, hx, mem_closedBall.2 hc.le⟩
    refine hi.ne' (measure_mono_null hcov ?_)
    exact (measure_biUnion_null_iff hD).2 fun c _ => le_antisymm (hn c) zero_le
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = G ∩ closedBall c (δ / 2) := ⟨_, rfl⟩
  have hA₀m : MeasurableSet A₀ := hA₀ ▸ hG.inter measurableSet_closedBall
  rw [← hA₀] at hc
  -- the copies of `A₀`, translated by `ν`
  obtain ⟨A, hA⟩ : ∃ A : (Fin 3 → ℤ) → Set (E3 × E3),
      A = fun ν => ⋃ v : Fin 3 → ℤ, tshift (2 • v - ν) ⁻¹' A₀ := ⟨_, rfl⟩
  have hAm : ∀ ν, MeasurableSet (A ν) := fun ν => by
    rw [hA]; exact MeasurableSet.iUnion fun v => measurable_tshift _ hA₀m
  have hmem : ∀ ν x, x ∈ A ν ↔ ∃ v : Fin 3 → ℤ, tshift (2 • v - ν) x ∈ A₀ := fun ν x => by
    rw [hA]; simp only [mem_iUnion, mem_preimage]
  have hAp : ∀ ν, IsPeriodicTwo (A ν) := fun ν v x => by
    rw [hmem, hmem]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u + v, ?_⟩
      rw [tshift_tshift] at hu
      convert hu using 2
      rw [smul_add]; abel
    · rintro ⟨u, hu⟩
      refine ⟨u - v, ?_⟩
      rw [tshift_tshift]
      convert hu using 2
      rw [smul_sub]; abel
  have hAμ : ∀ ν, 0 < T.muTwo (A ν) := fun ν => by
    obtain ⟨ε, v, hε⟩ : ∃ (ε : Fin 3 → Fin 2) (v : Fin 3 → ℤ),
        2 • v - ν = -fun j => ((ε j : ℕ) : ℤ) := by
      refine ⟨fun j => ⟨(ν j % 2).toNat, by omega⟩, fun j => ν j / 2, ?_⟩
      funext j
      simp only [Pi.sub_apply, Pi.neg_apply, two_nsmul, Pi.add_apply]
      omega
    refine muTwo_pos i ε ?_
    have hsub : tshift (-fun j => ((ε j : ℕ) : ℤ)) ⁻¹' A₀ ⊆ A ν := fun x hx =>
      (hmem ν x).2 ⟨v, by rw [hε]; exact hx⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have := lintegral_tshift_out (T := T) (f := A₀.indicator 1) (measurable_one.indicator hA₀m) i
      (fun j => ((ε j : ℕ) : ℤ)) (-fun j => ((ε j : ℕ) : ℤ))
    rw [add_neg_cancel, lintegral_indicator_one hA₀m] at this
    rw [← lintegral_indicator_one (measurable_tshift _ hA₀m)]
    exact hc.trans_eq this.symm
  -- mixing
  have hlim := h (A 0) (A ν) (hAm 0) (hAm ν) (hAp 0) (hAp ν)
  have hev := hlim.eventually (lt_mem_nhds (ENNReal.mul_pos (hAμ 0).ne' (hAμ ν).ne'))
  obtain ⟨k, hk, hk2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  obtain ⟨x, hx1, hx2⟩ := nonempty_of_measure_ne_zero hk.ne'
  obtain ⟨v, hv⟩ := (hmem 0 x).1 hx1
  obtain ⟨u, hu⟩ := (hmem ν _).1 hx2
  rw [sub_zero] at hv
  rw [hA₀] at hv hu
  refine ⟨_, hv.1, _, hu.1, k, ν + 2 • (v - u), hk2, ⟨_, rfl⟩, ?_, ?_⟩
  · have h1 := mem_closedBall.1 hv.2
    have h2 := mem_closedBall.1 hu.2
    exact (dist_triangle_right _ _ c).trans (by linarith)
  · rw [iterate_F_tshift, tshift_tshift]
    congr 1
    rw [smul_sub]; abel

end Table

end Billiard3D
