module

public import Billiard3D.FirstEncounter.FirstCells
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Tools for the proof of Paper `thm:E` (Appendix A, `sec:proof-E`)

* The finite periodic partition of `Σ_♭` into Borel sets of small diameter in the torus with
  `μ^♭`-null boundaries (`Table.exists_partition`), and the inner sets `Q^-`
  (`Table.exists_innerSet`).

It is first proved for any closed `ℤ³`-invariant set of the lift and any finite measure.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## The partition -/

/-- The orbit of `c` under `ℤ³`. -/
def latticeOrbit (c : E3 × E3) : Set (E3 × E3) := range fun v => tshift v c

lemma latticeOrbit_invariant (c : E3 × E3) :
    ∀ v, ∀ x ∈ latticeOrbit c, tshift v x ∈ latticeOrbit c := by
  rintro v _ ⟨w, rfl⟩
  exact ⟨w + v, (tshift_tshift v w c).symm⟩

/-- The open neighbourhoods of a periodic set are periodic. -/
lemma isPeriodic_thickening {A : Set (E3 × E3)} (h : ∀ v, ∀ x ∈ A, tshift v x ∈ A) (r : ℝ) :
    IsPeriodic (thickening r A) := fun v x => by
  have e : tshift v '' A = A := by
    refine Subset.antisymm ?_ fun x hx => ⟨tshift (-v) x, h _ x hx, tshift_self_neg v x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h v x hx
  have e2 : infEDist (tshift v x) A = infEDist x A := by
    conv_lhs => rw [← e]
    exact infEDist_image (isometry_tshift v)
  show infEDist _ _ < _ ↔ infEDist _ _ < _
  rw [e2]

/-- A subset of `A` defined by the memberships in finitely many sets `B i` has its boundary relative
to `A` in the union of the frontiers of the `B i`. -/
lemma closure_inter_closure_subset_frontier {N : ℕ} (B : Fin N → Set (E3 × E3))
    (A : Set (E3 × E3)) (p : (Fin N → Prop) → Prop) :
    closure (A ∩ {y | p fun i => y ∈ B i}) ∩ closure (A \ (A ∩ {y | p fun i => y ∈ B i})) ⊆
      ⋃ i, frontier (B i) := by
  rintro x ⟨h1, h2⟩
  by_contra hx
  simp only [mem_iUnion, not_exists] at hx
  have hev : ∀ᶠ y in 𝓝 x, (fun i => y ∈ B i) = fun i => x ∈ B i := by
    have : ∀ i, ∀ᶠ y in 𝓝 x, (y ∈ B i ↔ x ∈ B i) := fun i => by
      by_cases hi : x ∈ B i
      · have : x ∈ interior (B i) := by
          by_contra h
          exact hx i ⟨subset_closure hi, h⟩
        filter_upwards [mem_interior_iff_mem_nhds.1 this] with y hy
        exact iff_of_true hy hi
      · have : x ∉ closure (B i) := fun h => hx i ⟨h, fun h' => hi (interior_subset h')⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with y hy
        exact iff_of_false (fun h => hy (subset_closure h)) hi
    filter_upwards [Filter.eventually_all.2 this] with y hy
    exact funext fun i => propext (hy i)
  obtain ⟨y, hy, hye⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually hev).exists
  obtain ⟨z, hz, hze⟩ := ((mem_closure_iff_frequently.1 h2).and_eventually hev).exists
  have hpy : p fun i => y ∈ B i := hy.2
  rw [hye] at hpy
  have hpz : p fun i => z ∈ B i := by rw [hze]; exact hpy
  exact hz.2 ⟨hz.1, hpz⟩

/-- The partition, for a closed `ℤ³`-invariant set `A` of unit velocities and a finite measure `μ`:
finitely many periodic Borel sets, pairwise disjoint, covering `A`, of diameter at most `ε` in
the torus, whose boundaries relative to `A` are `μ`-null. They are built from periodised balls whose
radii are chosen so that their spheres are `μ`-null. -/
theorem exists_partition_mod_lattice (μ : Measure (E3 × E3)) [IsFiniteMeasure μ]
    {A : Set (E3 × E3)} (hc : IsClosed A) (hp : ∀ x ∈ A, ‖x.2‖ = 1)
    (hinv : ∀ v, ∀ x ∈ A, tshift v x ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒬 : Finset (Set (E3 × E3)), A = ⋃ Q ∈ 𝒬, Q ∧
      (𝒬 : Set (Set (E3 × E3))).PairwiseDisjoint id ∧
      ∀ Q ∈ 𝒬, MeasurableSet Q ∧ IsPeriodic Q ∧ μ (closure Q ∩ closure (A \ Q)) = 0 ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ∃ v, ‖tshift v x - y‖ ≤ ε := by
  classical
  obtain ⟨K, -, hK, hKo⟩ := (compact_mod_lattice hc hp hinv).1
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => ball x (ε / 4))
    fun x _ => ball_mem_nhds x (by positivity)
  have hrad : ∀ c : E3 × E3, ∃ r ∈ Ioo (ε / 4) (ε / 2),
      μ (frontier (thickening r (latticeOrbit c))) = 0 :=
    fun c => exists_null_frontier_thickening μ _ (by linarith)
  choose r hr hr0 using hrad
  let c : Fin t.card → E3 × E3 := fun j => (t.equivFin.symm j : E3 × E3)
  let B : Fin t.card → Set (E3 × E3) := fun j => thickening (r (c j)) (latticeOrbit (c j))
  let p : Fin t.card → (Fin t.card → Prop) → Prop := fun j b => b j ∧ ∀ i < j, ¬ b i
  let Q : Fin t.card → Set (E3 × E3) := fun j => A ∩ {y | p j fun i => y ∈ B i}
  have hQA : ∀ j, Q j ⊆ A := fun j => inter_subset_left
  have hBper : ∀ j, IsPeriodic (B j) := fun j =>
    isPeriodic_thickening (latticeOrbit_invariant _) _
  -- every point of `A` is in some `B j`
  have hcov : ∀ x ∈ A, ∃ j, x ∈ B j := by
    intro x hx
    obtain ⟨v, hv⟩ := hKo x hx
    obtain ⟨c0, hc0, hxc⟩ := mem_iUnion₂.1 (ht hv)
    refine ⟨t.equivFin ⟨c0, hc0⟩, ?_⟩
    have hcj : c (t.equivFin ⟨c0, hc0⟩) = c0 := by simp [c]
    show x ∈ thickening _ _
    rw [hcj, mem_thickening_iff]
    refine ⟨tshift (-v) c0, ⟨-v, rfl⟩, ?_⟩
    rw [← (isometry_tshift v).dist_eq, tshift_self_neg]
    exact lt_trans (mem_ball.1 hxc) (hr c0).1
  refine ⟨Finset.univ.image Q, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun Q' hQ' => ?_)
    · obtain ⟨j0, hj0⟩ := hcov x hx
      have hne : {i | x ∈ B i}.Nonempty := ⟨j0, hj0⟩
      let j := WellFounded.min wellFounded_lt _ hne
      refine mem_iUnion₂.2 ⟨Q j, Finset.mem_image_of_mem _ (Finset.mem_univ _), hx,
        WellFounded.min_mem _ _ hne, fun i hi hxi => ?_⟩
      exact WellFounded.not_lt_min (wellFounded_lt (α := Fin t.card)) {i | x ∈ B i} hxi hi
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ'
      exact hQA j
  · intro Q1 hQ1 Q2 hQ2 hne
    obtain ⟨j1, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ1)
    obtain ⟨j2, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ2)
    refine Set.disjoint_left.2 fun y h1 h2 => ?_
    rcases lt_trichotomy j1 j2 with h | h | h
    · exact h2.2.2 j1 h h1.2.1
    · exact hne (by rw [h])
    · exact h1.2.2 j2 h h2.2.1
  · intro Q' hQ'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : Q j = A ∩ (B j ∩ ⋂ i, ⋂ (_ : i < j), (B i)ᶜ) := by
        ext y; simp [Q, p]
      rw [e]
      exact hc.measurableSet.inter (isOpen_thickening.measurableSet.inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          isOpen_thickening.measurableSet.compl))
    · refine isPeriodic_of_invariant fun v y hy => ⟨hinv v y hy.1, (hBper j v y).2 hy.2.1,
        fun i hi h => hy.2.2 i hi ((hBper i v y).1 h)⟩
    · exact measure_mono_null (closure_inter_closure_subset_frontier B A (p j))
        (measure_iUnion_null fun i => hr0 _)
    · intro x hx y hy
      obtain ⟨_, ⟨v1, rfl⟩, h1⟩ := mem_thickening_iff.1 hx.2.1
      obtain ⟨_, ⟨v2, rfl⟩, h2⟩ := mem_thickening_iff.1 hy.2.1
      refine ⟨-v1 + v2, ?_⟩
      have e1 : dist (tshift (-v1 + v2) x) (tshift v2 (c j)) = dist x (tshift v1 (c j)) := by
        rw [← tshift_tshift, (isometry_tshift v2).dist_eq, ← (isometry_tshift v1).dist_eq,
          tshift_self_neg]
      rw [← dist_eq_norm]
      have := dist_triangle (tshift (-v1 + v2) x) (tshift v2 (c j)) y
      rw [dist_comm (tshift v2 (c j)) y] at this
      linarith [(hr (c j)).2]

/-- `Q^-` (`sec:proof-E`): the points of `Q` at distance more than `d` from `A ∖ Q`. -/
def innerSet (A Q : Set (E3 × E3)) (d : ℝ) : Set (E3 × E3) := Q \ cthickening d (A \ Q)

/-- For finitely many sets `Q` whose boundaries relative to `A` are `μ`-null, `μ(Q^-) ≥ θ μ(Q)` for
all of them, `θ < 1`, if `d` is small. -/
theorem exists_innerSet (μ : Measure (E3 × E3)) [IsFiniteMeasure μ] (A : Set (E3 × E3))
    (𝒬 : Finset (Set (E3 × E3))) (h : ∀ Q ∈ 𝒬, μ (closure Q ∩ closure (A \ Q)) = 0) {θ : ℝ≥0∞}
    (hθ : θ < 1) : ∃ d > 0, ∀ d', 0 < d' → d' ≤ d → ∀ Q ∈ 𝒬, θ * μ Q ≤ μ (innerSet A Q d') := by
  have key : ∀ Q ∈ 𝒬, ∃ n : ℕ, θ * μ Q ≤ μ (innerSet A Q (1 / ((n : ℝ) + 1))) := by
    intro Q hQ
    by_cases hQ0 : μ Q = 0
    · exact ⟨0, by simp [hQ0]⟩
    have hmono : Monotone fun n : ℕ => innerSet A Q (1 / ((n : ℝ) + 1)) := fun m n hmn =>
      sdiff_subset_sdiff_right (cthickening_mono (Nat.one_div_le_one_div hmn) _)
    have hU : ⋃ n : ℕ, innerSet A Q (1 / ((n : ℝ) + 1)) = Q \ closure (A \ Q) := by
      ext x
      simp only [innerSet, mem_iUnion, Set.mem_sdiff]
      constructor
      · rintro ⟨n, hx, hn⟩
        exact ⟨hx, fun h => hn (closure_subset_cthickening _ _ h)⟩
      · rintro ⟨hx, hn⟩
        rw [closure_eq_iInter_cthickening] at hn
        simp only [mem_iInter, not_forall] at hn
        obtain ⟨δ, hδ, hxδ⟩ := hn
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        exact ⟨n, hx, fun h => hxδ (cthickening_mono hn.le _ h)⟩
    have hμ : μ (Q \ closure (A \ Q)) = μ Q := by
      have e : Q \ closure (A \ Q) = Q \ (closure Q ∩ closure (A \ Q)) := by
        ext x
        constructor
        · rintro ⟨hx, hn⟩
          exact ⟨hx, fun h => hn h.2⟩
        · rintro ⟨hx, hn⟩
          exact ⟨hx, fun h => hn ⟨subset_closure hx, h⟩⟩
      rw [e, measure_sdiff_null (h Q hQ)]
    have hlt : θ * μ Q < ⨆ n : ℕ, μ (innerSet A Q (1 / ((n : ℝ) + 1))) := by
      rw [← hmono.measure_iUnion, hU, hμ]
      conv_rhs => rw [← one_mul (μ Q)]
      exact ENNReal.mul_lt_mul_left hQ0 (measure_ne_top μ Q) hθ
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
    exact ⟨n, hn.le⟩
  choose! n hn using key
  refine ⟨1 / (((𝒬.sup n : ℕ) : ℝ) + 1), by positivity, fun d' _ hd' Q hQ =>
    (hn Q hQ).trans (measure_mono (sdiff_subset_sdiff_right (cthickening_mono ?_ _)))⟩
  exact hd'.trans (Nat.one_div_le_one_div (Finset.le_sup hQ))

namespace Table

variable {T : Table} {τmin s : ℝ}

/-- **Paper `sec:proof-E`** (partial: the partition) For a table with finite horizon, obstacles at distance at
least `τmin`, `0 < s < τmin` and `ε > 0`: a finite partition `𝒬` of `Σ_♭` into periodic Borel sets
of diameter at most `ε` in the torus with `μ^♭(∂Q) = 0` (the boundary relative to `Σ_♭`); these are
the partition clauses of `Table.Equi` plus the null boundaries, which the proof of Paper `thm:E` uses. It exists because, for each point, all but countably
many spheres around it are `μ^♭`-null. -/
theorem exists_partition (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒬 : Finset (Set (E3 × E3)), T.Sigma s = ⋃ Q ∈ 𝒬, Q ∧
      (𝒬 : Set (Set (E3 × E3))).PairwiseDisjoint id ∧
      ∀ Q ∈ 𝒬, MeasurableSet Q ∧ IsPeriodic Q ∧
        T.muFlat s (closure Q ∩ closure (T.Sigma s \ Q)) = 0 ∧
        ∀ x ∈ Q, ∀ y ∈ Q, ∃ v, ‖tshift v x - y‖ ≤ ε := by
  have := isProbabilityMeasure_muFlat hg hs hT
  exact exists_partition_mod_lattice (T.muFlat s) (hg.isClosed_sigma hs)
    (fun _ hx => (sigma_subset_Omega h0.le hx).2.1) (fun _ _ hx => hg.sigma_tshift hs hx) hε

/-- **Paper `sec:proof-E`** (partial: the sets `Q^-`) For a finite family `𝒬` of sets with `μ^♭`-null
boundaries relative to `Σ_♭` (as in `exists_partition`) and `θ < 1`, there is `d > 0` such that
for `0 < d' ≤ d` the set `Q^-` of the points of `Q` at distance more than `d'` from `Σ_♭ ∖ Q`
has `μ^♭(Q^-) ≥ θ μ^♭(Q)`, for all `Q ∈ 𝒬`. -/
theorem exists_innerSet (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (hs : s < τmin)
    (𝒬 : Finset (Set (E3 × E3)))
    (h : ∀ Q ∈ 𝒬, T.muFlat s (closure Q ∩ closure (T.Sigma s \ Q)) = 0) {θ : ℝ≥0∞} (hθ : θ < 1) :
    ∃ d > 0, ∀ d', 0 < d' → d' ≤ d → ∀ Q ∈ 𝒬,
      θ * T.muFlat s Q ≤ T.muFlat s (innerSet (T.Sigma s) Q d') := by
  have := isProbabilityMeasure_muFlat hg hs hT
  exact Billiard3D.exists_innerSet (T.muFlat s) (T.Sigma s) 𝒬 h hθ

end Table

end Billiard3D
