module

public import Billiard3D.FirstEncounter.FirstCells
public import Billiard3D.FirstEncounter.FirstShift

/-!
# Periodic sets and the mixing of `𝓕_♭` (beginning of Paper `app:E`)

* `perSet`: the `ℤ³`-periodisation of a set of the lift (the paper works in `𝕋³ × ℝ³`).
* `Table.mixing_flat`: mixing of `𝓕_♭` for `μ^♭`, from the mixing of the billiard map (conjugation by
  `Φ_{s_♭}`).
-/

@[expose] public section

open Metric Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## Periodisation -/

/-- The `ℤ³`-periodisation `⋃_u (S - u)` of a set of the lift. -/
def perSet (S : Set (E3 × E3)) : Set (E3 × E3) := {x | ∃ u, tshift u x ∈ S}

lemma subset_perSet (S : Set (E3 × E3)) : S ⊆ perSet S := fun x hx => ⟨0, by rwa [tshift_zero]⟩

lemma isPeriodic_perSet (S : Set (E3 × E3)) : IsPeriodic (perSet S) := fun v x => by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨v + u, by rwa [← tshift_tshift]⟩
  · rintro ⟨u, hu⟩
    refine ⟨u - v, ?_⟩
    rw [tshift_tshift, add_sub_cancel]
    exact hu

lemma measurableSet_perSet {S : Set (E3 × E3)} (hS : MeasurableSet S) :
    MeasurableSet (perSet S) := by
  have e : perSet S = ⋃ u : Fin 3 → ℤ, tshift u ⁻¹' S := by ext x; simp [perSet]
  rw [e]
  exact MeasurableSet.iUnion fun u => (isometry_tshift u).continuous.measurable hS

lemma perSet_mono {S S' : Set (E3 × E3)} (h : S ⊆ S') : perSet S ⊆ perSet S' :=
  fun _ ⟨u, hu⟩ => ⟨u, h hu⟩

lemma perSet_inter {S E : Set (E3 × E3)} (hE : IsPeriodic E) : perSet S ∩ E = perSet (S ∩ E) := by
  ext x
  constructor
  · rintro ⟨⟨u, hu⟩, hx⟩
    exact ⟨u, hu, (hE u x).2 hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨⟨u, hu⟩, (hE u x).1 hx⟩

/-- The periodisation only depends on the set modulo `ℤ³`. -/
lemma perSet_eq_of_tshift {S S' : Set (E3 × E3)} {u : Fin 3 → ℤ}
    (h : ∀ y, y ∈ S' ↔ tshift (-u) y ∈ S) : perSet S' = perSet S := by
  ext x
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w + -u, ?_⟩
    rw [← tshift_tshift]
    exact (h _).1 hw
  · rintro ⟨w, hw⟩
    refine ⟨w + u, (h _).2 ?_⟩
    rw [tshift_tshift, add_neg_cancel_right]
    exact hw

namespace Table

variable {T : Table} {P : Params}

/-! ## Mixing of `𝓕_♭` -/

/-- **Paper `app:E`** (beginning) `𝓕_♭` is mixing for `μ^♭`, since `Φ_{s_♭}` conjugates it to the
billiard map: for measurable periodic `A`, `B`, `μ^♭(A ∩ 𝓕_♭^{-n} B) → μ^♭(A) μ^♭(B)`. Here
`𝓕_♭` is its measurable version `Fbs`, equal to `Fb` on `Σ_♭`. -/
theorem mixing_flat {τmin s : ℝ} (hF : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin)
    (hmix : ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B → IsPeriodic A →
      IsPeriodic B → Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)))
    {A B : Set (E3 × E3)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAp : IsPeriodic A)
    (hBp : IsPeriodic B) :
    Tendsto (fun n : ℕ => T.muFlat s (A ∩ (T.Fbs s)^[n] ⁻¹' B)) atTop
      (𝓝 (T.muFlat s A * T.muFlat s B)) := by
  have hm := (continuous_flow0 s).measurable
  have hper : ∀ X : Set (E3 × E3), IsPeriodic X → IsPeriodic (flow0 s ⁻¹' X) := fun X hX v x => by
    rw [mem_preimage, flow0_tshift, hX v, mem_preimage]
  have h := hmix _ _ (hm hA) (hm hB) (hper A hAp) (hper B hBp)
  rw [muFlat_apply hg hs hA, muFlat_apply hg hs hB]
  refine h.congr fun n => ?_
  rw [muFlat_apply hg hs (hA.inter ((measurable_Fbs.iterate n) hB))]
  refine measure_congr ?_
  filter_upwards [ae_mu] with x hx
  have hM := MPos_subset_M hx
  have e : (T.Fbs s)^[n] (flow0 s x) = flow0 s (T.F^[n] x) := by
    rw [iterate_Fbs_eq hF hg h0 hs (hg.flow0_mem_sigma hs hM), Fb_iterate hF hg h0 hs hM]
  simp only [mem_inter_iff, mem_preimage, e]


end Table

lemma isPeriodic_cthickening_of {S : Set (E3 × E3)} (hS : IsPeriodic S) (d : ℝ) :
    IsPeriodic (cthickening d S) := fun v x => by
  have himg : tshift v '' S = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hS v x).2 hx
    · intro hy
      refine ⟨tshift (-v) y, (hS (-v) y).2 hy, ?_⟩
      rw [tshift_tshift, neg_add_cancel, tshift_zero]
  rw [mem_cthickening_iff, mem_cthickening_iff]
  conv_lhs => rw [← himg]
  rw [Metric.infEDist_image (isometry_tshift v)]

lemma isPeriodic_diff {A B : Set (E3 × E3)} (hA : IsPeriodic A) (hB : IsPeriodic B) :
    IsPeriodic (A \ B) := fun v x => by
  simp only [Set.mem_sdiff, hA v x, hB v x]

namespace Table

variable {T : Table}

lemma isPeriodic_sigma {τmin s : ℝ} (hg : T.SepBound τmin) (hs : s < τmin) :
    IsPeriodic (T.Sigma s) :=
  isPeriodic_of_invariant fun _ _ h => hg.sigma_tshift hs h

lemma isPeriodic_preimage_iterate_Fbs {s : ℝ} {B : Set (E3 × E3)} (hB : IsPeriodic B) (n : ℕ) :
    IsPeriodic ((T.Fbs s)^[n] ⁻¹' B) := fun v x => by
  have e : ∀ m : ℕ, ∀ y, (T.Fbs s)^[m] (tshift v y) = tshift v ((T.Fbs s)^[m] y) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => intro y; rw [Function.iterate_succ_apply, Fbs_tshift, ih,
        Function.iterate_succ_apply]
  simp only [mem_preimage, e]
  exact hB v _

end Table

end Billiard3D
