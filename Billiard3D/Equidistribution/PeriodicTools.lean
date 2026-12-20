module

public import Billiard3D.FirstEncounter.FirstCells
public import Billiard3D.FirstEncounter.FirstShift

/-!
# Periodic sets and the mixing of `𝓕_♭` (beginning of Paper `app:E`)

* `Table.mixing_flat`: mixing of `𝓕_♭` for `μ^♭`, from the mixing of the billiard map (conjugation by
  `Φ_{s_♭}`).
-/

@[expose] public section

open Metric Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Billiard3D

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
