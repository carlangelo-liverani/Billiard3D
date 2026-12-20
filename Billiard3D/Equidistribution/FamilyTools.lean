module

public import Billiard3D.Equidistribution.AppEPartition
public import Billiard3D.Equidistribution.PeriodicTools
public import Billiard3D.FirstEncounter.FirstClose

/-!
# Tools for the families (Paper `sec:proof-E`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `Q^-` is periodic. -/
lemma isPeriodic_innerSet {A Q : Set (E3 × E3)} (hA : IsPeriodic A) (hQ : IsPeriodic Q) (d : ℝ) :
    IsPeriodic (innerSet A Q d) :=
  isPeriodic_diff hQ (isPeriodic_cthickening_of (isPeriodic_diff hA hQ) d)

/-- `Q^-` is Borel. -/
lemma measurableSet_innerSet {A Q : Set (E3 × E3)} (hQ : MeasurableSet Q) (d : ℝ) :
    MeasurableSet (innerSet A Q d) :=
  hQ.diff isClosed_cthickening.measurableSet

/-- The points of `A` within `d` of `Q^-` are in `Q`. -/
lemma mem_of_innerSet {A Q : Set (E3 × E3)} {d d' : ℝ} (hd : d' ≤ d) {x y : E3 × E3}
    (hx : x ∈ innerSet A Q d) (hy : y ∈ A) (h : ‖x - y‖ ≤ d') : y ∈ Q := by
  by_contra hn
  exact hx.2 (mem_cthickening_of_dist_le x y d _ ⟨hy, hn⟩ (by rw [dist_eq_norm]; exact h.trans hd))

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair}

/-- `μ^♭_𝒢(S) = ∑ p_i μ^♭_{ℓ_i}(S)`. -/
lemma flatMeasColl_apply (s : ℝ) (𝒢 : Coll) {S : Set (E3 × E3)} (hS : MeasurableSet S) :
    T.flatMeasColl s 𝒢 S = 𝒢.sum fun ℓ => T.flatMeas s ℓ S := by
  rw [flatMeasColl, Measure.sum_apply _ hS]
  refine tsum_congr fun i => ?_
  rw [smul_apply, smul_eq_mul]

lemma _root_.Billiard3D.Coll.sum_add (𝒢 : Coll) (f g : StdPair → ℝ≥0∞) :
    𝒢.sum (fun ℓ => f ℓ + g ℓ) = 𝒢.sum f + 𝒢.sum g := by
  rw [Coll.sum, Coll.sum, Coll.sum, ← tsum_add]
  exact tsum_congr fun i => mul_add _ _ _

/-- `∑ p_i f(ℓ_i) ≤ K 𝔓(𝒢)` if `f(ℓ) ≤ K 𝔓(ℓ)`. -/
lemma _root_.Billiard3D.Coll.sum_le_bdry (𝒢 : Coll) {f : StdPair → ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i, f (𝒢.pair i) ≤ ENNReal.ofReal (K * (𝒢.pair i).bdry)) :
    𝒢.sum f ≤ ENNReal.ofReal K * 𝒢.bdry := by
  rw [Coll.bdry, ← Coll.sum_const_mul]
  refine Coll.sum_mono fun i => (h i).trans (le_of_eq ?_)
  exact ENNReal.ofReal_mul hK

/-- `𝓕^k_{♭,*}`, with the measurable version `Fbs` of `𝓕_♭`. -/
lemma Evolution.meas_add' (hT : T.Adm P) {w : WParams} {k₀ : ℕ} {C₀ : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₀ 𝒜) (n k : ℕ) : T.flatMeasColl P.sf (𝒜 (n + k)) =
      Measure.map (T.Fbs P.sf)^[k] (T.flatMeasColl P.sf (𝒜 n)) := by
  rw [hE.meas_add hT n k]
  refine Measure.map_congr ?_
  filter_upwards [hT.ae_sigma_coll (hE.pairs n)] with x hx
  exact (iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx k).symm

/-- The mass of the points of `ℓ^♭` within `r` of the boundary of the chart. -/
lemma IsPair.flatMeas_layer_le (hT : T.Adm P) (h : T.IsPair P ℓ) (r : ℝ) :
    T.flatMeas P.sf ℓ (T.xf P.sf ℓ.toStdGraph '' ℓ.layer r) ≤ ENNReal.ofReal (ℓ.layerMass r) := by
  have hm : MeasurableSet (T.xf P.sf ℓ.toStdGraph '' ℓ.layer r) :=
    (h.std.isGen.measurableSet_layer r).image_of_continuousOn_injOn
      ((h.continuousOn_xf hT).mono fun _ hξ => hξ.1) ((h.injOn_xf hT).mono fun _ hξ => hξ.1)
  rw [h.flatMeas_apply hT hm, ← h.std.isGen.chartMeas_layer]
  refine measure_mono_ae ?_
  filter_upwards [h.std.isGen.ae_chartMeas] with ξ hξ hx
  obtain ⟨ζ, hζ, e⟩ := hx
  rw [← h.injOn_xf hT hζ.1 hξ e]
  exact hζ

end Table

end Billiard3D
