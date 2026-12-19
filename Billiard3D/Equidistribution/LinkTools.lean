import Billiard3D.Equidistribution.DiscCollisionDens
import Billiard3D.Equidistribution.Tent
import Billiard3D.FirstEncounter.FirstMass

/-!
# The measure of a piece and that of its image (used in Paper `sec:proof-E`)
-/

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

variable {P : Params} {ℓ ℓ' : StdPair} {Y : E2 → E2} {m : ℝ}

/-- `∫ Φ dμ_ℓ`, in the chart; `Φ` is arbitrary. -/
lemma Params.IsGenStdPair.lintegral_chartMeas (h : P.IsGenStdPair ℓ) (Φ : E2 → ℝ≥0∞) :
    ∫⁻ ξ, Φ ξ ∂ℓ.chartMeas = ∫⁻ ξ in ℓ.D, Φ ξ * ENNReal.ofReal (ℓ.ρ ξ) := by
  rw [StdPair.chartMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable₀]
  · exact lintegral_congr fun ξ => mul_comm _ _
  · exact (h.continuousOn_ρ.aemeasurable h.graph.measurableSet).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- The change of variables, for the functions that vanish off the piece. -/
lemma StdPair.Link.lintegral (hL : ℓ.Link ℓ' Y m) (h : P.IsGenStdPair ℓ) (h' : P.IsGenStdPair ℓ')
    {Φ : E2 → ℝ≥0∞} (hΦ : ∀ ξ ∈ ℓ.D, ξ ∉ Y '' ℓ'.D → Φ ξ = 0) :
    ENNReal.ofReal m * ∫⁻ ζ, Φ (Y ζ) ∂ℓ'.chartMeas = ∫⁻ ξ, Φ ξ ∂ℓ.chartMeas := by
  have hm : MeasurableSet (Y '' ℓ'.D) := (hL.opn _ subset_rfl h'.graph.isOpen).measurableSet
  rw [h.lintegral_chartMeas, h'.lintegral_chartMeas, hL.int,
    ← setLIntegral_indicator_sub hL.maps.image_subset hm]
  refine setLIntegral_congr_fun h.graph.measurableSet fun ξ hξ => ?_
  by_cases hx : ξ ∈ Y '' ℓ'.D
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hΦ ξ hξ hx, zero_mul]

lemma StdPair.Link.le_one (hL : ℓ.Link ℓ' Y m) (h : P.IsGenStdPair ℓ) (h' : P.IsGenStdPair ℓ') :
    m ≤ 1 := by
  have e1 := h'.lintegral_chartMeas fun _ => 1
  have e2 := h.lintegral_chartMeas fun _ => 1
  rw [lintegral_one, h'.chartMeas_univ] at e1
  rw [lintegral_one, h.chartMeas_univ] at e2
  have e := hL.int fun _ => 1
  have e3 : ENNReal.ofReal m * 1 ≤ 1 := by
    calc ENNReal.ofReal m * 1 = _ := congrArg (ENNReal.ofReal m * ·) e1
      _ = _ := e
      _ ≤ _ := lintegral_mono_set hL.maps.image_subset
      _ = 1 := e2.symm
  rw [mul_one] at e3
  exact ENNReal.ofReal_le_one.1 e3

end Billiard3D
