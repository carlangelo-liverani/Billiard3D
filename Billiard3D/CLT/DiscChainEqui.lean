module

public import Billiard3D.CLT.EquiClass
public import Billiard3D.Equidistribution.SingleCouples

/-!
# Equidistribution of a disc with a weight (for Paper `lem:CLT-tube`)

`Table.Setup.disc_equi`: for the pairs on the disc of a given radius, and the weights with values in
`[1/2,1]` and a given Hölder constant, the sum of the correlations is bounded uniformly. This is the
step of the proof which uses Paper `lem:regular` and `lem:CLT-equi`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- The sums of the correlations on the discs of radius `r`, with a weight, are bounded. -/
theorem Setup.disc_equi (h : T.Setup P w k₀ C₀ B Nc) {α G : ℝ} {g : E3 × E3 → ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hg : T.DynHolder P.sf α G g) (hmean : ∫ x, g x ∂(T.muFlat P.sf) = 0)
    {r H : ℝ} (hr : 0 < r) (hH : 1 ≤ H) : ∃ C ≥ 0, ∀ ℓ : StdPair, T.IsPair P ℓ → ℓ.D = ball 0 r →
      ∀ d : E2 → ℝ, (∀ ξ ∈ ℓ.D, 1 / 2 ≤ d ξ ∧ d ξ ≤ 1) →
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |d ξ - d ζ| ≤
        H * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ^ P.γ) →
      ∀ K : ℕ, ∑ k ∈ Finset.range K,
        |∫ ξ, d ξ * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ)) ∂ℓ.chartMeas| ≤ C := by
  have hT := h.adm
  obtain ⟨CR, hCR, hreg⟩ := h.regular
  obtain ⟨C, hC, θ, hθ, hθ1, hequi⟩ := h.equi_dyn hα hα1 hg
  obtain ⟨Cb, hCb, hbd⟩ := exists_bdry_le P hr
  have hδ := P.δ_pos
  have hγ := w.one_add_Λ_pos
  obtain ⟨A, hA⟩ : ∃ A, A = max 1 ((1 + w.Λ) * Cb * P.δ) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ le_max_left _ _
  have hN : 1 ≤ Nc := h.one_le_k₀.trans h.Nc_ge
  obtain ⟨r', hr'⟩ := exists_nat_ge (CR * (1 + Real.log (A * H / (1 / 2 * (1 / 2)))))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = θ ^ (-((r' : ℝ) * Nc)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos hθ _
  refine ⟨C * t * (1 - θ)⁻¹, by have := sub_pos.2 hθ1; positivity, fun ℓ hℓ hD d hd hdH K => ?_⟩
  have hgen := hℓ.std.isGen.toIsGenStdPair
  have hprob := isProbabilityMeasure_chartMeas hgen
  have hae := hgen.ae_chartMeas
  have hdc : ContinuousOn d ℓ.D := fun ξ hξ => by
    have h1 : Tendsto (fun ζ => H * ‖T.xf P.sf ℓ.toStdGraph ζ - T.xf P.sf ℓ.toStdGraph ξ‖ ^ P.γ)
        (𝓝[ℓ.D] ξ) (𝓝 0) := by
      have k := (((hℓ.continuousOn_xf hT ξ hξ).tendsto.sub_const
        (T.xf P.sf ℓ.toStdGraph ξ)).norm.rpow_const (p := P.γ) (Or.inr P.γ_pos.le)).const_mul H
      simpa [Real.zero_rpow P.γ_pos.ne'] using k
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ h1)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [Real.dist_eq]
    exact hdH ζ hζ ξ hξ
  have hdi : Integrable d ℓ.chartMeas := integrable_chartMeas hgen hdc (K := 1) fun ξ hξ => by
    rw [abs_of_nonneg (by linarith [(hd ξ hξ).1])]; exact (hd ξ hξ).2
  -- the mass
  obtain ⟨m, hm⟩ : ∃ m, m = ℓ.wt d := ⟨_, rfl⟩
  have hρi := hgen.integrableOn_ρ
  have hprod : IntegrableOn (fun ζ => d ζ * ℓ.ρ ζ) ℓ.D := by
    refine hρi.bdd_mul (c := 1) (hdc.aestronglyMeasurable hgen.graph.measurableSet) ?_
    filter_upwards [ae_restrict_mem hgen.graph.measurableSet] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hd ξ hξ).1])]; exact (hd ξ hξ).2
  have hm1 : 1 / 2 ≤ m := by
    have := setIntegral_mono_on (hρi.const_mul (1 / 2)) hprod hgen.graph.measurableSet
      fun ξ hξ => mul_le_mul_of_nonneg_right (hd ξ hξ).1 (hgen.ρ_pos ξ hξ).le
    rw [integral_const_mul, hgen.integral_one, mul_one] at this
    rw [hm]; exact this
  have hm2 : m ≤ 1 := by
    have := setIntegral_mono_on hprod hρi hgen.graph.measurableSet
      fun ξ hξ => mul_le_of_le_one_left (hgen.ρ_pos ξ hξ).le (hd ξ hξ).2
    rw [hgen.integral_one] at this
    rw [hm]; exact this
  have hm0 : 0 < m := by linarith
  -- the class
  have hcls := hreg (Coll.single ℓ) ⟨fun _ => hℓ.std.isGen.toIsGenStdPair,
    Coll.mass_eq_one_iff.1 (Coll.sum_single ℓ fun _ => 1)⟩ (fun _ => hℓ) (fun _ => d) A H (1 / 2) m
    hA1 hH (by norm_num) (by norm_num) (by
      rw [Coll.W_single]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hδ]
      refine le_trans ?_ (hA ▸ le_max_right _ _)
      exact mul_le_mul_of_nonneg_right ((w.pairW_le hgen).trans
        (mul_le_mul_of_nonneg_left (hbd ℓ hℓ.std.toIsStdPair hD) hγ.le)) hδ.le)
    (fun _ => hd) (fun _ => hdH) (by
      have e : (Coll.single ℓ).p () * ((Coll.single ℓ).pair ()).wt d = m := by
        rw [hm]; exact one_mul _
      rw [← e]
      exact hasSum_unique (fun i : Unit => (Coll.single ℓ).p i * ((Coll.single ℓ).pair i).wt d))
    Nc r' (by
      refine le_trans ?_ (hr'.trans (by
        push_cast; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hN)))
      have : Real.log (A * H / (1 / 2 * m)) ≤ Real.log (A * H / (1 / 2 * (1 / 2))) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr)
  have e1 : (Measure.sum fun i => ENNReal.ofReal ((Coll.single ℓ).p i) •
      T.flatW P ((Coll.single ℓ).pair i) d) = T.flatW P ℓ d := by
    ext S hS
    rw [Measure.sum_apply _ hS]
    exact Coll.sum_single ℓ fun ℓ => T.flatW P ℓ d S
  rw [e1] at hcls
  have key : ∀ k : ℕ, |∫ ξ, d ξ * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ)) ∂ℓ.chartMeas| ≤
      C * t * θ ^ k := by
    intro k
    have k1 := hequi r' _ hcls k
    have hgm : AEStronglyMeasurable (fun x => g ((T.Fb P.sf)^[k] x)) (T.flatW P ℓ d) := by
      refine ⟨fun x => g ((T.Fbs P.sf)^[k] x),
        (hg.meas.comp (measurable_Fbs.iterate k)).stronglyMeasurable, ?_⟩
      filter_upwards [hℓ.ae_sigma_flatW hT d] with x hx
      rw [iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx]
    rw [hmean, sub_zero, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hm0).le,
      smul_eq_mul, flatW, integral_map (hℓ.aemeasurable_xf hT _) hgm,
      integral_withDensity_eq_integral_toReal_smul₀
        hdi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), abs_mul,
      abs_of_pos (inv_pos.2 hm0)] at k1
    have e2 : ∫ ξ, (ENNReal.ofReal (d ξ)).toReal • g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ))
        ∂ℓ.chartMeas =
        ∫ ξ, d ξ * g ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ)) ∂ℓ.chartMeas := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ξ hξ
      rw [ENNReal.toReal_ofReal (by linarith [(hd ξ hξ).1]), smul_eq_mul]
    rw [e2] at k1
    have e3 : θ ^ ((k : ℝ) - r' * Nc) = t * θ ^ k := by
      rw [sub_eq_add_neg, Real.rpow_add hθ, Real.rpow_natCast, ht, mul_comm]
    rw [e3] at k1
    refine le_trans (le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hm0).2 hm2)) (k1.trans ?_)
    rw [mul_assoc]
  refine (Finset.sum_le_sum fun k _ => key k).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hθ.le hθ1]
  exact (summable_geometric_of_lt_one hθ.le hθ1).sum_le_tsum _ fun _ _ => by positivity

end Table

end Billiard3D
