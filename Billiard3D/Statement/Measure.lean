module

public import Billiard3D.Statement.Lift
public import Billiard3D.CLT.CLTMap

/-!
# The definitions on the torus and those on the lift: the invariant measure

* `Table.mu_eq_map`: `μ` is the projection of the measure `μ` of the library;
* `Table.mu_invariant'`: it is an invariant probability on `𝓜`;
* `Table.mixing_toLib`: mixing on the torus is mixing for periodic sets on the lift;
* `Table.map_secS_ac`: a law `≪ μ` is lifted to a law `≪ ⟪p,n⟫ dA dω`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace SinaiBilliard

open Billiard3D (lattice lattice_apply tshift)

/-- A check of the definitions, not used in the proofs. -/
lemma sphereArea_eq : sphereArea = Billiard3D.area := rfl

instance : IsFiniteMeasure sphereArea := inferInstanceAs (IsFiniteMeasure Billiard3D.area)

namespace Table

variable {T : Table}

lemma outMeasure_map (c : E3) {r : ℝ} (hr : 0 < r) :
    (Billiard3D.outMeasure c r).map piS = ENNReal.ofReal (r ^ 2) •
      ((sphereArea.prod sphereArea).withDensity fun x => ENNReal.ofReal ⟪x.2, x.1⟫).map
        fun x => (proj (c + r • x.1), x.2) := by
  have hm : Measurable fun x : E3 × E3 => ((proj (c + r • x.1), x.2) : State) :=
    (measurable_proj.comp (by fun_prop)).prodMk measurable_snd
  have hd : Measurable fun x : E3 × E3 => ENNReal.ofReal ⟪x.2, x.1⟫ := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : Measurable fun x : E3 × E3 => f (proj (c + r • x.1), x.2) := hf.comp hm
  rw [lintegral_map hf measurable_piS, lintegral_smul_measure, lintegral_map hf hm,
    lintegral_withDensity_eq_lintegral_mul _ hd h1, lintegral_prod _ (hd.mul h1).aemeasurable]
  refine (Billiard3D.lintegral_outMeasure' hr (hf.comp measurable_piS)).trans ?_
  rw [smul_eq_mul]
  refine congrArg _ (lintegral_congr fun n => lintegral_congr fun p => ?_)
  exact mul_comm _ _

theorem collisionMeasure_eq_map : T.collisionMeasure = T.toLib.cellMeasure.map piS := by
  have h0 : T.toLib.cellMeasure.map piS =
      Measure.sum fun i : Fin T.k => (T.toLib.outO (i, 0)).map piS :=
    Measure.map_sum measurable_piS.aemeasurable
  rw [h0, Measure.sum_fintype, collisionMeasure]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := outMeasure_map (T.center i + lattice 0) (T.radius_pos i)
  rw [Billiard3D.lattice_zero, add_zero] at h
  rw [← h]
  show _ = (Billiard3D.outMeasure (T.center i + lattice 0) (T.radius i)).map piS
  rw [Billiard3D.lattice_zero, add_zero]

theorem mu_eq_map : T.mu = T.toLib.mu.map piS := by
  have h : (T.toLib.cellMeasure univ)⁻¹ • T.toLib.cellMeasure.map piS =
      ((T.toLib.cellMeasure univ)⁻¹ • T.toLib.cellMeasure).map piS :=
    (Measure.map_smul _ measurable_piS.aemeasurable).symm
  rw [mu, Billiard3D.Table.mu, ← h, collisionMeasure_eq_map,
    Measure.map_apply measurable_piS MeasurableSet.univ, preimage_univ]

lemma billiardMap_eq_comp : T.billiardMap = piS ∘ T.toLib.F ∘ secS := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, ← billiardMap_piS, piS_secS]

theorem measurable_billiardMap : Measurable T.billiardMap := by
  rw [billiardMap_eq_comp]
  exact measurable_piS.comp (Billiard3D.Table.measurable_F.comp measurable_secS)

theorem measurable_freeFlight : Measurable T.freeFlight := by
  have : T.freeFlight = T.toLib.tau1 ∘ secS := by
    funext x; rw [Function.comp_apply, ← freeFlight_piS, piS_secS]
  rw [this]
  exact Billiard3D.Table.measurable_tau1.comp measurable_secS

lemma isPeriodic_preimage (A : Set State) : Billiard3D.IsPeriodic (piS ⁻¹' A) := fun v x => by
  rw [mem_preimage, piS_tshift, mem_preimage]

lemma measurableSet_collisionSpace : MeasurableSet T.collisionSpace := by
  have h : T.collisionSpace = secS ⁻¹' T.toLib.M := by
    ext x; rw [mem_preimage, ← piS_mem_collisionSpace, piS_secS]
  rw [h]
  exact measurable_secS Billiard3D.Table.isClosed_M.measurableSet

theorem isProbabilityMeasure_mu (hT : T.FiniteHorizon) : IsProbabilityMeasure T.mu := by
  have := Billiard3D.Table.isProbabilityMeasure_mu (finiteHorizon_toLib hT)
  rw [mu_eq_map]
  infer_instance

theorem ae_mem_collisionSpace : ∀ᵐ x ∂T.mu, x ∈ T.collisionSpace := by
  rw [mu_eq_map]
  refine (ae_map_iff measurable_piS.aemeasurable measurableSet_collisionSpace).2 ?_
  exact Billiard3D.Table.ae_mu.mono fun x hx =>
    piS_mem_collisionSpace.2 (Billiard3D.Table.MPos_subset_M hx)

theorem measurePreserving_billiardMap (hT : T.FiniteHorizon) :
    MeasurePreserving T.billiardMap T.mu T.mu := by
  refine ⟨measurable_billiardMap, Measure.ext fun A hA => ?_⟩
  have h1 : piS ⁻¹' (T.billiardMap ⁻¹' A) = T.toLib.F ⁻¹' (piS ⁻¹' A) := by
    ext x; simp only [mem_preimage, billiardMap_piS]
  rw [Measure.map_apply measurable_billiardMap hA, mu_eq_map,
    Measure.map_apply measurable_piS (measurable_billiardMap hA), Measure.map_apply measurable_piS hA, h1]
  exact Billiard3D.Table.mu_preimage_F (finiteHorizon_toLib hT) (measurable_piS hA)
    (isPeriodic_preimage A)

lemma preimage_secS {A : Set (E3 × E3)} (hA : Billiard3D.IsPeriodic A) : piS ⁻¹' (secS ⁻¹' A) = A := by
  ext x
  obtain ⟨v, hv⟩ := exists_secS_piS x
  rw [mem_preimage, mem_preimage, hv, hA v x]

theorem mixing_toLib (h : T.Mixing) : T.toLib.Mixing := by
  intro A B hA hB hAp hBp
  have hA' := measurable_secS hA
  have hB' := measurable_secS hB
  have key := h _ _ hA' hB'
  have e : ∀ S : Set State, MeasurableSet S → T.mu S = T.toLib.mu (piS ⁻¹' S) := fun S hS => by
    rw [mu_eq_map, Measure.map_apply measurable_piS hS]
  rw [e _ hA', e _ hB', preimage_secS hAp, preimage_secS hBp] at key
  refine key.congr fun n => ?_
  rw [e _ (hA'.inter ((measurable_billiardMap.iterate n) hB')), preimage_inter, preimage_secS hAp]
  congr 2
  ext x
  rw [mem_preimage, mem_preimage, iterate_billiardMap_piS]
  exact iff_of_eq (congrArg (T.toLib.F^[n] x ∈ ·) (preimage_secS hBp))

/-- The integrals on the torus are those of the periodic functions on the lift. -/
lemma integral_mu {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : State → G}
    (hf : AEStronglyMeasurable f T.mu) : ∫ x, f x ∂T.mu = ∫ x, f (piS x) ∂T.toLib.mu := by
  rw [mu_eq_map] at hf ⊢
  exact integral_map measurable_piS.aemeasurable hf

/-- The representatives in `[0,1)³` of a law `≪ μ` have a law `≪ ⟪p,n⟫ dA dω`. -/
theorem map_secS_ac {ν : Measure State} (hν : ν ≪ T.mu) : ν.map secS ≪ T.toLib.liftMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply measurable_secS hA]
  refine hν ?_
  rw [mu_eq_map, Measure.map_apply measurable_piS (measurable_secS hA), Billiard3D.Table.mu, smul_apply,
    smul_eq_mul]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := ⋃ v, tshift v ⁻¹' A) (fun x hx => ?_) ?_)
  · obtain ⟨v, hv⟩ := exists_secS_piS x
    exact mem_iUnion.2 ⟨v, by rw [mem_preimage, ← hv]; exact hx⟩
  · refine measure_iUnion_null fun v => ?_
    have hv := Billiard3D.Table.measurable_tshift v hA
    rw [Billiard3D.Table.liftMeasure, Measure.sum_apply _ hA, tsum_eq_zero_iff] at h0
    rw [Billiard3D.Table.cellMeasure, Measure.sum_apply _ hv, tsum_eq_zero_iff]
    intro i
    have h1 := Billiard3D.Table.lintegral_tshift_out (T := T.toLib)
      ((measurable_one (α := ℝ≥0∞)).indicator hA) i 0 v
    rw [lintegral_indicator_one hA, h0 _] at h1
    rw [← lintegral_indicator_one hv, ← h1]
    rfl

end Table

end SinaiBilliard
