module

public import Billiard3D.Steps.ImageGraph
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The child of a pair on an open set `V ⊂ D_*` (Paper `def:cutting-rule`, second part)

In Paper `def:cutting-rule` a connected piece `U` of the image is written in the chart based at
`ξ_U = Υ(ζ_U)`, `ζ_U ∈ U`. With `V = Υ(U) ⊂ D_*` (open, and independent of the chart), the new pair is
`ℓ_U = ((U,G_U), p_U⁻¹ρ_U)`, with domain `𝓕^u(V)` in the chart based at `ξ_U`, and
`p_U = ∫_V ρ`.

* `Table.massOn ℓ V = ∫_V ρ`, `Table.childOn t R ξ₀ V ℓ`: `p_U` and `ℓ_U`.
* `Table.StarStep.childOn_props`: the properties of `ℓ_U`.
* `Table.StarStep.childOn_meas`: `p_U μ_{ℓ_U} = (Φ_t)_*(μ_ℓ|_{𝔾(V)})`.
* `Table.StarStep.meas_decomp`: if the `V_j` are disjoint and cover `D_*` up to a null set, then
  `(Φ_t)_*(μ_ℓ|_{𝔾(D_*)}) = ∑_j p_j μ_{ℓ_j}`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- `p = ∫_V ρ`. -/
def massOn (ℓ : StdPair) (V : Set E2) : ℝ := ∫ ξ in V, ℓ.ρ ξ

/-- The pair `((U,G_U), p_U⁻¹ρ_U)` of Paper `def:cutting-rule`, for `V = Υ(U)`, in the chart based at
`ξ₀ ∈ V` with rotation `R`: the image of the restriction of `ℓ` to `V`, with normalised density. -/
def childOn (T : Table) (t : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₀ : E2) (V : Set E2) (ℓ : StdPair) : StdPair where
  toStdGraph := T.imGraph ℓ.toStdGraph t R ξ₀ V
  ρ := fun ζ => (massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ V ℓ).ρ ζ

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}

/-- If the open sets `V_j ⊂ Ds` cover `Ds ⊂ D` up to a null set, then the sets `𝔾(V_j)` cover `𝔾(Ds)`
up to a `μ_ℓ`-null set. -/
lemma meas_restrict_iUnion (hℓ : P.IsGenStdPairOf T ℓ) (hDs : MeasurableSet Ds) (hD : Ds ⊆ ℓ.D)
    {ι : Type*} [Countable ι] {V : ι → Set E2} (hV : ∀ j, IsOpen (V j)) (hVD : ∀ j, V j ⊆ Ds)
    (h0 : volume (Ds \ ⋃ j, V j) = 0) :
    ℓ.meas.restrict (ℓ.phase '' Ds) = ℓ.meas.restrict (⋃ j, ℓ.phase '' V j) := by
  have hc : ContinuousOn ℓ.phase Ds :=
    hℓ.graph.continuousOn_phase.mono (hD.trans subset_closure)
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [← image_iUnion, ← image_sdiff ℓ.phase_injective]
    have hn : MeasurableSet (Ds \ ⋃ j, V j) := hDs.diff (isOpen_iUnion hV).measurableSet
    have hm' : MeasurableSet (ℓ.phase '' (Ds \ ⋃ j, V j)) :=
      hn.image_of_continuousOn_injOn (hc.mono sdiff_subset) ℓ.phase_injective.injOn
    rw [StdPair.meas, Measure.map_apply_of_aemeasurable hℓ.aemeasurable_phase hm',
      ℓ.phase_injective.preimage_image]
    exact withDensity_absolutelyContinuous _ _ (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self h0)
  · rw [sdiff_eq_empty.2 (iUnion_subset fun j => image_mono (hVD j)), measure_empty]

namespace StarStep

section One

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ ζ : E2} {V : Set E2} (h : T.StarStep P ℓ t i z Ds)
  (hV : IsOpen V) (hVD : V ⊆ Ds) (hξ₀ : ξ₀ ∈ V) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
include h hVD hξ₀ hR

/-- The inverse of `𝓕^u` on `V` is the restriction of that on `D_*`. -/
lemma Ups_eq (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V) :
    T.Ups ℓ.toStdGraph t R ξ₀ V ζ = T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ :=
  (h.diffeo (hVD hξ₀) hR).1 (hVD (Ups_mem hζ)) (Ups_mem (image_mono hVD hζ))
    ((Fu_Ups hζ).trans (Fu_Ups (image_mono hVD hζ)).symm)

include hV

/-- `𝓕^u(V)` is open. -/
lemma isOpen_Fu_image : IsOpen (T.Fu ℓ.toStdGraph t R ξ₀ '' V) :=
  (inverse_of_expanding hV (fun _ hξ => h.contDiffAt_Fu (hVD hξ)) (inv_pos.2 (P.νe_pos P.a_pos))
    fun _ hξ _ hξ' => h.expansion_bound (hVD hξ₀) hR (hVD hξ) (hVD hξ')).2.1

lemma Ups_eventuallyEq (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V) :
    T.Ups ℓ.toStdGraph t R ξ₀ V =ᶠ[𝓝 ζ] T.Ups ℓ.toStdGraph t R ξ₀ Ds := by
  filter_upwards [(h.isOpen_Fu_image hV hVD hξ₀ hR).mem_nhds hζ] with x hx
    using h.Ups_eq hVD hξ₀ hR hx

lemma G_eventuallyEq (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ V).G =ᶠ[𝓝 ζ] (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G := by
  filter_upwards [h.Ups_eventuallyEq hV hVD hξ₀ hR hζ] with x hx
  show T.Fs ℓ.toStdGraph t R ξ₀ _ = T.Fs ℓ.toStdGraph t R ξ₀ _
  rw [hx]

/-- On `𝓕^u(V)` the graph is the restriction of the image graph of `D_*`. -/
lemma phase_eq (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V) :
    (T.imGraph ℓ.toStdGraph t R ξ₀ V).phase ζ = (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).phase ζ := by
  have e := h.G_eventuallyEq hV hVD hξ₀ hR hζ
  have e1 := e.eq_of_nhds
  have e2 : ∇ (T.imGraph ℓ.toStdGraph t R ξ₀ V).G ζ = ∇ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G ζ := by
    rw [gradient, gradient, e.fderiv_eq]
  refine Prod.ext ?_ ?_
  · show StdGraph.pos _ ζ = StdGraph.pos _ ζ
    rw [StdGraph.pos, StdGraph.pos, e1]; rfl
  · show StdGraph.vel _ ζ = StdGraph.vel _ ζ
    rw [StdGraph.vel, StdGraph.vel, StdGraph.varpi, StdGraph.varpi, StdGraph.N, StdGraph.N, e2]; rfl

lemma ρ_eq (hζ : ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V) :
    (T.imPair t R ξ₀ V ℓ).ρ ζ = (T.imPair t R ξ₀ Ds ℓ).ρ ζ := by
  have e := h.Ups_eventuallyEq hV hVD hξ₀ hR hζ
  simp only [imPair]
  rw [e.fderiv_eq, e.eq_of_nhds]

omit hR in
/-- `p = ∫_V ρ > 0`. -/
lemma massOn_pos : 0 < massOn ℓ V := by
  have hi := h.gen.integrableOn_ρ.mono_set (hVD.trans h.subset)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).2 ?_
  · filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      using (h.gen.ρ_pos x (h.subset (hVD hx))).le
  · have : Function.support ℓ.ρ ∩ V = V :=
      inter_eq_right.2 fun x hx => (h.gen.ρ_pos x (h.subset (hVD hx))).ne'
    rw [this]
    exact hV.measure_pos volume ⟨ξ₀, hξ₀⟩

/-- `∫_{𝓕^u(V)} ρ_1 = ∫_V ρ`. -/
lemma integral_imPair :
    ∫ ζ in T.Fu ℓ.toStdGraph t R ξ₀ '' V, (T.imPair t R ξ₀ V ℓ).ρ ζ = massOn ℓ V := by
  have ho := h.isOpen_Fu_image hV hVD hξ₀ hR
  have hD := hVD hξ₀
  have himg : T.Ups ℓ.toStdGraph t R ξ₀ Ds '' (T.Fu ℓ.toStdGraph t R ξ₀ '' V) = V := by
    ext ξ
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [h.Ups_Fu hD hR (hVD hx)]
    · exact fun hξ => ⟨_, ⟨ξ, hξ, rfl⟩, h.Ups_Fu hD hR (hVD hξ)⟩
  rw [massOn]
  conv_rhs => rw [← himg]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet
    (fun ζ hζ => (h.hasFDerivWithinAt_Ups hD hR ζ (image_mono hVD hζ)).mono (image_mono hVD))
    (Ups_injOn.mono (image_mono hVD))]
  refine setIntegral_congr_fun ho.measurableSet fun ζ hζ => ?_
  show (T.imPair t R ξ₀ V ℓ).ρ ζ = _
  rw [h.ρ_eq hV hVD hξ₀ hR hζ, smul_eq_mul, mul_comm]
  rfl

/-- The properties of the pair `ℓ_U = childOn t R ξ₀ V ℓ`: the domain is open and contains `0`, and it
is connected if `V` is; `G_U ∈ 𝒞²`, `G_U(0) = 0`, `∇G_U(0) = 0`; `𝔾_U = Φ_t ∘ 𝔾 ∘ Υ`, so that the
leaf is `Φ_t(𝔾(V))`; the density is positive, with integral one; `ℓ_U` is a child of `ℓ`. -/
theorem childOn_props {ℓ' : StdPair} (hℓ' : ℓ' = T.childOn t R ξ₀ V ℓ) :
    (ℓ'.D = T.Fu ℓ.toStdGraph t R ξ₀ '' V ∧ IsOpen ℓ'.D ∧ 0 ∈ ℓ'.D ∧
      (IsConnected V → IsConnected ℓ'.D)) ∧
    ((∀ ζ ∈ ℓ'.D, ContDiffAt ℝ 2 ℓ'.G ζ) ∧ ℓ'.G 0 = 0 ∧ ∇ ℓ'.G 0 = 0) ∧
    (∀ ζ ∈ ℓ'.D, ℓ'.phase ζ = T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ))) ∧
    ℓ'.leaf = T.flow t '' (ℓ.phase '' V) ∧
    (∀ ζ ∈ ℓ'.D, 0 < ℓ'.ρ ζ) ∧ ∫ ζ in ℓ'.D, ℓ'.ρ ζ = 1 ∧ T.IsChild P ℓ t ℓ' := by
  subst hℓ'
  have hD := hVD hξ₀
  have h0 : (0 : E2) ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V := ⟨ξ₀, hξ₀, Fu_base ..⟩
  obtain ⟨-, -, -, ⟨-, -, g0, g1⟩, -⟩ := T.image_graph h hD hR rfl rfl rfl
  have hp := h.massOn_pos hV hVD hξ₀
  have hcd : ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V,
      ContDiffAt ℝ 2 (T.imGraph ℓ.toStdGraph t R ξ₀ V).G ζ := fun ζ hζ =>
    (h.contDiffAt_imGraph hD hR (image_mono hVD hζ)).congr_of_eventuallyEq
      (h.G_eventuallyEq hV hVD hξ₀ hR hζ)
  have hph : ∀ ζ ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' V, (T.imGraph ℓ.toStdGraph t R ξ₀ V).phase ζ =
      T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) := fun ζ hζ =>
    (h.phase_eq hV hVD hξ₀ hR hζ).trans (h.imGraph_phase hD hR (image_mono hVD hζ))
  have hleaf : (T.imGraph ℓ.toStdGraph t R ξ₀ V).leaf = T.flow t '' (ℓ.phase '' V) := by
    ext y
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      have hm : T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ ∈ V := by
        rw [← h.Ups_eq hVD hξ₀ hR hζ]; exact Ups_mem hζ
      exact ⟨_, ⟨_, hm, rfl⟩, (hph ζ hζ).symm⟩
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact ⟨_, ⟨ξ, hξ, rfl⟩, by rw [hph _ ⟨ξ, hξ, rfl⟩, h.Ups_Fu hD hR (hVD hξ)]⟩
  refine ⟨⟨rfl, h.isOpen_Fu_image hV hVD hξ₀ hR, h0, fun hc => hc.image _ fun ξ hξ =>
      (h.contDiffAt_Fu (hVD hξ)).continuousAt.continuousWithinAt⟩,
    ⟨hcd, (h.G_eventuallyEq hV hVD hξ₀ hR h0).eq_of_nhds.trans g0, ?_⟩, hph, hleaf,
    fun ζ hζ => ?_, ?_, ⟨h.gen, hcd, i, z, Ds, h.step, h.star, ?_⟩⟩
  · refine Eq.trans ?_ g1
    show ∇ (T.imGraph ℓ.toStdGraph t R ξ₀ V).G 0 = _
    rw [gradient, gradient, (h.G_eventuallyEq hV hVD hξ₀ hR h0).fderiv_eq]
  · refine mul_pos (inv_pos.2 hp) ?_
    rw [h.ρ_eq hV hVD hξ₀ hR hζ]
    exact h.imPair_ρ_pos hD hR (image_mono hVD hζ)
  · show ∫ ζ in T.Fu ℓ.toStdGraph t R ξ₀ '' V, (massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ V ℓ).ρ ζ = 1
    rw [integral_const_mul, h.integral_imPair hV hVD hξ₀ hR, inv_mul_cancel₀ hp.ne']
  · show (T.imGraph ℓ.toStdGraph t R ξ₀ V).leaf ⊆ _
    rw [hleaf]; exact image_mono (image_mono hVD)

/-- `p_U μ_{ℓ_U}` is the image under `Φ_t` of `μ_ℓ` restricted to `𝔾(V)`. -/
theorem childOn_meas : ENNReal.ofReal (massOn ℓ V) • (T.childOn t R ξ₀ V ℓ).meas =
    Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' V)) := by
  have hD := hVD hξ₀
  have ho := h.isOpen_Fu_image hV hVD hξ₀ hR
  have hp := h.massOn_pos hV hVD hξ₀
  have hDo := (h.diffeo hD hR).2.1
  obtain ⟨F, hF⟩ : ∃ F, F = T.Fu ℓ.toStdGraph t R ξ₀ := ⟨_, rfl⟩
  obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ₁, ℓ₁ = T.imPair t R ξ₀ Ds ℓ := ⟨_, rfl⟩
  have hph : ∀ ζ ∈ F '' Ds, ℓ₁.phase ζ = T.flow t (ℓ.phase (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) := by
    subst hF hℓ₁; exact fun ζ hζ => h.imGraph_phase hD hR hζ
  have hFph : ∀ ξ ∈ Ds, ℓ₁.phase (F ξ) = T.flow t (ℓ.phase ξ) := fun ξ hξ => by
    rw [hph _ ⟨ξ, hξ, rfl⟩, hF, h.Ups_Fu hD hR hξ]
  rw [← hF] at ho hDo
  have hVm : MeasurableSet (ℓ.phase '' V) := hV.measurableSet.image_of_continuousOn_injOn
    (h.continuousOn_phase.mono hVD) ℓ.phase_injective.injOn
  have hc1 : ContinuousOn ℓ₁.phase (F '' Ds) := by
    subst hF hℓ₁
    intro ζ hζ
    exact (StdGraph.contDiffAt_phase (h.contDiffAt_imGraph hD hR hζ)).continuousAt.continuousWithinAt
  -- `A = Φ_t(𝔾(V))`
  obtain ⟨A, hA⟩ : ∃ A, A = ℓ₁.phase '' (F '' V) := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact ho.measurableSet.image_of_continuousOn_injOn (hc1.mono (image_mono hVD))
      ℓ₁.phase_injective.injOn
  have hpre : T.flow t ⁻¹' A ∩ ℓ.phase '' Ds = ℓ.phase '' V := by
    ext y
    constructor
    · rintro ⟨hy, ξ, hξ, rfl⟩
      rw [hA] at hy
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hy
      rw [← hFph ξ hξ] at e
      have e1 : x = ξ := by
        have := ℓ₁.phase_injective e
        rw [hF] at this
        exact (h.diffeo hD hR).1 (hVD hx) hξ this
      exact ⟨ξ, e1 ▸ hx, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨?_, ξ, hVD hξ, rfl⟩
      rw [hA]
      exact ⟨_, ⟨ξ, hξ, rfl⟩, hFph ξ (hVD hξ)⟩
  have key := congrArg (fun μ : Measure (E3 × E3) => μ.restrict A) (h.map_flow_meas hD hR)
  have hnull : NullMeasurableSet (T.flow t ⁻¹' A) (ℓ.meas.restrict (ℓ.phase '' Ds)) :=
    h.aemeasurable_flow.nullMeasurableSet_preimage hAm
  rw [Measure.restrict_map_of_aemeasurable h.aemeasurable_flow hAm, Measure.restrict_restrict₀ hnull,
    hpre] at key
  rw [key, ← hℓ₁]
  have hrho : ContinuousOn ℓ₁.ρ (F '' Ds) := by subst hF hℓ₁; exact h.continuousOn_imPair_ρ hD hR
  have hD1 : ℓ₁.D = F '' Ds := by rw [hℓ₁, hF]; rfl
  have hae1 : AEMeasurable ℓ₁.phase
      ((volume.restrict ℓ₁.D).withDensity fun z => ENNReal.ofReal (ℓ₁.ρ z)) := by
    rw [hD1]
    exact (hc1.aemeasurable hDo.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [show ℓ₁.meas = Measure.map ℓ₁.phase _ from rfl,
    Measure.restrict_map_of_aemeasurable hae1 hAm, hA,
    ℓ₁.phase_injective.preimage_image, restrict_withDensity ho.measurableSet,
    Measure.restrict_restrict ho.measurableSet, hD1, inter_eq_left.2 (image_mono hVD)]
  -- the child
  have e1 : (T.childOn t R ξ₀ V ℓ).D = F '' V := by rw [hF]; rfl
  rw [StdPair.meas, e1, ← Measure.map_smul, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  have e2 : (volume.restrict (F '' V)).withDensity
      (ENNReal.ofReal (massOn ℓ V) • fun z => ENNReal.ofReal ((T.childOn t R ξ₀ V ℓ).ρ z)) =
      (volume.restrict (F '' V)).withDensity fun z => ENNReal.ofReal (ℓ₁.ρ z) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with ζ hζ
    have e3 : (T.imPair t R ξ₀ V ℓ).ρ ζ = ℓ₁.ρ ζ := by
      rw [hℓ₁]; exact h.ρ_eq hV hVD hξ₀ hR (hF ▸ hζ)
    show ENNReal.ofReal (massOn ℓ V) * ENNReal.ofReal ((massOn ℓ V)⁻¹ * (T.imPair t R ξ₀ V ℓ).ρ ζ) = _
    rw [← ENNReal.ofReal_mul hp.le, mul_inv_cancel_left₀ hp.ne', e3]
  have e4 : (T.childOn t R ξ₀ V ℓ).phase =ᵐ[volume.restrict (F '' V)] ℓ₁.phase := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with ζ hζ
    rw [hℓ₁]
    exact h.phase_eq hV hVD hξ₀ hR (hF ▸ hζ)
  · rw [e2]
    exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le e4)
  · exact (((hc1.mono (image_mono hVD)).aemeasurable ho.measurableSet).congr
      (Filter.EventuallyEq.symm (by
        filter_upwards [ae_restrict_mem ho.measurableSet] with ζ hζ
        rw [hℓ₁]
        exact h.phase_eq hV hVD hξ₀ hR (hF ▸ hζ)))).mono_ac (withDensity_absolutelyContinuous _ _)

end One

/-- The decomposition of the image measure: if the open sets `V_j ⊂ D_*` are pairwise disjoint and
cover `D_*` up to a null set, then `(Φ_t)_*(μ_ℓ|_{𝔾(D_*)}) = ∑_j p_j μ_{ℓ_j}`, for any choice of the
base points `ξ_j ∈ V_j` and of the rotations. -/
theorem meas_decomp (h : T.StarStep P ℓ t i z Ds) {ι : Type*} [Countable ι] {V : ι → Set E2}
    (hV : ∀ j, IsOpen (V j)) (hVD : ∀ j, V j ⊆ Ds) (hd : Pairwise (Function.onFun Disjoint V))
    (h0 : volume (Ds \ ⋃ j, V j) = 0) {x : ι → E2} {R : ι → (E3 ≃ₗᵢ[ℝ] E3)} (hx : ∀ j, x j ∈ V j)
    (hR : ∀ j, R j e3 = T.imVel ℓ.toStdGraph t (x j)) :
    Measure.map (T.flow t) (ℓ.meas.restrict (ℓ.phase '' Ds)) =
      Measure.sum fun j => ENNReal.ofReal (massOn ℓ (V j)) • (T.childOn t (R j) (x j) (V j) ℓ).meas := by
  have hm : ∀ j, MeasurableSet (ℓ.phase '' V j) := fun j =>
    (hV j).measurableSet.image_of_continuousOn_injOn (h.continuousOn_phase.mono (hVD j))
      ℓ.phase_injective.injOn
  have e1 := meas_restrict_iUnion h.gen h.isOpen.measurableSet h.subset hV hVD h0
  have hae := h.aemeasurable_flow
  rw [e1, Measure.restrict_iUnion (fun j k hjk => (disjoint_image_iff ℓ.phase_injective).2 (hd hjk))
    hm] at hae ⊢
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hae hs, Measure.sum_apply₀ _ (hae.nullMeasurableSet_preimage hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun j => ?_
  rw [h.childOn_meas (hV j) (hVD j) (hx j) (hR j),
    Measure.map_apply_of_aemeasurable (hae.mono_measure (Measure.le_sum _ j)) hs]

end StarStep

end Table

end Billiard3D

end
