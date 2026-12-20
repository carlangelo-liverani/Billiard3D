module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Billiard3D.StandardPairs.StandardGraph
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.CategoryTheory.Category.Init

/-!
# Comparison of two images of a measure, for `lem:update`
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

lemma measurableSet_inter_preimage {f : E2 → E2} {S A : Set E2} (hf : ContinuousOn f S)
    (hS : MeasurableSet S) (hA : MeasurableSet A) : MeasurableSet (S ∩ f ⁻¹' A) := by
  have k := hS.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hf).measurable hA)
  rwa [show S.domRestrict f ⁻¹' A = Subtype.val ⁻¹' (f ⁻¹' A) from rfl,
    Subtype.image_preimage_coe] at k

/-- `∫_B f d(ρ dξ)` for `B ⊂ D` measurable. -/
lemma setLIntegral_chart {D B : Set E2} {ρ f : E2 → ℝ} (hD : MeasurableSet D)
    (hB : MeasurableSet B) (hBD : B ⊆ D) (hρ : ContinuousOn ρ D) (hρ0 : ∀ ξ ∈ D, 0 ≤ ρ ξ)
    (hf : ContinuousOn f D) :
    ∫⁻ ξ in B, ENNReal.ofReal (f ξ) ∂((volume.restrict D).withDensity
      fun z => ENNReal.ofReal (ρ z)) = ∫⁻ ξ in B, ENNReal.ofReal (f ξ * ρ ξ) := by
  have h1 : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (volume.restrict D) :=
    (hρ.aemeasurable hD).ennreal_ofReal
  have h2 : AEMeasurable (fun z => ENNReal.ofReal (f z)) (volume.restrict D) :=
    (hf.aemeasurable hD).ennreal_ofReal
  have e : (volume.restrict D).restrict B = volume.restrict B := by
    rw [Measure.restrict_restrict hB, inter_eq_left.2 hBD]
  rw [restrict_withDensity hB, e, lintegral_withDensity_eq_lintegral_mul₀'
    (h1.mono_measure (Measure.restrict_mono hBD le_rfl))
    ((h2.mono_measure (Measure.restrict_mono hBD le_rfl)).mono_ac
      (withDensity_absolutelyContinuous _ _))]
  refine setLIntegral_congr_fun hB fun ξ hξ => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm (f ξ), ENNReal.ofReal_mul (hρ0 ξ (hBD hξ))]

/-- The core of `image_le_image`: here `S` and `Q` are two open sets, `V₁` is injective on `S` and `V`
on `Q`, and each point of `S` has the same image of a point of `Q`. -/
theorem image_le_image_on {D S Q : Set E2} {ρ f q : E2 → ℝ} {V₁ V : E2 → E2} (hD : IsOpen D)
    (hSo : IsOpen S) (hQo : IsOpen Q) (hSD : S ⊆ D) (hQD : Q ⊆ D)
    (hρ : ContinuousOn ρ D) (hρ0 : ∀ ξ ∈ D, 0 ≤ ρ ξ) (hf : ContinuousOn f D) (hq : ContinuousOn q D)
    (hi₁ : InjOn V₁ S) (hi : InjOn V Q)
    (h : ∀ ξ ∈ S, ∃ ξh ∈ Q, V₁ ξ = V ξh ∧ ∃ L₁ L₂ : E2 →L[ℝ] E2,
      HasFDerivWithinAt V₁ L₁ S ξ ∧ L₁.det ≠ 0 ∧ HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
      f ξ * (ρ ξ / |L₁.det|) ≤ q ξh * (ρ ξh / |L₂.det|)) {A : Set E2} (hA : MeasurableSet A) :
    ∫⁻ ξ in S ∩ V₁ ⁻¹' A, ENNReal.ofReal (f ξ) ∂((volume.restrict D).withDensity
      fun z => ENNReal.ofReal (ρ z)) ≤
    ∫⁻ ξ in {ξ ∈ Q | V ξ ∈ A}, ENNReal.ofReal (q ξ) ∂((volume.restrict D).withDensity
      fun z => ENNReal.ofReal (ρ z)) := by
  have h' : ∀ ξ : E2, ∃ (ξh : E2) (L₁ L₂ : E2 →L[ℝ] E2), ξ ∈ S → ξh ∈ Q ∧ V₁ ξ = V ξh ∧
      HasFDerivWithinAt V₁ L₁ S ξ ∧ L₁.det ≠ 0 ∧ HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
      f ξ * (ρ ξ / |L₁.det|) ≤ q ξh * (ρ ξh / |L₂.det|) := fun ξ => by
    by_cases hξ : ξ ∈ S
    · obtain ⟨ξh, a1, a3, L₁, L₂, a4⟩ := h ξ hξ
      exact ⟨ξh, L₁, L₂, fun _ => ⟨a1, a3, a4⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hξ⟩
  choose φ L₁ L₂ hφ using h'
  have hc₁ : ContinuousOn V₁ S := fun ξ hξ => (hφ ξ hξ).2.2.1.continuousWithinAt
  obtain ⟨B, hB⟩ : ∃ B, B = S ∩ V₁ ⁻¹' A := ⟨_, rfl⟩
  have hBS : B ⊆ S := hB ▸ inter_subset_left
  have hBm : MeasurableSet B := hB ▸ measurableSet_inter_preimage hc₁ hSo.measurableSet hA
  obtain ⟨W, hW⟩ : ∃ W, W = V₁ '' B := ⟨_, rfl⟩
  have hWm : MeasurableSet W :=
    hW ▸ hBm.image_of_continuousOn_injOn (hc₁.mono hBS) (hi₁.mono hBS)
  have hWA : W ⊆ A := by
    rw [hW, hB]; rintro _ ⟨ξ, hξ, rfl⟩; exact hξ.2
  -- the points `ξ̂`
  obtain ⟨G, hG⟩ : ∃ G, G = Q ∩ {x | ContinuousAt V x} := ⟨_, rfl⟩
  have hGm : MeasurableSet G :=
    hG ▸ hQo.measurableSet.inter (IsGδ.setOfPred_continuousAt V).measurableSet
  have hGc : ContinuousOn V G := fun x hx => by
    rw [hG] at hx; exact ContinuousAt.continuousWithinAt hx.2
  obtain ⟨R, hR⟩ : ∃ R, R = G ∩ V ⁻¹' W := ⟨_, rfl⟩
  have hRm : MeasurableSet R := hR ▸ measurableSet_inter_preimage hGc hGm hWm
  have hRQ : R ⊆ Q := by rw [hR, hG]; exact fun _ hx => hx.1.1
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Function.invFunOn V₁ B := ⟨_, rfl⟩
  have hψ1 : ∀ ξ ∈ B, ψ (V₁ ξ) = ξ := fun ξ hξ => by
    rw [hψ]; exact (hi₁.mono hBS).leftInvOn_invFunOn hξ
  have hRφ : ∀ y ∈ R, ψ (V y) ∈ B ∧ φ (ψ (V y)) = y := fun y hy => by
    have hy' := hy
    rw [hR, hW] at hy'
    obtain ⟨ξ, hξ, e⟩ := hy'.2
    rw [← e, hψ1 ξ hξ]
    have k := hφ ξ (hBS hξ)
    exact ⟨hξ, hi k.1 (hRQ hy) (k.2.1.symm.trans e)⟩
  have hVR : V '' R = W := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; rw [hR] at hy; exact hy.2
    · intro w hw
      have hw' := hw
      rw [hW] at hw'
      obtain ⟨ξ, hξ, rfl⟩ := hw'
      have k := hφ ξ (hBS hξ)
      refine ⟨φ ξ, ?_, k.2.1.symm⟩
      rw [hR, hG]
      exact ⟨⟨k.1, k.2.2.2.2.1.continuousAt⟩, by rw [mem_preimage, ← k.2.1]; exact hw⟩
  -- the density of the first image
  obtain ⟨g, hg⟩ : ∃ g : E2 → ℝ≥0∞, ∀ w, g w =
    ENNReal.ofReal (f (ψ w) * (ρ (ψ w) / |(L₁ (ψ w)).det|)) := ⟨_, fun _ => rfl⟩
  have i1 : ∫⁻ ξ in B, ENNReal.ofReal (f ξ * ρ ξ) = ∫⁻ w in W, g w := by
    rw [hW, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm
      (fun ξ hξ => (hφ ξ (hBS hξ)).2.2.1.mono hBS) (hi₁.mono hBS)]
    refine setLIntegral_congr_fun hBm fun ξ hξ => ?_
    have k := abs_pos.2 (hφ ξ (hBS hξ)).2.2.2.1
    rw [hg, hψ1 ξ hξ, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1; field_simp
  have i2 : ∫⁻ w in W, g w ≤ ∫⁻ ξ in R, ENNReal.ofReal (q ξ * ρ ξ) := by
    rw [← hVR, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hRm
      (f' := fun y => L₂ (ψ (V y))) (fun y hy => by
        have k := (hφ _ (hBS (hRφ y hy).1)).2.2.2.2.1
        rw [(hRφ y hy).2] at k
        exact k.hasFDerivWithinAt) (hi.mono hRQ)]
    refine setLIntegral_mono' hRm fun y hy => ?_
    have k := hφ _ (hBS (hRφ y hy).1)
    rw [(hRφ y hy).2] at k
    have k1 := abs_pos.2 k.2.2.2.2.2.1
    rw [hg, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left k.2.2.2.2.2.2 k1.le).trans
      (le_of_eq ?_))
    field_simp
  have i3 : ∫⁻ ξ in R, ENNReal.ofReal (q ξ) ∂((volume.restrict D).withDensity
      fun z => ENNReal.ofReal (ρ z)) ≤ ∫⁻ ξ in {ξ ∈ Q | V ξ ∈ A}, ENNReal.ofReal (q ξ)
        ∂((volume.restrict D).withDensity fun z => ENNReal.ofReal (ρ z)) := by
    refine lintegral_mono_set fun y hy => ⟨hRQ hy, hWA ?_⟩
    rw [hR] at hy; exact hy.2
  refine le_trans ?_ i3
  rw [← hB, setLIntegral_chart hD.measurableSet hBm (hBS.trans hSD) hρ hρ0 hf,
    setLIntegral_chart hD.measurableSet hRm (hRQ.trans hQD) hρ hρ0 hq, i1]
  exact i2

/-- The measure-theoretic part of Paper `lem:update`: if at the points `V₁ ξ = V ξ̂`, `f(ξ) > 0`, the
density of the image of `f ρ dξ` under `V₁` is at most that of `q ρ dξ` under `V`, then the first
image is at most the second one. The maps are
injective where `f > 0` and `q > 0`; no measurability of `V`, `V₁` is
assumed. -/
theorem image_le_image {D : Set E2} {ρ f q : E2 → ℝ} {V₁ V : E2 → E2} (hD : IsOpen D)
    (hρ : ContinuousOn ρ D) (hρ0 : ∀ ξ ∈ D, 0 ≤ ρ ξ) (hf : ContinuousOn f D) (hq : ContinuousOn q D)
    (hi₁ : InjOn V₁ {ξ ∈ D | 0 < f ξ}) (hi : InjOn V {ξ ∈ D | 0 < q ξ})
    (h : ∀ ξ ∈ D, 0 < f ξ → ∃ ξh ∈ D, 0 < q ξh ∧ V₁ ξ = V ξh ∧ ∃ L₁ L₂ : E2 →L[ℝ] E2,
      HasFDerivWithinAt V₁ L₁ {ξ ∈ D | 0 < f ξ} ξ ∧ L₁.det ≠ 0 ∧ HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
      f ξ * (ρ ξ / |L₁.det|) ≤ q ξh * (ρ ξh / |L₂.det|)) {A : Set E2} (hA : MeasurableSet A) :
    ∫⁻ ξ in {ξ ∈ D | V₁ ξ ∈ A}, ENNReal.ofReal (f ξ) ∂((volume.restrict D).withDensity
      fun z => ENNReal.ofReal (ρ z)) ≤
    ∫⁻ ξ in {ξ ∈ D | V ξ ∈ A}, ENNReal.ofReal (q ξ) ∂((volume.restrict D).withDensity
      fun z => ENNReal.ofReal (ρ z)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (volume.restrict D).withDensity fun z => ENNReal.ofReal (ρ z) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = {ξ ∈ D | 0 < f ξ} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = {ξ ∈ D | 0 < q ξ} := ⟨_, rfl⟩
  have hSo : IsOpen S := hS ▸ hf.isOpen_inter_preimage hD (isOpen_Ioi (a := (0 : ℝ)))
  have hQo : IsOpen Q := hQ ▸ hq.isOpen_inter_preimage hD (isOpen_Ioi (a := (0 : ℝ)))
  have hSD : S ⊆ D := hS ▸ fun _ hξ => hξ.1
  have hQD : Q ⊆ D := hQ ▸ fun _ hξ => hξ.1
  rw [← hS] at hi₁
  rw [← hQ] at hi
  -- the points where `f ≤ 0`
  have i0 : ∫⁻ ξ in {ξ ∈ D | V₁ ξ ∈ A}, ENNReal.ofReal (f ξ) ∂μ ≤
      ∫⁻ ξ in S ∩ V₁ ⁻¹' A, ENNReal.ofReal (f ξ) ∂μ := by
    have e : S ∩ {ξ ∈ D | V₁ ξ ∈ A} = S ∩ V₁ ⁻¹' A := by
      ext ξ
      exact ⟨fun hξ => ⟨hξ.1, hξ.2.2⟩, fun hξ => ⟨hξ.1, hSD hξ.1, hξ.2⟩⟩
    rw [← lintegral_add_compl _ hSo.measurableSet, Measure.restrict_restrict hSo.measurableSet, e]
    have z : ∫⁻ ξ in Sᶜ, ENNReal.ofReal (f ξ) ∂(μ.restrict {ξ ∈ D | V₁ ξ ∈ A}) = 0 := by
      have hae : ∀ᵐ ξ ∂μ, ξ ∈ D := by
        rw [hμ]
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hD.measurableSet)
      rw [lintegral_eq_zero_iff' ?_]
      · filter_upwards [ae_restrict_mem hSo.measurableSet.compl,
          ae_mono ((Measure.restrict_le_self).trans Measure.restrict_le_self) hae] with ξ h1 h2
        refine ENNReal.ofReal_eq_zero.2 (not_lt.1 fun h3 => h1 ?_)
        rw [hS]; exact ⟨h2, h3⟩
      · have : AEMeasurable (fun ξ => ENNReal.ofReal (f ξ)) μ := by
          rw [hμ]
          exact ((hf.aemeasurable hD.measurableSet).ennreal_ofReal).mono_ac
            (withDensity_absolutelyContinuous _ _)
        exact this.mono_measure ((Measure.restrict_le_self).trans Measure.restrict_le_self)
    rw [z, add_zero]
  have k := image_le_image_on hD hSo hQo hSD hQD hρ hρ0 hf hq hi₁ hi (A := A) (fun ξ hξ => by
    have hξ' := hξ
    rw [hS] at hξ'
    obtain ⟨ξh, a1, a2, a3, a4⟩ := h ξ hξ'.1 hξ'.2
    rw [← hS] at a4
    exact ⟨ξh, hQ ▸ ⟨a1, a2⟩, a3, a4⟩) hA
  rw [← hμ] at k ⊢
  exact i0.trans (k.trans (lintegral_mono_set fun ξ hξ => ⟨hQD hξ.1, hξ.2⟩))

end Billiard3D
