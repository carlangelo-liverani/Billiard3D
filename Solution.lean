module

public import Billiard3D.Statement.Trajectory
public import Billiard3D.PeriodicOrbits.DoubledTable

/-!
# The statements of `Challenge.lean`, with their proofs

The definitions are in `Billiard3D/Statement/Defs.lean`. The proofs translate the theorems of the library,
which are stated on the lift `ℝ³` (see `Billiard3D/Main.lean`), to the torus. `lake comparator` checks that
definitions and statements are those of `Challenge.lean`, and that only the three standard axioms are used.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace SinaiBilliard

namespace Table

variable (T : Table)

/-- The billiard map is what it should be: with finite horizon, the first collision of a unit velocity
exists and determines the next state. -/
theorem isNext_iff (hT : T.FiniteHorizon) {x : State} (hx : ‖x.2‖ = 1) (y : State) :
    T.IsNext x y ↔ y = T.billiardMap x := by
  have h := isNext_post (hasCol_toLib (finiteHorizon_toLib hT) (x := secS x) hx)
  rw [piS_secS] at h
  rw [billiardMap_eq h]
  exact ⟨fun h' => isNext_unique h' h, fun h' => h' ▸ h⟩

/-- `μ` is a probability on `𝓜`, invariant under the billiard map. -/
theorem mu_invariant (hT : T.FiniteHorizon) :
    IsProbabilityMeasure T.mu ∧ (∀ᵐ x ∂T.mu, x ∈ T.collisionSpace) ∧
      MeasurePreserving T.billiardMap T.mu T.mu :=
  ⟨isProbabilityMeasure_mu hT, ae_mem_collisionSpace, measurePreserving_billiardMap hT⟩

/-- **Mixing implies exponential mixing** (paper, `thm:main`). -/
theorem exponential_mixing (hT : T.FiniteHorizon) (hmix : T.Mixing) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ f g : State → ℝ,
      MemHolder α (T.collisionSpace.domRestrict f) → MemHolder α (T.collisionSpace.domRestrict g) →
      ∀ n : ℕ, |∫ x, f (T.billiardMap^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
        C * T.holderNorm α f * T.holderNorm α g * θ ^ n := by
  obtain ⟨C, hC, θ, hθ, hθ1, h⟩ := Billiard3D.exp_mixing T.toLib (finiteHorizon_toLib hT)
    (mixing_toLib hmix) α hα hα1
  refine ⟨C, hC, θ, ⟨hθ, hθ1⟩, fun f g hf hg n => ?_⟩
  have hf' := aestronglyMeasurable_of_memHolder hα hf
  have hg' := aestronglyMeasurable_of_memHolder hα hg
  have hfn := hf'.comp_measurePreserving ((measurePreserving_billiardMap hT).iterate n)
  have e : ∫ x, f (T.billiardMap^[n] x) * g x ∂T.mu =
      ∫ x, f (piS (T.toLib.F^[n] x)) * g (piS x) ∂T.toLib.mu := by
    refine (integral_mu (hfn.mul hg')).trans ?_
    simp only [Pi.mul_apply, Function.comp_apply, iterate_billiardMap_piS]
  rw [e, integral_mu hf', integral_mu hg']
  exact h _ _ _ _ (holderOn_piS hf) (holderOn_piS hg) n

/-- **The Central Limit Theorem** (paper, `thm:CLT`, for Hölder functions). If `f` is Hölder on `𝓜` with zero
average, the series of `Σ_f` converges, `Σ_f ≥ 0`, and `n^{-1/2} ∑_{k<n} f∘𝓕ᵏ` converges in law to
`𝒩(0, Σ_f)`, for every initial law `ν` absolutely continuous with respect to `μ`. -/
theorem central_limit_theorem (hT : T.FiniteHorizon) (hmix : T.Mixing) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) {d : ℕ} {f : State → EuclideanSpace ℝ (Fin d)}
    (hf : MemHolder α (T.collisionSpace.domRestrict f)) (hf0 : ∫ x, f x ∂T.mu = 0) :
    (∀ i j, Summable fun k : ℕ => ∫ x, f x i * f (T.billiardMap^[k] x) j ∂T.mu) ∧
    (T.covariance f).PosSemidef ∧
    ∀ (ν : Measure State) [IsProbabilityMeasure ν], ν ≪ T.mu →
      TendstoInDistribution
        (fun (n : ℕ) x => (√n)⁻¹ • ∑ k ∈ Finset.range n, f (T.billiardMap^[k] x)) atTop
        id (fun _ => ν) (ProbabilityTheory.multivariateGaussian 0 (T.covariance f)) := by
  have hT' := finiteHorizon_toLib hT
  have hmix' := mixing_toLib hmix
  have hp := isProbabilityMeasure_mu hT
  have hcm := measurable_cut hα hf
  obtain ⟨F, hF⟩ := dynHolder_piS hα hf
  have hint : Integrable (T.cut f) T.mu := by
    obtain ⟨B, hB⟩ := exists_bound hf
    exact Integrable.of_bound hcm.aestronglyMeasurable B
      (ae_mem_collisionSpace.mono fun x hx => by rw [cut_eq hx]; exact hB x hx)
  have hF0 : ∀ i, ∫ x, T.cut f (piS x) i ∂T.toLib.mu = 0 := fun i => by
    rw [← integral_mu (aestronglyMeasurable_coord hcm.aestronglyMeasurable i)]
    have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hint
    rw [← integral_congr_ae cut_ae_eq, hf0, map_zero] at h1
    exact h1
  have hcov : T.covariance f = T.toLib.covM fun x => T.cut f (piS x) := by
    rw [covariance_congr hT cut_ae_eq, covariance_eq hT hcm.aestronglyMeasurable]
  obtain ⟨C, hC, θ, hθ, hθ1, hcorr⟩ := T.toLib.clt_corr hT' hmix' (α := α) hα hα1 hF hF0
  obtain ⟨hS, hclt⟩ := T.toLib.clt hT' hmix' (α := α) hα hα1 hF hF0
  rw [hcov]
  refine ⟨fun i j => ?_, hS, fun ν _ hν => ?_⟩
  · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hθ.le hθ1).mul_left C) fun k => ?_
    rw [corr_congr hT cut_ae_eq, integral_corr hT hcm.aestronglyMeasurable]
    exact hcorr i j k
  · have : IsProbabilityMeasure (ν.map secS) := inferInstance
    refine (tendstoInDistribution_of_map measurable_secS (hclt _ (map_secS_ac hν))).congr (fun n => ?_)
      (ae_eq_refl _)
    have h1 : ∀ᵐ x ∂T.mu, ∀ k, f (T.billiardMap^[k] x) = T.cut f (T.billiardMap^[k] x) :=
      ae_all_iff.2 fun k => ae_eq_iterate hT cut_ae_eq k
    filter_upwards [hν.ae_le h1] with x hx
    simp only [← iterate_billiardMap_piS, piS_secS, hx]

/-- **The periodic Lorentz gas** (paper, `thm:lorentz`): `q(t)/√t` converges in law to `𝒩(0, D)`, for every
initial law `ν` absolutely continuous with respect to the Liouville measure. -/
theorem lorentz_gas (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    T.diffusion.PosSemidef ∧
    ∀ (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν], ν ≪ T.liouville →
      TendstoInDistribution (fun (t : ℝ) x => (√t)⁻¹ • T.position t x) atTop id (fun _ => ν)
        (ProbabilityTheory.multivariateGaussian 0 T.diffusion) := by
  have hT' := finiteHorizon_toLib hT
  obtain ⟨hS, h⟩ := T.toLib.lorentz_clt hT' (mixing_toLib hmix)
  rw [← diffusion_eq hT] at hS h
  refine ⟨hS, fun ν _ hν => ?_⟩
  have hν' := hν.trans liouville_ac
  have key := h ν hν'
  refine TendstoInDistribution.congr (fun t => ?_) (ae_eq_refl _) key
  have hO : ∀ᵐ x ∂ν, x ∈ T.toLib.Omega := hν'.ae_le Billiard3D.Table.ae_liouville_Omega
  filter_upwards [hO] with x hx
  rcases le_or_gt t 0 with ht | ht
  · simp [Real.sqrt_eq_zero_of_nonpos ht]
  · rw [position_eq hT' hx.2.1 ht.le]

/-- **The limit is not degenerate** (paper, `cor:lorentz-D`): if all the tables with finite horizon are mixing,
the diffusion matrix is positive definite for all of them. -/
theorem diffusion_posDef (hmix : ∀ T : Table, T.FiniteHorizon → T.Mixing) (hT : T.FiniteHorizon) :
    T.diffusion.PosDef := by
  have h : ∀ T' : Billiard3D.Table, T'.FiniteHorizon → T'.Mixing := fun T' hT' => by
    have := mixing_toLib (hmix (ofLib T') (finiteHorizon_ofLib hT'))
    rwa [toLib_ofLib] at this
  rw [diffusion_eq hT]
  exact Billiard3D.Table.diffusion_posDef_of_forall_mixing h _ (finiteHorizon_toLib hT)

end Table

end SinaiBilliard
