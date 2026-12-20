module

public import Billiard3D.Statement.Measure
public import Billiard3D.Equidistribution.EquiMix

/-!
# The definitions on the torus and those on the lift: the observables

* `Table.holderOn_piS`: a Hölder function on `𝓜 ⊂ 𝕋³ × ℝ³`, read on the lift, is Hölder with constant its norm;
* `Table.covariance_eq`: the covariance;
* `Table.dynHolder_piS`: Hölder functions are adapted Hölder;
* `tendstoInDistribution_of_map`: convergence in law, for the image of the initial law.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace SinaiBilliard

open Billiard3D (lattice lattice_apply tshift)

/-- Convergence in law for the initial law `φ_* ν` is convergence in law of the composition with `φ`. -/
lemma tendstoInDistribution_of_map {Ω₁ Ω₂ Ω' ι E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {l : Filter ι} {ν : Measure Ω₁} [IsProbabilityMeasure ν] {φ : Ω₁ → Ω₂}
    (hφ : Measurable φ) [IsProbabilityMeasure (ν.map φ)] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ι → Ω₂ → E} {Z : Ω' → E} (h : TendstoInDistribution X l Z (fun _ => ν.map φ) μ') :
    TendstoInDistribution (fun n x => X n (φ x)) l Z (fun _ => ν) μ' := by
  have hX : ∀ i, AEMeasurable (fun x => X i (φ x)) ν := fun i =>
    (h.forall_aemeasurable i).comp_measurable hφ
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX h.aemeasurable_limit]
  intro f
  refine ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h f).congr fun i => ?_
  exact integral_map hφ.aemeasurable
    (f.continuous.measurable.comp_aemeasurable (h.forall_aemeasurable i)).aestronglyMeasurable

namespace Table

variable {T : Table}

/-! ## Hölder functions on `𝓜` -/

section Holder

variable {G : Type*} [NormedAddCommGroup G] {α : ℝ≥0} {f : State → G}

lemma norm_sub_le_holder (hf : MemHolder α (T.collisionSpace.domRestrict f)) {x y : State}
    (hx : x ∈ T.collisionSpace) (hy : y ∈ T.collisionSpace) :
    ‖f x - f y‖ ≤ nnHolderNorm α (T.collisionSpace.domRestrict f) * dist x y ^ (α : ℝ) := by
  rw [← dist_eq_norm]
  exact hf.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩

lemma exists_bound (hf : MemHolder α (T.collisionSpace.domRestrict f)) :
    ∃ B, ∀ x ∈ T.collisionSpace, ‖f x‖ ≤ B := by
  rcases T.collisionSpace.eq_empty_or_nonempty with h | ⟨x₀, h₀⟩
  · exact ⟨0, fun x hx => by rw [h] at hx; exact hx.elim⟩
  have hb : Bornology.IsBounded T.collisionSpace :=
    ((isCompact_univ (X := Torus)).isBounded.prod (Metric.isBounded_closedBall (x := (0 : E3)) (r := 1))).subset
      fun x hx => ⟨mem_univ _, by rw [mem_closedBall_zero_iff]; exact hx.1.le⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
  refine ⟨‖f x₀‖ + nnHolderNorm α (T.collisionSpace.domRestrict f) * R ^ (α : ℝ), fun x hx => ?_⟩
  have h1 := norm_sub_le_holder hf hx h₀
  have h2 : dist x x₀ ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (hR hx h₀) α.coe_nonneg
  have h3 := mul_le_mul_of_nonneg_left h2 (nnHolderNorm α (T.collisionSpace.domRestrict f)).coe_nonneg
  have h4 := norm_le_norm_add_norm_sub' (f x) (f x₀)
  linarith

lemma continuousOn_of_memHolder (hα : 0 < α) (hf : MemHolder α (T.collisionSpace.domRestrict f)) :
    ContinuousOn f T.collisionSpace :=
  continuousOn_iff_continuous_domRestrict.2 (hf.holderWith.continuous hα)

lemma restrict_mu : T.mu.restrict T.collisionSpace = T.mu :=
  Measure.restrict_eq_self_of_ae_mem ae_mem_collisionSpace

lemma aestronglyMeasurable_of_memHolder [SecondCountableTopology G] (hα : 0 < α)
    (hf : MemHolder α (T.collisionSpace.domRestrict f)) : AEStronglyMeasurable f T.mu := by
  rw [← restrict_mu]
  exact (continuousOn_of_memHolder hα hf).aestronglyMeasurable measurableSet_collisionSpace

end Holder

theorem holderOn_piS {α : ℝ≥0} {f : State → ℝ} (hf : MemHolder α (T.collisionSpace.domRestrict f)) :
    Billiard3D.HolderOn T.toLib.M α (T.holderNorm α f) (fun x => f (piS x)) where
  periodic v x := by rw [piS_tshift]
  bound x hx := by
    obtain ⟨B, hB⟩ := exists_bound hf
    refine le_trans ?_ (le_max_left _ _)
    exact le_ciSup (f := fun x : T.collisionSpace => |f x|) ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y y.2⟩
      ⟨piS x, piS_mem_collisionSpace.2 hx⟩
  holder x hx y hy := by
    refine (norm_sub_le_holder hf (piS_mem_collisionSpace.2 hx) (piS_mem_collisionSpace.2 hy)).trans ?_
    exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow dist_nonneg (dist_piS_le x y) α.coe_nonneg) (by positivity)
      ((NNReal.coe_nonneg _).trans (le_max_right _ _))

/-! ## The covariance -/

section Covariance

variable {d : ℕ} {f g : State → EuclideanSpace ℝ (Fin d)}

lemma aestronglyMeasurable_iterate (hT : T.FiniteHorizon) (hf : AEStronglyMeasurable f T.mu) (k : ℕ) :
    AEStronglyMeasurable (fun x => f (T.billiardMap^[k] x)) T.mu :=
  hf.comp_measurePreserving ((measurePreserving_billiardMap hT).iterate k)

lemma aestronglyMeasurable_coord (hf : AEStronglyMeasurable f T.mu) (i : Fin d) :
    AEStronglyMeasurable (fun x => f x i) T.mu :=
  (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) => v i).comp_aestronglyMeasurable hf

/-- The correlations. -/
lemma integral_corr (hT : T.FiniteHorizon) (hf : AEStronglyMeasurable f T.mu) (i j : Fin d) (k : ℕ) :
    ∫ x, f x i * f (T.billiardMap^[k] x) j ∂T.mu =
      ∫ x, f (piS x) i * f (piS (T.toLib.F^[k] x)) j ∂T.toLib.mu := by
  refine (integral_mu ((aestronglyMeasurable_coord hf i).mul
    (aestronglyMeasurable_coord (aestronglyMeasurable_iterate hT hf k) j))).trans ?_
  simp only [Pi.mul_apply, iterate_billiardMap_piS]

theorem covariance_eq (hT : T.FiniteHorizon) (hf : AEStronglyMeasurable f T.mu) :
    T.covariance f = T.toLib.covM fun x => f (piS x) := by
  ext i j
  simp only [covariance, Billiard3D.Table.covM, Matrix.of_apply]
  congr 1
  · exact integral_corr hT hf i j 0
  · refine tsum_congr fun k => ?_
    rw [integral_corr hT hf i j (k + 1)]
    simp_rw [mul_comm (f (T.billiardMap^[k + 1] _) i)]
    rw [integral_corr hT hf j i (k + 1)]
    simp_rw [mul_comm (f (piS _) j) (f (piS (T.toLib.F^[k + 1] _)) i)]

lemma ae_eq_iterate (hT : T.FiniteHorizon) (h : f =ᵐ[T.mu] g) (k : ℕ) :
    ∀ᵐ x ∂T.mu, f (T.billiardMap^[k] x) = g (T.billiardMap^[k] x) :=
  ((measurePreserving_billiardMap hT).iterate k).quasiMeasurePreserving.ae h

lemma corr_congr (hT : T.FiniteHorizon) (h : f =ᵐ[T.mu] g) (i j : Fin d) (k : ℕ) :
    ∫ x, f x i * f (T.billiardMap^[k] x) j ∂T.mu = ∫ x, g x i * g (T.billiardMap^[k] x) j ∂T.mu := by
  refine integral_congr_ae ?_
  filter_upwards [h, ae_eq_iterate hT h k] with x h1 h2
  rw [h1, h2]

lemma covariance_congr (hT : T.FiniteHorizon) (h : f =ᵐ[T.mu] g) : T.covariance f = T.covariance g := by
  ext i j
  simp only [covariance, Matrix.of_apply]
  congr 1
  · exact corr_congr hT h i j 0
  · refine tsum_congr fun k => congrArg₂ _ (corr_congr hT h i j (k + 1)) ?_
    simp_rw [mul_comm _ (f _ j), mul_comm _ (g _ j)]
    exact corr_congr hT h j i (k + 1)

end Covariance

/-! ## Hölder functions are adapted Hölder -/

/-- `f` on `𝓜`, zero elsewhere. -/
def cut {d : ℕ} (T : Table) (f : State → EuclideanSpace ℝ (Fin d)) : State → EuclideanSpace ℝ (Fin d) :=
  T.collisionSpace.indicator f

variable {d : ℕ} {α : ℝ≥0} {f : State → EuclideanSpace ℝ (Fin d)}

lemma cut_eq {x : State} (hx : x ∈ T.collisionSpace) : T.cut f x = f x := indicator_of_mem hx _

lemma cut_ae_eq : f =ᵐ[T.mu] T.cut f := ae_mem_collisionSpace.mono fun _ hx => (cut_eq hx).symm

lemma measurable_cut (hα : 0 < α) (hf : MemHolder α (T.collisionSpace.domRestrict f)) :
    Measurable (T.cut f) := by
  classical
  have := (continuousOn_of_memHolder hα hf).measurable_piecewise
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin d)))) measurableSet_collisionSpace
  rw [cut, ← piecewise_eq_indicator]
  exact this

theorem dynHolder_piS (hα : 0 < α) (hf : MemHolder α (T.collisionSpace.domRestrict f)) :
    ∃ F, ∀ i, T.toLib.DynHolderM α F fun x => T.cut f (piS x) i := by
  obtain ⟨B, hB⟩ := exists_bound hf
  refine ⟨max B (nnHolderNorm α (T.collisionSpace.domRestrict f)), fun i => ?_⟩
  refine ⟨(by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin d) => v i).comp
    ((measurable_cut hα hf).comp measurable_piS), fun v x => by rw [piS_tshift], fun x hx => ?_,
    fun x hx y hy _ => ?_⟩
  · have h := piS_mem_collisionSpace.2 hx
    rw [cut_eq h]
    exact ((PiLp.norm_apply_le (f (piS x)) i).trans (hB _ h)).trans (le_max_left _ _)
  · have hx' := piS_mem_collisionSpace.2 (Billiard3D.Table.MPos_subset_M hx)
    have hy' := piS_mem_collisionSpace.2 (Billiard3D.Table.MPos_subset_M hy)
    rw [cut_eq hx', cut_eq hy']
    refine ((PiLp.norm_apply_le (f (piS x) - f (piS y)) i).trans (norm_sub_le_holder hf hx' hy')).trans ?_
    exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow dist_nonneg (dist_piS_le x y) α.coe_nonneg) (by positivity)
      ((NNReal.coe_nonneg _).trans (le_max_right _ _))

end Table

end SinaiBilliard
