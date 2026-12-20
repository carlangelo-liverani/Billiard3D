module

public import Billiard3D.CLT.CLTFlat
public import Billiard3D.CLT.Setup

/-!
# The Central Limit Theorem for the billiard map (Paper `thm:CLT`)

* `Table.foldMeasure`: the image of a measure on the lift, when every obstacle is translated to the
  cell `0`. It is `≪ μ` if the measure is `≪ T.liftMeasure` (`Table.foldMeasure_ac`), and the
  integrals of the periodic functions do not change (`Table.integral_foldMeasure`);
* `Table.DynHolderM.flat`: adapted Hölder functions on `𝓜` give such functions on `Σ_♭`;
* `Table.Setup.clt_cls`: the Central Limit Theorem on `Σ_♭`, for the measures of the classes `𝒰_r`;
* `Table.corr_decay_M`, `Table.clt`, `Table.clt_corr`: the theorems on `𝓜`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-! ## Folding on one cell -/

section Fold

variable (T : Table)

open Classical in
/-- The translation of the state `x` of the obstacle `(i,v)` to the obstacle `(i,0)`. -/
def cellFold (x : E3 × E3) : E3 × E3 :=
  if h : ∃ a : Fin T.k × (Fin 3 → ℤ), x ∈ T.onO a then tshift (-h.choose.2) x else x

/-- The image of `ν` under the translation of every obstacle to the cell `0`. -/
def foldMeasure (ν : Measure (E3 × E3)) : Measure (E3 × E3) := ν.map T.cellFold

variable {T}

lemma measurable_tshift (v : Fin 3 → ℤ) : Measurable (tshift v) := by unfold tshift; fun_prop

lemma cellFold_eq {a : Fin T.k × (Fin 3 → ℤ)} {x : E3 × E3} (hx : x ∈ T.onO a) :
    T.cellFold x = tshift (-a.2) x := by
  have h : ∃ a : Fin T.k × (Fin 3 → ℤ), x ∈ T.onO a := ⟨a, hx⟩
  rw [cellFold, dite_eq_left h, onO_unique h.choose_spec hx]

lemma measurable_cellFold : Measurable T.cellFold := by
  refine measurable_of_pieces (N := T.onO) (g := fun a => tshift (-a.2)) (f₀ := id)
    measurableSet_onO (fun a => measurable_tshift _) measurable_id (fun a x hx => cellFold_eq hx)
    fun x hx => ?_
  have h : ¬ ∃ a : Fin T.k × (Fin 3 → ℤ), x ∈ T.onO a := fun ⟨a, ha⟩ => hx a ha
  rw [cellFold, dite_eq_right h]; rfl

/-- A periodic function does not see the folding. -/
lemma apply_cellFold {G : Type*} {F : E3 × E3 → G} (hF : ∀ v x, F (tshift v x) = F x)
    (x : E3 × E3) : F (T.cellFold x) = F x := by
  unfold cellFold
  split_ifs
  · exact hF _ _
  · rfl

lemma isProbabilityMeasure_foldMeasure (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (T.foldMeasure ν) := by
  unfold foldMeasure; infer_instance

/-- The fold of a measure `≪ ⟪p,n⟫ dA dω` on the lift is `≪ μ`. -/
theorem foldMeasure_ac {ν : Measure (E3 × E3)} (hν : ν ≪ T.liftMeasure) :
    T.foldMeasure ν ≪ T.mu := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [foldMeasure, Measure.map_apply measurable_cellFold hA]
  refine hν ?_
  have h1 : T.cellMeasure A = 0 := by
    rw [mu, smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (ENNReal.inv_ne_zero.2 cell_lt_top.ne)
  rw [cellMeasure, Measure.sum_apply _ hA, tsum_eq_zero_iff] at h1
  rw [liftMeasure, Measure.sum_apply _ (measurable_cellFold hA), tsum_eq_zero_iff]
  rintro ⟨i, v⟩
  have hm : Measurable (A.indicator (1 : E3 × E3 → ℝ≥0∞)) := measurable_one.indicator hA
  have h2 := lintegral_tshift_out (T := T) hm i v (-v)
  rw [add_neg_cancel, lintegral_indicator_one hA, h1 i] at h2
  rw [← lintegral_indicator_one (measurable_cellFold hA), ← h2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_outO (T := T) (i, v)] with x hx
  have hx' : x ∈ T.onO (i, v) := hx.2
  show A.indicator 1 (T.cellFold x) = _
  rw [cellFold_eq hx']

/-- The integral of a periodic function does not change with the folding. -/
theorem integral_foldMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (ν : Measure (E3 × E3))
    {F : E3 × E3 → G} (hF : Measurable F) (hper : ∀ v x, F (tshift v x) = F x) :
    ∫ x, F x ∂(T.foldMeasure ν) = ∫ x, F x ∂ν := by
  rw [foldMeasure, integral_map measurable_cellFold.aemeasurable hF.aestronglyMeasurable]
  simp only [apply_cellFold hper]

/-- The measure of a periodic set does not change with the folding. -/
theorem foldMeasure_apply (ν : Measure (E3 × E3)) {A : Set (E3 × E3)} (hA : MeasurableSet A)
    (hper : IsPeriodic A) : T.foldMeasure ν A = ν A := by
  rw [foldMeasure, Measure.map_apply measurable_cellFold hA]
  congr 1
  ext x
  exact iff_of_eq (apply_cellFold (F := (· ∈ A)) (fun v x => propext (hper v x)) x)

/-- `ν(A_n) → 0` if `μ(A_n) → 0` and `ν ≪ μ`. -/
lemma tendsto_measure_of_ac {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (h : ν ≪ μ) {A : ℕ → Set Ω}
    (hA : Tendsto (fun n => μ (A n)) atTop (𝓝 0)) : Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
  have h1 : ∫⁻ x, ν.rnDeriv μ x ∂μ ≠ ∞ := (Measure.lintegral_rnDeriv_lt_top ν μ).ne
  refine (tendsto_setLIntegral_zero h1 hA).congr fun n => ?_
  rw [← withDensity_apply', Measure.withDensity_rnDeriv_eq _ _ h]

/-- If `ν ≪ ⟪p,n⟫ dA dω` on the lift and `A_n` are periodic sets with `μ(A_n) → 0`, then
`ν(A_n) → 0`. -/
theorem tendsto_measure_periodic (hT : T.FiniteHorizon) {ν : Measure (E3 × E3)}
    [IsProbabilityMeasure ν] (hν : ν ≪ T.liftMeasure) {A : ℕ → Set (E3 × E3)}
    (hA : ∀ n, MeasurableSet (A n)) (hper : ∀ n, IsPeriodic (A n))
    (h : Tendsto (fun n => T.mu (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
  have := isProbabilityMeasure_mu hT
  have := isProbabilityMeasure_foldMeasure (T := T) ν
  exact (tendsto_measure_of_ac (foldMeasure_ac hν) h).congr fun n =>
    foldMeasure_apply ν (hA n) (hper n)

end Fold

/-! ## From `𝓜` to `Σ_♭` -/

section Flat

variable {T : Table} {P : Params}

/-- `flow0 s` as a measurable equivalence. -/
private def flowEquiv (s : ℝ) : (E3 × E3) ≃ᵐ (E3 × E3) where
  toFun := flow0 s
  invFun := flow0 (-s)
  left_inv := flow0_neg_flow0
  right_inv := fun x => by rw [flow0_flow0, neg_add_cancel, flow0_zero']
  measurable_toFun := (continuous_flow0 _).measurable
  measurable_invFun := (continuous_flow0 _).measurable

lemma integral_map_flow0 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : ℝ)
    (ν : Measure (E3 × E3)) (u : E3 × E3 → G) :
    ∫ x, u x ∂(ν.map (flow0 s)) = ∫ x, u (flow0 s x) ∂ν :=
  (flowEquiv s).measurableEmbedding.integral_map u

/-- `flow0 (-s)` is Lipschitz. -/
private lemma norm_flow0_sub_le {s : ℝ} (hs : 0 ≤ s) (x y : E3 × E3) :
    ‖flow0 (-s) x - flow0 (-s) y‖ ≤ (1 + s) * ‖x - y‖ := by
  have a1 := norm_fst_le (x - y)
  have a2 := norm_snd_le (x - y)
  have e : (flow0 (-s) x - flow0 (-s) y).1 = (x - y).1 - s • (x - y).2 := by
    simp only [flow0, Prod.fst_sub, Prod.snd_sub]; module
  refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
  · rw [e, add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add a1 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left a2 hs
  · exact a2.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))

/-- An adapted Hölder function on `𝓜`, carried to `Σ_♭`. -/
theorem DynHolderM.flat (hT : T.Adm P) {α F : ℝ} {f : E3 × E3 → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hf : T.DynHolderM α F f) :
    T.DynHolder P.sf α (F * (1 + P.sf)) fun x => f (flow0 (-P.sf) x) := by
  have hg := hT.const.sep
  have hs := P.sf_lt_τmin
  have hs0 := P.sf_pos
  have hK1 : 1 ≤ 1 + P.sf := by linarith
  refine ⟨hf.meas.comp (continuous_flow0 _).measurable,
    fun v x => by rw [flow0_tshift, hf.periodic], fun x hx => ?_, ?_⟩
  · have h1 := hf.bdd _ ((hg.mem_sigma_iff hs).1 hx)
    exact h1.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h1) hK1)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨i, v, h1, h2⟩
    rw [isCol_tau1_flow0 hs0.le (hT.not_colBy hx hs) (hT.hasCol hx)] at h1
    rw [isCol_tau1_flow0 hs0.le (hT.not_colBy hy hs) (hT.hasCol hy)] at h2
    have hF0 : 0 ≤ F := (abs_nonneg _).trans (hf.bdd _ (MPos_subset_M hx))
    have h3 := norm_flow0_sub_le hs0.le (flow0 P.sf x) (flow0 P.sf y)
    rw [flow0_neg_flow0, flow0_neg_flow0] at h3 ⊢
    refine (hf.holder x hx y hy ⟨i, v, h1, h2⟩).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hF0
    refine (Real.rpow_le_rpow (norm_nonneg _) h3 hα).trans ?_
    rw [Real.mul_rpow (by linarith) (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    exact (Real.rpow_le_rpow_of_exponent_le hK1 hα1).trans_eq (Real.rpow_one _)

/-- Integrals with respect to `μ^♭` of functions of the orbit. -/
lemma integral_flat (hT : T.Adm P) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : (ℕ → E3 × E3) → G) :
    ∫ x, u (fun n => flow0 (-P.sf) ((T.Fb P.sf)^[n] x)) ∂(T.muFlat P.sf) =
      ∫ x, u (fun n => T.F^[n] x) ∂T.mu := by
  rw [muFlat_eq hT.const.sep P.sf_lt_τmin, integral_map_flow0]
  refine integral_congr_ae (ae_mu.mono fun x hx => ?_)
  simp only [hT.iterate_Fb hx, flow0_neg_flow0]

end Flat

/-! ## The covariance and the characteristic functions on `Σ_♭` -/

section Cov

variable (T : Table)

/-- The covariance `Σ_f = ∫ f⊗f dμ^♭ + ∑_{k ≥ 1} ∫ (f⊗f∘𝓕_♭^k + f∘𝓕_♭^k⊗f) dμ^♭`, on `Σ_♭`. -/
def covFlat {d : ℕ} (s : ℝ) (f : E3 × E3 → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ x, f x i * f x j ∂(T.muFlat s) +
    ∑' k : ℕ, (∫ x, f x i * f ((T.Fb s)^[k + 1] x) j ∂(T.muFlat s) +
      ∫ x, f ((T.Fb s)^[k + 1] x) i * f x j ∂(T.muFlat s))

variable {T} {P : Params} {w : WParams} {k₀ Nc d : ℕ} {C₀ B α F : ℝ}
  {f : E3 × E3 → EuclideanSpace ℝ (Fin d)}

lemma covFlat_eq_covM (hT : T.Adm P) (f : E3 × E3 → EuclideanSpace ℝ (Fin d)) :
    T.covFlat P.sf (fun x => f (flow0 (-P.sf) x)) = T.covM f := by
  ext i j
  have h0 := integral_flat hT fun o => f (o 0) i * f (o 0) j
  have h1 := fun k : ℕ => integral_flat hT fun o => f (o 0) i * f (o (k + 1)) j
  have h2 := fun k : ℕ => integral_flat hT fun o => f (o (k + 1)) i * f (o 0) j
  simp only [Function.iterate_zero, id_eq] at h0 h1 h2
  simp only [covFlat, covM, Matrix.of_apply, h0, h1, h2]

/-- Linear combinations of the components. -/
private lemma dynHolderOn_comb {S S₀ : Set (E3 × E3)}
    (hf : ∀ i, T.DynHolderOn S S₀ α F fun x => f x i) (ξ : Fin d → ℝ) :
    T.DynHolderOn S S₀ α ((∑ i, |ξ i|) * F) fun x => ∑ i, ξ i * f x i := by
  refine ⟨Finset.measurable_sum _ fun i _ => (hf i).meas.const_mul _,
    fun v x => Finset.sum_congr rfl fun i _ => by rw [(hf i).periodic], fun x hx => ?_,
    fun x hx y hy hxy => ?_⟩
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hf i).bdd x hx) (abs_nonneg _)
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hf i).holder x hx y hy hxy) (abs_nonneg _)

/-- The products in the correlations are integrable. -/
private lemma integrable_corr (hT : T.Adm P) {g h : E3 × E3 → ℝ} {G H : ℝ}
    (hg : T.DynHolder P.sf α G g) (hh : T.DynHolder P.sf α H h) (n : ℕ) :
    Integrable (fun x => g x * h ((T.Fb P.sf)^[n] x)) (T.muFlat P.sf) := by
  have hsep := hT.const.sep
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have := isProbabilityMeasure_muFlat (T := T) hsep hs hT.const.finiteHorizon
  refine Integrable.of_bound (hg.meas.aemeasurable.mul
    (hh.meas.comp_aemeasurable (hT.iterate_Fb_ae hae n).1)).aestronglyMeasurable (G * H)
    (hae.mono fun x hx => ?_)
  have h1 := hg.bdd x hx
  have h2 := hh.bdd _ (Fb_iterate_mem hT.const.finiteHorizon hsep P.sf_pos hs hx n)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

private lemma integrable_comp (hT : T.Adm P) {g : E3 × E3 → ℝ} {G : ℝ}
    (hg : T.DynHolder P.sf α G g) : Integrable g (T.muFlat P.sf) := by
  have hae := ae_muFlat_sigma (T := T) hT.const.sep P.sf_lt_τmin
  have := isProbabilityMeasure_muFlat (T := T) hT.const.sep P.sf_lt_τmin hT.const.finiteHorizon
  exact Integrable.of_bound hg.meas.aestronglyMeasurable G (hae.mono fun x hx => hg.bdd x hx)

private lemma integral_comb (hT : T.Adm P) (hf : ∀ i, T.DynHolder P.sf α F fun x => f x i)
    (hf0 : ∀ i, ∫ x, f x i ∂(T.muFlat P.sf) = 0) (ξ : Fin d → ℝ) :
    ∫ x, ∑ i, ξ i * f x i ∂(T.muFlat P.sf) = 0 := by
  rw [integral_finsetSum _ fun i _ => (integrable_comp hT (hf i)).const_mul _]
  simp only [integral_const_mul, hf0, mul_zero, Finset.sum_const_zero]

/-- `σ²(⟪ξ,f⟫) = ⟪ξ, Σ_f ξ⟫`. -/
private lemma sigma2_comb (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolder P.sf α F fun x => f x i)
    (hf0 : ∀ i, ∫ x, f x i ∂(T.muFlat P.sf) = 0) (ξ : Fin d → ℝ) :
    T.sigma2 P.sf (fun x => ∑ i, ξ i * f x i) = ξ ⬝ᵥ (T.covFlat P.sf f).mulVec ξ := by
  have hα0 : 0 < α := P.γ_pos.trans_le hα
  obtain ⟨m, hm⟩ : ∃ m : Fin d → Fin d → ℕ → ℝ, m = fun i j n =>
    ∫ x, f x i * f ((T.Fb P.sf)^[n] x) j ∂(T.muFlat P.sf) := ⟨_, rfl⟩
  have hsum : ∀ i j, Summable fun n => m i j (n + 1) := fun i j => by
    obtain ⟨C, hC, θ, hθ, hθ1, hb⟩ := h.cov_decay hα hα1 (hf i) hα0 hα1 (hf j) (hf0 j)
    refine (Summable.of_norm_bounded (g := fun n => C * θ ^ n)
      ((summable_geometric_of_lt_one hθ.le hθ1).mul_left C) fun n => ?_).comp_injective
      (add_left_injective 1)
    rw [hm]; exact hb n
  have hc : ∀ n, T.corr P.sf (fun x => ∑ i, ξ i * f x i) n = ∑ i, ∑ j, ξ i * ξ j * m i j n := by
    intro n
    have e : ∀ x, (∑ i, ξ i * f x i) * ∑ j, ξ j * f ((T.Fb P.sf)^[n] x) j =
        ∑ i, ∑ j, ξ i * ξ j * (f x i * f ((T.Fb P.sf)^[n] x) j) := fun x => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hi : ∀ i j, Integrable (fun x => ξ i * ξ j * (f x i * f ((T.Fb P.sf)^[n] x) j))
        (T.muFlat P.sf) := fun i j => (integrable_corr h.adm (hf i) (hf j) n).const_mul _
    simp only [corr, e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hm]
  have hcov : ∀ i j, T.covFlat P.sf f i j =
      m i j 0 + (∑' n, m i j (n + 1) + ∑' n, m j i (n + 1)) := fun i j => by
    rw [← (hsum i j).tsum_add (hsum j i), hm]
    simp only [covFlat, Matrix.of_apply, Function.iterate_zero, id_eq]
    congr 1
    refine tsum_congr fun n => ?_
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have ht : ∑' n, T.corr P.sf (fun x => ∑ i, ξ i * f x i) (n + 1) =
      ∑ i, ∑ j, ξ i * ξ j * ∑' n, m i j (n + 1) := by
    simp only [hc]
    rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hsum i j).mul_left _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => (hsum i j).mul_left _]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have hswap : ∑ i, ∑ j, ξ i * ξ j * ∑' n, m j i (n + 1) =
      ∑ i, ∑ j, ξ i * ξ j * ∑' n, m i j (n + 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hr : ξ ⬝ᵥ (T.covFlat P.sf f).mulVec ξ = ∑ i, ∑ j, ξ i * ξ j * m i j 0 +
      (∑ i, ∑ j, ξ i * ξ j * ∑' n, m i j (n + 1) +
        ∑ i, ∑ j, ξ i * ξ j * ∑' n, m j i (n + 1)) := by
    simp only [dotProduct, Matrix.mulVec, hcov, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [sigma2, hc, ht, hr, hswap]; ring

/-- `Σ_f` is symmetric and positive semidefinite. -/
theorem Setup.covFlat_posSemidef (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolder P.sf α F fun x => f x i)
    (hf0 : ∀ i, ∫ x, f x i ∂(T.muFlat P.sf) = 0) : (T.covFlat P.sf f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ξ => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [covFlat, Matrix.of_apply, star_trivial]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    · refine tsum_congr fun n => ?_
      rw [add_comm]
      congr 1 <;> exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  · rw [star_trivial, ← sigma2_comb h hα hα1 hf hf0]
    exact (h.charFun_cls hα hα1 (dynHolderOn_comb hf ξ) (integral_comb h.adm hf hf0 ξ) 0).1

/-- The limit theorem from the limit of the characteristic functions of the sums of `⟪ξ, Y_j⟫`. -/
private lemma tendsto_gaussian {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ j, AEMeasurable (Y j) ν) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (h : ∀ ξ : Fin d → ℝ, Tendsto (fun n : ℕ =>
      ∫ x, expSum (fun j x => ∑ i, ξ i * Y j x i) (√n)⁻¹ n x ∂ν) atTop
        (𝓝 (Complex.exp (-(ξ ⬝ᵥ S.mulVec ξ : ℝ) / 2)))) :
    TendstoInDistribution (fun (n : ℕ) x => (√n)⁻¹ • ∑ k ∈ Finset.range n, Y k x) atTop
      id (fun _ => ν) (ProbabilityTheory.multivariateGaussian 0 S) := by
  have hX : ∀ n : ℕ, AEMeasurable (fun x => (√n)⁻¹ • ∑ k ∈ Finset.range n, Y k x) ν := fun n => by
    have h1 := Finset.aemeasurable_fun_sum (Finset.range n) fun k _ => hY k
    exact h1.const_smul (√n)⁻¹
  refine TendstoInDistribution.of_tendsto_charFun hX aemeasurable_id fun ξ => ?_
  rw [Measure.map_id, ProbabilityTheory.charFun_multivariateGaussian hS]
  have e : Complex.exp ((inner ℝ ξ (0 : EuclideanSpace ℝ (Fin d)) : ℝ) * Complex.I -
      ((ξ.ofLp ⬝ᵥ S.mulVec ξ.ofLp : ℝ) : ℂ) / 2) =
      Complex.exp (-(ξ.ofLp ⬝ᵥ S.mulVec ξ.ofLp : ℝ) / 2) := by
    rw [inner_zero_right]; congr 1; push_cast; ring
  rw [e]
  refine (h ξ.ofLp).congr fun n => ?_
  rw [charFun_apply, integral_map (hX n) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [expSum]
  rw [mul_comm Complex.I]
  congr 3
  rw [real_inner_smul_left, sum_inner]
  congr 1

private lemma measurable_vec (hf : ∀ i, Measurable fun x => f x i) : Measurable f :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_pi_iff.2 hf : Measurable fun x i => f x i)

end Cov

/-- **Paper `thm:CLT`**, on `Σ_♭`, for the measures of the classes `𝒰_r`. -/
theorem Setup.clt_cls {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}
    (h : T.Setup P w k₀ C₀ B Nc) {d : ℕ} {α F : ℝ} {f : E3 × E3 → EuclideanSpace ℝ (Fin d)}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : ∀ i, T.DynHolder P.sf α F fun x => f x i)
    (hf0 : ∀ i, ∫ x, f x i ∂(T.muFlat P.sf) = 0) (r : ℕ) (ν : Measure (E3 × E3))
    [IsProbabilityMeasure ν] (hν : ν ∈ T.cls P w B Nc r) :
    TendstoInDistribution
      (fun (n : ℕ) x => (√n)⁻¹ • ∑ k ∈ Finset.range n, f ((T.Fb P.sf)^[k] x)) atTop
      id (fun _ => ν) (ProbabilityTheory.multivariateGaussian 0 (T.covFlat P.sf f)) := by
  refine tendsto_gaussian (Y := fun k x => f ((T.Fb P.sf)^[k] x)) (fun k =>
    (measurable_vec fun i => (hf i).meas).comp_aemeasurable (h.adm.iterate_Fb_ae hν.2.1 k).1)
    (h.covFlat_posSemidef hα hα1 hf hf0) fun ξ => ?_
  rw [← sigma2_comb h hα hα1 hf hf0]
  exact (h.charFun_cls hα hα1 (dynHolderOn_comb hf ξ) (integral_comb h.adm hf hf0 ξ) r).2 ν hν

/-! ## The theorems on `𝓜` -/

/-- The parameters for the exponent `α`. -/
private lemma exists_setup_le (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {α : ℝ}
    (hα : 0 < α) : ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.γ ≤ α ∧ T.Setup P w k₀ C₀ B Nc := by
  obtain ⟨P, w, k₀, C₀, B, Nc, h1, h⟩ := exists_setup T hT hmix (γ := min α (1 / 4))
    (lt_min hα (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  exact ⟨P, w, k₀, C₀, B, Nc, h1 ▸ min_le_left _ _, h⟩

/-- Decay of correlations and bound of the variance, on `𝓜`. -/
theorem corr_decay_M (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {α F : ℝ}
    {f g : E3 × E3 → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hf : T.DynHolderM α F f)
    (hg : T.DynHolderM α F g) (hg0 : ∫ x, g x ∂T.mu = 0) :
    (∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n : ℕ, |∫ x, f x * g (T.F^[n] x) ∂T.mu| ≤ C * θ ^ n) ∧
      ∃ C ≥ 0, ∀ n : ℕ, ∫ x, (∑ j ∈ Finset.range n, g (T.F^[j] x)) ^ 2 ∂T.mu ≤ C * n := by
  obtain ⟨P, w, k₀, C₀, B, Nc, hγ, h⟩ := exists_setup_le T hT hmix hα
  have hf' := hf.flat h.adm hα.le hα1
  have hg' := hg.flat h.adm hα.le hα1
  have hg0' : ∫ x, g (flow0 (-P.sf) x) ∂(T.muFlat P.sf) = 0 :=
    (integral_flat h.adm fun o => g (o 0)).trans hg0
  constructor
  · obtain ⟨C, hC, θ, hθ, hθ1, hb⟩ := h.cov_decay hγ hα1 hf' hα hα1 hg' hg0'
    refine ⟨C, hC, θ, hθ, hθ1, fun n => ?_⟩
    have e := integral_flat h.adm fun o => f (o 0) * g (o n)
    simp only [Function.iterate_zero, id_eq] at e
    rw [← e]; exact hb n
  · obtain ⟨C, hC, hb⟩ := h.var_le hγ hα1 hg' hg0'
    refine ⟨C, hC, fun n => ?_⟩
    rw [← integral_flat h.adm fun o => (∑ j ∈ Finset.range n, g (o j)) ^ 2]
    exact hb n

/-- **Paper `thm:CLT`** The Central Limit Theorem for the billiard map. The initial law is any
probability measure absolutely continuous with respect to the invariant measure `⟪p,n⟫ dA dω` on the
lift; `T.mu` and the measures `≪ T.mu` are such. -/
theorem clt (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {d : ℕ} {α F : ℝ}
    {f : E3 × E3 → EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolderM α F fun x => f x i) (hf0 : ∀ i, ∫ x, f x i ∂T.mu = 0) :
    (T.covM f).PosSemidef ∧ ∀ (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν], ν ≪ T.liftMeasure →
      TendstoInDistribution (fun (n : ℕ) x => (√n)⁻¹ • ∑ k ∈ Finset.range n, f (T.F^[k] x)) atTop
        id (fun _ => ν) (ProbabilityTheory.multivariateGaussian 0 (T.covM f)) := by
  obtain ⟨P, w, k₀, C₀, B, Nc, hγ, h⟩ := exists_setup_le T hT hmix hα
  have hf' := fun i => (hf i).flat h.adm hα.le hα1
  have hf0' : ∀ i, ∫ x, f (flow0 (-P.sf) x) i ∂(T.muFlat P.sf) = 0 := fun i =>
    (integral_flat h.adm fun o => f (o 0) i).trans (hf0 i)
  have hS := h.covFlat_posSemidef (f := fun x => f (flow0 (-P.sf) x)) hγ hα1 hf' hf0'
  have hσ := sigma2_comb (f := fun x => f (flow0 (-P.sf) x)) h hγ hα1 hf' hf0'
  rw [covFlat_eq_covM h.adm] at hS hσ
  refine ⟨hS, fun ν _ hν => ?_⟩
  have hfm : Measurable f := measurable_vec fun i => (hf i).meas
  refine tendsto_gaussian (Y := fun k x => f (T.F^[k] x))
    (fun k => (hfm.comp (measurable_F.iterate k)).aemeasurable) hS fun ξ => ?_
  have hp := isProbabilityMeasure_foldMeasure (T := T) ν
  have hν0 := foldMeasure_ac hν
  have hae : ∀ᵐ x ∂(T.foldMeasure ν), x ∈ T.MPos := hν0.ae_le ae_mu
  have hν1 : (T.foldMeasure ν).map (flow0 P.sf) ≪ T.muFlat P.sf := by
    rw [muFlat_eq h.adm.const.sep P.sf_lt_τmin]
    exact hν0.map (continuous_flow0 _).measurable
  have key := h.charFun_ac hγ hα1 (dynHolderOn_comb (f := fun x => f (flow0 (-P.sf) x)) hf' ξ)
    (integral_comb (f := fun x => f (flow0 (-P.sf) x)) h.adm hf' hf0' ξ) _ hν1
  rw [hσ] at key
  refine key.congr fun n => ?_
  rw [integral_map_flow0, ← integral_foldMeasure ν (F := expSum
    (fun j x => ∑ i, ξ i * f (T.F^[j] x) i) (√n)⁻¹ n)]
  · refine integral_congr_ae (hae.mono fun x hx => ?_)
    simp only [expSum, h.adm.iterate_Fb hx, flow0_neg_flow0]
  · have h1 : Measurable fun x => (√n)⁻¹ * ∑ j ∈ Finset.range n, ∑ i, ξ i * f (T.F^[j] x) i :=
      (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
        ((hf i).meas.comp (measurable_F.iterate j)).const_mul _).const_mul _
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).const_mul _)
  · intro v x
    simp only [expSum, iterate_F_tshift, fun i y => (hf i).periodic v y]

/-- Exponential bounds for finitely many sequences, with the same constants. -/
private lemma exists_uniform_rate {ι : Type*} [Fintype ι] {u : ι → ℕ → ℝ}
    (h : ∀ a, ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n, |u a n| ≤ C * θ ^ n) :
    ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a n, |u a n| ≤ C * θ ^ n := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, le_rfl, 1 / 2, by norm_num, by norm_num, fun a => isEmptyElim a⟩
  choose C hC θ hθ hθ1 hb using h
  obtain ⟨a₀, h0⟩ := Finite.exists_max θ
  refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a, θ a₀, hθ a₀, hθ1 a₀, fun a n => ?_⟩
  exact (hb a n).trans (mul_le_mul (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a))
    (pow_le_pow_left₀ (hθ a).le (h0 a) n) (pow_nonneg (hθ a).le n)
    (Finset.sum_nonneg fun a _ => hC a))

/-- **Paper `thm:CLT`** The terms of the series of `Σ_f` decay exponentially fast. -/
theorem clt_corr (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {d : ℕ} {α F : ℝ}
    {f : E3 × E3 → EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolderM α F fun x => f x i) (hf0 : ∀ i, ∫ x, f x i ∂T.mu = 0) :
    ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ i j (k : ℕ),
      |∫ x, f x i * f (T.F^[k] x) j ∂T.mu| ≤ C * θ ^ k := by
  obtain ⟨C, hC, θ, hθ, hθ1, hb⟩ := exists_uniform_rate (ι := Fin d × Fin d)
    (u := fun a k => ∫ x, f x a.1 * f (T.F^[k] x) a.2 ∂T.mu) fun a =>
      (corr_decay_M T hT hmix hα hα1 (hf a.1) (hf a.2) (hf0 a.2)).1
  exact ⟨C, hC, θ, hθ, hθ1, fun i j => hb (i, j)⟩

end Table

end Billiard3D
