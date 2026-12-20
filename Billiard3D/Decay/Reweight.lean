module

public import Billiard3D.Coupling.FirstDefs
public import Billiard3D.Coupling.GrowChain
public import Billiard3D.FirstEncounter.FirstMass
public import Mathlib

/-!
# Pairs whose density is multiplied by a function (proof of Paper `lem:regular`)

* `StdPair.rew ℓ d`: the pair with the graph of `ℓ` and the density `m_ℓ⁻¹ d ρ`, `m_ℓ = ∫ d ρ`;
* `IsPair.rew`: it is a pair, if its density is standard (children do not depend on the densities);
* `bdry_rew_le`: `𝔓(ℓ_d) ≤ m_ℓ⁻¹ 𝔓(ℓ)`, for `d ≤ 1`;
* `Evolution.push`: the image under `𝓕_♭^n` of `∑ p_i d_i μ^♭_{ℓ_i}`, on the descendants.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `g_*((f ∘ g) μ) = f g_*μ`. -/
lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {g : α → β} (hg : AEMeasurable g μ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    Measure.map g (μ.withDensity fun x => f (g x)) = (Measure.map g μ).withDensity f := by
  have h1 : g =ᵐ[μ] hg.mk g := hg.ae_eq_mk
  have hm := hg.measurable_mk
  have h2 : (μ.withDensity fun x => f (g x)) = μ.withDensity fun x => f (hg.mk g x) :=
    withDensity_congr_ae (h1.mono fun x hx => congrArg f hx)
  have h3 : g =ᵐ[μ.withDensity fun x => f (hg.mk g x)] hg.mk g :=
    (withDensity_absolutelyContinuous _ _).ae_le h1
  rw [h2, Measure.map_congr h3, Measure.map_congr h1]
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hm]

/-- The mass `∫_D d ρ`. -/
def StdPair.wt (ℓ : StdPair) (d : E2 → ℝ) : ℝ := ∫ ζ in ℓ.D, d ζ * ℓ.ρ ζ

/-- The pair with the density `m⁻¹ d ρ`, `m = ∫_D d ρ`. -/
def StdPair.rew (ℓ : StdPair) (d : E2 → ℝ) : StdPair :=
  { ℓ with ρ := fun ξ => (ℓ.wt d)⁻¹ * (d ξ * ℓ.ρ ξ) }

/-- A function on `D` with values in `[ε,1]` and `γ`-Hölder with constant `H`, with respect to the
positions. -/
structure StdPair.Weight (P : Params) (ℓ : StdPair) (d : E2 → ℝ) (ε H : ℝ) : Prop where
  pos : 0 < ε
  nonneg : 0 ≤ H
  ge : ∀ ξ ∈ ℓ.D, ε ≤ d ξ
  le : ∀ ξ ∈ ℓ.D, d ξ ≤ 1
  holder : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |d ξ - d ζ| ≤ H * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ

namespace StdPair.Weight

variable {P : Params} {ℓ : StdPair} {d : E2 → ℝ} {ε H : ℝ}

lemma continuousOn (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) : ContinuousOn d ℓ.D := by
  intro ζ hζ
  have hp : Tendsto ℓ.pos (𝓝[ℓ.D] ζ) (𝓝 (ℓ.pos ζ)) :=
    (h.graph.hasFDerivAt_pos (subset_closure hζ)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h1 : Tendsto (fun ξ => H * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ) (𝓝[ℓ.D] ζ) (𝓝 0) := by
    have := ((hp.sub_const (ℓ.pos ζ)).norm.rpow_const (p := P.γ) (Or.inr P.γ_pos.le)).const_mul H
    simpa [Real.zero_rpow P.γ_pos.ne'] using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h1)
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  rw [Real.dist_eq]
  exact hd.holder ξ hξ ζ hζ

lemma integrableOn (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) :
    IntegrableOn (fun ξ => d ξ * ℓ.ρ ξ) ℓ.D := by
  refine Integrable.bdd_mul (c := 1) h.integrableOn_ρ
    ((hd.continuousOn h).aestronglyMeasurable h.graph.measurableSet) ?_
  filter_upwards [ae_restrict_mem h.graph.measurableSet] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (hd.pos.le.trans (hd.ge ξ hξ))]
  exact hd.le ξ hξ

/-- `ε ≤ ∫ d ρ ≤ 1`. -/
lemma wt_mem (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) : ε ≤ ℓ.wt d ∧ ℓ.wt d ≤ 1 := by
  have hm := h.graph.measurableSet
  constructor
  · have := setIntegral_mono_on (h.integrableOn_ρ.const_mul ε) (hd.integrableOn h) hm
      fun ξ hξ => mul_le_mul_of_nonneg_right (hd.ge ξ hξ) (h.ρ_pos ξ hξ).le
    rwa [integral_const_mul, h.integral_one, mul_one] at this
  · have := setIntegral_mono_on (hd.integrableOn h) h.integrableOn_ρ hm
      fun ξ hξ => mul_le_of_le_one_left (h.ρ_pos ξ hξ).le (hd.le ξ hξ)
    rwa [h.integral_one] at this

lemma wt_pos (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) : 0 < ℓ.wt d :=
  hd.pos.trans_le (hd.wt_mem h).1

/-- The log-Hölder constant of `m⁻¹ d ρ` is at most `𝔠(ℓ) + H/ε`. -/
lemma logHolder_rew_le (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) :
    P.logHolder (ℓ.rew d) ≤ ENNReal.ofReal (P.lc ℓ + H / ε) := by
  have hm := inv_pos.2 (hd.wt_pos h)
  have hl : 0 ≤ P.lc ℓ := ENNReal.toReal_nonneg
  have hHε : 0 ≤ H / ε := div_nonneg hd.nonneg hd.pos.le
  have hρ := (StdGraph.holderSemi_le_iff (W := ℓ.toStdGraph) hl).1
    (ENNReal.ofReal_toReal h.logHolder_ne_top).ge
  have key : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D,
      Real.log (d ξ) - Real.log (d ζ) ≤ H / ε * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ := fun ξ hξ ζ hζ => by
    have h1 := hd.pos.trans_le (hd.ge ξ hξ)
    have h2 := hd.pos.trans_le (hd.ge ζ hζ)
    have hn : 0 ≤ H * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ :=
      mul_nonneg hd.nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    rw [← Real.log_div h1.ne' h2.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
    rw [div_sub_one h2.ne', div_mul_eq_mul_div]
    exact div_le_div₀ hn ((le_abs_self _).trans (hd.holder ξ hξ ζ hζ)) hd.pos (hd.ge ζ hζ)
  refine (StdGraph.holderSemi_le_iff (W := ℓ.toStdGraph) (add_nonneg hl hHε)).2
    fun ξ hξ ζ hζ => ?_
  have e : ∀ x ∈ ℓ.D, Real.log ((ℓ.rew d).ρ x) =
      Real.log (ℓ.wt d)⁻¹ + (Real.log (d x) + Real.log (ℓ.ρ x)) := fun x hx => by
    change Real.log ((ℓ.wt d)⁻¹ * (d x * ℓ.ρ x)) = _
    have h1 := hd.pos.trans_le (hd.ge x hx)
    rw [Real.log_mul hm.ne' (mul_pos h1 (h.ρ_pos x hx)).ne', Real.log_mul h1.ne' (h.ρ_pos x hx).ne']
  have h1 : |Real.log (d ξ) - Real.log (d ζ)| ≤ H / ε * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ := by
    refine abs_sub_le_iff.2 ⟨key ξ hξ ζ hζ, ?_⟩
    rw [norm_sub_rev]; exact key ζ hζ ξ hξ
  have h2 := hρ ξ hξ ζ hζ
  rw [Real.norm_eq_abs] at h2 ⊢
  rw [e ξ hξ, e ζ hζ, show ∀ a b c b' c' : ℝ, a + (b + c) - (a + (b' + c')) = (c - c') + (b - b')
    from fun _ _ _ _ _ => by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h2 h1)

lemma isGen_rew (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) : P.IsGenStdPair (ℓ.rew d) where
  graph := h.graph
  ρ_pos := fun ξ hξ => mul_pos (inv_pos.2 (hd.wt_pos h))
    (mul_pos (hd.pos.trans_le (hd.ge ξ hξ)) (h.ρ_pos ξ hξ))
  integral_one := by
    change ∫ ξ in ℓ.D, (ℓ.wt d)⁻¹ * (d ξ * ℓ.ρ ξ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (hd.wt_pos h).ne'
  logHolder_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hd.logHolder_rew_le h)

/-- `𝔓(ℓ_d) ≤ m⁻¹ 𝔓(ℓ)`, since `d ≤ 1`. -/
lemma bdry_rew_le (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) :
    (ℓ.rew d).bdry ≤ (ℓ.wt d)⁻¹ * ℓ.bdry := by
  have hm := inv_pos.2 (hd.wt_pos h)
  have h' := hd.isGen_rew h
  have key : ∀ x ∈ closure ℓ.D, (ℓ.rew d).ρbar x ≤ (ℓ.wt d)⁻¹ * ℓ.ρbar x := fun x hx => by
    have hne : NeBot (𝓝[ℓ.D] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hne' : NeBot (𝓝[(ℓ.rew d).D] x) := hne
    refine le_of_tendsto_of_tendsto (h'.tendsto_ρbar (z := x) hx)
      ((h.tendsto_ρbar hx).const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h.ρ_pos ξ hξ).le (hd.le ξ hξ)) hm.le
  have hc := h.isCurve_frontier
  change ∫ x in frontier ℓ.D, (ℓ.rew d).ρbar x ∂_ ≤ _ * ∫ x in frontier ℓ.D, ℓ.ρbar x ∂_
  rw [← integral_const_mul]
  exact setIntegral_mono_on (h'.integrableOn_ρbar h'.isCurve_frontier)
    ((h.integrableOn_ρbar hc).const_mul _) hc.measurableSet fun x hx => key x (hc.subset hx)

lemma aemeasurable (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) :
    AEMeasurable d (volume.restrict ℓ.D) :=
  (hd.continuousOn h).aemeasurable h.graph.measurableSet

/-- The measure of `ℓ_d` in the chart. -/
lemma chartMeas_rew (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) : (ℓ.rew d).chartMeas =
    ENNReal.ofReal (ℓ.wt d)⁻¹ • ℓ.chartMeas.withDensity fun ξ => ENNReal.ofReal (d ξ) := by
  have hm := inv_pos.2 (hd.wt_pos h)
  have hρ : AEMeasurable (fun ξ => ENNReal.ofReal (ℓ.ρ ξ)) (volume.restrict ℓ.D) :=
    h.integrableOn_ρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change (volume.restrict ℓ.D).withDensity _ =
    _ • ((volume.restrict ℓ.D).withDensity _).withDensity _
  rw [← withDensity_mul₀ hρ (hd.aemeasurable h).ennreal_ofReal,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem h.graph.measurableSet] with ξ hξ
  have h1 := hd.pos.le.trans (hd.ge ξ hξ)
  change ENNReal.ofReal ((ℓ.wt d)⁻¹ * (d ξ * ℓ.ρ ξ)) =
    ENNReal.ofReal (ℓ.wt d)⁻¹ * (ENNReal.ofReal (ℓ.ρ ξ) * ENNReal.ofReal (d ξ))
  rw [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_mul h1, mul_comm (ENNReal.ofReal (d ξ))]

/-- The mass of `d ρ`. -/
lemma chartMeas_univ (hd : ℓ.Weight P d ε H) (h : P.IsGenStdPair ℓ) :
    (ℓ.chartMeas.withDensity fun ξ => ENNReal.ofReal (d ξ)) univ = ENNReal.ofReal (ℓ.wt d) := by
  have h1 := (hd.isGen_rew h).chartMeas_univ
  have hm := hd.wt_pos h
  rw [hd.chartMeas_rew h, smul_apply, smul_eq_mul, ENNReal.ofReal_inv_of_pos hm] at h1
  have h0 : ENNReal.ofReal (ℓ.wt d) ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  calc _ = ENNReal.ofReal (ℓ.wt d) * ((ENNReal.ofReal (ℓ.wt d))⁻¹ *
        (ℓ.chartMeas.withDensity fun ξ => ENNReal.ofReal (d ξ)) univ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h1, mul_one]

end StdPair.Weight

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {d : E2 → ℝ} {ε H : ℝ}

/-- A pair remains a pair if its density is changed: the children of a pair do not depend on the
densities. -/
lemma IsPair.rew (h : T.IsPair P ℓ) (hs : P.IsStdPair (ℓ.rew d)) : T.IsPair P (ℓ.rew d) := by
  refine ⟨⟨hs, h.std.inConfig⟩, ?_⟩
  obtain ⟨ℓ₀, s, h1, h2, h3, h4⟩ := h.desc
  cases h3 with
  | refl =>
    exfalso
    have hne : ℓ.D.Nonempty := by
      by_contra hn
      have := h.std.isGen.integral_one
      rw [not_nonempty_iff_eq_empty.1 hn] at this
      simp at this
    obtain ⟨ξ, hξ⟩ := hne
    obtain ⟨x, -, hx, -⟩ := h4 _ ⟨ξ, hξ, rfl⟩
    exact absurd hx.2 (not_le.2 (tau1_pos hx.1))
  | child hd hc => exact ⟨ℓ₀, _, h1, h2, .child hd ⟨hc.gen, hc.contDiff, hc.sub⟩, h4⟩

/-- The measure `d μ^♭_ℓ`. -/
def flatW (T : Table) (P : Params) (ℓ : StdPair) (d : E2 → ℝ) : Measure (E3 × E3) :=
  Measure.map (T.xf P.sf ℓ.toStdGraph) (ℓ.chartMeas.withDensity fun ξ => ENNReal.ofReal (d ξ))

lemma IsPair.aemeasurable_xf (hT : T.Adm P) (h : T.IsPair P ℓ) (f : E2 → ℝ≥0∞) :
    AEMeasurable (T.xf P.sf ℓ.toStdGraph) (ℓ.chartMeas.withDensity f) :=
  (h.flatMeas_map hT).1.mono_ac (withDensity_absolutelyContinuous _ _)

lemma IsPair.ae_sigma_flatW (hT : T.Adm P) (h : T.IsPair P ℓ) (d : E2 → ℝ) :
    ∀ᵐ x ∂(T.flatW P ℓ d), x ∈ T.Sigma P.sf := by
  refine (ae_map_iff (p := (· ∈ T.Sigma P.sf)) (h.aemeasurable_xf hT _) hT.measurableSet_sigma).2 ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h.std.isGen.ae_chartMeas] with ξ hξ
  exact (h.flat_point hT hξ).2.2.1

/-- `d μ^♭_ℓ = m μ^♭_{ℓ_d}`. -/
lemma IsPair.flatMeas_rew (hT : T.Adm P) (h : T.IsPair P ℓ) (hd : ℓ.Weight P d ε H)
    (hs : P.IsStdPair (ℓ.rew d)) :
    T.flatMeas P.sf (ℓ.rew d) = ENNReal.ofReal (ℓ.wt d)⁻¹ • T.flatW P ℓ d := by
  rw [((h.rew hs).flatMeas_map hT).2, hd.chartMeas_rew h.std.isGen.toIsGenStdPair]
  exact Measure.map_smul _ (h.aemeasurable_xf hT _)

/-- The iterates of `𝓕_♭` on a measure carried by `Σ_♭`. -/
lemma Adm.iterate_Fb_ae (hT : T.Adm P) {μ : Measure (E3 × E3)} (hμ : ∀ᵐ x ∂μ, x ∈ T.Sigma P.sf)
    (n : ℕ) : AEMeasurable (T.Fb P.sf)^[n] μ ∧
      ∀ᵐ x ∂(Measure.map (T.Fb P.sf)^[n] μ), x ∈ T.Sigma P.sf := by
  induction n with
  | zero => exact ⟨aemeasurable_id, by rw [Function.iterate_zero, Measure.map_id]; exact hμ⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hT.aemeasurable_Fb h2
    rw [Function.iterate_succ']
    exact ⟨h3.comp_aemeasurable h1, by
      rw [← AEMeasurable.map_map_of_aemeasurable h3 h1]; exact h4⟩

lemma Adm.map_iterate_add (hT : T.Adm P) {μ : Measure (E3 × E3)}
    (hμ : ∀ᵐ x ∂μ, x ∈ T.Sigma P.sf) (n k : ℕ) : Measure.map (T.Fb P.sf)^[n + k] μ =
      Measure.map (T.Fb P.sf)^[k] (Measure.map (T.Fb P.sf)^[n] μ) := by
  have h := hT.iterate_Fb_ae hμ n
  rw [AEMeasurable.map_map_of_aemeasurable (hT.iterate_Fb_ae h.2 k).1 h.1, ← Function.iterate_add,
    add_comm]

/-- A function on `ℓ^♭`, read on `𝓕_♭^n(ℓ^♭)`: `𝓕_♭^n` is injective on `ℓ^♭`. -/
lemma IsPair.exists_density (hT : T.Adm P) (h : T.IsPair P ℓ) (n : ℕ) (hd : ContinuousOn d ℓ.D) :
    ∃ D : E3 × E3 → ℝ, Measurable D ∧
      ∀ ξ ∈ ℓ.D, D ((T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ)) = d ξ := by
  have := h.std.isGen.graph.measurableSet.standardBorel
  have e : ∀ ξ ∈ ℓ.D, (T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) =
      (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) := fun ξ hξ =>
    iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin
      (h.flat_point hT hξ).2.2.1 n
  have hm : Measurable fun ξ : ℓ.D => (T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) :=
    (measurable_Fbs.iterate n).comp (continuousOn_iff_continuous_domRestrict.1
      (h.continuousOn_xf hT)).measurable
  have hi : Function.Injective fun ξ : ℓ.D => (T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) := by
    intro ξ ζ he
    simp only [e ξ ξ.2, e ζ ζ.2] at he
    exact Subtype.ext (h.injOn_xf hT ξ.2 ζ.2 (h.eq_of_iterate hT ξ.2 ζ.2 he))
  obtain ⟨D, hD, hD'⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (continuousOn_iff_continuous_domRestrict.1 hd).measurable fun _ => ⟨0⟩
  refine ⟨D, hD, fun ξ hξ => ?_⟩
  rw [← e ξ hξ]
  exact congrFun hD' ⟨ξ, hξ⟩

/-- `d μ^♭_ℓ`, if `d` is the restriction of a function on the phase space. -/
lemma IsPair.flatW_eq (hT : T.Adm P) (h : T.IsPair P ℓ) {D : E3 × E3 → ℝ} (hD : Measurable D)
    (hd : ∀ ξ ∈ ℓ.D, D (T.xf P.sf ℓ.toStdGraph ξ) = d ξ) :
    T.flatW P ℓ d = (T.flatMeas P.sf ℓ).withDensity fun x => ENNReal.ofReal (D x) := by
  rw [flatW, (h.flatMeas_map hT).2, ← map_withDensity_comp (h.flatMeas_map hT).1 hD.ennreal_ofReal]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [h.std.isGen.ae_chartMeas] with ξ hξ
  rw [hd ξ hξ]

lemma IsPair.map_flatW (hT : T.Adm P) (h : T.IsPair P ℓ) {n : ℕ} {D : E3 × E3 → ℝ}
    (hD : Measurable D)
    (hd : ∀ ξ ∈ ℓ.D, D ((T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ)) = d ξ) :
    Measure.map (T.Fb P.sf)^[n] (T.flatW P ℓ d) =
      (Measure.map (T.Fb P.sf)^[n] (T.flatMeas P.sf ℓ)).withDensity
        fun x => ENNReal.ofReal (D x) := by
  have h1 := (h.flatMeas_map hT).1
  have h2 := (hT.iterate_Fb_ae (h.ae_sigma hT) n).1
  have h3 := (hT.iterate_Fb_ae (h.ae_sigma_flatW hT d) n).1
  rw [(h.flatMeas_map hT).2] at h2 ⊢
  rw [flatW] at h3 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h2 h1,
    AEMeasurable.map_map_of_aemeasurable h3 (h.aemeasurable_xf hT _),
    ← map_withDensity_comp (h2.comp_aemeasurable h1) hD.ennreal_ofReal]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [h.std.isGen.ae_chartMeas] with ξ hξ
  rw [Function.comp_apply, hd ξ hξ]

/-- A sum over the descendants, grouped by ancestors. -/
lemma sum_fiber {α I J : Type*} [MeasurableSpace α] (π : J → I) (μ : J → Measure α) :
    (Measure.sum fun i => Measure.sum fun j : {j // π j = i} => μ j) = Measure.sum μ := by
  ext s hs
  simp only [Measure.sum_apply _ hs]
  rw [← _root_.tsum_sigma' fun x : Σ i, {j // π j = i} => μ x.2 s]
  exact (Equiv.sigmaFiberEquiv π).tsum_eq fun j => μ j s

/-- The image of `∑ p_i d_i μ^♭_{ℓ_i}` under `𝓕_♭^n` is `∑ p_j (d_{π j} ∘ Y_j) μ^♭_{ℓ_j}`, over the
descendants, where `Y_j` is the map to the ancestor. -/
theorem Evolution.push (hT : T.Adm P) {w : WParams} {k₀ : ℕ} {C₀ : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₀ 𝒜) (n : ℕ) {d : (𝒜 0).ι → E2 → ℝ}
    (hd : ∀ i, ContinuousOn (d i) ((𝒜 0).pair i).D) :
    ∃ (π : (𝒜 n).ι → (𝒜 0).ι) (Y : (𝒜 n).ι → E2 → E2),
      (∀ j, T.BackTo P n (Y j) ((𝒜 0).pair (π j)) ((𝒜 n).pair j)) ∧
      Measure.map (T.Fb P.sf)^[n]
          (Measure.sum fun i => ENNReal.ofReal ((𝒜 0).p i) • T.flatW P ((𝒜 0).pair i) (d i)) =
        Measure.sum fun j => ENNReal.ofReal ((𝒜 n).p j) •
          T.flatW P ((𝒜 n).pair j) fun ζ => d (π j) (Y j ζ) := by
  have hsp := hE.split 0 n
  rw [zero_add] at hsp
  obtain ⟨π, hπ, hm, -⟩ := hsp
  have hp := hE.pairs 0
  choose Y hY using fun j => (hπ j).chain hT (hp (π j)) (hE.pairs n j)
  choose D hD hDd using fun i => (hp i).exists_density hT n (hd i)
  refine ⟨π, Y, hY, ?_⟩
  have := (𝒜 0).countable
  have hae : ∀ᵐ x ∂(Measure.sum fun i => ENNReal.ofReal ((𝒜 0).p i) •
      T.flatW P ((𝒜 0).pair i) (d i)), x ∈ T.Sigma P.sf := by
    rw [Measure.ae_sum_iff]
    exact fun i => Measure.ae_smul_measure ((hp i).ae_sigma_flatW hT _) _
  rw [Measure.map_sum (hT.iterate_Fb_ae hae n).1, ← sum_fiber π]
  refine congrArg _ (funext fun i => ?_)
  rw [Measure.map_smul _ (hT.iterate_Fb_ae ((hp i).ae_sigma_flatW hT _) n).1,
    (hp i).map_flatW hT (hD i) (hDd i), ← withDensity_smul_measure, ← hm i, withDensity_sum]
  refine congrArg _ (funext fun j => ?_)
  obtain ⟨j, rfl⟩ := j
  rw [withDensity_smul_measure, (hE.pairs n j).flatW_eq hT (hD (π j)) fun ζ hζ => ?_]
  rw [(hY j ζ hζ).2.1]
  exact hDd _ _ (hY j ζ hζ).1

end Table

end Billiard3D
