module

public import Billiard3D.Decay.SourceFamily
public import Billiard3D.Persistence.CouplesLoss

/-!
# The measures `∑ p_i d_i μ^♭_{ℓ_i}` (for Paper `sec:decay`)

`Table.wMeas` is the measure with density `d_i` on the pair `ℓ_i` of a family. The sums and the
multiples, the image under `𝓕_♭`, and Paper `lem:regular` (second statement) in the form used for Paper `lem:scheme`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢₁ : Coll}

/-- `∑ p_i d_i μ^♭_{ℓ_i}`. -/
def wMeas (T : Table) (P : Params) (𝒢 : Coll) (d : 𝒢.ι → E2 → ℝ) : Measure (E3 × E3) :=
  Measure.sum fun i => ENNReal.ofReal (𝒢.p i) • T.flatW P (𝒢.pair i) (d i)

lemma ae_sigma_wMeas (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) (d : 𝒢.ι → E2 → ℝ) :
    ∀ᵐ x ∂(T.wMeas P 𝒢 d), x ∈ T.Sigma P.sf := by
  rw [wMeas, Measure.ae_sum_iff]
  exact fun i => Measure.ae_smul_measure ((hp i).ae_sigma_flatW hT _) _

lemma lintegral_wMeas (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {d : 𝒢.ι → E2 → ℝ}
    (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(T.wMeas P 𝒢 d) = ∑' i, ENNReal.ofReal (𝒢.p i) *
      ∫⁻ ξ, ENNReal.ofReal (d i ξ) * f (T.xf P.sf (𝒢.pair i).toStdGraph ξ)
        ∂(𝒢.pair i).chartMeas := by
  rw [wMeas, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, smul_eq_mul, flatW,
    lintegral_map' hf.aemeasurable ((hp i).aemeasurable_xf hT _)]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀ (Step.aemeasurable_chart (hp i) (hd i))
    (hf.comp_aemeasurable ((hp i).flatMeas_map hT).1)

lemma wMeas_congr {d d' : 𝒢.ι → E2 → ℝ} (hp : ∀ i, T.IsPair P (𝒢.pair i))
    (h : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, d i ξ = d' i ξ) : T.wMeas P 𝒢 d = T.wMeas P 𝒢 d' := by
  unfold wMeas flatW
  congr 1
  funext i
  congr 2
  refine withDensity_congr_ae ?_
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
  rw [h i ξ hξ]

lemma wMeas_add (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {d d' : 𝒢.ι → E2 → ℝ}
    (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) (hd' : ∀ i, ContinuousOn (d' i) (𝒢.pair i).D)
    (h0 : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, 0 ≤ d i ξ) (h0' : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, 0 ≤ d' i ξ) :
    T.wMeas P 𝒢 (fun i ξ => d i ξ + d' i ξ) = T.wMeas P 𝒢 d + T.wMeas P 𝒢 d' := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_add_measure, lintegral_wMeas hT hp (d := fun i ξ => d i ξ + d' i ξ) (fun i => (hd i).add (hd' i)) hf,
    lintegral_wMeas hT hp hd hf, lintegral_wMeas hT hp hd' hf, ← tsum_add]
  refine tsum_congr fun i => ?_
  rw [← mul_add]
  congr 1
  refine (lintegral_congr_ae ?_).trans (lintegral_add_left' ((Step.aemeasurable_chart (hp i)
    (hd i)).mul (hf.comp_aemeasurable ((hp i).flatMeas_map hT).1)) _)
  filter_upwards [(hp i).std.isGen.ae_chartMeas] with ξ hξ
  rw [ENNReal.ofReal_add (h0 i ξ hξ) (h0' i ξ hξ), add_mul]
  rfl

lemma wMeas_mul (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {d : 𝒢.ι → E2 → ℝ}
    (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) {c : ℝ} (hc : 0 ≤ c) :
    T.wMeas P 𝒢 (fun i ξ => c * d i ξ) = ENNReal.ofReal c • T.wMeas P 𝒢 d := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_smul_measure, lintegral_wMeas hT hp (fun i => (hd i).const_mul c) hf,
    lintegral_wMeas hT hp hd hf, smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [mul_left_comm (ENNReal.ofReal c)]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.ofReal_mul hc, mul_assoc]

lemma wMeas_one (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) :
    T.wMeas P 𝒢 (fun _ _ => 1) = T.flatMeasColl P.sf 𝒢 := by
  unfold wMeas flatMeasColl flatW
  congr 1
  funext i
  rw [((hp i).flatMeas_map hT).2]
  simp

/-- The total mass. -/
lemma wMeas_univ (hT : T.Adm P) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {d : 𝒢.ι → E2 → ℝ}
    (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) : T.wMeas P 𝒢 d univ =
      ∑' i, ENNReal.ofReal (𝒢.p i) * ∫⁻ ξ, ENNReal.ofReal (d i ξ) ∂(𝒢.pair i).chartMeas := by
  have k := lintegral_wMeas hT hp hd (f := fun _ => 1) measurable_const
  simpa using k

/-- The image of `∑ p_i d_i μ^♭_{ℓ_i}` after one collision. -/
theorem Gen.push (hT : T.Adm P) {π : 𝒢₁.ι → 𝒢.ι} {Y : 𝒢₁.ι → E2 → E2}
    (hG : T.Gen P 𝒢 𝒢₁ π Y) {d : 𝒢.ι → E2 → ℝ} (hd : ∀ i, ContinuousOn (d i) (𝒢.pair i).D) :
    Measure.map (T.Fb P.sf) (T.wMeas P 𝒢 d) = T.wMeas P 𝒢₁ fun j ζ => d (π j) (Y j ζ) := by
  have hp := hG.pairs
  choose D hD hDd using fun i => (hp i).exists_density hT 1 (hd i)
  have hae := ae_sigma_wMeas hT hp d
  have h1 := (hT.iterate_Fb_ae hae 1).1
  rw [Function.iterate_one] at h1
  unfold wMeas at h1 ⊢
  rw [Measure.map_sum h1, ← sum_fiber π]
  refine congrArg _ (funext fun i => ?_)
  have h2 := (hT.iterate_Fb_ae ((hp i).ae_sigma_flatW hT (d i)) 1).1
  have h3 := (hp i).map_flatW hT (hD i) (hDd i)
  rw [Function.iterate_one] at h2 h3
  rw [Measure.map_smul _ h2, h3, ← withDensity_smul_measure, ← hG.mass i, withDensity_sum]
  refine congrArg _ (funext fun j => ?_)
  obtain ⟨j, rfl⟩ := j
  rw [withDensity_smul_measure, (hG.pairs₁ j).flatW_eq hT (hD (π j)) fun ζ hζ => ?_]
  rw [hG.xf_eq hζ]
  exact hDd _ _ (hG.mem hζ)

/-- A `γ`-Hölder function of the positions is continuous. -/
lemma IsPair.continuousOn_of_holder {ℓ : StdPair} (h : T.IsPair P ℓ) {d : E2 → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hd : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |d ξ - d ζ| ≤ H * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ) :
    ContinuousOn d ℓ.D := fun y hy => by
  have hs := h.std.isGen.graph.smallLeaf P.a_pos.le
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun x => H * (2 * ‖x - y‖) ^ P.γ) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx y hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (hs.norm_pos_sub_le hy hx) P.γ_pos.le) hH)
  · have h1 : Continuous fun x : E2 => H * (2 * ‖x - y‖) ^ P.γ := continuous_const.mul
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).rpow_const
        fun _ => Or.inr P.γ_pos.le)
    have h2 := (h1.tendsto y).mono_left (nhdsWithin_le_nhds (s := ℓ.D))
    simpa [Real.zero_rpow P.γ_pos.ne'] using h2

/-- Paper `lem:regular` (second statement) for functions `d_i` with values in `[ε,C]`, of mass `m`; `K` bounds the
distance of the positions by that of `Σ_♭`. -/
theorem RegularB.mem {w : WParams} {B CR : ℝ} (hreg : T.RegularB P w B CR) (hT : T.Adm P)
    (h𝒢 : P.IsGenFamily 𝒢) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {d : 𝒢.ι → E2 → ℝ}
    {A C H K ε m : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 1 ≤ H) (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 0 < m)
    (hKp : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, ∀ ζ ∈ (𝒢.pair i).D, ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ≤
      K * ‖T.xf P.sf (𝒢.pair i).toStdGraph ξ - T.xf P.sf (𝒢.pair i).toStdGraph ζ‖)
    (hW : 𝒢.W w ≤ ENNReal.ofReal (A * P.δ⁻¹))
    (hd : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, ε ≤ d i ξ ∧ d i ξ ≤ C)
    (hdH : ∀ i, ∀ ξ ∈ (𝒢.pair i).D, ∀ ζ ∈ (𝒢.pair i).D, |d i ξ - d i ζ| ≤
      H * ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ^ P.γ)
    (hmass : T.wMeas P 𝒢 d univ = ENNReal.ofReal m) {Nc r : ℕ}
    (hr : CR * (1 + Real.log (A * (H * K ^ P.γ) / (C⁻¹ * ε * (C⁻¹ * m)))) ≤ ((r * Nc : ℕ) : ℝ)) :
    ENNReal.ofReal m⁻¹ • T.wMeas P 𝒢 d ∈ T.cls P w B Nc r := by
  have hC0 : 0 < C := by linarith
  have hCi : 0 < C⁻¹ := inv_pos.2 hC0
  have hCi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hγ := P.γ_pos
  have hKγ := Real.one_le_rpow hK hγ.le
  have hdc : ∀ i, ContinuousOn (d i) (𝒢.pair i).D := fun i =>
    (hp i).continuousOn_of_holder (by linarith) (hdH i)
  have hwt : ∀ i, (𝒢.pair i).Weight P (fun ξ => C⁻¹ * d i ξ) (C⁻¹ * ε) (C⁻¹ * H) := fun i =>
    ⟨by positivity, by positivity, fun ξ hξ => mul_le_mul_of_nonneg_left (hd i ξ hξ).1 hCi.le,
      fun ξ hξ => by
        have := mul_le_mul_of_nonneg_left (hd i ξ hξ).2 hCi.le
        rwa [inv_mul_cancel₀ hC0.ne'] at this,
      fun ξ hξ ζ hζ => by
        rw [← mul_sub, abs_mul, abs_of_pos hCi, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdH i ξ hξ ζ hζ) hCi.le⟩
  have hg := fun i => (hp i).std.isGen.toIsGenStdPair
  have e1 := wMeas_mul hT hp hdc hCi.le
  -- the mass
  have hsum : HasSum (fun i => 𝒢.p i * (𝒢.pair i).wt (fun ξ => C⁻¹ * d i ξ)) (C⁻¹ * m) := by
    have h0 : ∀ i, 0 ≤ 𝒢.p i * (𝒢.pair i).wt (fun ξ => C⁻¹ * d i ξ) := fun i =>
      mul_nonneg (𝒢.p_pos i).le ((hwt i).wt_pos (hg i)).le
    have hs : Summable fun i => 𝒢.p i * (𝒢.pair i).wt (fun ξ => C⁻¹ * d i ξ) :=
      Summable.of_nonneg_of_le h0 (fun i => mul_le_of_le_one_right (𝒢.p_pos i).le
        ((hwt i).wt_mem (hg i)).2) h𝒢.hasSum.summable
    rw [hs.hasSum_iff, ← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h0) (by positivity),
      ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.ofReal_mul hCi.le, ← hmass, ← smul_eq_mul,
      ← smul_apply, ← e1, wMeas, Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_congr fun i => ?_
    rw [smul_apply, (hp i).flatW_univ hT (hwt i), smul_eq_mul,
      ENNReal.ofReal_mul (𝒢.p_pos i).le]
  have k := hreg 𝒢 h𝒢 hp (fun i ξ => C⁻¹ * d i ξ) A (H * K ^ P.γ) (C⁻¹ * ε) (C⁻¹ * m) hA
    (by nlinarith) (by positivity) (by nlinarith) hW
    (fun i ξ hξ => ⟨(hwt i).ge ξ hξ, (hwt i).le ξ hξ⟩) (fun i ξ hξ ζ hζ => ?_) hsum Nc r hr
  · change ENNReal.ofReal (C⁻¹ * m)⁻¹ • T.wMeas P 𝒢 (fun i ξ => C⁻¹ * d i ξ) ∈ _ at k
    rw [e1, smul_smul, ← ENNReal.ofReal_mul (by positivity)] at k
    convert k using 3
    field_simp
  · refine ((hwt i).holder ξ hξ ζ hζ).trans ?_
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hKp i ξ hξ ζ hζ) hγ.le
    rw [Real.mul_rpow (by linarith) (norm_nonneg _)] at h1
    rw [mul_assoc H]
    exact mul_le_mul (mul_le_of_le_one_left (by linarith) hCi1) h1
      (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)

end Table

end Billiard3D
