module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Billiard3D.StandardPairs.BoundaryNormal
public import Billiard3D.StandardPairs.BoundaryConnected

/-!
# Boundary functionals of a pair (Paper, `sec:dir-families`, first part)

For a generalized standard pair `ℓ` and `Γ ⊂ closure D`:

* `ℓ.bdryOn Γ` = `𝔓(Γ) = ∫_Γ ρ dℋ¹`, `ℓ.dirBdryOn u Γ` = `𝔓_u(Γ) = ∫_Γ ρ |⟨n,u⟩| dℋ¹`, with
  `n = unitNormal Γ` (file `BoundaryNormal`); `dirBdryOn_eq`: any unit normal of `Γ`, or of a set
  that contains `Γ`, gives the same value;
* `ℓ.bdry` = `𝔓(ℓ)`, `ℓ.dirBdry u` = `𝔓_u(ℓ)`: the case `Γ = ∂D`;
* `w.pairW ℓ` = `W(ℓ) = 𝔓(ℓ) + Λ min_{‖u‖=1} 𝔓_u(ℓ)`, where `w : WParams` contains `Λ ≥ 1`.

All are real numbers (the pair is fixed, so they are finite). `ℓ.IsCurve Γ` collects the
conditions on `Γ`: Borel, in `closure D`, of finite length, covered by Lipschitz curves. It holds
for `∂D` (`isCurve_frontier`) and passes to Borel subsets.

The functionals of the families are in the file `StandardFamily`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- The unit vector `u_θ = (cos θ, sin θ)`. -/
def dirU (θ : ℝ) : E2 := !₂[Real.cos θ, Real.sin θ]

lemma continuous_dirU : Continuous dirU := by unfold dirU; fun_prop

@[simp] lemma norm_dirU (θ : ℝ) : ‖dirU θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_E2]
  simp [dirU]

/-- `∫_0^π |⟨n,u_θ⟩| dθ = 2` for a unit vector `n`. -/
lemma integral_abs_inner_dirU {n : E2} (hn : ‖n‖ = 1) :
    ∫ θ in (0 : ℝ)..Real.pi, |⟪n, dirU θ⟫| = 2 := by
  obtain ⟨φ, h0, h1⟩ : ∃ φ : ℝ, n 0 = Real.cos φ ∧ n 1 = Real.sin φ := by
    refine ⟨Complex.arg (toC n), ?_, ?_⟩
    · have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I (toC n))
      rw [norm_toC, hn] at h
      simpa [Complex.exp_re, toC] using h.symm
    · have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I (toC n))
      rw [norm_toC, hn] at h
      simpa [Complex.exp_im, toC] using h.symm
  have e : ∀ θ, |⟪n, dirU θ⟫| = |Real.cos (θ - φ)| := fun θ => by
    rw [inner_E2, h0, h1, Real.cos_sub]
    simp [dirU, mul_comm]
  have hper : Function.Periodic (fun x => |Real.cos x|) Real.pi := fun x => by
    simp [Real.cos_add_pi]
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|),
    show Real.pi - φ = (0 - φ) + Real.pi by ring,
    hper.intervalIntegral_add_eq (0 - φ) (-(Real.pi / 2)),
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    intervalIntegral.integral_congr (g := Real.cos) (fun x hx => ?_), integral_cos]
  · simp; norm_num
  · rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)

lemma measurable_abs_inner_dirU {n : E2 → E2} (hn : Measurable n) :
    Measurable fun p : ℝ × E2 => |⟪n p.2, dirU p.1⟫| := by
  have h : Measurable fun p : ℝ × E2 => ⟪n p.2, dirU p.1⟫ :=
    (hn.comp measurable_snd).inner (continuous_dirU.measurable.comp measurable_fst)
  exact continuous_abs.measurable.comp h

lemma integrable_uncurry_dir {μ : Measure ℝ} [IsFiniteMeasure μ] {ν : Measure E2} [SFinite ν]
    {f : E2 → ℝ} (hf : Integrable f ν) {n : E2 → E2} (hn : Measurable n)
    (hn1 : ∀ x, ‖n x‖ = 1) :
    Integrable (Function.uncurry fun (θ : ℝ) (x : E2) => f x * |⟪n x, dirU θ⟫|) (μ.prod ν) := by
  have h1 : Integrable (fun p : ℝ × E2 => f p.2) (μ.prod ν) := hf.comp_snd μ
  refine Integrable.mono' h1.norm
    (h1.aestronglyMeasurable.mul (measurable_abs_inner_dirU hn).aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  rw [Function.uncurry_def, norm_mul, Real.norm_eq_abs |⟪n p.2, dirU p.1⟫|, abs_abs]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simpa [hn1] using abs_real_inner_le_norm (n p.2) (dirU p.1)

/-! ## The functionals on a curve -/

namespace StdPair

variable (ℓ : StdPair)

/-- `𝔓(Γ) = ∫_Γ ρ dℋ¹`, with `ρ` extended to `closure D`. -/
def bdryOn (Γ : Set E2) : ℝ := ∫ x in Γ, ℓ.ρbar x ∂μH[1]

/-- `𝔓_u(Γ) = ∫_Γ ρ |⟨n,u⟩| dℋ¹`, with `n` the unit normal to `Γ`. -/
def dirBdryOn (u : E2) (Γ : Set E2) : ℝ :=
  ∫ x in Γ, ℓ.ρbar x * |⟪unitNormal Γ x, u⟫| ∂μH[1]

/-- The boundary `𝔓(ℓ) = ∫_{∂D} ρ dℋ¹` of the pair. -/
def bdry : ℝ := ℓ.bdryOn (frontier ℓ.D)

/-- The directional boundary `𝔓_u(ℓ) = ∫_{∂D} ρ |⟨n,u⟩| dℋ¹`. -/
def dirBdry (u : E2) : ℝ := ℓ.dirBdryOn u (frontier ℓ.D)

/-- `Γ` is a Borel subset of `closure D`, of finite length, contained in a countable union of
Lipschitz curves. -/
structure IsCurve (Γ : Set E2) : Prop where
  measurableSet : MeasurableSet Γ
  subset : Γ ⊆ closure ℓ.D
  length_lt_top : μH[1] Γ < ∞
  covered : CurveCovered Γ

variable {ℓ}

lemma IsCurve.mono {Γ Δ : Set E2} (h : ℓ.IsCurve Γ) (hΔ : MeasurableSet Δ) (hs : Δ ⊆ Γ) :
    ℓ.IsCurve Δ :=
  ⟨hΔ, hs.trans h.subset, (measure_mono hs).trans_lt h.length_lt_top, h.covered.mono hs⟩

lemma IsCurve.isUnitNormal {Γ : Set E2} (h : ℓ.IsCurve Γ) : IsUnitNormal Γ (unitNormal Γ) :=
  isUnitNormal_unitNormal h.measurableSet h.covered

/-- `𝔓_u(Γ)` can be computed with any unit normal, e.g. with that of a larger curve. -/
lemma IsCurve.dirBdryOn_eq {Γ : Set E2} (h : ℓ.IsCurve Γ) {n : E2 → E2} (hn : IsUnitNormal Γ n)
    (u : E2) : ℓ.dirBdryOn u Γ = ∫ x in Γ, ℓ.ρbar x * |⟪n x, u⟫| ∂μH[1] := by
  refine integral_congr_ae ?_
  filter_upwards [hn.ae_abs_inner_eq h.measurableSet h.covered h.isUnitNormal] with x hx
  simp only [hx u]

lemma dirBdryOn_neg (u : E2) (Γ : Set E2) : ℓ.dirBdryOn (-u) Γ = ℓ.dirBdryOn u Γ := by
  simp [dirBdryOn, inner_neg_right]

end StdPair

namespace Params.IsGenStdPair

variable {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ)
include h

lemma isCurve_frontier : ℓ.IsCurve (frontier ℓ.D) :=
  ⟨isClosed_frontier.measurableSet, frontier_subset_closure, h.graph.admissible.length_lt_top,
    h.graph.admissible.curveCovered⟩

lemma ρbar_pos {x : E2} (hx : x ∈ closure ℓ.D) : 0 < ℓ.ρbar x :=
  let ⟨_, hm, hle⟩ := h.exists_le_ρbar; hm.trans_le (hle x hx)

lemma isCompact_closure : IsCompact (closure ℓ.D) := h.graph.admissible.isBounded.isCompact_closure

variable {Γ : Set E2} (hΓ : ℓ.IsCurve Γ)
include hΓ

lemma integrableOn_ρbar : IntegrableOn ℓ.ρbar Γ μH[1] := by
  obtain ⟨C, hC⟩ := h.isCompact_closure.exists_bound_of_continuousOn h.continuousOn_ρbar
  have hfin : IsFiniteMeasure ((μH[1] : Measure E2).restrict Γ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΓ.length_lt_top⟩
  refine Integrable.of_bound
    ((h.continuousOn_ρbar.mono hΓ.subset).aestronglyMeasurable hΓ.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hΓ.measurableSet] with x hx using hC x (hΓ.subset hx)

lemma integrableOn_dir {n : E2 → E2} (hn : Measurable n) (hn1 : ∀ x, ‖n x‖ = 1) (u : E2) :
    IntegrableOn (fun x => ℓ.ρbar x * |⟪n x, u⟫|) Γ μH[1] := by
  have hm : Measurable fun x => |⟪n x, u⟫| :=
    (continuous_id.inner continuous_const).abs.measurable.comp hn
  refine (h.integrableOn_ρbar hΓ).mul_bdd (c := ‖u‖) hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  simpa [hn1 x] using abs_real_inner_le_norm (n x) u

lemma bdryOn_nonneg : 0 ≤ ℓ.bdryOn Γ :=
  setIntegral_nonneg hΓ.measurableSet fun _ hx => (h.ρbar_pos (hΓ.subset hx)).le

lemma dirBdryOn_nonneg (u : E2) : 0 ≤ ℓ.dirBdryOn u Γ :=
  setIntegral_nonneg hΓ.measurableSet fun _ hx =>
    mul_nonneg (h.ρbar_pos (hΓ.subset hx)).le (abs_nonneg _)

/-- `|𝔓_u(Γ) - 𝔓_v(Γ)| ≤ ‖u - v‖ 𝔓(Γ)`. -/
lemma abs_dirBdryOn_sub_le (u v : E2) :
    |ℓ.dirBdryOn u Γ - ℓ.dirBdryOn v Γ| ≤ ‖u - v‖ * ℓ.bdryOn Γ := by
  have hi := fun u => h.integrableOn_dir hΓ (measurable_unitNormal Γ) (norm_unitNormal Γ) u
  rw [StdPair.dirBdryOn, StdPair.dirBdryOn, ← integral_sub (hi u) (hi v), StdPair.bdryOn,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h.integrableOn_ρbar hΓ).const_mul _) ?_
  filter_upwards [ae_restrict_mem hΓ.measurableSet] with x hx
  have hρ := h.ρbar_pos (hΓ.subset hx)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos hρ, mul_comm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ hρ.le
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← inner_sub_right]
  simpa [norm_unitNormal] using abs_real_inner_le_norm (unitNormal Γ x) (u - v)

/-- `𝔓_u(Γ) ≤ 𝔓(Γ)` for a unit vector `u`. -/
lemma dirBdryOn_le {u : E2} (hu : ‖u‖ = 1) : ℓ.dirBdryOn u Γ ≤ ℓ.bdryOn Γ := by
  refine setIntegral_mono_on (h.integrableOn_dir hΓ (measurable_unitNormal Γ) (norm_unitNormal Γ) u)
    (h.integrableOn_ρbar hΓ) hΓ.measurableSet fun x hx => ?_
  refine mul_le_of_le_one_right (h.ρbar_pos (hΓ.subset hx)).le ?_
  simpa [hu, norm_unitNormal] using abs_real_inner_le_norm (unitNormal Γ x) u

/-- `𝔓` is additive on disjoint curves. -/
lemma bdryOn_union {Δ : Set E2} (hΔ : ℓ.IsCurve Δ) (hd : Disjoint Γ Δ) :
    ℓ.bdryOn (Γ ∪ Δ) = ℓ.bdryOn Γ + ℓ.bdryOn Δ :=
  setIntegral_union hd hΔ.measurableSet (h.integrableOn_ρbar hΓ) (h.integrableOn_ρbar hΔ)

/-- `𝔓_u` is additive on disjoint curves. -/
lemma dirBdryOn_union {Δ : Set E2} (hΔ : ℓ.IsCurve Δ) (hΓΔ : ℓ.IsCurve (Γ ∪ Δ))
    (hd : Disjoint Γ Δ) (u : E2) :
    ℓ.dirBdryOn u (Γ ∪ Δ) = ℓ.dirBdryOn u Γ + ℓ.dirBdryOn u Δ := by
  have hn := hΓΔ.isUnitNormal
  rw [hΓ.dirBdryOn_eq (hn.mono subset_union_left), hΔ.dirBdryOn_eq (hn.mono subset_union_right)]
  exact setIntegral_union hd hΔ.measurableSet (h.integrableOn_dir hΓ hn.measurable hn.norm_eq_one u)
    (h.integrableOn_dir hΔ hn.measurable hn.norm_eq_one u)

/-- The crossing formula for `𝔓_u`: `𝔓_u(Γ) = ∫_ℝ ∑_{x ∈ Γ, ⟨x,v⟩ = r} ρ(x) dr` if `u ⟂ v` are unit
vectors. -/
theorem ofReal_dirBdryOn {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ENNReal.ofReal (ℓ.dirBdryOn u Γ) =
      ∫⁻ r, ∑' x : {x | x ∈ Γ ∧ ⟪x, v⟫ = r}, ENNReal.ofReal (ℓ.ρbar x) := by
  classical
  have hn := hΓ.isUnitNormal
  -- a Borel function equal to `ρ` on `closure D`
  let g : E2 → ℝ≥0∞ := (closure ℓ.D).piecewise (fun x => ENNReal.ofReal (ℓ.ρbar x)) fun _ => 0
  have hg : Measurable g := ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn h.continuousOn_ρbar) continuousOn_const
    isClosed_closure.measurableSet
  have hge : ∀ x ∈ Γ, g x = ENNReal.ofReal (ℓ.ρbar x) := fun x hx =>
    piecewise_eq_of_mem _ _ _ (hΓ.subset hx)
  have hc := hn.crossing hΓ.measurableSet hΓ.covered hu hv huv hg
  rw [StdPair.dirBdryOn, ofReal_integral_eq_lintegral_ofReal
    (h.integrableOn_dir hΓ hn.measurable hn.norm_eq_one u) (by
      filter_upwards [ae_restrict_mem hΓ.measurableSet] with x hx using
        mul_nonneg (h.ρbar_pos (hΓ.subset hx)).le (abs_nonneg _))]
  calc ∫⁻ x in Γ, ENNReal.ofReal (ℓ.ρbar x * |⟪unitNormal Γ x, u⟫|) ∂μH[1]
      = ∫⁻ x in Γ, g x * ‖⟪unitNormal Γ x, u⟫‖ₑ ∂μH[1] := by
        refine setLIntegral_congr_fun hΓ.measurableSet fun x hx => ?_
        rw [hge x hx, ENNReal.ofReal_mul (h.ρbar_pos (hΓ.subset hx)).le, ← ofReal_norm,
          Real.norm_eq_abs]
    _ = _ := by
        rw [hc]
        exact lintegral_congr fun r => tsum_congr fun x => hge x x.2.1

/-- `∫_0^π 𝔓_{u_θ}(Γ) dθ = 2 𝔓(Γ)`. -/
theorem integral_dirBdryOn :
    ∫ θ in (0 : ℝ)..Real.pi, ℓ.dirBdryOn (dirU θ) Γ = 2 * ℓ.bdryOn Γ := by
  have hfin : IsFiniteMeasure ((μH[1] : Measure E2).restrict Γ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΓ.length_lt_top⟩
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have hint := integrable_uncurry_dir (μ := volume.restrict (Ioc 0 Real.pi))
    (h.integrableOn_ρbar hΓ) (measurable_unitNormal Γ)
    (norm_unitNormal Γ)
  simp only [StdPair.dirBdryOn]
  rw [integral_integral_swap hint, StdPair.bdryOn, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_abs_inner_dirU (norm_unitNormal Γ x), mul_comm]

lemma bddAbove_dirBdryOn : BddAbove (range fun u : Metric.sphere (0 : E2) 1 => ℓ.dirBdryOn u Γ) :=
  ⟨ℓ.bdryOn Γ, by
    rintro _ ⟨u, rfl⟩
    exact h.dirBdryOn_le hΓ (mem_sphere_zero_iff_norm.1 u.2)⟩

lemma dirBdryOn_le_iSup {u : E2} (hu : ‖u‖ = 1) :
    ℓ.dirBdryOn u Γ ≤ ⨆ v : Metric.sphere (0 : E2) 1, ℓ.dirBdryOn v Γ :=
  le_ciSup (h.bddAbove_dirBdryOn hΓ) ⟨u, mem_sphere_zero_iff_norm.2 hu⟩

omit h hΓ in
/-- `θ ↦ 𝔓_{u_θ}(Γ)` is continuous. -/
lemma continuous_dirBdryOn (h : P.IsGenStdPair ℓ) (hΓ : ℓ.IsCurve Γ) :
    Continuous fun u => ℓ.dirBdryOn u Γ := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ℓ.bdryOn Γ)) fun u v => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (h.bdryOn_nonneg hΓ), mul_comm]
  exact h.abs_dirBdryOn_sub_le hΓ u v

/-- `𝔓(Γ) ≤ (π/2) sup_v 𝔓_v(Γ)`. -/
lemma bdryOn_le :
    ℓ.bdryOn Γ ≤ Real.pi / 2 * ⨆ v : Metric.sphere (0 : E2) 1, ℓ.dirBdryOn v Γ := by
  have h1 := h.integral_dirBdryOn hΓ
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, ℓ.dirBdryOn (dirU θ) Γ ≤
      ∫ _θ in (0 : ℝ)..Real.pi, ⨆ v : Metric.sphere (0 : E2) 1, ℓ.dirBdryOn v Γ := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (((h.continuous_dirBdryOn hΓ).comp continuous_dirU).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun θ _ => h.dirBdryOn_le_iSup hΓ (norm_dirU θ)
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  linarith

end Params.IsGenStdPair

/-! ## The functionals of a pair -/

namespace Params.IsGenStdPair

variable {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ)
include h

/-- **Paper `eq:crofton`** `∫_0^π 𝔓_{u_θ}(ℓ) dθ = 2 𝔓(ℓ)` and, for each unit vector `u`,
`𝔓_u(ℓ) ≤ 𝔓(ℓ) ≤ (π/2) sup_v 𝔓_v(ℓ)`. The same holds for a curve `Γ ⊂ closure D`:
`integral_dirBdryOn`, `dirBdryOn_le`, `bdryOn_le`. -/
theorem crofton :
    ∫ θ in (0 : ℝ)..Real.pi, ℓ.dirBdry (dirU θ) = 2 * ℓ.bdry ∧
    ∀ u : E2, ‖u‖ = 1 → ℓ.dirBdry u ≤ ℓ.bdry ∧
      ℓ.bdry ≤ Real.pi / 2 * ⨆ v : Metric.sphere (0 : E2) 1, ℓ.dirBdry v :=
  ⟨h.integral_dirBdryOn h.isCurve_frontier, fun _ hu =>
    ⟨h.dirBdryOn_le h.isCurve_frontier hu, h.bdryOn_le h.isCurve_frontier⟩⟩

/-- If `B(0,r₀) ⊂ D` and `m ≤ ρ` on `D`, then `𝔓_u(ℓ) ≥ 2 r₀ m` for all unit vectors `u`: a line
that meets `D` meets `∂D`. -/
lemma le_dirBdry {r₀ m : ℝ} (hball : Metric.ball 0 r₀ ⊆ ℓ.D) (hm : 0 ≤ m)
    (hle : ∀ z ∈ ℓ.D, m ≤ ℓ.ρ z) {u : E2} (hu : ‖u‖ = 1) : 2 * r₀ * m ≤ ℓ.dirBdry u := by
  have hle' : ∀ z ∈ closure ℓ.D, m ≤ ℓ.ρbar z := fun z hz => by
    have hne : NeBot (𝓝[ℓ.D] z) := mem_closure_iff_nhdsWithin_neBot.1 hz
    refine ge_of_tendsto (h.tendsto_ρbar hz) ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ using hle ξ hξ
  set v := rot90 u with hv
  have hv1 : ‖v‖ = 1 := (norm_rot90 u).trans hu
  have huv : ⟪u, v⟫ = 0 := by rw [real_inner_comm, hv, inner_rot90_self]
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have key : ENNReal.ofReal (2 * r₀ * m) ≤ ENNReal.ofReal (ℓ.dirBdry u) := by
    rw [StdPair.dirBdry, h.ofReal_dirBdryOn h.isCurve_frontier hu hv1 huv]
    calc ENNReal.ofReal (2 * r₀ * m) = ∫⁻ _r in Ioo (-r₀) r₀, ENNReal.ofReal m := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hm]
          congr 1; ring
      _ ≤ ∫⁻ r in Ioo (-r₀) r₀, ∑' x : {x | x ∈ frontier ℓ.D ∧ ⟪x, v⟫ = r},
            ENNReal.ofReal (ℓ.ρbar x) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
          have hmem : r • v ∈ ℓ.D := hball (by
            rw [mem_ball_zero_iff, norm_smul, hv1, mul_one, Real.norm_eq_abs]
            exact abs_lt.2 hr')
          obtain ⟨s, -, hs⟩ := exists_exit h.graph.isOpen h.graph.admissible.isBounded hmem hu0
          have hin : ⟪r • v + s • u, v⟫ = r := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, huv,
              real_inner_self_eq_norm_sq, hv1]
            ring
          refine le_trans (ENNReal.ofReal_le_ofReal (hle' _ (frontier_subset_closure hs))) ?_
          exact le_tsum (fun x : {x | x ∈ frontier ℓ.D ∧ ⟪x, v⟫ = r} =>
            ENNReal.ofReal (ℓ.ρbar x)) ⟨r • v + s • u, hs, hin⟩
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact (ENNReal.ofReal_le_ofReal_iff (h.dirBdryOn_nonneg h.isCurve_frontier u)).1 key

/-- The infimum of `𝔓_u(ℓ)` is positive. -/
lemma exists_pos_le_dirBdry : ∃ c > 0, ∀ u : E2, ‖u‖ = 1 → c ≤ ℓ.dirBdry u := by
  obtain ⟨m, hm, hle⟩ := h.exists_le_ρ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h.graph.isOpen 0 h.graph.zero_mem
  exact ⟨2 * r * m, by positivity, fun u hu => h.le_dirBdry hball hm.le hle hu⟩

lemma bdry_nonneg : 0 ≤ ℓ.bdry := h.bdryOn_nonneg h.isCurve_frontier

lemma dirBdry_nonneg (u : E2) : 0 ≤ ℓ.dirBdry u := h.dirBdryOn_nonneg h.isCurve_frontier u

lemma dirBdry_le {u : E2} (hu : ‖u‖ = 1) : ℓ.dirBdry u ≤ ℓ.bdry :=
  h.dirBdryOn_le h.isCurve_frontier hu

lemma dirBdry_pos {u : E2} (hu : ‖u‖ = 1) : 0 < ℓ.dirBdry u :=
  let ⟨_, hc, hle⟩ := h.exists_pos_le_dirBdry; hc.trans_le (hle u hu)

lemma bdry_pos : 0 < ℓ.bdry := (h.dirBdry_pos (norm_dirU 0)).trans_le (h.dirBdry_le (norm_dirU 0))

/-- There is a unit vector that minimises `𝔓_u(ℓ)`. -/
lemma exists_min_dirBdry :
    ∃ u₀ : E2, ‖u₀‖ = 1 ∧ ∀ u : E2, ‖u‖ = 1 → ℓ.dirBdry u₀ ≤ ℓ.dirBdry u := by
  obtain ⟨u₀, h0, h1⟩ := (isCompact_sphere (0 : E2) 1).exists_isMinOn
    ⟨dirU 0, mem_sphere_zero_iff_norm.2 (norm_dirU 0)⟩
    (h.continuous_dirBdryOn h.isCurve_frontier).continuousOn
  exact ⟨u₀, mem_sphere_zero_iff_norm.1 h0, fun u hu => h1 (mem_sphere_zero_iff_norm.2 hu)⟩

end Params.IsGenStdPair

/-! ## The functional `W(ℓ)` -/

instance : Nonempty (Metric.sphere (0 : E2) 1) :=
  ⟨⟨dirU 0, mem_sphere_zero_iff_norm.2 (norm_dirU 0)⟩⟩

namespace Params.IsGenStdPair

variable {P : Params} {ℓ : StdPair} (h : P.IsGenStdPair ℓ)
include h

lemma iInf_dirBdry_le {u : E2} (hu : ‖u‖ = 1) :
    ⨅ v : Metric.sphere (0 : E2) 1, ℓ.dirBdry v ≤ ℓ.dirBdry u :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact h.dirBdry_nonneg v⟩
    (⟨u, mem_sphere_zero_iff_norm.2 hu⟩ : Metric.sphere (0 : E2) 1)

/-- `min_u 𝔓_u(ℓ) > 0`. -/
lemma iInf_dirBdry_pos : 0 < ⨅ v : Metric.sphere (0 : E2) 1, ℓ.dirBdry v := by
  obtain ⟨c, hc, hle⟩ := h.exists_pos_le_dirBdry
  exact hc.trans_le (le_ciInf fun v => hle v (mem_sphere_zero_iff_norm.1 v.2))

/-- The infimum is attained at each vector that minimises `𝔓_u(ℓ)` (see `exists_min_dirBdry`). -/
lemma iInf_dirBdry_eq {u₀ : E2} (hu₀ : ‖u₀‖ = 1)
    (hmin : ∀ u : E2, ‖u‖ = 1 → ℓ.dirBdry u₀ ≤ ℓ.dirBdry u) :
    ⨅ v : Metric.sphere (0 : E2) 1, ℓ.dirBdry v = ℓ.dirBdry u₀ :=
  le_antisymm (h.iInf_dirBdry_le hu₀) (le_ciInf fun v => hmin v (mem_sphere_zero_iff_norm.1 v.2))

end Params.IsGenStdPair

/-- The parameter `Λ ≥ 1` of Paper `def:W`. -/
structure WParams where
  Λ : ℝ
  one_le_Λ : 1 ≤ Λ

namespace WParams

variable (w : WParams) {P : Params} {ℓ : StdPair}

/-- **Paper `def:W`** (**Paper `eq:new-idea`**) `W(ℓ) = 𝔓(ℓ) + Λ min_{‖u‖=1} 𝔓_u(ℓ)`. The minimum is written
as an infimum; it is attained, see `exists_pairW_eq`. -/
def pairW (ℓ : StdPair) : ℝ := ℓ.bdry + w.Λ * ⨅ u : Metric.sphere (0 : E2) 1, ℓ.dirBdry u

lemma Λ_pos : 0 < w.Λ := one_pos.trans_le w.one_le_Λ

lemma one_add_Λ_pos : 0 < 1 + w.Λ := by linarith [w.one_le_Λ]

/-- `W(ℓ) ≤ 𝔓(ℓ) + Λ 𝔓_u(ℓ)` for every unit vector `u`. -/
lemma pairW_le_add (h : P.IsGenStdPair ℓ) {u : E2} (hu : ‖u‖ = 1) :
    w.pairW ℓ ≤ ℓ.bdry + w.Λ * ℓ.dirBdry u :=
  add_le_add_right (mul_le_mul_of_nonneg_left (h.iInf_dirBdry_le hu) w.Λ_pos.le) _

/-- `W(ℓ) = 𝔓(ℓ) + Λ 𝔓_{u₀}(ℓ)` for a unit vector `u₀` that minimises `𝔓_u(ℓ)`. -/
lemma exists_pairW_eq (h : P.IsGenStdPair ℓ) : ∃ u₀ : E2, ‖u₀‖ = 1 ∧
    (∀ u : E2, ‖u‖ = 1 → ℓ.dirBdry u₀ ≤ ℓ.dirBdry u) ∧
    w.pairW ℓ = ℓ.bdry + w.Λ * ℓ.dirBdry u₀ := by
  obtain ⟨u₀, h0, h1⟩ := h.exists_min_dirBdry
  exact ⟨u₀, h0, h1, by rw [pairW, h.iInf_dirBdry_eq h0 h1]⟩

/-- `𝔓(ℓ) ≤ W(ℓ)`. -/
lemma bdry_le_pairW (h : P.IsGenStdPair ℓ) : ℓ.bdry ≤ w.pairW ℓ :=
  le_add_of_nonneg_right (mul_nonneg w.Λ_pos.le h.iInf_dirBdry_pos.le)

/-- `W(ℓ) ≤ (1 + Λ) 𝔓(ℓ)`. -/
lemma pairW_le (h : P.IsGenStdPair ℓ) : w.pairW ℓ ≤ (1 + w.Λ) * ℓ.bdry := by
  have := mul_le_mul_of_nonneg_left (h.dirBdry_le (norm_dirU 0)) w.Λ_pos.le
  linarith [w.pairW_le_add h (norm_dirU 0)]

lemma pairW_pos (h : P.IsGenStdPair ℓ) : 0 < w.pairW ℓ := h.bdry_pos.trans_le (w.bdry_le_pairW h)

lemma pairW_nonneg (h : P.IsGenStdPair ℓ) : 0 ≤ w.pairW ℓ := (w.pairW_pos h).le

end WParams

/-! ## Invariance under the isometries of the chart -/

/-- A unit normal is mapped to a unit normal by the isometry `x ↦ O x + b`. -/
lemma IsUnitNormal.image {A : Set E2} {n : E2 → E2} (hn : IsUnitNormal A n) (O : E2 ≃ₗᵢ[ℝ] E2)
    (b : E2) : IsUnitNormal ((fun x => O x + b) '' A) fun y => O (n (O.symm (y - b))) := by
  refine ⟨O.continuous.measurable.comp (hn.measurable.comp
    (O.symm.continuous.comp (continuous_id.sub continuous_const)).measurable),
    fun x => by rw [O.norm_map, hn.norm_eq_one], fun σ K hσ => ?_⟩
  have hτ : LipschitzWith K fun t => O.symm (σ t - b) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [O.symm.dist_map, dist_sub_right]
    exact hσ.dist_le_mul s t
  filter_upwards [hn.orthogonal _ K hτ, hσ.ae_differentiableAt_real] with t ht hd htA
  obtain ⟨x, hx, hxt⟩ := htA
  have e1 : O.symm (σ t - b) = x := by rw [← hxt]; simp
  have e2 : deriv (fun t => O.symm (σ t - b)) t = O.symm (deriv σ t) :=
    (O.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hd.hasDerivAt.sub_const b)).deriv
  have h1 := ht (show O.symm (σ t - b) ∈ A from e1 ▸ hx)
  rw [e2, ← O.inner_map_map, O.apply_symm_apply] at h1
  exact h1

section Isometry

variable {P : Params} {ℓ ℓ' : StdPair} (h : P.IsGenStdPair ℓ) (O : E2 ≃ₗᵢ[ℝ] E2) (b : E2)
  (hD : ℓ'.D = (fun x => O x + b) '' ℓ.D) (hρ : ∀ x ∈ ℓ.D, ℓ'.ρ (O x + b) = ℓ.ρ x)
include h hD hρ

/-- If the chart is changed by the isometry `x ↦ O x + b`, then `𝔓(ℓ') = 𝔓(ℓ)` and
`𝔓_{Ou}(ℓ') = 𝔓_u(ℓ)`. -/
lemma bdry_isometry : ℓ'.bdry = ℓ.bdry ∧ ∀ u, ℓ'.dirBdry (O u) = ℓ.dirBdry u := by
  let φ : E2 ≃ᵢ E2 := O.toIsometryEquiv.trans (IsometryEquiv.addRight b)
  have hφ : ∀ x, φ x = O x + b := fun x => rfl
  have hfr : frontier ℓ'.D = φ '' frontier ℓ.D := by
    rw [hD]; exact (φ.toHomeomorph.image_frontier ℓ.D).symm
  have hbar : ∀ x ∈ closure ℓ.D, ℓ'.ρbar (φ x) = ℓ.ρbar x := by
    intro x hx
    have hD' : ℓ'.D = φ '' ℓ.D := hD
    refine extendFrom_eq ?_ ?_
    · have := φ.toHomeomorph.image_closure ℓ.D
      rw [hD']; exact this ▸ mem_image_of_mem φ hx
    · have e : 𝓝[ℓ'.D] (φ x) = map φ (𝓝[ℓ.D] x) := by
        rw [hD']; exact (φ.toHomeomorph.isEmbedding.map_nhdsWithin_eq ℓ.D x).symm
      rw [e, tendsto_map'_iff]
      refine (h.tendsto_ρbar hx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (hρ y hy).symm
  have hmp := φ.measurePreserving_hausdorffMeasure 1
  have hemb := φ.toHomeomorph.measurableEmbedding
  have hm : MeasurableSet (frontier ℓ.D) := isClosed_frontier.measurableSet
  have hc := h.isCurve_frontier
  refine ⟨?_, fun u => ?_⟩
  · rw [StdPair.bdry, StdPair.bdryOn, hfr, hmp.setIntegral_image_emb hemb]
    exact setIntegral_congr_fun hm fun x hx => hbar x (frontier_subset_closure hx)
  · have hn := hc.isUnitNormal
    have hn' := hn.image O b
    have hcov' : CurveCovered (φ '' frontier ℓ.D) := by
      obtain ⟨σ, h1, h2⟩ := hc.covered
      refine ⟨fun k t => φ (σ k t), fun k => ?_, ?_⟩
      · obtain ⟨K, hK⟩ := h1 k
        exact ⟨1 * K, φ.isometry.lipschitzWith.comp hK⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨k, t, rfl⟩ := mem_iUnion.1 (h2 hx)
        exact mem_iUnion.2 ⟨k, t, rfl⟩
    have hm' : MeasurableSet (φ '' frontier ℓ.D) := by
      rw [← hfr]; exact isClosed_frontier.measurableSet
    have e1 : ℓ'.dirBdry (O u) = ∫ y in φ '' frontier ℓ.D,
        ℓ'.ρbar y * |⟪O (unitNormal (frontier ℓ.D) (O.symm (y - b))), O u⟫| ∂μH[1] := by
      rw [StdPair.dirBdry, StdPair.dirBdryOn, hfr]
      refine integral_congr_ae ?_
      filter_upwards [IsUnitNormal.ae_abs_inner_eq hm' hcov' hn'
        (isUnitNormal_unitNormal hm' hcov')] with y hy
      simp only [hy (O u)]
    rw [e1, hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun hm fun x hx => ?_
    have := hbar x (frontier_subset_closure hx)
    rw [hφ] at this
    simp only [O.inner_map_map, hφ, add_sub_cancel_right, O.symm_apply_apply, this]

/-- Remark, not used in the proofs. `W(ℓ)` does not change if the coordinates in `D` are rotated (or translated); `G` plays no role. -/
theorem pairW_isometry (w : WParams) : w.pairW ℓ' = w.pairW ℓ := by
  obtain ⟨h0, h1⟩ := bdry_isometry h O b hD hρ
  let e : Metric.sphere (0 : E2) 1 ≃ Metric.sphere (0 : E2) 1 :=
    O.toEquiv.subtypeEquiv fun x => by simp
  have e2 : (⨅ u : Metric.sphere (0 : E2) 1, ℓ'.dirBdry u) =
      ⨅ u : Metric.sphere (0 : E2) 1, ℓ.dirBdry u :=
    (e.iInf_congr fun u => h1 u).symm
  rw [WParams.pairW, WParams.pairW, h0, e2]

end Isometry

end Billiard3D

end
