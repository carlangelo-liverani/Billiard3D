module

public import Billiard3D.Setting.BilliardMeasure

/-!
# The billiard measure seen from larger spheres (proof of Paper `lem:sources`)

Every line that leaves the ball `B(c,r)` crosses the larger sphere `S(c,R)` once on its way out. In
terms of lines the measures `⟪p,n⟫ dA dω` of the two spheres coincide (`lintegral_exitAt`), so the
measure of the small sphere is the image of the one of the large sphere, restricted to the lines
that meet `B(c,r)`. In Paper, `exitAt c r (z,p) = ι(z,p)`.
-/

@[expose] public section

open Metric RealInnerProductSpace MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Billiard3D

section Spheres

variable {c : E3} {r R : ℝ} {y : E3 × E3}

lemma tanS_add (hp : ‖y.2‖ = 1) (t : ℝ) : tanS c (y.1 + t • y.2, y.2) = tanS c y + t := by
  have e : y.1 + t • y.2 - c = (y.1 - c) + t • y.2 := by abel
  simp only [tanS, e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
  ring

lemma tanH_add (hp : ‖y.2‖ = 1) (t : ℝ) : tanH c r (y.1 + t • y.2, y.2) = tanH c r y := by
  have e : y.1 + t • y.2 - c = (y.1 - c) + t • y.2 := by abel
  rw [tanH_eq (y := (y.1 + t • y.2, y.2)) hp, tanH_eq hp, tanS_add hp]
  simp only [e]
  rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs]
  simp only [tanS]
  ring

/-- `exitAt` depends only on the line. -/
lemma exitAt_add (hp : ‖y.2‖ = 1) (t : ℝ) : exitAt c r (y.1 + t • y.2, y.2) = exitAt c r y := by
  simp only [exitAt, tanS_add hp, tanH_add hp]
  refine Prod.ext ?_ rfl
  simp only
  module

/-- The measure of a sphere in terms of the one of a larger concentric sphere. -/
theorem lintegral_outMeasure_larger (hr : 0 < r) (hR : r < R) {f : E3 × E3 → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂outMeasure c r =
      ∫⁻ x, (meets c r).indicator (fun x => f (exitAt c r x)) x ∂outMeasure c R := by
  have hm : Measurable ((meets c r).indicator fun x => f (exitAt c r x)) :=
    (hf.comp measurable_exitAt).indicator measurableSet_meets
  rw [lintegral_exitAt hr hf, lintegral_exitAt (hr.trans hR) hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lineMeasure] with y hy
  have hsub : y ∈ meets c r → y ∈ meets c R := fun h => by
    have h' : tanH c r y < 0 := h
    show tanH c R y < 0
    rw [tanH_eq hy] at h' ⊢
    nlinarith
  have hiff : exitAt c R y ∈ meets c r ↔ y ∈ meets c r := by
    show tanH c r (exitAt c R y) < 0 ↔ tanH c r y < 0
    rw [exitAt, tanH_add hy]
  have he : exitAt c r (exitAt c R y) = exitAt c r y := by
    conv_lhs => rw [show exitAt c R y = (y.1 + (-tanS c y + √(-tanH c R y)) • y.2, y.2) from rfl]
    exact exitAt_add hy _
  by_cases h : y ∈ meets c r
  · rw [indicator_of_mem h, indicator_of_mem (hsub h), indicator_of_mem (hiff.2 h), he]
  · rw [indicator_of_notMem h]
    by_cases h' : y ∈ meets c R
    · rw [indicator_of_mem h', indicator_of_notMem (mt hiff.1 h)]
    · rw [indicator_of_notMem h']

end Spheres

namespace Table

variable {T : Table} {τmin s d : ℝ}

/-- The point of `Σ_♭` on the line that leaves the obstacle `(i,0)` and passes through `z = c_i +
(r_i+d) n` with velocity `p`: `π_♭(z,p)` in the paper. -/
def srcPt (T : Table) (s d : ℝ) (i : Fin T.k) (n p : E3) : E3 × E3 :=
  flow0 s (exitAt (T.ctr i 0) (T.radius i) (T.ctr i 0 + (T.radius i + d) • n, p))

/-- The directions `𝒪(z)` of the lines through `z = c_i + (r_i+d) n` that come from the interior of
the obstacle. -/
def srcDir (T : Table) (d : ℝ) (i : Fin T.k) (n : E3) : Set E3 :=
  {p | 0 < ⟪p, n⟫ ∧ (T.ctr i 0 + (T.radius i + d) • n, p) ∈ meets (T.ctr i 0) (T.radius i)}

lemma measurable_srcPt (i : Fin T.k) : Measurable fun x : E3 × E3 => T.srcPt s d i x.1 x.2 :=
  (continuous_flow0 s).measurable.comp (measurable_exitAt.comp (by fun_prop))

/-- `μ^♭` as an integral over the sources `z = c_i + (r_i+d) n`. -/
theorem lintegral_muFlat_sources (hg : T.SepBound τmin) (hs : s < τmin) (hd : 0 < d)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(T.muFlat s) = (T.cellMeasure univ)⁻¹ * ∑ i, ENNReal.ofReal ((T.radius i + d) ^ 2) *
      ∫⁻ n, ∫⁻ p in T.srcDir d i n, f (T.srcPt s d i n p) * ENNReal.ofReal ⟪p, n⟫ ∂area ∂area := by
  have hF : Measurable (flow0 s : E3 × E3 → E3 × E3) := (continuous_flow0 s).measurable
  rw [muFlat_eq hg hs, lintegral_map hf hF, mu, lintegral_smul_measure, smul_eq_mul, cellMeasure,
    lintegral_sum_measure, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := T.radius_pos i
  change ∫⁻ x, f (flow0 s x) ∂outMeasure (T.ctr i 0) (T.radius i) = _
  have hm : Measurable ((meets (T.ctr i 0) (T.radius i)).indicator
      fun x => f (flow0 s (exitAt (T.ctr i 0) (T.radius i) x))) :=
    ((hf.comp hF).comp measurable_exitAt).indicator measurableSet_meets
  rw [lintegral_outMeasure_larger hr (by linarith : T.radius i < T.radius i + d)
    (f := fun x => f (flow0 s x)) (hf.comp hF), lintegral_outMeasure' (by linarith) hm]
  congr 1
  refine lintegral_congr fun n => ?_
  have hS : MeasurableSet (T.srcDir d i n) :=
    (measurableSet_lt (f := fun _ => (0 : ℝ)) (g := fun p : E3 => ⟪p, n⟫) measurable_const
      (by fun_prop)).inter ((measurableSet_meets (c := T.ctr i 0) (r := T.radius i)).preimage
        (by fun_prop : Measurable fun p : E3 => (T.ctr i 0 + (T.radius i + d) • n, p)))
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun p => ?_
  by_cases h : p ∈ T.srcDir d i n
  · rw [indicator_of_mem h, indicator_of_mem h.2]; rfl
  · rw [indicator_of_notMem h]
    by_cases h' : 0 < ⟪p, n⟫
    · rw [indicator_of_notMem fun h2 => h ⟨h', h2⟩, zero_mul]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h'), mul_zero]

end Table

end Billiard3D
