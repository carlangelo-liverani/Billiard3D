module

public import Billiard3D.Steps.CurveCrossing
public import Billiard3D.StandardPairs.BoundaryFunctional

/-!
# The tangency cut (Paper `sec:onecut`)

`ℓ` is a standard pair of the table `T`, near tangency with the obstacle `(i,z)`
(`Table.NearTangent`; a step of type N gives this, by `Table.types`), and `h = T.hAt ℓ i z`. The
function `h` is given by a formula which is continuous on the closure of `D`, so its extension to
`∂D` is `h` itself.

* `Table.Ac`, `Table.An`: `A^c = ∂D ∩ {h < 0}`, `A^n = ∂D ∩ {h ≥ 0}`; `Table.normal₀`: `ς̂_G(0)`;
  `Table.thetaD`: `θ_δ`; `Params.rhoD`: `ϱ_δ`; `Table.δcut`: the threshold for `δ`, which gives
  `θ_δ ≤ 1/2`.
* `Table.theta_delta`: Paper `eq:theta-delta`.
* `Table.volume_S₀`: `𝒮₀` is Lebesgue null and the integrals on `D` split in `D_c` and `D_f`.
* `Table.isCurve_S₀`: `𝒮₀` has finite length (the paper uses this without saying it; it follows from the
  proof of `lem:dir-projection`, with `ρ = 1`).
* `Table.dir_projection`: Paper `lem:dir-projection`, with `eq:S0-proj`.
* `Table.thin_direction`: Paper `eq:thin-direction`.
* `Table.one_cut`: Paper `prop:one-cut` (`eq:one-cut-W`).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## The tangency cut: definitions -/

namespace Table

section Defs

variable (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ)

/-- `A^c = ∂D ∩ {h < 0}`, the part of `∂D` on the colliding side. -/
def Ac : Set E2 := {x | x ∈ frontier W.D ∧ T.hAt W i z x < 0}

/-- `A^n = ∂D ∩ {h ≥ 0}`, the part of `∂D` on the other side. -/
def An : Set E2 := {x | x ∈ frontier W.D ∧ 0 ≤ T.hAt W i z x}

/-- `ς̂_G(0)`. -/
def normal₀ : E2 := T.unitNormal W i z 0

/-- `θ_δ = sup_{ξ ∈ D} ‖ς̂_G(ξ) - ς̂_G(0)‖`. -/
def thetaD : ℝ := sSup ((fun ξ => ‖T.unitNormal W i z ξ - T.normal₀ W i z‖) '' W.D)

end Defs

/-- The threshold for `δ` in Paper `sec:onecut`, depending only on the table, `b`, `Z` and `γ`. -/
def δcut (T : Table) (c : TableConst) (b Z γ : ℝ) : ℝ :=
  min (T.δtg c b) ((4 * (T.Cn c b + 1) * (1 + Z))⁻¹ ^ (1 / γ))

end Table

/-- The distortion `e^{𝔠(2δ)^γ}` of the density. -/
def Params.distE (P : Params) : ℝ := Real.exp (P.c * (2 * P.δ) ^ P.γ)

/-- `ϱ_δ = e^{𝔠(2δ)^γ} (1 - θ)⁻¹`. -/
def Params.rhoD (P : Params) (θ : ℝ) : ℝ := P.distE * (1 - θ)⁻¹

lemma Params.one_le_distE (P : Params) : 1 ≤ P.distE :=
  Real.one_le_exp (mul_nonneg P.c_pos.le (Real.rpow_nonneg (by linarith [P.δ_pos]) _))

lemma Table.Cn_nonneg (T : Table) {c : TableConst} {b : ℝ} (hb : 0 < b) : 0 ≤ T.Cn c b := by
  have := T.rmin_pos
  have := c.Cς_nonneg hb
  unfold Cn; positivity

lemma Table.δcut_pos (T : Table) {c : TableConst} {b Z γ : ℝ} (hb : 0 < b) (hZ : 0 ≤ Z) :
    0 < T.δcut c b Z γ := by
  have := T.Cn_nonneg (c := c) hb
  exact lt_min (T.δtg_pos hb) (Real.rpow_pos_of_pos (by positivity) _)

/-! ## Plane linear algebra -/

/-- Bessel in the plane, with equality. -/
lemma sq_add_sq_of_orthonormal {e e' u : E2} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (h : ⟪e, e'⟫ = 0) :
    ⟪u, e⟫ ^ 2 + ⟪u, e'⟫ ^ 2 = ‖u‖ ^ 2 := by
  have h1 := eq_smul_rot90 he h
  set c := ⟪rot90 e, e'⟫
  have h2 : c ^ 2 = 1 := by
    have : ‖e'‖ ^ 2 = 1 := by rw [he']; norm_num
    rw [h1, norm_smul, mul_pow, norm_rot90, he, Real.norm_eq_abs, sq_abs] at this
    linarith
  have h3 : ⟪u, e'⟫ ^ 2 = ⟪u, rot90 e⟫ ^ 2 := by
    rw [h1, real_inner_smul_right, mul_pow, h2, one_mul]
  have h4 := norm_sq_E2 e
  rw [he] at h4
  rw [h3, inner_E2, inner_E2, norm_sq_E2 u, rot90_zero, rot90_one]
  linear_combination (u 0 ^ 2 + u 1 ^ 2) * (-h4)

namespace Table

variable {T : Table} {i : Fin T.k} {z : Fin 3 → ℤ} {P : Params} {ℓ : StdPair}

section Geometry

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
  (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)

include hℓ in
/-- `h` extends continuously to the closure of `D`: the extension is given by the same formula. -/
lemma continuousOn_hAt_closure : ContinuousOn (T.hAt ℓ.toStdGraph i z) (closure ℓ.D) :=
  fun ξ hξ => (contDiffAt_hAt (hℓ.graph.contDiff ξ hξ)).continuousAt.continuousWithinAt

include hℓ in
lemma fderiv_hAt_apply {ξ : E2} (hξ : ξ ∈ ℓ.D) (v : E2) :
    fderiv ℝ (T.hAt ℓ.toStdGraph i z) ξ v = ⟪∇ (T.hAt ℓ.toStdGraph i z) ξ, v⟫ := by
  have hd : DifferentiableAt ℝ (T.hAt ℓ.toStdGraph i z) ξ :=
    (contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hξ)).differentiableAt one_ne_zero
  rw [hd.hasGradientAt.hasFDerivAt.fderiv]
  rfl

lemma norm_unitNormal_le (W : StdGraph) (ξ : E2) : ‖T.unitNormal W i z ξ‖ ≤ 1 := by
  unfold unitNormal
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

lemma norm_sub_normal₀_le (W : StdGraph) {ξ : E2} (hξ : ξ ∈ W.D) :
    ‖T.unitNormal W i z ξ - T.normal₀ W i z‖ ≤ T.thetaD W i z :=
  le_csSup ⟨2, by
    rintro _ ⟨ζ, -, rfl⟩
    exact (norm_sub_le _ _).trans (by
      have := norm_unitNormal_le (T := T) (i := i) (z := z) W ζ
      have := norm_unitNormal_le (T := T) (i := i) (z := z) W 0
      unfold normal₀; linarith)⟩ (mem_image_of_mem _ hξ)

lemma thetaD_nonneg (W : StdGraph) : 0 ≤ T.thetaD W i z :=
  Real.sSup_nonneg (by rintro _ ⟨ζ, -, rfl⟩; exact norm_nonneg _)

include hP hℓ hN in
/-- **Paper `eq:theta-delta`** `θ_δ ≤ 2C(1+Z)δ^γ`, with `C = T.Cn c b` depending only on the table and on
`b`; moreover `ς̂_G(0)` is a unit vector. -/
theorem theta_delta (hδ : P.δ ≤ T.δtg P.toTableConst P.b) :
    ‖T.normal₀ ℓ.toStdGraph i z‖ = 1 ∧
    T.thetaD ℓ.toStdGraph i z = sSup ((fun ξ => ‖T.unitNormal ℓ.toStdGraph i z ξ -
      T.unitNormal ℓ.toStdGraph i z 0‖) '' ℓ.D) ∧
    T.thetaD ℓ.toStdGraph i z ≤ 2 * T.Cn P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ := by
  have h := (singularity hP hℓ hN hδ).2.2
  have h0 := hℓ.graph.zero_mem
  refine ⟨(h 0 h0 0 h0).1, rfl, csSup_le ((nonempty_of_mem h0).image _) ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (h ξ hξ 0 h0).2.1.trans (h ξ hξ 0 h0).2.2

include hP hℓ hN in
lemma thetaD_le_half (hδ : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ) :
    T.thetaD ℓ.toStdGraph i z ≤ 1 / 2 := by
  refine (theta_delta hP hℓ hN (hδ.trans (min_le_left _ _))).2.2.trans ?_
  have hC := T.Cn_nonneg (c := P.toTableConst) P.b_pos
  have hZ := P.Z_pos
  set C := T.Cn P.toTableConst P.b
  have h1 : P.δ ^ P.γ ≤ (4 * (C + 1) * (1 + P.Z))⁻¹ := by
    have h2 := Real.rpow_le_rpow P.δ_pos.le (hδ.trans (min_le_right _ _)) P.γ_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel P.γ_pos.ne', Real.rpow_one] at h2
  calc 2 * C * (1 + P.Z) * P.δ ^ P.γ ≤ 2 * (C + 1) * (1 + P.Z) * (4 * (C + 1) * (1 + P.Z))⁻¹ := by
        refine mul_le_mul ?_ h1 (Real.rpow_nonneg P.δ_pos.le _) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 2 := by field_simp; norm_num

include hP hℓ hN in
/-- On `D`, `⟪∇h, v⟫ < 0` if `⟪ς̂_G(0), v⟫ < -θ_δ`. -/
lemma fderiv_hAt_neg (hδ : P.δ ≤ T.δtg P.toTableConst P.b) {v : E2} (hv : ‖v‖ = 1)
    (hvn : ⟪T.normal₀ ℓ.toStdGraph i z, v⟫ < -T.thetaD ℓ.toStdGraph i z) {ξ : E2} (hξ : ξ ∈ ℓ.D) :
    fderiv ℝ (T.hAt ℓ.toStdGraph i z) ξ v < 0 := by
  rw [fderiv_hAt_apply hℓ hξ]
  have h1 := (singularity hP hℓ hN hδ).2.1.2.1 ξ hξ
  have hr := T.radius_pos i
  have h0 : 0 < ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by linarith
  have h2 : ∇ (T.hAt ℓ.toStdGraph i z) ξ =
      ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ • T.unitNormal ℓ.toStdGraph i z ξ := by
    rw [unitNormal, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have h3 : ⟪T.unitNormal ℓ.toStdGraph i z ξ, v⟫ < 0 := by
    have e : ⟪T.unitNormal ℓ.toStdGraph i z ξ - T.normal₀ ℓ.toStdGraph i z, v⟫ ≤
        T.thetaD ℓ.toStdGraph i z := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hv, mul_one]
      exact norm_sub_normal₀_le _ hξ
    rw [inner_sub_left] at e
    linarith
  rw [h2, real_inner_smul_left]
  exact mul_neg_of_pos_of_neg h0 h3

end Geometry

/-! ## The curves `𝒮₀`, `A^c`, `A^n` -/

section Curves

variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
  (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)

include hℓ in
lemma isCurve_An : ℓ.IsCurve (T.An ℓ.toStdGraph i z) := by
  refine hℓ.isCurve_frontier.mono ?_ fun x hx => hx.1
  have h := (continuousOn_hAt_closure (T := T) (i := i) (z := z) hℓ).mono frontier_subset_closure
  exact (h.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici).measurableSet

lemma Ac_eq : T.Ac ℓ.toStdGraph i z = frontier ℓ.D \ T.An ℓ.toStdGraph i z := by
  ext x
  simp only [Ac, An, Set.mem_sdiff, mem_ofPred_eq, not_and, not_le]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

include hℓ in
lemma isCurve_Ac : ℓ.IsCurve (T.Ac ℓ.toStdGraph i z) := by
  refine hℓ.isCurve_frontier.mono ?_ fun x hx => hx.1
  rw [Ac_eq]
  exact isClosed_frontier.measurableSet.diff (isCurve_An hℓ).measurableSet

include hℓ in
/-- `𝔓(A^c) + 𝔓(A^n) = 𝔓(ℓ)`, and the same for `𝔓_u`. -/
lemma bdryOn_Ac_add_An :
    ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) + ℓ.bdryOn (T.An ℓ.toStdGraph i z) = ℓ.bdry ∧
    ∀ u, ℓ.dirBdryOn u (T.Ac ℓ.toStdGraph i z) + ℓ.dirBdryOn u (T.An ℓ.toStdGraph i z) =
      ℓ.dirBdry u := by
  have hU : T.Ac ℓ.toStdGraph i z ∪ T.An ℓ.toStdGraph i z = frontier ℓ.D := by
    rw [Ac_eq]; exact sdiff_union_of_subset fun x hx => hx.1
  have hd : Disjoint (T.Ac ℓ.toStdGraph i z) (T.An ℓ.toStdGraph i z) := by
    rw [Ac_eq]; exact disjoint_sdiff_left
  have h1 := isCurve_Ac (T := T) (i := i) (z := z) hℓ
  have h2 := isCurve_An (T := T) (i := i) (z := z) hℓ
  have h3 : ℓ.IsCurve (T.Ac ℓ.toStdGraph i z ∪ T.An ℓ.toStdGraph i z) := by
    rw [hU]; exact hℓ.isCurve_frontier
  refine ⟨?_, fun u => ?_⟩
  · rw [← hℓ.bdryOn_union h1 h2 hd, hU]; rfl
  · rw [← hℓ.dirBdryOn_union h1 h2 h3 hd, hU]; rfl

include hℓ in
lemma measurableSet_S₀ : MeasurableSet (T.S₀ ℓ.toStdGraph i z) := by
  have h := (continuousOn_hAt_closure (T := T) (i := i) (z := z) hℓ).preimage_isClosed_of_isClosed
    isClosed_closure (isClosed_singleton (x := (0 : ℝ)))
  have e : T.S₀ ℓ.toStdGraph i z =
      ℓ.D ∩ (closure ℓ.D ∩ T.hAt ℓ.toStdGraph i z ⁻¹' {0}) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, subset_closure hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [e]
  exact hℓ.graph.measurableSet.inter h.measurableSet

/-- The normal field of `𝒮₀`: `ς̂_G` on `D`, extended by the constant `ς̂_G(0)`. -/
def nS (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) : E2 → E2 :=
  open Classical in W.D.piecewise (T.unitNormal W i z) fun _ => T.normal₀ W i z

include hP hℓ hN in
/-- The unit normal of `𝒮₀` is `ς̂_G`. -/
lemma isUnitNormal_S₀ (hδ : P.δ ≤ T.δtg P.toTableConst P.b) :
    IsUnitNormal (T.S₀ ℓ.toStdGraph i z) (T.nS ℓ.toStdGraph i z) := by
  classical
  have hs := singularity hP hℓ hN hδ
  have hn1 : ∀ ξ ∈ ℓ.D, ‖T.unitNormal ℓ.toStdGraph i z ξ‖ = 1 := fun ξ hξ => (hs.2.2 ξ hξ ξ hξ).1
  have hcont : ContinuousOn (T.unitNormal ℓ.toStdGraph i z) ℓ.D := by
    have hg : ContinuousOn (∇ (T.hAt ℓ.toStdGraph i z)) ℓ.D := fun ξ hξ => by
      have h1 := contDiffAt_hAt (T := T) (i := i) (z := z) (hℓ.graph.contDiffAt_of_mem hξ)
      have h2 : ContinuousAt (fderiv ℝ (T.hAt ℓ.toStdGraph i z)) ξ :=
        (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
      exact ((InnerProductSpace.toDual ℝ E2).symm.continuous.continuousAt.comp h2).continuousWithinAt
    have hr := T.radius_pos i
    exact (hg.norm.inv₀ fun ξ hξ => by linarith [hs.2.1.2.1 ξ hξ]).smul hg
  refine IsUnitNormal.of_level (h := T.hAt ℓ.toStdGraph i z) (c := 0) ?_ (fun x => ?_)
    (fun x hx => hx.2)
    (fun x hx => (contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hx.1)).differentiableAt one_ne_zero)
    fun x hx w hw => ?_
  · exact hcont.measurable_piecewise continuousOn_const hℓ.graph.measurableSet
  · by_cases hx : x ∈ ℓ.D
    · rw [nS, piecewise_eq_of_mem _ _ _ hx]; exact hn1 x hx
    · rw [nS, piecewise_eq_of_notMem _ _ _ hx]; exact hn1 0 hℓ.graph.zero_mem
  · rw [nS, piecewise_eq_of_mem _ _ _ hx.1, unitNormal, real_inner_smul_left,
      ← fderiv_hAt_apply hℓ hx.1, hw, mul_zero]

/-- `|⟪ς̂_G, v⟫| ≥ |⟪v, ς̂_G(0)⟫| - θ_δ` on `𝒮₀`. -/
lemma abs_inner_nS_ge {v : E2} (hv : ‖v‖ = 1) {x : E2}
    (hx : x ∈ T.S₀ ℓ.toStdGraph i z) :
    |⟪v, T.normal₀ ℓ.toStdGraph i z⟫| - T.thetaD ℓ.toStdGraph i z ≤
      |⟪T.nS ℓ.toStdGraph i z x, v⟫| := by
  classical
  rw [nS, piecewise_eq_of_mem _ _ _ hx.1]
  have e : |⟪T.unitNormal ℓ.toStdGraph i z x - T.normal₀ ℓ.toStdGraph i z, v⟫| ≤
      T.thetaD ℓ.toStdGraph i z := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
    exact norm_sub_normal₀_le _ hx.1
  rw [inner_sub_left] at e
  rw [real_inner_comm]
  have := abs_sub_abs_le_abs_sub ⟪T.normal₀ ℓ.toStdGraph i z, v⟫ ⟪T.unitNormal ℓ.toStdGraph i z x, v⟫
  rw [abs_sub_comm] at this
  linarith

include hP hℓ hN in
/-- The crossings of `𝒮₀`, `A^c` and `A^n` with the lines parallel to `v`. -/
lemma tsum_S₀_le (hδ : P.δ ≤ T.δtg P.toTableConst P.b) {v w : E2} (hv : ‖v‖ = 1)
    (hvw : ⟪v, w⟫ = 0) (hvn : ⟪T.normal₀ ℓ.toStdGraph i z, v⟫ < -T.thetaD ℓ.toStdGraph i z)
    {ρ : E2 → ℝ≥0∞} {E : ℝ≥0∞} (hρ : ∀ x ∈ closure ℓ.D, ∀ y ∈ closure ℓ.D, ρ x ≤ E * ρ y) (r : ℝ) :
    ∑' x : {x | x ∈ T.S₀ ℓ.toStdGraph i z ∧ ⟪x, w⟫ = r}, ρ x ≤
        E * ∑' x : {x | x ∈ T.Ac ℓ.toStdGraph i z ∧ ⟪x, w⟫ = r}, ρ x ∧
      ∑' x : {x | x ∈ T.S₀ ℓ.toStdGraph i z ∧ ⟪x, w⟫ = r}, ρ x ≤
        E * ∑' x : {x | x ∈ T.An ℓ.toStdGraph i z ∧ ⟪x, w⟫ = r}, ρ x := by
  have hD := hℓ.graph.isOpen
  have hb := hℓ.graph.admissible.isBounded
  have hc := continuousOn_hAt_closure (T := T) (i := i) (z := z) hℓ
  have hd : ∀ x ∈ ℓ.D, DifferentiableAt ℝ (T.hAt ℓ.toStdGraph i z) x := fun x hx =>
    (contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hx)).differentiableAt one_ne_zero
  have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have hneg := fun x (hx : x ∈ ℓ.D) => fderiv_hAt_neg hP hℓ hN hδ hv hvn hx
  constructor
  · exact tsum_line_le (S := T.S₀ ℓ.toStdGraph i z) (A := T.Ac ℓ.toStdGraph i z) hD hb hv0 hvw hc hd
      hneg (fun x hx => hx) (fun x hx hlt => ⟨hx, hlt⟩) hρ r
  · refine tsum_line_le (S := T.S₀ ℓ.toStdGraph i z) (A := T.An ℓ.toStdGraph i z) (v := -v)
      (g := fun x => -T.hAt ℓ.toStdGraph i z x) hD hb (neg_ne_zero.2 hv0)
      (by rw [inner_neg_left, hvw, neg_zero]) hc.neg (fun x hx => (hd x hx).neg) (fun x hx => ?_)
      (fun x hx => ⟨hx.1, by rw [show T.hAt ℓ.toStdGraph i z x = 0 from hx.2, neg_zero]⟩)
      (fun x hx hlt => ⟨hx, by linarith⟩) hρ r
    rw [fderiv_fun_neg]
    simpa using hneg x hx

include hP hℓ hN in
/-- `𝒮₀` is a curve of finite length, and it is Lebesgue null. -/
theorem isCurve_S₀ (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hθ : T.thetaD ℓ.toStdGraph i z < 1) :
    ℓ.IsCurve (T.S₀ ℓ.toStdGraph i z) := by
  have hcov : CurveCovered (T.S₀ ℓ.toStdGraph i z) :=
    (singularity hP hℓ hN hδ).2.1.2.2.1.curveCovered
  have hm := measurableSet_S₀ (T := T) (i := i) (z := z) hℓ
  refine ⟨hm, fun x hx => subset_closure hx.1, ?_, hcov⟩
  set n₀ := T.normal₀ ℓ.toStdGraph i z with hn₀
  have h1 : ‖n₀‖ = 1 := (theta_delta hP hℓ hN hδ).1
  set v := -n₀ with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_neg, h1]
  have hin : ⟪n₀, v⟫ = -1 := by rw [hv, inner_neg_right, real_inner_self_eq_norm_sq, h1]; norm_num
  have hw1 : ‖rot90 v‖ = 1 := (norm_rot90 v).trans hv1
  have hvw : ⟪v, rot90 v⟫ = 0 := by rw [real_inner_comm, inner_rot90_self]
  have hA := isCurve_Ac (T := T) (i := i) (z := z) hℓ
  have hnS := isUnitNormal_S₀ hP hℓ hN hδ
  set c : ℝ := 1 - T.thetaD ℓ.toStdGraph i z with hc
  have hc0 : 0 < c := by linarith
  have key : ENNReal.ofReal c * μH[1] (T.S₀ ℓ.toStdGraph i z) ≤
      μH[1] (T.Ac ℓ.toStdGraph i z) := by
    calc ENNReal.ofReal c * μH[1] (T.S₀ ℓ.toStdGraph i z)
        = ∫⁻ _ in T.S₀ ℓ.toStdGraph i z, ENNReal.ofReal c ∂μH[1] := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in T.S₀ ℓ.toStdGraph i z, 1 * ‖⟪T.nS ℓ.toStdGraph i z x, v⟫‖ₑ ∂μH[1] := by
          refine setLIntegral_mono' hm fun x hx => ?_
          rw [one_mul, ← ofReal_norm, Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have := abs_inner_nS_ge hv1 hx
          rw [← hn₀, real_inner_comm, hin] at this
          simpa [hc] using this
      _ = ∫⁻ r, ∑' x : {x | x ∈ T.S₀ ℓ.toStdGraph i z ∧ ⟪x, rot90 v⟫ = r}, (1 : ℝ≥0∞) :=
          hnS.crossing hm hcov hv1 hw1 hvw (g := fun _ => 1) measurable_const
      _ ≤ ∫⁻ r, ∑' x : {x | x ∈ T.Ac ℓ.toStdGraph i z ∧ ⟪x, rot90 v⟫ = r}, (1 : ℝ≥0∞) := by
          refine lintegral_mono fun r => ?_
          have := (tsum_S₀_le hP hℓ hN hδ hv1 hvw (by rw [← hn₀, hin]; linarith)
            (ρ := fun _ => 1) (E := 1) (fun _ _ _ _ => by simp) r).1
          rwa [one_mul] at this
      _ = ∫⁻ x in T.Ac ℓ.toStdGraph i z,
            1 * ‖⟪Billiard3D.unitNormal (T.Ac ℓ.toStdGraph i z) x, v⟫‖ₑ ∂μH[1] :=
          (hA.isUnitNormal.crossing hA.measurableSet hA.covered hv1 hw1 hvw (g := fun _ => 1)
            measurable_const).symm
      _ ≤ ∫⁻ _ in T.Ac ℓ.toStdGraph i z, 1 ∂μH[1] := by
          refine lintegral_mono fun x => ?_
          rw [one_mul, ← ofReal_norm, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [hv1, Billiard3D.norm_unitNormal] using
            norm_inner_le_norm (𝕜 := ℝ) (Billiard3D.unitNormal (T.Ac ℓ.toStdGraph i z) x) v
      _ = _ := by rw [setLIntegral_const, one_mul]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne'] at key
  exact absurd hA.length_lt_top (not_lt.2 key)

include hP hℓ hN in
/-- The tangency set `𝒮₀` is a Lebesgue null subset of `D`; hence `D_c` and `D_f` carry all the
mass. -/
theorem volume_S₀ (hδ : P.δ ≤ T.δtg P.toTableConst P.b) :
    volume (T.S₀ ℓ.toStdGraph i z) = 0 ∧
    ∀ f : E2 → ℝ, IntegrableOn f ℓ.D → ∫ ξ in ℓ.D, f ξ =
      (∫ ξ in T.Dc ℓ.toStdGraph i z, f ξ) + ∫ ξ in T.Dm ℓ.toStdGraph i z, f ξ := by
  have h0 : volume (T.S₀ ℓ.toStdGraph i z) = 0 :=
    (singularity hP hℓ hN hδ).2.1.2.2.1.curveCovered.volume_eq_zero
  refine ⟨h0, fun f hf => ?_⟩
  have hc : ContinuousOn (T.hAt ℓ.toStdGraph i z) ℓ.D := continuousOn_hAt hℓ
  have hm2 : MeasurableSet (T.Dm ℓ.toStdGraph i z) :=
    (hc.isOpen_inter_preimage hℓ.graph.isOpen (isOpen_Ioi (a := (0 : ℝ)))).measurableSet
  have hd : Disjoint (T.Dc ℓ.toStdGraph i z) (T.Dm ℓ.toStdGraph i z) :=
    disjoint_left.2 fun x h1 h2 => lt_asymm h1.2 h2.2
  have hs1 : T.Dc ℓ.toStdGraph i z ⊆ ℓ.D := fun x hx => hx.1
  have hs2 : T.Dm ℓ.toStdGraph i z ⊆ ℓ.D := fun x hx => hx.1
  rw [← setIntegral_union hd hm2 (hf.mono_set hs1) (hf.mono_set hs2)]
  refine setIntegral_congr_set ?_
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun x hx => ?_) h0
    refine ⟨hx.1, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx.2 (Or.inl ⟨hx.1, h⟩)
    · exact hx.2 (Or.inr ⟨hx.1, h⟩)
  · rw [sdiff_eq_empty.2 (union_subset hs1 hs2), measure_empty]

end Curves

end Table

/-! ## The projection lemma -/

namespace Params

variable {P : Params} {ℓ : StdPair}

/-- `ρ(x) ≤ e^{𝔠(2δ)^γ} ρ(x')` on the closure of `D`. -/
lemma IsStdPair.ρbar_le_distE (h : P.IsStdPair ℓ) {x y : E2} (hx : x ∈ closure ℓ.D)
    (hy : y ∈ closure ℓ.D) : ℓ.ρbar x ≤ P.distE * ℓ.ρbar y := by
  have hcl : ‖ℓ.pos x - ℓ.pos y‖ ≤ 2 * P.δ := by
    have hc := h.graph.continuousOn_pos
    have h1 : ∀ a ∈ ℓ.D, ∀ b ∈ closure ℓ.D, ‖ℓ.pos a - ℓ.pos b‖ ≤ 2 * P.δ := fun a ha b hb => by
      have hm : MapsTo (fun b => ‖ℓ.pos a - ℓ.pos b‖) ℓ.D (Iic (2 * P.δ)) := fun b hb =>
        (h.graph.norm_pos_sub_lt ha hb).le
      have := hm.closure_of_continuousOn (continuousOn_const.sub hc).norm hb
      rwa [closure_Iic] at this
    have hm : MapsTo (fun a => ‖ℓ.pos a - ℓ.pos y‖) ℓ.D (Iic (2 * P.δ)) := fun a ha => h1 a ha y hy
    have := hm.closure_of_continuousOn (hc.sub continuousOn_const).norm hx
    rwa [closure_Iic] at this
  refine (h.ρbar_le hx hy).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (h.ρbar_pos hy).le
  unfold distE
  have := P.c_pos
  have := P.γ_pos
  gcongr

end Params

namespace Table

variable {T : Table} {i : Fin T.k} {z : Fin 3 → ℤ} {P : Params} {ℓ : StdPair}
variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsStdPairOf T ℓ)
  (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)

include hP hℓ hN in
/-- The second inequality of Paper `lem:dir-projection`. -/
lemma dirBdryOn_S₀_le (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hθ : T.thetaD ℓ.toStdGraph i z < 1)
    {v : E2} (hv : ‖v‖ = 1)
    (hvn : T.thetaD ℓ.toStdGraph i z < |⟪v, T.normal₀ ℓ.toStdGraph i z⟫|) :
    ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤ P.distE * ℓ.dirBdryOn v (T.Ac ℓ.toStdGraph i z) ∧
    ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤ P.distE * ℓ.dirBdryOn v (T.An ℓ.toStdGraph i z) := by
  have hg := hℓ.isGen
  have hS := isCurve_S₀ hP hg hN hδ hθ
  have hAc := isCurve_Ac (T := T) (i := i) (z := z) hg
  have hAn := isCurve_An (T := T) (i := i) (z := z) hg
  -- the case `⟪ς̂_G(0), v⟫ < -θ`
  have main : ∀ v : E2, ‖v‖ = 1 →
      ⟪T.normal₀ ℓ.toStdGraph i z, v⟫ < -T.thetaD ℓ.toStdGraph i z →
      ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤ P.distE * ℓ.dirBdryOn v (T.Ac ℓ.toStdGraph i z) ∧
      ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤
        P.distE * ℓ.dirBdryOn v (T.An ℓ.toStdGraph i z) := by
    intro v hv hvn
    have hw1 : ‖rot90 v‖ = 1 := (norm_rot90 v).trans hv
    have hvw : ⟪v, rot90 v⟫ = 0 := by rw [real_inner_comm, inner_rot90_self]
    have hE : 0 ≤ P.distE := zero_le_one.trans P.one_le_distE
    have hρ : ∀ x ∈ closure ℓ.D, ∀ y ∈ closure ℓ.D, ENNReal.ofReal (ℓ.ρbar x) ≤
        ENNReal.ofReal P.distE * ENNReal.ofReal (ℓ.ρbar y) := fun x hx y hy => by
      rw [← ENNReal.ofReal_mul hE]
      exact ENNReal.ofReal_le_ofReal (hℓ.toIsStdPair.ρbar_le_distE hx hy)
    have hts := tsum_S₀_le hP hg hN hδ hv hvw hvn hρ
    have fin : ∀ A : Set E2, ℓ.IsCurve A →
        (∀ r, ∑' x : {x | x ∈ T.S₀ ℓ.toStdGraph i z ∧ ⟪x, rot90 v⟫ = r}, ENNReal.ofReal (ℓ.ρbar x) ≤
          ENNReal.ofReal P.distE *
            ∑' x : {x | x ∈ A ∧ ⟪x, rot90 v⟫ = r}, ENNReal.ofReal (ℓ.ρbar x)) →
        ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤ P.distE * ℓ.dirBdryOn v A := by
      intro A hA hle
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE (hg.dirBdryOn_nonneg hA v)),
        ENNReal.ofReal_mul hE, hg.ofReal_dirBdryOn hS hv hw1 hvw, hg.ofReal_dirBdryOn hA hv hw1 hvw,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hle
    exact ⟨fin _ hAc fun r => (hts r).1, fin _ hAn fun r => (hts r).2⟩
  rw [real_inner_comm] at hvn
  rcases lt_abs.1 hvn with h | h
  · have := main (-v) (by rwa [norm_neg]) (by rw [inner_neg_right]; linarith)
    simpa only [StdPair.dirBdryOn_neg] using this
  · exact main v hv (by linarith)

include hP hℓ hN in
/-- **Paper `lem:dir-projection`** (Projection.) Let `ℓ` be a standard pair of the table `T` near
tangency with the obstacle `(i,z)` (this holds for a step of type N, see `Table.types`), and let
`δ ≤ T.δcut c b Z γ`, a positive threshold depending only on the table, `b`, `Z` and `γ`. Let
`θ_δ = T.thetaD` (so `θ_δ ≤ 1/2`), `ς̂ = ς̂_G(0)`, `A^c = ∂D ∩ {h < 0}`, `A^n = ∂D ∩ {h ≥ 0}`, where
`h` is extended to `closure D` by its formula, which is continuous there. Then `𝒮₀` is a curve of
finite length and, for each unit vector `v` with `|⟪v,ς̂⟫| > θ_δ`,

`(|⟪v,ς̂⟫| - θ_δ) 𝔓(𝒮₀) ≤ 𝔓_v(𝒮₀) ≤ e^{𝔠(2δ)^γ} min {𝔓_v(A^c), 𝔓_v(A^n)}`.

In particular (**Paper `eq:S0-proj`**), with `ϱ_δ = e^{𝔠(2δ)^γ} (1-θ_δ)⁻¹`,
`𝔓(𝒮₀) ≤ ϱ_δ min {𝔓_ς̂(A^c), 𝔓_ς̂(A^n)}`. -/
theorem dir_projection (hδ : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ) :
    0 < T.δcut P.toTableConst P.b P.Z P.γ ∧ T.thetaD ℓ.toStdGraph i z ≤ 1 / 2 ∧
    ℓ.IsCurve (T.S₀ ℓ.toStdGraph i z) ∧
    (∀ v : E2, ‖v‖ = 1 → T.thetaD ℓ.toStdGraph i z < |⟪v, T.normal₀ ℓ.toStdGraph i z⟫| →
      (|⟪v, T.normal₀ ℓ.toStdGraph i z⟫| - T.thetaD ℓ.toStdGraph i z) *
          ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ∧
      ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤ Real.exp (P.c * (2 * P.δ) ^ P.γ) *
        min (ℓ.dirBdryOn v (T.Ac ℓ.toStdGraph i z)) (ℓ.dirBdryOn v (T.An ℓ.toStdGraph i z))) ∧
    ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ P.rhoD (T.thetaD ℓ.toStdGraph i z) *
      min (ℓ.dirBdryOn (T.normal₀ ℓ.toStdGraph i z) (T.Ac ℓ.toStdGraph i z))
        (ℓ.dirBdryOn (T.normal₀ ℓ.toStdGraph i z) (T.An ℓ.toStdGraph i z)) := by
  have hδ' := hδ.trans (min_le_left _ _)
  have hg := hℓ.isGen
  have hθ := thetaD_le_half hP hg hN hδ
  have hθ1 : T.thetaD ℓ.toStdGraph i z < 1 := by linarith
  have hS := isCurve_S₀ hP hg hN hδ' hθ1
  have hn := isUnitNormal_S₀ hP hg hN hδ'
  have hE : 0 < P.distE := one_pos.trans_le P.one_le_distE
  have hmain : ∀ v : E2, ‖v‖ = 1 → T.thetaD ℓ.toStdGraph i z < |⟪v, T.normal₀ ℓ.toStdGraph i z⟫| →
      (|⟪v, T.normal₀ ℓ.toStdGraph i z⟫| - T.thetaD ℓ.toStdGraph i z) *
          ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ∧
      ℓ.dirBdryOn v (T.S₀ ℓ.toStdGraph i z) ≤ P.distE *
        min (ℓ.dirBdryOn v (T.Ac ℓ.toStdGraph i z)) (ℓ.dirBdryOn v (T.An ℓ.toStdGraph i z)) := by
    intro v hv hvn
    obtain ⟨k1, k2⟩ := dirBdryOn_S₀_le hP hℓ hN hδ' hθ1 hv hvn
    refine ⟨?_, ?_⟩
    · rw [hS.dirBdryOn_eq hn, StdPair.bdryOn, ← integral_const_mul]
      refine setIntegral_mono_on ((hg.integrableOn_ρbar hS).const_mul _)
        (hg.integrableOn_dir hS hn.measurable hn.norm_eq_one v) hS.measurableSet fun x hx => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_inner_nS_ge hv hx) (hg.ρbar_pos (hS.subset hx)).le
    · rcases min_choice (ℓ.dirBdryOn v (T.Ac ℓ.toStdGraph i z))
        (ℓ.dirBdryOn v (T.An ℓ.toStdGraph i z)) with h | h <;> rw [h]
      exacts [k1, k2]
  refine ⟨T.δcut_pos P.b_pos P.Z_pos.le, hθ, hS, hmain, ?_⟩
  have h1 : ‖T.normal₀ ℓ.toStdGraph i z‖ = 1 := (theta_delta hP hg hN hδ').1
  have h2 : |⟪T.normal₀ ℓ.toStdGraph i z, T.normal₀ ℓ.toStdGraph i z⟫| = 1 := by
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h3 := hmain _ h1 (by rw [h2]; exact hθ1)
  rw [h2] at h3
  have h4 := h3.1.trans h3.2
  have h5 : 0 < 1 - T.thetaD ℓ.toStdGraph i z := by linarith
  rw [Params.rhoD, mul_assoc, mul_comm _⁻¹, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h5, mul_comm]
  exact h4

end Table

/-! ## One cut -/

/-- If `|⟪u,e⟫| ≤ a` then `±u` is at distance at most `2a` from `e'`. -/
lemma exists_sign_norm_sub_le {e e' u : E2} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (h : ⟪e, e'⟫ = 0)
    (hu : ‖u‖ = 1) {a : ℝ} (ha : |⟪u, e⟫| ≤ a) : ‖e' - u‖ ≤ 2 * a ∨ ‖e' - -u‖ ≤ 2 * a := by
  have h1 := sq_add_sq_of_orthonormal (u := u) he he' h
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have h2 : ⟪u, e⟫ ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [neg_abs_le ⟪u, e⟫]) ((le_abs_self _).trans ha)
  rw [hu] at h1
  have e1 : ‖e' - u‖ ^ 2 = 2 - 2 * ⟪u, e'⟫ := by
    rw [norm_sub_sq_real, he', hu, real_inner_comm]; ring
  have e2 : ‖e' - -u‖ ^ 2 = 2 + 2 * ⟪u, e'⟫ := by
    rw [norm_sub_sq_real, he', norm_neg, hu, inner_neg_right, real_inner_comm]; ring
  rcases le_total 0 ⟪u, e'⟫ with h0 | h0
  · left
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [e1]; nlinarith [sq_nonneg (1 - ⟪u, e'⟫), sq_nonneg ⟪u, e⟫]
  · right
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [e2]; nlinarith [sq_nonneg (1 + ⟪u, e'⟫), sq_nonneg ⟪u, e⟫]

namespace Table

variable {T : Table} {i : Fin T.k} {z : Fin 3 → ℤ} {P : Params} {ℓ : StdPair}
variable (hP : T.IsConst P.toTableConst) (hℓ : P.IsStdPairOf T ℓ)
  (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)

include hP hℓ hN in
/-- **Paper `eq:thin-direction`** Let `ℓ` be near tangency, `δ ≤ T.δcut c b Z γ`, let `u₀` be a unit vector,
`m = 𝔓_{u₀}(ℓ)`, `a = |⟪u₀,ς̂_G(0)⟫|`. Then `𝔓_{u₀}(A^n ∪ 𝒮₀) ≤ ϱ_δ (m + 2 θ_δ 𝔓(ℓ))` and, if `a > θ_δ`,
`𝔓_{u₀}(A^n ∪ 𝒮₀) ≤ ϱ_δ m`. (`A^n` and `𝒮₀` are disjoint: the functional of the union is written as a sum.) -/
theorem thin_direction (hδ : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ) {u₀ : E2} (hu₀ : ‖u₀‖ = 1) :
    ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) ≤
      P.rhoD (T.thetaD ℓ.toStdGraph i z) *
        (ℓ.dirBdry u₀ + 2 * T.thetaD ℓ.toStdGraph i z * ℓ.bdry) ∧
    (T.thetaD ℓ.toStdGraph i z < |⟪u₀, T.normal₀ ℓ.toStdGraph i z⟫| →
      ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) ≤
        P.rhoD (T.thetaD ℓ.toStdGraph i z) * ℓ.dirBdry u₀) := by
  have hg := hℓ.isGen
  obtain ⟨-, hθ, hS, hproj, hS0⟩ := dir_projection hP hℓ hN hδ
  have hAc := isCurve_Ac (T := T) (i := i) (z := z) hg
  have hAn := isCurve_An (T := T) (i := i) (z := z) hg
  obtain ⟨a1, a2⟩ := bdryOn_Ac_add_An (T := T) (i := i) (z := z) hg
  have hθ0 := T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = T.thetaD ℓ.toStdGraph i z := ⟨_, rfl⟩
  rw [← hθe] at hθ hproj hS0 hθ0 ⊢
  have hE := P.one_le_distE
  have hinv : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hρE : P.distE ≤ P.rhoD θ := le_mul_of_one_le_right (by linarith) hinv
  have hρ1 : 1 ≤ P.rhoD θ := hE.trans hρE
  have hb := hg.bdry_nonneg
  have hd0 := hg.dirBdry_nonneg u₀
  have hc0 := hg.dirBdryOn_nonneg hAc u₀
  have hn0 := hg.dirBdryOn_nonneg hAn u₀
  have hcase : θ < |⟪u₀, T.normal₀ ℓ.toStdGraph i z⟫| →
      ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) ≤
        P.rhoD θ * ℓ.dirBdry u₀ := fun hc => by
    have k1 : ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) ≤ P.distE * ℓ.dirBdryOn u₀ (T.Ac ℓ.toStdGraph i z) :=
      (hproj u₀ hu₀ hc).2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le)
    rw [← a2 u₀]
    have := mul_le_mul_of_nonneg_right hρE hc0
    have := mul_le_mul_of_nonneg_right hρ1 hn0
    linarith
  refine ⟨?_, hcase⟩
  rcases lt_or_ge θ |⟪u₀, T.normal₀ ℓ.toStdGraph i z⟫| with hc | hc
  · refine (hcase hc).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact le_add_of_nonneg_right (by positivity)
  · -- `u₀` is almost tangent to `𝒮₀`
    have hδ' := hδ.trans (min_le_left _ _)
    have hnS := isUnitNormal_S₀ hP hg hN hδ'
    have k1 : ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z) ≤ 2 * θ * ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) := by
      rw [hS.dirBdryOn_eq hnS u₀, StdPair.bdryOn, ← integral_const_mul]
      refine setIntegral_mono_on (hg.integrableOn_dir hS hnS.measurable hnS.norm_eq_one u₀)
        ((hg.integrableOn_ρbar hS).const_mul _) hS.measurableSet fun x hx => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hg.ρbar_pos (hS.subset hx)).le
      have en : T.nS ℓ.toStdGraph i z x = T.unitNormal ℓ.toStdGraph i z x := by
        classical exact piecewise_eq_of_mem _ _ _ hx.1
      rw [en]
      have e := (abs_real_inner_le_norm (T.unitNormal ℓ.toStdGraph i z x - T.normal₀ ℓ.toStdGraph i z)
        u₀).trans_eq (by rw [hu₀, mul_one])
      have e' := e.trans (hθe ▸ norm_sub_normal₀_le (T := T) (i := i) (z := z) _ hx.1)
      rw [inner_sub_left, real_inner_comm u₀ (T.normal₀ ℓ.toStdGraph i z)] at e'
      rw [abs_le] at hc e' ⊢
      constructor <;> linarith [hc.1, hc.2, e'.1, e'.2]
    have k2 : ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ P.rhoD θ * ℓ.bdry := by
      refine hS0.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine (min_le_left _ _).trans ((hg.dirBdryOn_le hAc (theta_delta hP hg hN hδ').1).trans ?_)
      linarith [hg.bdryOn_nonneg hAn]
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * θ)
    have k4 : ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) ≤ ℓ.dirBdry u₀ := by linarith [a2 u₀]
    have k5 := le_mul_of_one_le_left hd0 hρ1
    linarith

include hP hℓ hN in
/-- **Paper `prop:one-cut`** (One cut.) Let `ℓ` be a standard pair of the table `T` near tangency with
the obstacle `(i,z)` (this holds for a step of type N, see `Table.types`), let `δ ≤ T.δcut c b Z γ`, a
positive threshold depending only on the table, `b`, `Z` and `γ`, and let `2 θ_δ ≤ Λ^{-1/2}`. Let `u₀` be a
unit vector that minimises `𝔓_u(ℓ)` and `u'` a unit vector orthogonal to `ς̂_G(0)`. Then

`𝔓(A^n) + 𝔓(𝒮₀) + 𝔓_{u'}(A^c) + Λ 𝔓_{u₀}(A^n ∪ 𝒮₀) ≤ ϱ_δ (1 + 2 Λ^{-1/2} + 2 Λ θ_δ) W(ℓ)`
(**Paper `eq:one-cut-W`**). -/
theorem one_cut (hδ : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ) (w : WParams)
    (hθΛ : 2 * T.thetaD ℓ.toStdGraph i z ≤ w.Λ ^ (-(1 / 2) : ℝ)) {u₀ : E2} (hu₀ : ‖u₀‖ = 1)
    (hmin : ∀ u : E2, ‖u‖ = 1 → ℓ.dirBdry u₀ ≤ ℓ.dirBdry u) {u' : E2} (hu' : ‖u'‖ = 1)
    (hu'n : ⟪T.normal₀ ℓ.toStdGraph i z, u'⟫ = 0) :
    ℓ.bdryOn (T.An ℓ.toStdGraph i z) + ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) +
        ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) +
        w.Λ * (ℓ.dirBdryOn u₀ (T.An ℓ.toStdGraph i z) + ℓ.dirBdryOn u₀ (T.S₀ ℓ.toStdGraph i z)) ≤
      P.rhoD (T.thetaD ℓ.toStdGraph i z) *
        (1 + 2 * w.Λ ^ (-(1 / 2) : ℝ) + 2 * w.Λ * T.thetaD ℓ.toStdGraph i z) * w.pairW ℓ := by
  have hg := hℓ.isGen
  obtain ⟨-, hθ, hS, hproj, hS0⟩ := dir_projection hP hℓ hN hδ
  obtain ⟨t1, t2⟩ := thin_direction hP hℓ hN hδ hu₀
  have h1 : ‖T.normal₀ ℓ.toStdGraph i z‖ = 1 := (theta_delta hP hg hN (hδ.trans (min_le_left _ _))).1
  have hAc := isCurve_Ac (T := T) (i := i) (z := z) hg
  have hAn := isCurve_An (T := T) (i := i) (z := z) hg
  obtain ⟨a1, a2⟩ := bdryOn_Ac_add_An (T := T) (i := i) (z := z) hg
  have hθ0 := T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph
  have hW : w.pairW ℓ = ℓ.bdry + w.Λ * ℓ.dirBdry u₀ := by
    rw [WParams.pairW, hg.iInf_dirBdry_eq hu₀ hmin]
  have hΛ := w.one_le_Λ
  have hΛ0 := w.Λ_pos
  obtain ⟨Λ, hΛe⟩ : ∃ Λ, Λ = w.Λ := ⟨_, rfl⟩
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = T.thetaD ℓ.toStdGraph i z := ⟨_, rfl⟩
  -- `σ = Λ^{-1/2}`, `q = Λ^{1/2}`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = w.Λ ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √w.Λ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.2 hΛ
  have hσq : σ * q = 1 := by
    rw [hσ, hq, Real.sqrt_eq_rpow, ← Real.rpow_add hΛ0]; norm_num
  have hqq : q * q = Λ := by rw [hq, hΛe]; exact Real.mul_self_sqrt hΛ0.le
  have hσ0 : 0 < σ := hσ ▸ Real.rpow_pos_of_pos hΛ0 _
  rw [← hσ] at hθΛ
  rw [hW, ← hσ, ← hΛe]
  rw [← hΛe] at hΛ hΛ0
  rw [← hθe] at hθ hproj hS0 hθ0 hθΛ t1 t2 ⊢
  have hE := P.one_le_distE
  have hinv : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hER : P.distE ≤ P.rhoD θ := le_mul_of_one_le_right (by linarith) hinv
  have hR : 1 ≤ P.rhoD θ := hE.trans hER
  have hpc0 := hg.bdryOn_nonneg hAc
  have hpn0 := hg.bdryOn_nonneg hAn
  have hS00 := hg.bdryOn_nonneg hS
  have hd' := hg.dirBdryOn_le hAc hu'
  have hd'0 := hg.dirBdryOn_nonneg hAc u'
  have hm0 := hg.dirBdry_nonneg u₀
  have hb0 := hg.bdry_nonneg
  have hmc : ℓ.dirBdryOn u₀ (T.Ac ℓ.toStdGraph i z) ≤ ℓ.dirBdry u₀ := by
    linarith [a2 u₀, hg.dirBdryOn_nonneg hAn u₀]
  obtain ⟨R, hRe⟩ : ∃ R, R = P.rhoD θ := ⟨_, rfl⟩
  rw [← hRe] at hER hR hS0 t1 t2 ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = ℓ.dirBdry u₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ.bdry := ⟨_, rfl⟩
  rw [← hm] at hm0 hmc t1 t2
  rw [← hb] at hb0 a1 t1
  rw [← hm, ← hb]
  have hR0 : 0 ≤ R := by linarith
  have hRθ : 0 ≤ R * (Λ * θ * (b + Λ * m)) := by positivity
  rcases le_or_gt σ |⟪u₀, T.normal₀ ℓ.toStdGraph i z⟫| with hcase | hcase
  · -- the tangency crosses the direction `u₀^⊥`
    have hlt : θ < |⟪u₀, T.normal₀ ℓ.toStdGraph i z⟫| := by linarith
    have k2 := hproj u₀ hu₀ hlt
    have k3 : σ / 2 * ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ R * m := by
      refine (mul_le_mul_of_nonneg_right (by linarith) hS00).trans (k2.1.trans (k2.2.trans ?_))
      exact mul_le_mul hER ((min_le_left _ _).trans hmc)
        (le_min (hg.dirBdryOn_nonneg hAc _) (hg.dirBdryOn_nonneg hAn _)) hR0
    have k4 : ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ 2 * q * (R * m) := by
      have := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * q)
      calc _ = σ * q * ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) := by rw [hσq, one_mul]
        _ ≤ _ := by linarith
    have k5 := mul_le_mul_of_nonneg_left (t2 hlt) hΛ0.le
    have k6 := le_mul_of_one_le_left hb0 hR
    have e : σ * Λ = q := by rw [← hqq, ← mul_assoc, hσq, one_mul]
    have k7 : 0 ≤ R * (σ * b) := by positivity
    calc _ ≤ R * b + 2 * q * (R * m) + Λ * (R * m) := by linarith
      _ ≤ R * b + 2 * q * (R * m) + Λ * (R * m) + 2 * (R * (σ * b)) +
          2 * (R * (Λ * θ * (b + Λ * m))) := by linarith
      _ = _ := by rw [← e]; ring
  · -- the tangency is almost parallel to `u₀^⊥`
    have k1 : ℓ.dirBdryOn u' (T.Ac ℓ.toStdGraph i z) ≤
        ℓ.dirBdryOn u₀ (T.Ac ℓ.toStdGraph i z) + 2 * σ * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) := by
      rcases exists_sign_norm_sub_le h1 hu' hu'n hu₀ hcase.le with h | h
      · have := (le_abs_self _).trans (hg.abs_dirBdryOn_sub_le hAc u' u₀)
        have := mul_le_mul_of_nonneg_right h hpc0
        linarith
      · have := (le_abs_self _).trans (hg.abs_dirBdryOn_sub_le hAc u' (-u₀))
        rw [StdPair.dirBdryOn_neg] at this
        have := mul_le_mul_of_nonneg_right h hpc0
        linarith
    have k2 : ℓ.bdryOn (T.S₀ ℓ.toStdGraph i z) ≤ R * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) :=
      hS0.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hg.dirBdryOn_le hAc h1)) hR0)
    have k3 : 2 * σ * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) ≤ 2 * σ * b :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k4 := mul_le_mul_of_nonneg_left t1 hΛ0.le
    have k5 := le_mul_of_one_le_left hpn0 hR
    have k6 : m + 2 * σ * b ≤ R * (m + 2 * σ * b) := le_mul_of_one_le_left (by positivity) hR
    have k7 : m ≤ σ * Λ * m := by
      have e : σ * Λ = q := by rw [← hqq, ← mul_assoc, hσq, one_mul]
      rw [e]; exact le_mul_of_one_le_left hm0 hq1
    have k8 := mul_le_mul_of_nonneg_left k7 hR0
    have k9 : R * (ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) + ℓ.bdryOn (T.An ℓ.toStdGraph i z)) = R * b := by
      rw [a1]
    have k10 : 0 ≤ R * (σ * Λ * m) := by positivity
    have k11 : 0 ≤ R * (Λ * θ * (Λ * m)) := by positivity
    calc _ ≤ R * b + R * (m + 2 * σ * b) + Λ * (R * (m + 2 * θ * b)) := by linarith
      _ ≤ R * b + R * (σ * Λ * m + 2 * σ * b) + Λ * (R * (m + 2 * θ * b)) +
          R * (σ * Λ * m) + 2 * (R * (Λ * θ * (Λ * m))) := by linarith
      _ = _ := by ring

end Table

end Billiard3D
