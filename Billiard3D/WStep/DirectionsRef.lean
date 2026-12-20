module

public import Billiard3D.WStep.DirectionsInverse
public import Billiard3D.WStep.LevelCurves
public import Billiard3D.WStep.GridCuts
public import Billiard3D.Steps.RefChart

/-!
# The estimates of Paper `sec:cuts`, `sec:aligned` in the reference chart

The files `Directions*`, `LevelCurves`, `GridCuts` work in a chart such that
`‖p(t,ξ) - p_{G_1}‖ ≤ K δ^{1/2}` on `D_*` (`ChartStep`). The reference chart of Paper `sec:tang_boundary`, based at
any point of `D`, has this property with `K = T.Cref c b` (`RefStep.near`). So here the results hold in every
reference chart, with constants that depend only on the table and the cone. `Table.crushing_law` is the paper
`lem:crushing`, in the same generality.
-/

@[expose] public section

open Set MeasureTheory Measure Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3}

/-- A reference chart satisfies the hypotheses of `ChartStep`, with `K = T.Cref c b`. -/
lemma RefStep.chartStep (h : T.RefStep P ℓ t i z Ds ξ₀ R) :
    T.ChartStep P ℓ t i z Ds ξ₀ R (T.Cref P.toTableConst P.b) :=
  ⟨h.st, h.rot, fun _ hξ => h.near hξ, h.small_ref⟩

/-- `ν ‖U‖ ≤ ‖π R⁻¹ U‖` for `U ⟂ p(t,ξ)`. -/
lemma ChartStep.norm_le_proj {K : ℝ} (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) (hξ : ξ ∈ Ds) {U : E3}
    (hU : ⟪U, T.imVel ℓ.toStdGraph t ξ⟫ = 0) : P.νe P.a * ‖U‖ ≤ ‖projE (R.symm U)‖ := by
  have k0 := P.νs_lt_one P.a_pos
  have k1 : |⟪U, T.imVel ℓ.toStdGraph t ξ - R e3⟫| ≤ ‖U‖ * √(1 - P.νs P.a) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (h.near_sq hξ)) (norm_nonneg _))
  rw [inner_sub_right, hU, zero_sub, abs_neg] at k1
  have k3 : ((R.symm U) 2) ^ 2 ≤ ‖U‖ ^ 2 * (1 - P.νs P.a) := by
    have e : (‖U‖ * √(1 - P.νs P.a)) ^ 2 = ‖U‖ ^ 2 * (1 - P.νs P.a) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [← e, symm_two, real_inner_comm]
    exact sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, sq, P.νe_mul_self P.a_pos, norm_sq_projE, LinearIsometryEquiv.norm_map]
  linarith

/-- If `L` is the differential of `ξ ↦ q(t,ξ)` then `D𝓕^u_G v = π R⁻¹ (L v)` and `L v ⟂ p(t,ξ)`. -/
lemma StarStep.fderiv_of_imPos (h : T.StarStep P ℓ t i z Ds)
    (hcol : ∀ ζ ∈ Ds, T.ColPt P.toTableConst ℓ.toStdGraph t i z ζ) (hξ : ξ ∈ Ds)
    {L : E2 →L[ℝ] E3} (hL : HasFDerivAt (T.imPos ℓ.toStdGraph t) L ξ) (v : E2) :
    fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ v = projE (R.symm (L v)) ∧
      ⟪L v, T.imVel ℓ.toStdGraph t ξ⟫ = 0 := by
  have c1 := hcol ξ hξ
  obtain ⟨M, hM, hMv⟩ := ColPt.hasFDerivAt_im h.isOpen hξ hcol
    (h.gen.graph.contDiffAt_of_mem c1.mem)
  have k1 : HasFDerivAt (T.imPos ℓ.toStdGraph t) ((ContinuousLinearMap.fst ℝ E3 E3).comp M) ξ := hM.fst
  have k2 : L v = (M v).1 := by
    rw [hL.unique k1, show ((ContinuousLinearMap.fst ℝ E3 E3).comp M) v = (M v).1 from rfl]
  refine ⟨(fderiv_Fu_apply hM v).trans (by rw [k2]), ?_⟩
  rw [k2, hMv, c1.imVel_eq]
  refine (dPhiOne_contact c1.norm_n c1.inner_neg.ne _ _ _ (ℓ.inner_dpos_vel ξ v) ?_).1
  exact inner_B_dpos h hξ v

/-- **Paper `lem:crushing`** (Crushing law; the two bounds of **Paper `eq:crushing-all`** and the two bounds
of **Paper `eq:crushing`**.) There are `ν = c.νe a ∈ (0,1)`, that of Paper `lem:expansion`, and `C`, `δ₀ > 0`,
which depend only on the table and on the cone `(a,b)`, such that, for `δ ≤ δ₀`, for every (generalized)
standard pair `ℓ`, every admissible step `t` with the obstacle `(i,z)`, `D_* = Ds`, and
`𝓕^u_G = T.Fu ℓ t R ξ₀` in the chart based at any point `ξ₀` of `D`, the following holds. For all
`ξ ∈ D_*` and all unit vectors `t̂ = e`, the differential `T = D𝓕^u_G(ξ)` is invertible,
`‖T⁻¹‖ ≤ ν` and `‖T t̂‖ / |det T| ≤ ν`. If the step is of type N and `ξ ∈ D_c`, then
`‖T⁻¹ û(ξ)‖ ≤ C cos φ(ξ)` and `‖T t̂‖ / |det T| ≤ ν |⟪t̂,ς̂_G(ξ)⟫| + C cos φ(ξ)`. Here
`cos φ(ξ) = T.cosAt ℓ i z ξ` is `-⟪p,n⟫` at the collision, `û = T.uStr` and `ς̂_G = T.unitNormal`. -/
theorem crushing_law (T : Table) (c : TableConst) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 < c.νe a ∧ c.νe a < 1) ∧ ∃ C > 0, ∃ δ₀ > 0, ∀ P : Params, P.toTableConst = c → P.a = a →
    P.b = b → P.δ ≤ δ₀ → T.IsConst c → ∀ (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3), P.IsGenStdPairOf T ℓ →
    T.IsStepOn c ℓ.toStdGraph t i z → T.IsStar ℓ.toStdGraph P.δ t i z Ds → ξ₀ ∈ ℓ.D →
    R e3 = T.imVel ℓ.toStdGraph t ξ₀ → ∀ ξ ∈ Ds, ∀ A : E2 →L[ℝ] E2,
      A = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ →
      (A.IsInvertible ∧ ‖A.inverse‖ ≤ c.νe a ∧ ∀ e : E2, ‖e‖ = 1 → ‖A e‖ / |A.det| ≤ c.νe a) ∧
      (T.TypeN ℓ.toStdGraph P.δ t i z → ξ ∈ T.Dc ℓ.toStdGraph i z →
        -⟪ℓ.vel ξ, T.nAt ℓ.toStdGraph i z ξ⟫ = T.cosAt ℓ.toStdGraph i z ξ ∧
        ‖A.inverse (T.uStr ℓ.toStdGraph i z R ξ)‖ ≤ C * T.cosAt ℓ.toStdGraph i z ξ ∧
        ∀ e : E2, ‖e‖ = 1 → ‖A e‖ / |A.det| ≤
          c.νe a * |⟪e, T.unitNormal ℓ.toStdGraph i z ξ⟫| + C * T.cosAt ℓ.toStdGraph i z ξ) := by
  have hCk : 0 ≤ T.Ckey c b := Finset.sum_nonneg fun j _ => keyK_nonneg (inv_pos.2 (T.radius_pos j))
    (by linarith [c.τmin_pos]) (inv_pos.2 hb).le
  have hCc : 0 ≤ T.Ccr c a b := T.Ccr_nonneg ha hb
  have hδt : 0 < T.δtg c b := T.δtg_pos hb
  have hδr : 0 < T.δref c a b := T.δref_pos ha hb
  have hδc : 0 < T.δcr c a b := T.δcr_pos ha hb
  refine ⟨⟨c.νe_pos ha, c.νe_lt_one ha⟩, 4 * T.Ckey c b + T.Ccr c a b + 1, by positivity,
    min (T.δref c a b) (min (T.δcr c a b) (T.δtg c b)), by positivity, ?_⟩
  rintro P rfl rfl rfl hδ hT ℓ t i z Ds ξ₀ R hℓ hs hD hξ₀ hR ξ hξ A hA
  have hδ1 := hδ.trans (min_le_left _ _)
  have hδ2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hS : T.StarStep P ℓ t i z Ds :=
    ⟨hT, hℓ, (hδ2.trans (min_le_left _ _)).trans (min_le_left _ _), hs, hD⟩
  have h : T.ChartStep P ℓ t i z Ds ξ₀ R (T.Cref P.toTableConst P.b) :=
    RefStep.chartStep ⟨hS, hδ1, hξ₀, hR⟩
  have hd : A.det ≠ 0 := hA ▸ h.det_ne_zero hξ
  have hd' := abs_pos.2 hd
  have hle : ∀ v, ‖v‖ ≤ P.νe P.a * ‖A v‖ := fun v => by rw [hA]; exact h.norm_le_fderiv_Fu hξ v
  have hν := P.νe_pos P.a_pos
  obtain ⟨E, hE⟩ : ∃ E : E2 ≃L[ℝ] E2, (E : E2 →L[ℝ] E2) = A :=
    ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hd,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
  have hAE : ∀ v, A (A.inverse v) = v := fun v => by
    rw [← hE, ContinuousLinearMap.inverse_equiv]; simp
  refine ⟨⟨⟨E, hE⟩, ?_, fun e he => ?_⟩, fun hN hξc => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hν.le fun v => ?_
    have := hle (A.inverse v)
    rwa [hAE] at this
  · rw [div_le_iff₀ hd']
    refine norm_le_mul_abs_det _ he fun v => ?_
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_rot90, he, one_mul]
    exact hle v
  have hDs : Ds = T.Dc ℓ.toStdGraph i z := by
    have htc := T.types_cases ℓ.toStdGraph P.δ t i z
    rcases hD with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact h
    · rw [h] at hξ; exact absurd hξ.2 (not_lt.2 hξc.2.le)
    · tauto
  have hcol := colPt hT hℓ hS.small₀ hs hN.1 hξc
  have hc0 : 0 < T.cosAt ℓ.toStdGraph i z ξ := hcol.cos_pos
  refine ⟨hcol.cos_eq, ?_, fun e he => ?_⟩
  · -- `û = π η̂₊ / ‖π η̂₊‖`, and `‖π η̂₊‖ ≥ 1/2`
    obtain ⟨y, hy⟩ : ∃ y, y = projE (R.symm (T.etaHat ℓ.toStdGraph i z ξ)) := ⟨_, rfl⟩
    have k1 : 1 / 2 ≤ ‖y‖ := hy ▸ (h.norm_proj_etaHat_add_le hδ3 hN hDs hξ).2.1
    have k2 := h.norm_preimage_etaHat_le hδ3 hN hDs hξ (x := A.inverse y)
      (by rw [← hA, hAE, hy])
    have k3 : ‖y‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    rw [uStr, ← hy, map_smul, norm_smul, norm_inv, norm_norm]
    have k4 := mul_le_mul k3 k2 (norm_nonneg _) zero_le_two
    have k5 := mul_nonneg hCc hc0.le
    linarith
  · rw [div_le_iff₀ hd']
    refine (norm_le_mul_abs_det _ he fun v => crushing_dual_of_le hT hℓ hδ2 hs hN hξc he v
      (N := ‖A v‖) fun L hL => ?_).trans ?_
    · have k1 := hS.fderiv_of_imPos (R := R) (ξ₀ := ξ₀) (fun ζ hζ =>
        colPt hT hℓ hS.small₀ hs hN.1 (hDs ▸ hζ)) hξ hL v
      rw [hA, k1.1]
      exact h.norm_le_proj hξ k1.2
    · refine mul_le_mul_of_nonneg_right ?_ hd'.le
      have := mul_nonneg hCk hc0.le
      linarith

/-- **Paper `lem:u-const`** (**Paper `eq:u-const`**) In every reference chart. `û` is a unit vector, constant on `D_c` up to `C δ`. -/
theorem RefStep.u_const (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    ‖T.uStr ℓ.toStdGraph i z R ξ‖ = 1 ∧
    ‖T.uStr ℓ.toStdGraph i z R ξ - T.uStr ℓ.toStdGraph i z R ξ'‖ ≤
      T.Cu P.toTableConst P.b (T.Cref P.toTableConst P.b) * P.δ :=
  Table.u_const h.chartStep hδ hN hDs hξ hξ'

/-- **Paper `eq:curve-weight`** In every reference chart `𝓕^u_G` has the extension `F` to the closure, for
which `curve_weight_dir` gives the second formula of Paper `eq:curve-weight`, for every `u`. -/
theorem RefStep.curve_weight_dir (h : T.RefStep P ℓ t i z Ds ξ₀ R) :
    ∃ F, T.ChartExt P ℓ t i z Ds ξ₀ R F ∧ ∀ σ : Set E2, MeasurableSet σ →
      σ ⊆ T.starCl ℓ.toStdGraph t i z Ds → CurveCovered σ → ∀ n n' : E2 → E2, IsUnitNormal σ n →
      IsUnitNormal (F '' σ) n' → ∀ ρ : E2 → ℝ≥0∞, Measurable (σ.indicator ρ) → ∀ Y : E2 → E2,
      (∀ x ∈ σ, Y (F x) = x) → ∀ u : E2,
      ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
          ENNReal.ofReal |⟪n' y, u⟫| ∂μH[1] =
        ∫⁻ x in σ, ρ x * ENNReal.ofReal (|⟪fderiv ℝ F x (rot90 (n x)), rot90 u⟫| /
          |(fderiv ℝ F x).det|) ∂μH[1] := by
  obtain ⟨F, hF⟩ := h.chartStep.exists_ext
  exact ⟨F, hF, fun σ hσ hσS hσc n n' hn hn' ρ hρ Y hY u =>
    Table.curve_weight_dir h.st hF hσ hσS hσc hn hn' hρ hY u⟩

/-- In every reference chart. See `aligned_point`. -/
theorem RefStep.aligned_point (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hδ : P.δ ≤ T.δtg P.toTableConst P.b) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) {ξd : E2} (hξd : ξd ∈ Ds) (hξ : ξ ∈ Ds) {u : E2}
    (hu : ‖u‖ = 1) :
    |⟪fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ u, rot90 (T.uStr ℓ.toStdGraph i z R ξd)⟫| /
        |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).det| ≤
      T.Cal P.toTableConst P.b (T.Cref P.toTableConst P.b) * (T.cosAt ℓ.toStdGraph i z ξ + P.δ) :=
  Table.aligned_point h.chartStep hδ hN hDs hξd hξ hu

/-- **Paper `eq:inverse-const`** In every reference chart. See `inverse_const`. -/
theorem RefStep.inverse_const (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).IsInvertible ∧
    ‖(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ).inverse -
        (fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) ξ').inverse‖ ≤
      T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ :=
  Table.inverse_const h.chartStep hξ hξ'

/-- **Paper `lem:free-directions`** In every reference chart. See `free_directions`. -/
theorem RefStep.free_directions (h : T.RefStep P ℓ t i z Ds ξ₀ R) {u : E2} (hu : ‖u‖ = 1) :
    ∃ v : E2, ‖v‖ = 1 ∧ ∀ F, T.ChartExt P ℓ t i z Ds ξ₀ R F → ∀ σ : Set E2, MeasurableSet σ →
      σ ⊆ T.starCl ℓ.toStdGraph t i z Ds → CurveCovered σ → ∀ n n' : E2 → E2, IsUnitNormal σ n →
      IsUnitNormal (F '' σ) n' → ∀ ρ : E2 → ℝ≥0∞, Measurable (σ.indicator ρ) → ∀ Y : E2 → E2,
      (∀ x ∈ σ, Y (F x) = x) →
      ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ *
          ENNReal.ofReal |⟪n' y, v⟫| ∂μH[1] ≤
        ENNReal.ofReal (P.νe P.a) * ∫⁻ x in σ, ρ x * ENNReal.ofReal |⟪n x, u⟫| ∂μH[1] +
        ENNReal.ofReal (T.Cinv P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ) *
          ∫⁻ x in σ, ρ x ∂μH[1] :=
  Table.free_directions h.chartStep hu

/-- **Paper `lem:level-curves`** (**Paper `eq:level-curves`**) In every reference chart. See `level_curves`. -/
theorem RefStep.level_curves (hℓ : P.IsStdPairOf T ℓ) (hδ : P.δ ≤ T.δlev P)
    (h : T.RefStep P ℓ t i z Ds ξ₀ R) (hN : T.TypeN ℓ.toStdGraph P.δ t i z)
    (hDs : Ds = T.Dc ℓ.toStdGraph i z) {x : ℝ} (hx : 0 < x) :
    0 < T.δlev P ∧ {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} ⊆ T.Dc ℓ.toStdGraph i z ∧
    ℓ.IsCurve {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} ∧
    ℓ.bdryOn {ξ ∈ ℓ.D | T.cosAt ℓ.toStdGraph i z ξ = x} ≤
      P.rhoD (T.thetaD ℓ.toStdGraph i z) * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) ∧
    ∫⁻ y in {y ∈ T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dc ℓ.toStdGraph i z |
          T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds y) = x},
        ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] ≤
      ENNReal.ofReal (8 * T.Ccr P.toTableConst P.a P.b * x * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z)) :=
  Table.level_curves hℓ hδ h.chartStep hN hDs hx

/-- The straight grid of Paper `lem:cut-contribution`, in every reference chart. See `grid_cuts`. -/
theorem RefStep.grid_cuts {D₁ D₂ A₁ A₂ : Set E2} (h₁ : T.RefStep P ℓ t i z D₁ ξ₀ R)
    (h₂ : T.RefStep P ℓ t i z D₂ ξ₀ R) (hd : Disjoint D₁ D₂) (m₁ : MeasurableSet A₁)
    (m₂ : MeasurableSet A₂) (s₁ : A₁ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' D₁)
    (s₂ : A₂ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' D₂) :
    2 * (P.δ / (2 * √2))⁻¹ = 4 * √2 * P.δ⁻¹ ∧
    ∃ a : E2, (a 0 ∈ Ico 0 (P.δ / (2 * √2)) ∧ a 1 ∈ Ico 0 (P.δ / (2 * √2))) ∧
      ∫⁻ y in A₁ ∩ gridLines a (P.δ / (2 * √2)), ENNReal.ofReal ((T.imPair t R ξ₀ D₁ ℓ).ρ y) ∂μH[1] +
      ∫⁻ y in A₂ ∩ gridLines a (P.δ / (2 * √2)), ENNReal.ofReal ((T.imPair t R ξ₀ D₂ ℓ).ρ y) ∂μH[1] ≤
        ENNReal.ofReal (4 * √2 * P.δ⁻¹) :=
  Table.grid_cuts h₁.chartStep h₂.chartStep hd m₁ m₂ s₁ s₂

end Table

end Billiard3D
