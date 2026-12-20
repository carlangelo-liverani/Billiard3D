module

public import Billiard3D.Coupling.FlatPairs
public import Billiard3D.Setting.SingularMeasure
public import Billiard3D.FirstEncounter.TangencyMassCore
public import Billiard3D.WStep.SideDefs

/-!
# Near tangencies on a pair (Paper `lem:tangency-mass`)

* `Table.IsPair.near_sing`: at a point of the leaf whose image in `ℓ^♭` is near `𝔖_{-1}`, `h_O` is
  small and has a large gradient, for an obstacle `O` at bounded distance.
* `tangency_mass`: Paper `lem:tangency-mass`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {ξ : E2}

/-- The bound of `‖q‖`, with the origin at the centre of an obstacle met by the orbit. -/
def massR (c : TableConst) : ℝ := c.κ⁻¹ + 2 * c.τmax + 3

/-- The Lipschitz constant of `h` for `‖q‖ ≤ massR c`. -/
def massA (c : TableConst) : ℝ := 4 * massR c + 2 * massR c ^ 2

/-- The lower bound of `‖∇h‖`: `κ⁻¹ s_♭ / (2 τ_max)`. -/
def massm (T : Table) (c : TableConst) : ℝ := c.sf / (2 * c.τmax) * T.rmin

lemma massR_pos (c : TableConst) : 3 < massR c := by
  have := inv_pos.2 c.κ_pos
  have := c.τmax_pos
  unfold massR; linarith

lemma massA_pos (c : TableConst) : 0 < massA c := by
  have := massR_pos c
  unfold massA; positivity

lemma massm_pos (T : Table) (c : TableConst) : 0 < T.massm c := by
  have := c.sf_pos
  have := c.τmax_pos
  have := T.rmin_pos
  unfold massm; positivity

/-- Let `π_♭(𝔾(ξ))` be at distance less than `σ ≤ δ` from `𝔖_{-1}`. Then, for an obstacle `O` at
bounded distance, `|h_O(ξ)| ≤ C σ` and `‖∇h_O(ξ)‖ ≥ m`, with `C, m` depending only on the table. -/
lemma IsPair.near_sing (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D)
    (hδ1 : P.δ ≤ 1 / 2) (hδ2 : (1 + massR P.toTableConst) * P.δ ≤ P.sf / 2)
    (hδ3 : massA P.toTableConst * P.δ ≤ 3 / 4 * T.rmin ^ 2) {σ : ℝ} (hσ : σ ≤ P.δ)
    {w : E3 × E3} (hw : w ∈ T.Sing P.sf (-1)) (hd : dist (T.xf P.sf ℓ.toStdGraph ξ) w < σ) :
    ∃ b : Fin T.k × (Fin 3 → ℤ), ‖ℓ.pos ξ - T.ctr b.1 b.2‖ ≤ massR P.toTableConst - 1 ∧
      |T.hAt ℓ.toStdGraph b.1 b.2 ξ| ≤ massA P.toTableConst * σ ∧
      T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph b.1 b.2) ξ‖ := by
  have hs0 := P.sf_pos
  have hsτ : P.sf < P.τmin := by
    have := P.τmin_pos
    unfold TableConst.sf; linarith
  have hτ := P.τmax_pos
  have hR3 := massR_pos P.toTableConst
  obtain ⟨h1, h2, -, h4⟩ := h.flat_point hT hξ
  have hG := h.std.isGen.graph.contDiffAt_of_mem hξ
  obtain ⟨hwp, ⟨i, z⟩, hb0, hbS, hbn⟩ := exists_tangent_ahead hs0 hT.const.flight hw
    hT.const.finiteHorizon hT.const.sep hsτ
  simp only at hb0 hbS hbn
  have hvel : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
  obtain ⟨t, ht⟩ : ∃ t, t = T.back (ℓ.phase ξ) := ⟨_, rfl⟩
  have hx : T.xf P.sf ℓ.toStdGraph ξ = flow0 (P.sf - t) (ℓ.phase ξ) := by rw [ht]; rfl
  rw [← ht] at h1 h2 h4
  rw [hx, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd
  obtain ⟨x, hxd⟩ : ∃ x, x = flow0 (P.sf - t) (ℓ.phase ξ) := ⟨_, rfl⟩
  have hx2 : ‖x.2‖ = 1 := by rw [hxd]; exact hvel
  have hSx := tanS_flow0 (c := T.ctr i z) hvel (P.sf - t)
  have hHx := tanH_flow0 (c := T.ctr i z) (r := T.radius i) hvel (P.sf - t)
  rw [← hxd] at hd hSx hHx
  have hrad := hT.const.radius_le i
  have hwR : ‖w.1 - T.ctr i z‖ ≤ massR P.toTableConst := by unfold massR; linarith
  have hσ0 : 0 < σ := (norm_nonneg _).trans_lt hd.1
  have hxc : ‖x.1 - T.ctr i z‖ ≤ P.κ⁻¹ + P.τmax + 1 / 2 := by
    have e : x.1 - T.ctr i z = (x.1 - w.1) + (w.1 - T.ctr i z) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [hd.1]
  have hxR : ‖x.1 - T.ctr i z‖ ≤ massR P.toTableConst := by unfold massR; linarith
  -- the function `h`
  have hh : |T.hAt ℓ.toStdGraph i z ξ| ≤ massA P.toTableConst * σ := by
    have := abs_tanH_sub_le' (c := T.ctr i z) (ρ := T.radius i) hx2 hwp hxR hwR hd.1.le hd.2.le
    rwa [hb0, sub_zero, hHx] at this
  -- the function `⟪q,p⟫`
  have hS : tanS (T.ctr i z) x ≤ P.sf / 2 := by
    have e : tanS (T.ctr i z) x = tanS (T.ctr i z) w + (⟪x.1 - w.1, x.2⟫ +
        ⟪w.1 - T.ctr i z, x.2 - w.2⟫) := by
      simp only [tanS, inner_sub_left, inner_sub_right]; ring
    have k1 := real_inner_le_norm (x.1 - w.1) x.2
    have k2 := real_inner_le_norm (w.1 - T.ctr i z) (x.2 - w.2)
    rw [hx2, mul_one] at k1
    have k3 := mul_le_mul hwR hd.2.le (norm_nonneg _) (by linarith)
    have k4 := mul_le_mul_of_nonneg_left hσ (by linarith : 0 ≤ 1 + massR P.toTableConst)
    rw [e]
    linarith [hd.1]
  have ht0 : 0 < t := hs0.trans_le h1
  refine ⟨(i, z), ?_, hh, ?_⟩
  · have e : ℓ.pos ξ - T.ctr i z = (x.1 - T.ctr i z) + (t - P.sf) • ℓ.vel ξ := by
      rw [hxd]; simp only [flow0, StdGraph.phase]; module
    show ‖ℓ.pos ξ - T.ctr i z‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    unfold massR; linarith
  · obtain ⟨θ, hθ⟩ : ∃ θ, θ = P.sf / (2 * P.τmax) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    have hθt : θ * t ≤ P.sf / 2 := by
      calc θ * t ≤ θ * P.τmax := mul_le_mul_of_nonneg_left h2 hθ0.le
        _ = _ := by rw [hθ]; field_simp
    have hθ1 : θ ≤ 1 := by
      rw [hθ, div_le_one (by positivity)]; linarith
    have k1 := mul_norm_tanPerp_le (c := T.ctr i z) (y := ℓ.phase ξ) (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3))
      hvel (fun _ hv => h.std.isGen.graph.B_nonneg P.a_pos.le hξ hv) ht0 hθ1 h4 (by linarith)
    have k2 := two_mul_impactW_le (T := T) (i := i) (z := z) hG
    have k3 : T.radius i / 2 ≤ ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ := by
      refine norm_tanPerp_ge (hh.trans ?_)
      have a1 := mul_le_mul_of_nonneg_left hσ (massA_pos P.toTableConst).le
      have a2 := pow_le_pow_left₀ T.rmin_pos.le (T.rmin_le i) 2
      linarith
    have k4 := mul_le_mul_of_nonneg_left k3 hθ0.le
    have k5 := mul_le_mul_of_nonneg_left (T.rmin_le i) hθ0.le
    have k6 : ‖tanW (T.ctr i z) (ℓ.B ξ : E3 →ₗ[ℝ] E3) (ℓ.phase ξ)‖ =
      ‖T.impactW ℓ.toStdGraph i z ξ‖ := rfl
    rw [k6] at k1
    show P.sf / (2 * P.τmax) * T.rmin ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖
    rw [← hθ]
    linarith

/-- The conditions on `δ` in the proof of Paper `lem:tangency-mass`. -/
structure MassSmall (T : Table) (P : Params) : Prop where
  distE_le : P.distE ≤ 2
  slope : 2 * (slopeC P.b (massR P.toTableConst) * (1 + P.Z) * (2 * P.δ) ^ P.γ) ≤
    T.massm P.toTableConst / 2
  le_half : P.δ ≤ 1 / 2
  le_sf : (1 + massR P.toTableConst) * P.δ ≤ P.sf / 2
  le_rmin : massA P.toTableConst * P.δ ≤ 3 / 4 * T.rmin ^ 2

/-- The conditions hold for `δ ≤ δ₀`, and `δ₀` depends only on the other parameters. -/
lemma exists_massSmall (T : Table) (P₀ : Params) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.MassSmall P := by
  have hp : Tendsto (fun δ : ℝ => (2 * δ) ^ P₀.γ) (𝓝 0) (𝓝 0) := by
    have := ((continuous_const.mul continuous_id).rpow_const (f := fun δ : ℝ => 2 * δ) (p := P₀.γ)
      fun _ => .inr P₀.γ_pos.le).tendsto 0
    simpa [Real.zero_rpow P₀.γ_pos.ne'] using this
  have t1 : Tendsto (fun δ : ℝ => Real.exp (P₀.c * (2 * δ) ^ P₀.γ)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp (hp.const_mul P₀.c)
  have t2 : Tendsto (fun δ : ℝ => 2 * (slopeC P₀.b (massR P₀.toTableConst) * (1 + P₀.Z) *
      (2 * δ) ^ P₀.γ)) (𝓝 0) (𝓝 0) := by
    simpa using (hp.const_mul (slopeC P₀.b (massR P₀.toTableConst) * (1 + P₀.Z))).const_mul 2
  have t3 : ∀ A : ℝ, Tendsto (fun δ : ℝ => A * δ) (𝓝 0) (𝓝 0) := fun A => by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul A
  have hr := T.rmin_pos
  have hall := ((t1.eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
    ((t2.eventually_le_const (half_pos (T.massm_pos P₀.toTableConst))).and
    ((ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
    (((t3 (1 + massR P₀.toTableConst)).eventually_le_const (half_pos P₀.sf_pos)).and
    ((t3 (massA P₀.toTableConst)).eventually_le_const
      (by positivity : (0 : ℝ) < 3 / 4 * T.rmin ^ 2))))))
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r / 2, by positivity, fun P hP hδ => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hP
  obtain ⟨k1, k2, k3, k4, k5⟩ := hall (y := P.δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos P.δ_pos]; linarith)
  refine ⟨?_, ?_, k3, ?_, ?_⟩
  · rw [Params.distE, e5, e6]; exact k1
  · rw [e1, e3, e4, e5]; exact k2
  · rw [e1]; exact k4
  · rw [e1]; exact k5

/-- Paper `lem:tangency-mass` for `σ ≤ δ`, if at most `N` obstacles are near a point. -/
lemma IsPair.mass_near_sing (hT : T.Adm P) (h : T.IsPair P ℓ) (hS : T.MassSmall P) {N : ℕ}
    (hN : ∀ a : E3, ∃ F : Finset (Fin T.k × (Fin 3 → ℤ)), F.card ≤ N ∧
      ∀ b, ‖a - T.ctr b.1 b.2‖ ≤ massR P.toTableConst → b ∈ F) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : σ ≤ P.δ) :
    T.flatMeas P.sf ℓ {x | ∃ w ∈ T.Sing P.sf (-1), dist x w < σ} ≤
      ENNReal.ofReal (N * (16 * massA P.toTableConst / T.massm P.toTableConst) * σ * ℓ.bdry) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = massA P.toTableConst := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T.massm P.toTableConst := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ massA_pos _
  have hm0 : 0 < m := hm ▸ T.massm_pos _
  have hG := h.std.isGen
  have hD := hG.graph.measurableSet
  have hbd := hG.toIsGenStdPair.bdry_nonneg
  obtain ⟨F, hFN, hF⟩ := hN ℓ.center
  obtain ⟨S, hSd⟩ : ∃ S, S = {x : E3 × E3 | ∃ w ∈ T.Sing P.sf (-1), dist x w < σ} := ⟨_, rfl⟩
  have hSo : IsOpen S := by
    have : S = ⋃ w ∈ T.Sing P.sf (-1), Metric.ball w σ := by rw [hSd]; ext; simp
    rw [this]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  obtain ⟨ν, hν⟩ : ∃ ν : Measure E2,
    ν = (volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z) := ⟨_, rfl⟩
  obtain ⟨-, f2, f3⟩ := h.flatMeas_eq hT
  rw [← hSd, f3, Measure.map_apply_of_aemeasurable f2 hSo.measurableSet, ← hν]
  have hνD : ∀ᵐ x ∂ν, x ∈ ℓ.D := by
    rw [hν]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hD)
  -- the points near the tangency with `b`
  let Q : Fin T.k × (Fin 3 → ℤ) → Set E2 := fun b =>
    {ξ | ξ ∈ ℓ.D ∧ ‖ℓ.pos ξ - T.ctr b.1 b.2‖ ≤ massR P.toTableConst - 1 ∧
      |T.hAt ℓ.toStdGraph b.1 b.2 ξ| ≤ A * σ ∧ m ≤ ‖∇ (T.hAt ℓ.toStdGraph b.1 b.2) ξ‖}
  have hcov : ∀ᵐ x ∂ν, x ∈ T.xf P.sf ℓ.toStdGraph ⁻¹' S → x ∈ ⋃ b ∈ F, Q b := by
    filter_upwards [hνD] with ξ hξ hξS
    rw [hSd] at hξS
    obtain ⟨w, hw, hd⟩ := hξS
    obtain ⟨b, b1, b2, b3⟩ := h.near_sing hT hξ hS.le_half hS.le_sf hS.le_rmin hσ hw hd
    refine mem_iUnion₂.2 ⟨b, hF b ?_, hξ, b1, by rw [hA]; exact b2, by rw [hm]; exact b3⟩
    have e : ℓ.center - T.ctr b.1 b.2 = (ℓ.pos ξ - T.ctr b.1 b.2) - (ℓ.pos ξ - ℓ.center) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hG.graph.dist_lt hξ, hS.le_half]
  have hone : ∀ b ∈ F, ν (Q b) ≤ ENNReal.ofReal (16 * A / m * σ * ℓ.bdry) := fun b _ => by
    rcases (Q b).eq_empty_or_nonempty with h0 | ⟨ξ₀, q0, q1, -, q3⟩
    · rw [h0, measure_empty]; exact zero_le
    have hs : 0 < 2 * (A * σ) := by positivity
    have key := tangent_slab_mass (i := b.1) (z := b.2) hT.const h.std hS.distE_le
      (R := massR P.toTableConst) (by linarith [massR_pos P.toTableConst]) hm0 (fun ξ hξ => by
        have e : ℓ.pos ξ - T.ctr b.1 b.2 = (ℓ.pos ξ - ℓ.pos ξ₀) + (ℓ.pos ξ₀ - T.ctr b.1 b.2) := by
          abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        linarith [hG.graph.norm_pos_sub_lt hξ q0, hS.le_half]) (by rw [hm]; exact hS.slope) q0 q3 hs
    obtain ⟨L, hL⟩ : ∃ L, L = {x | x ∈ ℓ.D ∧ -(2 * (A * σ)) < T.hAt ℓ.toStdGraph b.1 b.2 x ∧
      T.hAt ℓ.toStdGraph b.1 b.2 x < 2 * (A * σ)} := ⟨_, rfl⟩
    have hLm : MeasurableSet L := by
      rw [hL]
      exact ((continuousOn_hAt hG).isOpen_inter_preimage hG.graph.isOpen isOpen_Ioo).measurableSet
    have hQL : Q b ⊆ L := fun ξ hξ => by
      have a1 := abs_le.1 hξ.2.2.1
      have a2 : 0 < A * σ := by positivity
      rw [hL]
      exact ⟨hξ.1, by linarith [a1.1], by linarith [a1.2]⟩
    have hLD : L ⊆ ℓ.D := fun x hx => by rw [hL] at hx; exact hx.1
    rw [← hL] at key
    refine (measure_mono hQL).trans ?_
    rw [hν, withDensity_apply _ hLm, Measure.restrict_restrict hLm, inter_eq_left.2 hLD]
    refine key.trans (le_of_eq ?_)
    congr 1
    ring
  calc ν (T.xf P.sf ℓ.toStdGraph ⁻¹' S) ≤ ν (⋃ b ∈ F, Q b) := measure_mono_ae hcov
    _ ≤ ∑ b ∈ F, ν (Q b) := measure_biUnion_finset_le _ _
    _ ≤ F.card • ENNReal.ofReal (16 * A / m * σ * ℓ.bdry) := Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ N • ENNReal.ofReal (16 * A / m * σ * ℓ.bdry) := nsmul_le_nsmul_left zero_le hFN
    _ = _ := by
        rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, ← hA, ← hm]
        congr 1; ring

end Table

/-- **Paper `lem:tangency-mass`** There is `C_T`, depending only on the table and on `a, b`, such that,
for `δ` small enough, every pair `ℓ` and every `σ > 0`,
`μ^♭_ℓ({dist(·, 𝔖_{-1}) < σ}) ≤ C_T σ 𝔓(ℓ)`. In fact `C_T` does not depend on `a, b`. -/
theorem tangency_mass (T : Table) (c : TableConst) {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    ∃ CT > 0, ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → P₀.b = b → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ ℓ, T.IsPair P ℓ → ∀ σ > 0,
      T.flatMeas P.sf ℓ {x | ∃ w ∈ T.Sing P.sf (-1), dist x w < σ} ≤
        ENNReal.ofReal (CT * σ * ℓ.bdry) := by
  obtain ⟨N, hN⟩ := T.exists_card_near (Table.massR c)
  obtain ⟨K, hK⟩ : ∃ K, K = N * (16 * Table.massA c / T.massm c) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have := Table.massA_pos c
    have := T.massm_pos c
    rw [hK]; positivity
  refine ⟨K + 4, by positivity, fun P₀ hc _ _ => ?_⟩
  obtain ⟨δ₀, hδ₀, hsmall⟩ := T.exists_massSmall P₀
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ h σ hσ => ?_⟩
  have hS := hsmall P hP hδ
  have hG := h.std.isGen.toIsGenStdPair
  have hbd := hG.bdry_nonneg
  have hcP : P.toTableConst = c := hP.1.trans hc
  rcases le_total σ P.δ with hσδ | hσδ
  · refine (h.mass_near_sing hT hS (by rw [hcP]; exact hN) hσ hσδ).trans ?_
    rw [hcP, ← hK]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ σ * ℓ.bdry := by positivity
    nlinarith
  · have h1 := one_le_bdry h.std.toIsStdPair hS.distE_le
    have := hG.isProbabilityMeasure_meas
    have h2 : IsProbabilityMeasure (T.flatMeas P.sf ℓ) :=
      (Measure.isProbabilityMeasure_map_iff (h.flatMeas_eq hT).1).2 this
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    have k1 : P.δ * ℓ.bdry ≤ σ * ℓ.bdry := mul_le_mul_of_nonneg_right hσδ hbd
    have k2 : 0 ≤ K * (σ * ℓ.bdry) := by positivity
    linarith

end Billiard3D
