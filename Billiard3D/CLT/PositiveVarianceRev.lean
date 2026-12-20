module

public import Billiard3D.CLT.Defs
public import Billiard3D.Equidistribution.CosLast

/-!
# Time reversal for the positive variance (Paper `eq:CLT-rev`)

* `Table.PosVar.starb_lip`: `z ↦ z^*` is Lipschitz on `Σ_♭`;
* `Table.PosVar.neg_corr`: the correlations at negative times as correlations at positive times;
* `Table.PosVar.tilde_dyn`: `f^* ∘ 𝓕_♭` is adapted Hölder, with half the exponent;
* `Table.PosVar.isPer_star`, `muFlat_tube_star`: the periodic orbit of `z^*` and its tubes.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

namespace PosVar

variable {T : Table} {τmin s : ℝ}

/-- `1 ≤ a⁻¹ t^α` for `t ≥ a`, if `a ≤ 1`. -/
lemma rpow_aux {a t α : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : a ≤ t) : 1 ≤ a⁻¹ * t ^ α := by
  rw [le_inv_mul_iff₀ ha, mul_one]
  calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    _ ≤ a ^ α := Real.rpow_le_rpow_of_exponent_ge ha ha1 hα1
    _ ≤ t ^ α := Real.rpow_le_rpow ha.le ht hα.le

/-- The reflection `(n,p) ↦ 2⟪p,n⟫n - p` is Lipschitz on the unit vectors. -/
lemma refl_sub_le {p p' n n' : E3} {D N : ℝ} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hp' : ‖p'‖ = 1)
    (hD : ‖p - p'‖ ≤ D) (hN : ‖n - n'‖ ≤ N) :
    ‖((2 * ⟪p, n⟫) • n - p) - ((2 * ⟪p', n'⟫) • n' - p')‖ ≤ 3 * D + 4 * N := by
  have e : ((2 * ⟪p, n⟫) • n - p) - ((2 * ⟪p', n'⟫) • n' - p') = (2 * ⟪p - p', n⟫) • n +
      (2 * ⟪p', n - n'⟫) • n + (2 * ⟪p', n'⟫) • (n - n') - (p - p') := by
    rw [inner_sub_left, inner_sub_right]; module
  have a1 := abs_real_inner_le_norm (p - p') n
  have a2 := abs_real_inner_le_norm p' (n - n')
  have a3 := abs_real_inner_le_norm p' n'
  rw [hn, mul_one] at a1
  rw [hp', one_mul] at a2
  rw [hp', hn', mul_one] at a3
  have b1 : ‖(2 * ⟪p - p', n⟫) • n‖ ≤ 2 * D := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_two]; linarith
  have b2 : ‖(2 * ⟪p', n - n'⟫) • n‖ ≤ 2 * N := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_two]; linarith
  have b3 : ‖(2 * ⟪p', n'⟫) • (n - n')‖ ≤ 2 * N := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [norm_nonneg (n - n')]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add₃_le (a := (2 * ⟪p - p', n⟫) • n) (b := (2 * ⟪p', n - n'⟫) • n)
    (c := (2 * ⟪p', n'⟫) • (n - n'))
  linarith

/-- The iterates of `Fbs` commute with the translations. -/
lemma iterate_Fbs_tshift (j : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    (T.Fbs s)^[j] (tshift v x) = tshift v ((T.Fbs s)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, Fbs_tshift, Function.iterate_succ_apply']

/-- A map that preserves the measure of the periodic Borel sets preserves the integrals of the
periodic functions. -/
lemma integral_comp_periodic {μ : Measure (E3 × E3)} {Ψ : E3 × E3 → E3 × E3} (hΨ : Measurable Ψ)
    (h : ∀ A, MeasurableSet A → IsPeriodic A → μ (Ψ ⁻¹' A) = μ A) {φ : E3 × E3 → ℝ}
    (hφ : Measurable φ) (hper : ∀ v x, φ (tshift v x) = φ x) :
    ∫ x, φ (Ψ x) ∂μ = ∫ x, φ x ∂μ := by
  have e : Measure.map (fun x => φ (Ψ x)) μ = Measure.map φ μ := by
    ext A hA
    rw [Measure.map_apply (f := fun x => φ (Ψ x)) (hφ.comp hΨ) hA, Measure.map_apply hφ hA]
    exact h (φ ⁻¹' A) (hφ hA) fun v x => by rw [mem_preimage, hper, mem_preimage]
  have e4 : ∀ {g : E3 × E3 → ℝ}, Measurable g → ∫ x, g x ∂μ = ∫ y, y ∂(Measure.map g μ) :=
    fun hg => (integral_map (f := fun y : ℝ => y) hg.aemeasurable aestronglyMeasurable_id).symm
  rw [e4 (g := fun x => φ (Ψ x)) (hφ.comp hΨ), e4 hφ, e]

section

variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)

/-! ## The invariance of the measure -/

include hT hg h0 hs in
/-- `μ^♭` is invariant under `𝓕_♭^j`, for periodic Borel sets. -/
lemma muFlat_preimage_iterate (j : ℕ) {B : Set (E3 × E3)} (hB : MeasurableSet B)
    (hBp : IsPeriodic B) : T.muFlat s ((T.Fbs s)^[j] ⁻¹' B) = T.muFlat s B := by
  induction j generalizing B with
  | zero => rfl
  | succ j ih =>
    have e : (T.Fbs s)^[j + 1] ⁻¹' B = (T.Fbs s)^[j] ⁻¹' (T.Fbs s ⁻¹' B) := by
      rw [Function.iterate_succ', preimage_comp]
    rw [e, ih (measurable_Fbs hB) fun v x => by rw [mem_preimage, Fbs_tshift, hBp v, mem_preimage],
      ← muFlat_preimage_Fb hg hs hT h0.le hB hBp]
    refine measure_congr ?_
    filter_upwards [ae_muFlat_sigma hg hs] with z hz
    show T.Fbs s z ∈ B ↔ T.Fb s z ∈ B
    rw [Fb_eqOn hT hg h0 hs hz, Fbs]

include hT hg h0 hs in
/-- `μ^♭` is invariant under `x ↦ (𝓕_♭^j x)^*`, for periodic Borel sets. -/
lemma muFlat_preimage_rev (j : ℕ) {B : Set (E3 × E3)} (hB : MeasurableSet B)
    (hBp : IsPeriodic B) :
    T.muFlat s ((fun x => T.starb s ((T.Fbs s)^[j] x)) ⁻¹' B) = T.muFlat s B := by
  have e : (fun x => T.starb s ((T.Fbs s)^[j] x)) ⁻¹' B =
      (T.Fbs s)^[j] ⁻¹' (T.starb s ⁻¹' B) := rfl
  rw [e, muFlat_preimage_iterate hT hg h0 hs j (measurable_starb s hB) fun v x => by
    rw [mem_preimage, starb_tshift, hBp v, mem_preimage], muFlat_preimage_starb hg hs hB]

/-! ## Reversed orbits -/

include hT hg h0 hs in
/-- `𝓕_♭^i((𝓕_♭^L x)^*) = (𝓕_♭^{L-i} x)^*`, if the orbit has no tangent contact. -/
lemma rev_point {y : E3 × E3} (hy : y ∈ T.MPos) {L i : ℕ} (hf : T.Fwd L y) (hi : i ≤ L) :
    (T.Fb s)^[i] (T.starb s ((T.Fb s)^[L] (flow0 s y))) =
      T.starb s ((T.Fb s)^[L - i] (flow0 s y)) := by
  have hyM := MPos_subset_M hy
  have hw := iterate_mem_MPos hT hy (L - i)
  have e1 : T.F^[L] y = T.F^[i] (T.F^[L - i] y) := by
    rw [← Function.iterate_add_apply]; congr 2; omega
  have hf' : T.Fwd i (T.F^[L - i] y) := fun j hj => by
    rw [← Function.iterate_add_apply]; exact hf _ (by omega)
  rw [Fb_iterate hT hg h0 hs hyM, Fb_iterate hT hg h0 hs hyM, starb_flow0, starb_flow0,
    Fb_iterate hT hg h0 hs (star_mem_M (iterate_mem_M hyM L)), e1, (rev_orbit hT hw hf').2]

include hT hg h0 hs in
/-- The formula of `rev_point`, almost everywhere. -/
lemma ae_rev : ∀ᵐ x ∂(T.muFlat s), x ∈ T.Sigma s ∧ ∀ L i, i ≤ L →
    (T.Fb s)^[i] (T.starb s ((T.Fb s)^[L] x)) = T.starb s ((T.Fb s)^[L - i] x) := by
  have h1 : ∀ᵐ x ∂T.mu, flow0 s x ∈ T.Sigma s ∧ ∀ L i, i ≤ L →
      (T.Fb s)^[i] (T.starb s ((T.Fb s)^[L] (flow0 s x))) =
        T.starb s ((T.Fb s)^[L - i] (flow0 s x)) := by
    filter_upwards [ae_fwd hT hg h0 hs, ae_mu] with y hf hy
    exact ⟨hg.flow0_mem_sigma hs (MPos_subset_M hy), fun L i hi =>
      rev_point hT hg h0 hs hy (hf L) hi⟩
  let e : (E3 × E3) ≃ᵐ (E3 × E3) :=
    { toFun := flow0 s
      invFun := flow0 (-s)
      left_inv := fun x => by rw [flow0_flow0, add_neg_cancel, flow0_zero']
      right_inv := fun x => by rw [flow0_flow0, neg_add_cancel, flow0_zero']
      measurable_toFun := (continuous_flow0 s).measurable
      measurable_invFun := (continuous_flow0 (-s)).measurable }
  rw [muFlat_eq hg hs]
  exact (e.measurableEmbedding.ae_map_iff).2 h1

include hT hg h0 hs in
/-- **Paper `eq:CLT-rev`** The correlation at the time `-(j+1)`, with the variable
`x = (𝓕_♭^{L+j+1} y)^*`. -/
lemma neg_corr {h f : E3 × E3 → ℝ} (hh : Measurable h) (hhp : ∀ v x, h (tshift v x) = h x)
    (hf : Measurable f) (hfp : ∀ v x, f (tshift v x) = f x) (L j : ℕ) :
    ∫ x, h ((T.Fb s)^[j + 1] x) * f x ∂(T.muFlat s) =
      ∫ y, h (T.starb s ((T.Fb s)^[L] y)) * f (T.starb s (T.Fbs s ((T.Fb s)^[L + j] y)))
        ∂(T.muFlat s) := by
  have hφ : Measurable fun x => h ((T.Fbs s)^[j + 1] x) * f x :=
    (hh.comp (measurable_Fbs.iterate (j + 1))).mul hf
  have key := integral_comp_periodic (μ := T.muFlat s)
    ((measurable_starb s).comp (measurable_Fbs.iterate (L + j + 1)))
    (fun A hA hAp => muFlat_preimage_rev hT hg h0 hs (L + j + 1) hA hAp) hφ
    fun v x => by simp only [iterate_Fbs_tshift, hhp, hfp]
  have e1 : ∫ x, h ((T.Fb s)^[j + 1] x) * f x ∂(T.muFlat s) =
      ∫ x, h ((T.Fbs s)^[j + 1] x) * f x ∂(T.muFlat s) :=
    integral_congr_ae ((ae_muFlat_sigma hg hs).mono fun x hx => by
      simp only [iterate_Fbs_eq hT hg h0 hs hx])
  rw [e1, ← key]
  refine integral_congr_ae ((ae_rev hT hg h0 hs).mono fun y hy => ?_)
  obtain ⟨hyS, hy⟩ := hy
  have hS := Fb_iterate_mem hT hg h0 hs hyS (L + j)
  have e2 : T.Fbs s ((T.Fb s)^[L + j] y) = (T.Fb s)^[L + j + 1] y := by
    rw [Function.iterate_succ_apply', Fb_eqOn hT hg h0 hs hS, Fbs]
  have e3 := hy (L + j + 1) (j + 1) (by omega)
  rw [show L + j + 1 - (j + 1) = L by omega] at e3
  simp only [Function.comp_apply]
  rw [iterate_Fbs_eq hT hg h0 hs hyS, e2, iterate_Fbs_eq hT hg h0 hs
    (starb_mem hg hs (Fb_iterate_mem hT hg h0 hs hyS _)), e3]

/-! ## The involution is Lipschitz -/

include h0 in
/-- The distance on `Σ_♭` in terms of the base points. -/
lemma norm_flow0_sub_le {x y : E3 × E3} {a b : ℝ} (h1 : ‖x.1 - y.1‖ ≤ a) (h2 : ‖x.2 - y.2‖ ≤ b) :
    ‖flow0 s x - flow0 s y‖ ≤ a + (1 + s) * b := by
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  have hb : 0 ≤ b := (norm_nonneg _).trans h2
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have e : (flow0 s x - flow0 s y).1 = (x.1 - y.1) + s • (x.2 - y.2) := by
      simp only [flow0, Prod.fst_sub]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    nlinarith
  · have e : (flow0 s x - flow0 s y).2 = x.2 - y.2 := rfl
    rw [e]
    nlinarith [mul_nonneg h0.le hb]

include h0 in
/-- The converse bound. -/
lemma norm_base_le (x y : E3 × E3) : ‖x.1 - y.1‖ ≤ (1 + s) * ‖flow0 s x - flow0 s y‖ ∧
    ‖x.2 - y.2‖ ≤ ‖flow0 s x - flow0 s y‖ := by
  have h1 := norm_base_sub_le h0 (flow0 s x) (flow0 s y)
  rw [flow0_neg_flow0, flow0_neg_flow0, dist_eq_norm] at h1
  exact ⟨h1, norm_snd_le (flow0 s x - flow0 s y)⟩

include hg h0 in
/-- Two close points of `Σ_♭` have the same last obstacle. -/
lemma base_obs_eq {x y : E3 × E3} {i j : Fin T.k} {w v : Fin 3 → ℤ}
    (hx : ‖x.1 - T.ctr i w‖ = T.radius i) (hy : ‖y.1 - T.ctr j v‖ = T.radius j)
    (hd : ‖flow0 s x - flow0 s y‖ < τmin / (1 + s)) : (i, w) = (j, v) :=
  lastObs_eq_of_dist hg h0 (z := flow0 s x) (z' := flow0 s y)
    (by rw [LastObs, flow0_neg_flow0]; exact hx) (by rw [LastObs, flow0_neg_flow0]; exact hy)
    (by rw [dist_eq_norm]; exact hd)

include hg h0 hs in
/-- `z ↦ z^*` is Lipschitz on `Σ_♭`. -/
theorem starb_lip : ∃ C ≥ 1, ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s,
    ‖T.starb s x - T.starb s y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hτ := h0.trans hs
  obtain ⟨K, hK⟩ : ∃ K, K = 3 + 4 * (ρ⁻¹ * (1 + s)) + 2 * ((1 + s) / τmin) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨(1 + s) + (1 + s) * K, by nlinarith, fun x' hx' y' hy' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hx'
  obtain ⟨y, hy, rfl⟩ := hg.exists_base hs hy'
  obtain ⟨b1, b2⟩ := norm_base_le h0 x y
  obtain ⟨D, hD⟩ : ∃ D, D = ‖flow0 s x - flow0 s y‖ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ norm_nonneg _
  rw [← hD] at b1 b2 ⊢
  rw [starb_flow0, starb_flow0]
  have key : ‖(T.star x).2 - (T.star y).2‖ ≤ K * D := by
    obtain ⟨hpx, i, w, hxi, -⟩ := id hx
    obtain ⟨hpy, j, v, hyj, -⟩ := id hy
    have p1 : 0 ≤ ρ⁻¹ * (1 + s) * D := by positivity
    have p2 : 0 ≤ (1 + s) / τmin * D := by positivity
    by_cases hlt : D < τmin / (1 + s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (base_obs_eq hg h0 hxi hyj (hD ▸ hlt))
      have n1 : ‖T.nrm x.1‖ = 1 := norm_nrm hxi
      have n2 : ‖T.nrm y.1‖ = 1 := norm_nrm hyj
      have n3 : ‖T.nrm x.1 - T.nrm y.1‖ ≤ ρ⁻¹ * (1 + s) * D := by
        rw [nrm_eq hxi, nrm_eq hyj, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos (T.radius_pos i), mul_assoc]
        exact mul_le_mul (inv_anti₀ hρ0 (hρ i (Finset.mem_univ i))) b1 (norm_nonneg _)
          (by positivity)
      have := refl_sub_le n1 n2 hpy b2 n3
      refine (show ‖(T.star x).2 - (T.star y).2‖ ≤ _ from this).trans ?_
      rw [hK]; linarith
    · push Not at hlt
      rw [div_le_iff₀ (by linarith)] at hlt
      have k3 : 1 ≤ (1 + s) / τmin * D := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hτ]; linarith
      have k4 := norm_sub_le (T.star x).2 (T.star y).2
      rw [norm_star hx, norm_star hy] at k4
      rw [hK]; linarith
  have k1 : ‖(T.star x).1 - (T.star y).1‖ ≤ (1 + s) * D := b1
  refine (norm_flow0_sub_le h0 k1 key).trans_eq (by ring)

/-! ## The function `f^* ∘ 𝓕_♭` -/

include hT hg h0 hs in
/-- If `x`, `y` are close and not tangent, then `(𝓕 x)^*` and `(𝓕 y)^*`
have the same next obstacle: the last one of `x` and `y`. -/
lemma sameNext_star {x y : E3 × E3} (hx : x ∈ T.MPos) (hy : y ∈ T.MPos)
    (hd : ‖flow0 s x - flow0 s y‖ < τmin / (1 + s)) :
    T.SameNext (flow0 s (T.star (T.F x))) (flow0 s (T.star (T.F y))) := by
  have key : ∀ x ∈ T.MPos, ∃ i v, ‖x.1 - T.ctr i v‖ = T.radius i ∧
      T.IsCol (flow0 s (T.star (T.F x))) i v (T.tau1 (flow0 s (T.star (T.F x)))) := by
    intro x hx
    have hxM := MPos_subset_M hx
    obtain ⟨c1, c2, c3⟩ := F_star_F hx (hasCol_M hT hxM)
    obtain ⟨i, v, hc⟩ := isCol_tau1 c1
    have hSM := star_mem_M (F_mem_M hxM)
    refine ⟨i, v, ?_, (isCol_tau1_flow0 h0.le (hg.not_colBy hSM hs) c1).2 hc⟩
    have e := congrArg Prod.fst c3
    rw [show (T.F (T.star (T.F x))).1 = _ from post_fst c1] at e
    have := hc.2.1
    rw [e] at this
    exact this
  obtain ⟨i, v, a1, a2⟩ := key x hx
  obtain ⟨j, w, b1, b2⟩ := key y hy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (base_obs_eq hg h0 a1 b1 hd)
  exact ⟨i, v, a2, b2⟩

include hT hg h0 hs in
/-- `f^* ∘ 𝓕_♭` is adapted Hölder, with half the exponent of `f`. -/
theorem tilde_dyn {Fτ : ℝ} (hτ : T.DynHolderM (1 / 2) Fτ T.tau1) {α F : ℝ} {f : E3 × E3 → ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : T.DynHolder s α F f) :
    ∃ G, T.DynHolder s (α / 2) G fun x => f (T.starb s (T.Fbs s x)) := by
  obtain ⟨τM, hτM⟩ := exists_tau1_le hT
  have hprob := isProbabilityMeasure_muFlat (T := T) hg hs hT
  obtain ⟨x₀, hx₀⟩ : (T.Sigma s).Nonempty := (ae_muFlat_sigma (T := T) hg hs).exists
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hf.bdd x₀ hx₀)
  have hx₀' := (hg.mem_sigma_iff hs).1 hx₀
  have hFτ0 : 0 ≤ Fτ := (abs_nonneg _).trans (hτ.bdd _ hx₀')
  have hτM0 : 0 ≤ τM := (T.tau1_nonneg _).trans (hτM _ (M_subset_Omega hx₀')).2
  have hτm := h0.trans hs
  have hmem : ∀ x ∈ T.Sigma s, T.starb s (T.Fbs s x) ∈ T.Sigma s := fun x hx =>
    starb_mem hg hs (by simpa [Fbs, Fb_eqOn hT hg h0 hs hx] using Fb_iterate_mem hT hg h0 hs hx 1)
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + s) + τM + Fτ * (1 + s) ^ (1 / 2 : ℝ) + (1 + s) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (τmin / (1 + s)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm1 : m ≤ 1 := hm ▸ min_le_left _ _
  have hp1 : 0 ≤ F * A ^ α := by positivity
  have hp2 : 0 ≤ 2 * F * m⁻¹ := by positivity
  refine ⟨F + F * A ^ α + 2 * F * m⁻¹, ⟨hf.meas.comp ((measurable_starb s).comp measurable_Fbs),
    fun v x => by simp only [Fbs_tshift, starb_tshift, hf.periodic],
    fun x hx => (hf.bdd _ (hmem x hx)).trans (by linarith), ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨i, v, hcx, hcy⟩
  have hxM := MPos_subset_M hx
  have hyM := MPos_subset_M hy
  have cx := hasCol_M hT hxM
  have cy := hasCol_M hT hyM
  obtain ⟨b1, b2⟩ := norm_base_le h0 x y
  have hDm : ∀ α' : ℝ, 0 < α' → α' ≤ 1 → m ≤ ‖flow0 s x - flow0 s y‖ →
      1 ≤ m⁻¹ * ‖flow0 s x - flow0 s y‖ ^ α' := fun α' h1 h2 h3 => rpow_aux hm0 hm1 h1 h2 h3
  have hsn := sameNext_star hT hg h0 hs hx hy
  have hfar : |f (T.starb s (T.Fbs s (flow0 s x))) - f (T.starb s (T.Fbs s (flow0 s y)))| ≤
      2 * F := by
    have a1 := hf.bdd _ (hmem _ (hg.flow0_mem_sigma hs hxM))
    have a2 := hf.bdd _ (hmem _ (hg.flow0_mem_sigma hs hyM))
    refine (abs_sub _ _).trans ?_
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = ‖flow0 s x - flow0 s y‖ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ norm_nonneg _
  rw [← hD] at b1 b2 hDm hsn ⊢
  have hDα : 0 ≤ D ^ (α / 2) := Real.rpow_nonneg hD0 _
  rcases lt_or_ge D m with hlt | hge
  · have hD1 : D ≤ 1 := hlt.le.trans hm1
    have hDh : D ≤ D ^ (1 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hD0 hD1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hDh0 : 0 ≤ D ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD0 _
    have e : ∀ {x}, x ∈ T.MPos → T.starb s (T.Fbs s (flow0 s x)) = flow0 s (T.star (T.F x)) :=
      fun hx => by
        have hM := MPos_subset_M hx
        rw [Fbs, hg.F_flow0 h0.le hs hM (hasCol_M hT hM), starb_flow0]
    rw [e hx, e hy]
    have hX : ∀ {x}, x ∈ T.MPos → flow0 s (T.star (T.F x)) ∈ T.SigPos s := fun hx =>
      ⟨_, star_mem_MPos (F_mem_MPos' hT (M_subset_Omega (MPos_subset_M hx))), rfl⟩
    refine (hf.holder _ (hX hx) _ (hX hy)
      (hsn (hlt.trans_le (hm ▸ min_le_right _ _)))).trans ?_
    -- the flight times
    have hnxy : ‖x - y‖ ≤ (1 + s) * D := norm_prod_le_iff.2 ⟨b1, b2.trans (by nlinarith)⟩
    have ht : |T.tau1 x - T.tau1 y| ≤ Fτ * (1 + s) ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) := by
      refine (hτ.holder x hx y hy ⟨i, v,
        (isCol_tau1_flow0 h0.le (hg.not_colBy hxM hs) cx).1 hcx,
        (isCol_tau1_flow0 h0.le (hg.not_colBy hyM hs) cy).1 hcy⟩).trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by positivity) hD0]
      gcongr
    have hτx := (hτM x (M_subset_Omega hxM)).2
    have k1 : ‖(T.star (T.F x)).1 - (T.star (T.F y)).1‖ ≤
        (1 + s) * D + τM * D + |T.tau1 x - T.tau1 y| := by
      rw [star_F cx, star_F cy]
      have e1 : x.1 + T.tau1 x • x.2 - (y.1 + T.tau1 y • y.2) =
          (x.1 - y.1) + T.tau1 x • (x.2 - y.2) + (T.tau1 x - T.tau1 y) • y.2 := by module
      simp only [e1]
      refine norm_add₃_le.trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hy.1, mul_one,
        abs_of_nonneg (T.tau1_nonneg x)]
      have := mul_le_mul hτx b2 (norm_nonneg _) hτM0
      linarith
    have k2 : ‖(T.star (T.F x)).2 - (T.star (T.F y)).2‖ ≤ D := by
      rw [star_F cx, star_F cy]
      simp only [neg_sub_neg]
      rw [norm_sub_rev]; exact b2
    have k3 : ‖flow0 s (T.star (T.F x)) - flow0 s (T.star (T.F y))‖ ≤ A * D ^ (1 / 2 : ℝ) := by
      refine (norm_flow0_sub_le h0 k1 k2).trans ?_
      have m1 : (1 + s) * D ≤ (1 + s) * D ^ (1 / 2 : ℝ) := by gcongr
      have m2 : τM * D ≤ τM * D ^ (1 / 2 : ℝ) := by gcongr
      rw [hA]; linarith
    calc F * ‖flow0 s (T.star (T.F x)) - flow0 s (T.star (T.F y))‖ ^ α
        ≤ F * (A * D ^ (1 / 2 : ℝ)) ^ α := by gcongr
      _ = F * A ^ α * D ^ (α / 2) := by
        rw [Real.mul_rpow hA0 hDh0, ← Real.rpow_mul hD0, mul_assoc]
        congr 3; ring
      _ ≤ _ := by gcongr; linarith
  · have h1 := mul_le_mul_of_nonneg_left (hDm (α / 2) (by linarith) (by linarith) hge)
      (by positivity : 0 ≤ 2 * F)
    refine hfar.trans ?_
    calc 2 * F ≤ 2 * F * m⁻¹ * D ^ (α / 2) := by linarith
      _ ≤ _ := by gcongr; linarith

/-! ## The periodic orbit of `z^*` -/

include hT hg h0 hs in
/-- The base point of a nonsingular periodic point of `Σ_♭`. -/
lemma isPer_base {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) : ∃ a ∈ T.MPos, z = flow0 s a ∧
    (∀ m, T.Fwd m a) ∧ ∃ w, T.F^[q] a = tshift w a := by
  obtain ⟨hzS, hfw⟩ := (mem_regF_iff hT hg h0 hs).1 hz.mem
  obtain ⟨a, ha, rfl⟩ := hg.exists_base hs hzS
  rw [fwd_flow0 hT hg h0 hs ha] at hfw
  obtain ⟨w, hw⟩ := hz.per
  rw [Fb_iterate hT hg h0 hs ha, ← flow0_tshift] at hw
  have hw' : T.F^[q] a = tshift w a := by
    have := congrArg (flow0 (-s)) hw
    rwa [flow0_neg_flow0, flow0_neg_flow0] at this
  have hq := hz.one_le
  have haP : a ∈ T.MPos := by
    rw [← mem_MPos_tshift (v := w), ← hw']
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact F_mem_MPos' hT (M_subset_Omega (iterate_mem_M ha k))
  have hmul : ∀ j, ∃ u, T.F^[q * j] a = tshift u a := fun j => by
    induction j with
    | zero => exact ⟨0, by rw [tshift_zero]; rfl⟩
    | succ j ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨w + u, by rw [Nat.mul_succ, Function.iterate_add_apply, hw', iterate_F_tshift, hu,
        tshift_tshift, add_comm]⟩
  refine ⟨a, haP, rfl, fun m j _ => ?_, w, hw'⟩
  obtain ⟨u, hu⟩ := hmul (j / q)
  rw [← Nat.mod_add_div j q, Function.iterate_add_apply, hu, iterate_F_tshift, noTang_tshift]
  exact hfw _ (Nat.mod_lt _ hq)

/-- `𝓕_♭^{jq} z` is a translate of `z`. -/
lemma isPer_mul {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) (j : ℕ) :
    ∃ w, (T.Fb s)^[q * j] z = tshift w z := by
  obtain ⟨w, hw⟩ := hz.per
  induction j with
  | zero => exact ⟨0, by rw [tshift_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨w + u, by rw [Nat.mul_succ, Function.iterate_add_apply, hw, iterate_Fb_tshift, hu,
      tshift_tshift, add_comm]⟩

include hT hg h0 hs in
/-- `z^*` is a nonsingular periodic point. -/
lemma isPer_star {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) : T.IsPer s q (T.starb s z) := by
  obtain ⟨a, ha, rfl, hf, w, hw⟩ := isPer_base hT hg h0 hs hz
  have haM := MPos_subset_M ha
  obtain ⟨r1, r2⟩ := rev_orbit hT ha (hf q)
  rw [hw, star_tshift haM] at r1 r2
  rw [fwd_tshift] at r1
  rw [iterate_F_tshift] at r2
  rw [starb_flow0]
  refine ⟨hz.one_le, (mem_regF_iff hT hg h0 hs).2 ⟨hg.flow0_mem_sigma hs (star_mem_M haM),
    (fwd_flow0 hT hg h0 hs (star_mem_M haM)).2 r1⟩, -w, ?_⟩
  have r3 := congrArg (tshift (-w)) r2
  rw [tshift_neg_self] at r3
  rw [Fb_iterate hT hg h0 hs (star_mem_M haM), ← flow0_tshift, r3]

include hT hg h0 hs in
/-- The orbit of `z^*`, reversed, is a translate of that of `z`. -/
lemma star_orbit {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) (K : ℕ) : ∃ u, ∀ i ≤ K * q,
    T.starb s ((T.Fb s)^[i] (T.starb s z)) = tshift u ((T.Fb s)^[K * q - i] z) := by
  obtain ⟨w, hw⟩ := isPer_mul hz K
  rw [mul_comm] at hw
  obtain ⟨a, ha, rfl, hf, -⟩ := isPer_base hT hg h0 hs hz
  have hzS := hg.flow0_mem_sigma hs (MPos_subset_M ha)
  refine ⟨-w, fun i hi => ?_⟩
  have h1 : T.starb s (flow0 s a) =
      tshift (-w) (T.starb s ((T.Fb s)^[K * q] (flow0 s a))) := by
    rw [hw, starb_tshift, tshift_neg_self]
  rw [h1, iterate_Fb_tshift, rev_point hT hg h0 hs ha (hf _) hi, starb_tshift,
    starb_starb hg hs (Fb_iterate_mem hT hg h0 hs hzS _)]

/-! ## The tubes -/

include hg hs in
/-- The tubes are periodic. -/
lemma isPeriodic_tubeF (z : E3 × E3) (L : ℕ) (ρ : ℝ) : IsPeriodic (T.tubeF s z L ρ) := by
  refine isPeriodic_of_invariant fun v y hy => ?_
  obtain ⟨hyS, u, hu⟩ := hy
  refine ⟨hg.sigma_tshift hs hyS, u + v, fun i hi => ?_⟩
  rw [iterate_Fb_tshift, ← tshift_tshift, norm_tshift_sub]
  exact hu i hi

include hT hg h0 hs in
/-- The tubes are Borel sets. -/
lemma measurableSet_tubeF (z : E3 × E3) (L : ℕ) (ρ : ℝ) :
    MeasurableSet (T.tubeF s z L ρ) := by
  have e : T.tubeF s z L ρ = T.Sigma s ∩ ⋃ v, ⋂ i : ℕ, ⋂ _ : i ≤ L,
      {y | ‖(T.Fbs s)^[i] y - tshift v ((T.Fb s)^[i] z)‖ < ρ} := by
    ext y
    simp only [tubeF, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
    exact and_congr_right fun hy => by simp only [iterate_Fbs_eq hT hg h0 hs hy]
  rw [e]
  exact (hg.isClosed_sigma hs).measurableSet.inter (MeasurableSet.iUnion fun v =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((measurable_Fbs.iterate i).sub_const _).norm measurable_const)

include hT hg h0 hs in
/-- The tube of `z^*` of radius `ρ` is not larger than the tube of `z` of radius `Cρ`. -/
theorem muFlat_tube_star {C : ℝ} (hC : 1 ≤ C) (hlip : ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s,
    ‖T.starb s x - T.starb s y‖ ≤ C * ‖x - y‖) {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) (K : ℕ)
    (ρ : ℝ) : T.muFlat s (T.tubeF s (T.starb s z) (K * q) ρ) ≤
      T.muFlat s (T.tubeF s z (K * q) (C * ρ)) := by
  obtain ⟨u, hu⟩ := star_orbit hT hg h0 hs hz K
  have hzS := ((mem_regF_iff hT hg h0 hs).1 hz.mem).1
  have hzS' := starb_mem hg hs hzS
  rw [← muFlat_preimage_rev hT hg h0 hs (K * q) (measurableSet_tubeF hT hg h0 hs z (K * q) (C * ρ))
    (isPeriodic_tubeF hg hs z (K * q) (C * ρ))]
  refine measure_mono_ae ((ae_rev hT hg h0 hs).mono fun y hy hyt => ?_)
  obtain ⟨hyS, hy⟩ := hy
  obtain ⟨-, v, hv⟩ := hyt
  show T.starb s ((T.Fbs s)^[K * q] y) ∈ T.tubeF s z (K * q) (C * ρ)
  rw [iterate_Fbs_eq hT hg h0 hs hyS]
  refine ⟨starb_mem hg hs (Fb_iterate_mem hT hg h0 hs hyS _), u + v, fun i hi => ?_⟩
  have h1 := hu (K * q - i) (by omega)
  rw [show K * q - (K * q - i) = i by omega] at h1
  rw [hy _ i hi, ← tshift_tshift, ← h1, ← starb_tshift]
  refine (hlip _ (Fb_iterate_mem hT hg h0 hs hyS _) _
    (hg.sigma_tshift hs (Fb_iterate_mem hT hg h0 hs hzS' _))).trans_lt ?_
  exact mul_lt_mul_of_pos_left (hv _ (by omega)) (by linarith)

end

end PosVar

end Table

end Billiard3D
