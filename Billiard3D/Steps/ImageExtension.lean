module

public import Billiard3D.Steps.GraphInvariance

/-!
# Extension to the boundary (Paper `lem:E-images`, `lem:extension`)

Setting and notation as in `ImageStep.lean`, `ImageGraph.lean`: `ℓ` is a generalized standard pair,
`t` an admissible step, `Ds = D_*`, and `h : T.StarStep P ℓ t i z Ds` collects the hypotheses.

The formulas that define `𝓕^u_G`, `𝓕^s_G` on `D_*` (the free flight, or one reflection), applied to
the `𝒞²` function `G`, which is defined near `closure D`, make sense near each `x ∈ closure D_*` with
`h(x) < 0`, resp. near each `x ∈ closure D_*` if the points of `D_*` do not collide. On a compact set
`K` of such points the extended map is injective, with invertible differential; hence
(`Set.InjOn.exists_mem_nhdsSet`) it is a `𝒞¹` diffeomorphism of one neighbourhood of `K`. Its inverse
gives one `𝒞²` extension of `G_1`, defined near the whole `closure D_1`, as required in the
definition of `𝒞²(closure D_1)`.

* `Table.StarStep.exists_im_ext`: the extension of `Φ_t ∘ 𝔾`, with Paper `eq:contact`;
* `Table.StarStep.exists_diffeo`: the extensions of `𝓕^u_G` and of `G_1`;
* `Table.extension` (Paper `lem:extension`), `Table.E_images` (Paper `lem:E-images`).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology
open scoped NNReal

noncomputable section

namespace Billiard3D

/-! ## Inverse functions and graphs -/

lemma det_ne_zero_of_le {L : E2 →L[ℝ] E2} {K : ℝ} (hK : 0 < K) (h : ∀ v, K * ‖v‖ ≤ ‖L v‖) :
    L.det ≠ 0 := by
  have h3 : Function.Injective (L : E2 →ₗ[ℝ] E2) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have := h v
    rw [show L v = 0 from hv, norm_zero] at this
    by_contra hne
    have := mul_pos hK (norm_pos_iff.2 hne)
    linarith
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (L : E2 →ₗ[ℝ] E2) h3)).ne_zero

/-- An injective `𝒞¹` map on an open set `s`, with invertible differential, is a `𝒞¹`
diffeomorphism of `s` onto an open set. -/
lemma exists_diffeo_of_injOn {f : E2 → E2} {s : Set E2} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hd : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) (hi : InjOn f s) :
    ∃ e : OpenPartialHomeomorph E2 E2, (∀ x, e x = f x) ∧ e.source = s ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  have hL : ∀ x (hx : x ∈ s), HasStrictFDerivAt f
      ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hd x hx) : E2 →L[ℝ] E2) x :=
    fun x hx => by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hf x hx).hasStrictFDerivAt_fderiv one_ne_zero
  have hopen : IsOpenMap (s.domRestrict f) := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    have h1 := (hL x x.2).map_nhds_eq_of_equiv
    have h2 : map (s.domRestrict f) (𝓝 x) = 𝓝 (f x) := by
      rw [← h1, ← map_nhds_subtype_coe_eq_nhds x.2 (hs.mem_nhds x.2), Filter.map_map]
      rfl
    exact h2.ge
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f s)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hopen hs
  refine ⟨e, fun _ => rfl, rfl, fun x hx => (hf x hx).contDiffWithinAt, fun y hy => ?_⟩
  have hx : e.symm y ∈ s := e.map_target hy
  exact (e.contDiffAt_symm (a := y) hy (hL _ hx).hasFDerivAt (hf _ hx)).contDiffWithinAt

/-- A surface `x ↦ (e(x), S(x)) ∈ ℝ² × ℝ` with `e` a `𝒞¹` diffeomorphism, orthogonal to a `𝒞¹` field
`M` with third component different from zero, is the graph of the `𝒞²` function `S ∘ e⁻¹`. -/
lemma contDiffAt_two_of_normal {e : OpenPartialHomeomorph E2 E2}
    (he : ContDiffOn ℝ 1 e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    {S : E2 → ℝ} {M : E2 → E3} (hS : ∀ x ∈ e.source, ContDiffAt ℝ 1 S x)
    (hM : ∀ x ∈ e.source, ContDiffAt ℝ 1 M x) (hM2 : ∀ x ∈ e.source, (M x) 2 ≠ 0)
    (hct : ∀ x ∈ e.source, ∀ v,
      ⟪projE (M x), fderiv ℝ e x v⟫ + fderiv ℝ S x v * (M x) 2 = 0) :
    ∀ ζ ∈ e.target, ContDiffAt ℝ 2 (fun ζ => S (e.symm ζ)) ζ := by
  have hsy : ∀ ζ ∈ e.target, ContDiffAt ℝ 1 e.symm ζ := fun ζ hζ =>
    he'.contDiffAt (e.open_target.mem_nhds hζ)
  have hd : ∀ ζ ∈ e.target, HasFDerivAt (fun ζ => S (e.symm ζ))
      (innerSL ℝ (-(((M (e.symm ζ)) 2)⁻¹ • projE (M (e.symm ζ))))) ζ := fun ζ hζ => by
    have hx := e.map_target hζ
    have h1 := ((hsy ζ hζ).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := ((hS _ hx).differentiableAt one_ne_zero).hasFDerivAt
    have h3 := (((he.contDiffAt (e.open_source.mem_nhds hx))).differentiableAt
      one_ne_zero).hasFDerivAt
    have h4 : HasFDerivAt (fun x => x) ((fderiv ℝ e (e.symm ζ)) ∘L fderiv ℝ e.symm ζ) ζ := by
      refine (h3.comp ζ h1).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hζ] with y hy using (e.right_inv hy).symm
    have h5 := h4.unique (hasFDerivAt_id ζ)
    refine (h2.comp ζ h1).congr_fderiv ?_
    ext1 w
    have h6 : fderiv ℝ e (e.symm ζ) (fderiv ℝ e.symm ζ w) = w :=
      congrArg (fun A : E2 →L[ℝ] E2 => A w) h5
    have h7 := hct _ hx (fderiv ℝ e.symm ζ w)
    rw [h6] at h7
    have h8 := hM2 _ hx
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_neg_left, real_inner_smul_left]
    field_simp
    linarith
  have hg : ContDiffOn ℝ 1 (fun ζ => -(((M (e.symm ζ)) 2)⁻¹ • projE (M (e.symm ζ)))) e.target :=
    fun ζ hζ => by
      have hx := e.map_target hζ
      have h1 : ContDiffAt ℝ 1 (fun ζ => M (e.symm ζ)) ζ := (hM _ hx).comp ζ (hsy ζ hζ)
      have h2 : ContDiffAt ℝ 1 (fun ζ => (M (e.symm ζ)) 2) ζ :=
        (contDiffAt_const (c := e3)).inner ℝ h1 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun x => (inner_e3 _).symm)
      exact (((h2.inv (hM2 _ hx)).smul
        (projE.contDiff.contDiffAt.comp ζ h1)).neg).contDiffWithinAt
  have h2 : ContDiffOn ℝ (1 + 1) (fun ζ => S (e.symm ζ)) e.target := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen e.open_target).2
      ⟨fun ζ hζ => (hd ζ hζ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((innerSL ℝ (E := E2)).contDiff.comp_contDiffOn hg).congr fun ζ hζ => (hd ζ hζ).fderiv
  intro ζ hζ
  have h3 := h2.contDiffAt (e.open_target.mem_nhds hζ)
  rwa [one_add_one_eq_two] at h3

/-! ## The extension of `Φ_t ∘ 𝔾` -/

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ ξ' : E2}

/-- `h(x) < 0` at the points `x` of `K`, if the points of `D_*` collide (otherwise no condition).
Here `h` is extended to `closure D` by its formula. -/
def NegOn (T : Table) (W : StdGraph) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds K : Set E2) : Prop :=
  (∃ ξ ∈ Ds, T.ColBy (W.phase ξ) t) → ∀ x ∈ K, T.hAt W i z x < 0

/-- The differential of the free flight and the contact form. -/
private lemma inner_free {W : StdGraph} (hG : ContDiffAt ℝ 2 W.G ξ) (t : ℝ) :
    ContDiffAt ℝ 1 (fun ξ => flow0 t (W.phase ξ)) ξ ∧
      ∀ v, ⟪(fderiv ℝ (fun ξ => flow0 t (W.phase ξ)) ξ v).1, (flow0 t (W.phase ξ)).2⟫ = 0 := by
  have hc : ContDiff ℝ 1 (flow0 t : E3 × E3 → E3 × E3) := by unfold flow0; fun_prop
  refine ⟨hc.contDiffAt.comp ξ (StdGraph.contDiffAt_phase hG), fun v => ?_⟩
  have h1 := (StdGraph.hasFDerivAt_pos hG).add ((StdGraph.hasFDerivAt_vel hG).const_smul t)
  have h2 : HasFDerivAt (fun ξ => flow0 t (W.phase ξ))
      ((W.dpos ξ + t • W.dvel ξ).prod (W.dvel ξ)) ξ :=
    h1.prodMk (StdGraph.hasFDerivAt_vel hG)
  rw [h2.fderiv]
  show ⟪W.dpos ξ v + t • W.dvel ξ v, W.vel ξ⟫ = 0
  rw [inner_add_left, real_inner_smul_left, W.inner_dpos_vel, W.inner_dvel_vel]
  ring

/-- A `𝒞¹` map `g` of the phase space that satisfies the contact condition on the image of `D𝔾(ξ)`. -/
private lemma inner_comp {W : StdGraph} (hG : ContDiffAt ℝ 2 W.G ξ) {g : E3 × E3 → E3 × E3}
    (hg : ContDiffAt ℝ 1 g (W.phase ξ))
    (hc : ∀ v, ⟪(fderiv ℝ g (W.phase ξ) (W.dpos ξ v, W.dvel ξ v)).1, (g (W.phase ξ)).2⟫ = 0) :
    ContDiffAt ℝ 1 (fun ξ => g (W.phase ξ)) ξ ∧
      ∀ v, ⟪(fderiv ℝ (fun ξ => g (W.phase ξ)) ξ v).1, (g (W.phase ξ)).2⟫ = 0 := by
  refine ⟨hg.comp ξ (StdGraph.contDiffAt_phase hG), fun v => ?_⟩
  have h2 : HasFDerivAt (fun ξ => g (W.phase ξ)) _ ξ :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt.comp ξ (StdGraph.hasFDerivAt_phase hG)
  rw [h2.fderiv]
  exact hc v

/-- The differential of one reflection and the contact form: Paper `eq:contact`. -/
private lemma inner_one {x δ : E3 × E3} (hx : ‖x.2‖ = 1) (t : ℝ)
    (hh : tanH (T.ctr i z) (T.radius i) x < 0) (hτ : 0 < tanTau (T.ctr i z) (T.radius i) x)
    (h1 : ⟪δ.1, x.2⟫ = 0) (h2 : ⟪δ.2, x.2⟫ = 0) :
    ContDiffAt ℝ 1 (flowOne (T.ctr i z) (T.radius i) t) x ∧
      ⟪(fderiv ℝ (flowOne (T.ctr i z) (T.radius i) t) x δ).1,
        (flowOne (T.ctr i z) (T.radius i) t x).2⟫ = 0 := by
  have hr := T.radius_pos i
  have hc : T.IsCol x i z (tanTau (T.ctr i z) (T.radius i) x) :=
    (isCol_iff_tan hx).2 ⟨hτ, hh, rfl⟩
  obtain ⟨H, -⟩ : ∃ H, H = hit hc := ⟨_, rfl⟩
  have hin : ⟪x.2, H.normal⟫ < 0 := (H.tangent_iff hr hx).2.2 hh
  obtain ⟨hD, hp⟩ := H.colDisc_pos hr hin
  refine ⟨contDiffAt_flowOne hD hp t, ?_⟩
  rw [(H.fderiv_flowOne hr hin t).2, ← H.state_eq_flowOne hr hp t]
  exact (dPhiOne_contact (H.norm_normal hr) hin.ne _ _ _ h1 h2).1

namespace StarStep

variable (h : T.StarStep P ℓ t i z Ds)
include h

/-- The map `Φ_t ∘ 𝔾` extends from `D_*` to a `𝒞¹` map near the points of `D_*` and those of a set
`K ⊂ closure D_*`, with `h < 0` on `K` if the points of `D_*` collide; the extension is given by the
same formulas, so it satisfies Paper `eq:contact`. -/
lemma exists_im_ext {K : Set E2} (hKs : K ⊆ closure Ds) (hK : T.NegOn ℓ.toStdGraph t i z Ds K) :
    ∃ Φ : E2 → E3 × E3, (∀ ξ ∈ Ds, Φ ξ = T.flow t (ℓ.phase ξ)) ∧
      ∀ x ∈ Ds ∪ K, ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 1 Φ ξ ∧ ∀ v, ⟪(fderiv ℝ Φ ξ v).1, (Φ ξ).2⟫ = 0 := by
  have hcl : ∀ x ∈ Ds ∪ K, x ∈ closure Ds := fun x hx =>
    hx.elim (fun hx => subset_closure hx) fun hx => hKs hx
  have hG : ∀ x ∈ Ds ∪ K, ContDiffAt ℝ 2 ℓ.G x := fun x hx =>
    h.gen.graph.contDiff x (closure_mono h.subset (hcl x hx))
  by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
  · have hc := h.colPt_all hcb
    have hr := T.radius_pos i
    have hneg : ∀ x ∈ Ds ∪ K, T.hAt ℓ.toStdGraph i z x < 0 := by
      rintro x (hx | hx)
      · obtain ⟨H, h1, -⟩ := (hc x hx).hit
        have := (hc x hx).cos_pos
        rw [cosAt, tanCos] at this
        have h2 := Real.sqrt_pos.1 (pos_of_mul_pos_right this (inv_pos.2 hr).le)
        rw [hAt]; linarith
      · exact hK hcb x hx
    obtain ⟨g, hg, hg1⟩ : ∃ g : E3 × E3 → E3 × E3,
        (∀ ξ ∈ Ds, g (ℓ.phase ξ) = T.flow t (ℓ.phase ξ)) ∧
        ∀ x δ : E3 × E3, ‖x.2‖ = 1 → tanH (T.ctr i z) (T.radius i) x < 0 →
          0 < tanTau (T.ctr i z) (T.radius i) x → ⟪δ.1, x.2⟫ = 0 → ⟪δ.2, x.2⟫ = 0 →
          ContDiffAt ℝ 1 g x ∧ ⟪(fderiv ℝ g x δ).1, (g x).2⟫ = 0 := by
      refine ⟨flowOne (T.ctr i z) (T.radius i) t, fun ξ hξ => ?_,
        fun x δ hx hh hτ h1 h2 => inner_one hx t hh hτ h1 h2⟩
      obtain ⟨H, -, -, -, e⟩ := (hc ξ hξ).hit
      have hp : (ℓ.phase ξ).2 ≠ 0 := by
        rw [← norm_ne_zero_iff]; rw [show ‖(ℓ.phase ξ).2‖ = 1 from ℓ.norm_vel ξ]; norm_num
      rw [e, H.state_eq_flowOne hr hp]
    refine ⟨fun ξ => g (ℓ.phase ξ), hg, fun x hx => ?_⟩
    · have hph : ContinuousAt ℓ.phase x := (StdGraph.contDiffAt_phase (hG x hx)).continuousAt
      have hH : ContinuousAt (T.hAt ℓ.toStdGraph i z) x := by
        have h1 : Continuous (tanH (T.ctr i z) (T.radius i)) := by
          unfold tanH tanPerp tanS; fun_prop
        exact h1.continuousAt.comp hph
      have hτ : ContinuousAt (T.tauAt ℓ.toStdGraph i z) x := by
        have h1 : Continuous (tanTau (T.ctr i z) (T.radius i)) := by
          unfold tanTau tanCos tanH tanPerp tanS; fun_prop
        exact h1.continuousAt.comp hph
      have hτ0 : 0 < T.tauAt ℓ.toStdGraph i z x := by
        have hne : NeBot (𝓝[Ds] x) := mem_closure_iff_nhdsWithin_neBot.1 (hcl x hx)
        have h1 : P.τmin / 4 ≤ T.tauAt ℓ.toStdGraph i z x :=
          ge_of_tendsto (hτ.tendsto.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with y hy using (hc y hy).le_tau)
        linarith [P.τmin_pos]
      filter_upwards [(hG x hx).eventually (by simp), hH.eventually_lt_const (hneg x hx),
        hτ.eventually_const_lt hτ0] with ξ h1 h2 h3
      exact inner_comp h1 (hg1 (ℓ.phase ξ) 0 (ℓ.norm_vel ξ) h2 h3 (by simp) (by simp)).1
        fun v => (hg1 (ℓ.phase ξ) (ℓ.dpos ξ v, ℓ.dvel ξ v) (ℓ.norm_vel ξ) h2 h3 (ℓ.inner_dpos_vel ξ v) (ℓ.inner_dvel_vel ξ v)).2
  · refine ⟨fun ξ => flow0 t (ℓ.phase ξ), fun ξ hξ => ?_, fun x hx => ?_⟩
    · exact (flow_eq_flow0 fun hc => hcb ⟨ξ, hξ, hc⟩).symm
    · filter_upwards [(hG x hx).eventually (by simp)] with ξ h1 using inner_free h1 t

variable {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
include hξ₀ hR

/-- The momenta of the image have a component at least `1/2` along `p_{G_1}`. -/
lemma half_le_symm_imVel (hξ : ξ ∈ Ds) : 1 / 2 ≤ (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 := by
  have e : (R.symm (T.imVel ℓ.toStdGraph t ξ)) 2 =
      ⟪T.imVel ℓ.toStdGraph t ξ₀, T.imVel ℓ.toStdGraph t ξ⟫ := by
    rw [← inner_e3, ← R.inner_map_map, hR, R.apply_symm_apply]
  have h1 := @norm_sub_sq_real _ _ _ (T.imVel ℓ.toStdGraph t ξ₀) (T.imVel ℓ.toStdGraph t ξ)
  rw [h.norm_imVel hξ, h.norm_imVel hξ₀] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_imVel_sub_le hξ₀ hξ) 2
  have h3 := h.small_sq
  have h4 := P.νs_pos P.a_pos
  rw [e]
  linarith

/-- The extensions of `𝓕^u_G` and of `G_1`. Let `K ⊂ closure D_*` be compact, with `h < 0` on `K` if
the points of `D_*` collide. There are a `𝒞¹` diffeomorphism `e` of a neighbourhood of `K` onto an
open set, which coincides with `𝓕^u_G` on `D_*` and satisfies the bound of Paper `lem:expansion` on
`D_* ∪ K`, and a function `G₂`, `𝒞²` on the image of `e`, with `G₂ ∘ 𝓕^u_G = 𝓕^s_G` on the points of
`D_*` in the domain of `e`. -/
lemma exists_diffeo {K : Set E2} (hKc : IsCompact K) (hKs : K ⊆ closure Ds)
    (hK : T.NegOn ℓ.toStdGraph t i z Ds K) :
    ∃ (e : OpenPartialHomeomorph E2 E2) (G₂ : E2 → ℝ), K ⊆ e.source ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      EqOn e (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧ (∀ x ∈ Ds ∪ K, ContinuousAt e x) ∧
      (∀ x ∈ Ds ∪ K, ∀ y ∈ Ds ∪ K, (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖e y - e x‖) ∧
      (∀ ζ ∈ e.target, ContDiffAt ℝ 2 G₂ ζ) ∧
      ∀ ξ ∈ Ds, ξ ∈ e.source → G₂ (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = T.Fs ℓ.toStdGraph t R ξ₀ ξ := by
  obtain ⟨Φ, hΦ, hΦ1⟩ := h.exists_im_ext hKs hK
  have hν : 0 < (P.νe P.a)⁻¹ := inv_pos.2 (P.νe_pos P.a_pos)
  have hcl : ∀ x ∈ Ds ∪ K, x ∈ closure Ds := fun x hx =>
    hx.elim (fun hx => subset_closure hx) fun hx => hKs hx
  obtain ⟨A, hA⟩ : ∃ A : E2 → E3, A = fun ξ => R.symm ((Φ ξ).1 - T.imPos ℓ.toStdGraph t ξ₀) :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : E2 → E3, M = fun ξ => R.symm (Φ ξ).2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : E2 → E2, F = fun ξ => projE (A ξ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : E2 → ℝ, S = fun ξ => ⟪e3, A ξ⟫ := ⟨_, rfl⟩
  have hAc : ∀ x, ContDiffAt ℝ 1 Φ x → ContDiffAt ℝ 1 A x := fun x hx => by
    rw [hA]; exact R.symm.contDiff.contDiffAt.comp x (hx.fst.sub contDiffAt_const)
  have hMc : ∀ x, ContDiffAt ℝ 1 Φ x → ContDiffAt ℝ 1 M x := fun x hx => by
    rw [hM]; exact R.symm.contDiff.contDiffAt.comp x hx.snd
  have hFc : ∀ x, ContDiffAt ℝ 1 Φ x → ContDiffAt ℝ 1 F x := fun x hx => by
    rw [hF]; exact projE.contDiff.contDiffAt.comp x (hAc x hx)
  have hSc : ∀ x, ContDiffAt ℝ 1 Φ x → ContDiffAt ℝ 1 S x := fun x hx => by
    rw [hS]; exact contDiffAt_const.inner ℝ (hAc x hx)
  have hΦc : ∀ x ∈ Ds ∪ K, ContDiffAt ℝ 1 Φ x := fun x hx => (hΦ1 x hx).self_of_nhds.1
  have hFD : EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds := fun ξ hξ => by
    rw [hF, hA]; simp only [Fu, hΦ ξ hξ, imPos]
  have hSD : ∀ ξ ∈ Ds, S ξ = T.Fs ℓ.toStdGraph t R ξ₀ ξ := fun ξ hξ => by
    rw [hS, hA]; simp only [Fs, hΦ ξ hξ, imPos, inner_e3]
  have hNe : ∀ x ∈ Ds ∪ K, NeBot (𝓝[Ds] x) := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.1 (hcl x hx)
  -- the bound of `lem:expansion`, by continuity
  have hexp : ∀ x ∈ Ds ∪ K, ∀ y ∈ Ds ∪ K, (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖ := by
    intro x hx y hy
    have := hNe x hx
    have := hNe y hy
    have c1 : Tendsto F (𝓝[Ds] x) (𝓝 (F x)) :=
      (hFc x (hΦc x hx)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c2 : Tendsto F (𝓝[Ds] y) (𝓝 (F y)) :=
      (hFc y (hΦc y hy)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c3 : Tendsto (fun p : E2 × E2 => ‖F p.2 - F p.1‖) (𝓝[Ds] x ×ˢ 𝓝[Ds] y)
        (𝓝 ‖F y - F x‖) := ((c2.comp tendsto_snd).sub (c1.comp tendsto_fst)).norm
    have c4 : Tendsto (fun p : E2 × E2 => (P.νe P.a)⁻¹ * ‖p.2 - p.1‖) (𝓝[Ds] x ×ˢ 𝓝[Ds] y)
        (𝓝 ((P.νe P.a)⁻¹ * ‖y - x‖)) :=
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst)).norm.const_mul _
    refine le_of_tendsto_of_tendsto c4 c3 ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin : Ds ∈ 𝓝[Ds] x)
      (self_mem_nhdsWithin : Ds ∈ 𝓝[Ds] y)] with p hp
    rw [hFD hp.1, hFD hp.2]
    exact h.expansion_bound hξ₀ hR hp.1 hp.2
  -- the differential is invertible
  have hdet : ∀ x ∈ Ds ∪ K, (fderiv ℝ F x).det ≠ 0 := by
    intro x hx
    have := hNe x hx
    refine det_ne_zero_of_le hν fun v => ?_
    have c1 := ((hFc x (hΦc x hx)).continuousAt_fderiv one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ds))
    have c2 : Tendsto (fun y => ‖fderiv ℝ F y v‖) (𝓝[Ds] x) (𝓝 ‖fderiv ℝ F x v‖) :=
      ((ContinuousLinearMap.apply ℝ E2 v).continuous.tendsto _ |>.comp c1).norm
    refine ge_of_tendsto c2 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine le_norm_fderiv ((hFc y (hΦc y (.inl hy))).differentiableAt one_ne_zero).hasFDerivAt ?_ v
    filter_upwards [h.isOpen.mem_nhds hy] with w hw using hexp y (.inl hy) w (.inl hw)
  have hM2 : ∀ x ∈ Ds ∪ K, 0 < ⟪e3, M x⟫ := by
    intro x hx
    have := hNe x hx
    have c1 : Tendsto (fun y => ⟪e3, M y⟫) (𝓝[Ds] x) (𝓝 ⟪e3, M x⟫) :=
      ((contDiffAt_const.inner ℝ (hMc x (hΦc x hx))).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have : 1 / 2 ≤ ⟪e3, M x⟫ := by
      refine ge_of_tendsto c1 ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [inner_e3, hM]
      simp only [hΦ y hy]
      exact h.half_le_symm_imVel hξ₀ hR hy
    linarith
  -- injectivity in a neighbourhood of `K`
  have hinj : InjOn F K := fun x hx y hy e => by
    have := hexp x (.inr hx) y (.inr hy)
    rw [e, sub_self, norm_zero] at this
    have h0 : ‖y - x‖ ≤ 0 := by
      by_contra hc
      have := mul_pos hν (not_le.1 hc)
      linarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
  obtain ⟨U, hU, hUi⟩ := hinj.exists_mem_nhdsSet hKc
    (fun x hx => (hFc x (hΦc x (.inr hx))).continuousAt) fun x hx => by
      have h1 := (hFc x (hΦc x (.inr hx))).hasStrictFDerivAt_fderiv one_ne_zero
      rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hdet x (.inr hx))] at h1
      exact ⟨_, h1.toOpenPartialHomeomorph F |>.open_source.mem_nhds
        h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph F).injOn⟩
  have hV : {ξ | ξ ∈ U ∧ (ContDiffAt ℝ 1 Φ ξ ∧ ∀ v, ⟪(fderiv ℝ Φ ξ v).1, (Φ ξ).2⟫ = 0) ∧
      (fderiv ℝ F ξ).det ≠ 0 ∧ 0 < ⟪e3, M ξ⟫} ∈ 𝓝ˢ K := by
    refine mem_nhdsSet_iff_forall.2 fun x hx => ?_
    have hx' : x ∈ Ds ∪ K := .inr hx
    have c1 : ContinuousAt (fun ξ => (fderiv ℝ F ξ).det) x :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hFc x (hΦc x hx')).continuousAt_fderiv one_ne_zero)
    have c2 : ContinuousAt (fun y => ⟪e3, M y⟫) x :=
      (contDiffAt_const.inner ℝ (hMc x (hΦc x hx'))).continuousAt
    filter_upwards [mem_nhdsSet_iff_forall.1 hU x hx, hΦ1 x hx', c1.eventually_ne (hdet x hx'),
      c2.eventually_const_lt (hM2 x hx')] with ξ a b c d using ⟨a, b, c, d⟩
  obtain ⟨N, hNo, hKN, hN⟩ := mem_nhdsSet_iff_exists.1 hV
  obtain ⟨e, he, hes, he1, he2⟩ := exists_diffeo_of_injOn hNo
    (fun x hx => hFc x (hN hx).2.1.1) (fun x hx => (hN hx).2.2.1) (hUi.mono fun x hx => (hN hx).1)
  have hef : (e : E2 → E2) = F := funext he
  refine ⟨e, fun ζ => S (e.symm ζ), hes ▸ hKN, he1, he2, hef ▸ hFD,
    fun x hx => hef ▸ (hFc x (hΦc x hx)).continuousAt, hef ▸ hexp, ?_, fun ξ hξ hξ' => ?_⟩
  · refine contDiffAt_two_of_normal he1 he2 (M := M) (fun x hx => hSc x (hN (hes ▸ hx)).2.1.1)
      (fun x hx => hMc x (hN (hes ▸ hx)).2.1.1) (fun x hx => ?_) fun x hx v => ?_
    · rw [← inner_e3]; exact (hN (hes ▸ hx)).2.2.2.ne'
    · obtain ⟨hx1, hx2⟩ := (hN (hes ▸ hx)).2.1
      have d0 : HasFDerivAt Φ (fderiv ℝ Φ x) x := (hx1.differentiableAt one_ne_zero).hasFDerivAt
      obtain ⟨L, hL⟩ : ∃ L : E2 →L[ℝ] E3, L = (R.symm : E3 →L[ℝ] E3) ∘L
          (ContinuousLinearMap.fst ℝ E3 E3 ∘L fderiv ℝ Φ x) := ⟨_, rfl⟩
      have d1 : HasFDerivAt A L x := by
        rw [hA, hL]
        exact ((R.symm : E3 →L[ℝ] E3).hasFDerivAt).comp x (d0.fst.sub_const _)
      have d2 : HasFDerivAt F (projE ∘L L) x := by
        rw [hF]; exact projE.hasFDerivAt.comp x d1
      have d3 : HasFDerivAt S ((innerSL ℝ e3) ∘L L) x := by
        rw [hS]; exact (innerSL ℝ e3).hasFDerivAt.comp x d1
      rw [hef, d2.fderiv, d3.fderiv]
      have k := hx2 v
      rw [← R.symm.inner_map_map, ← inclE_projE_add (R.symm (fderiv ℝ Φ x v).1), inner_add_left,
        real_inner_smul_left, inner_e3, real_inner_comm, ← StdGraph.inner_projE] at k
      rw [hM, hL]
      simpa [inner_e3] using k
  · show S (e.symm _) = _
    rw [← hFD hξ, ← hef, e.left_inv hξ', hSD ξ hξ]

omit hξ₀ hR in
/-- A subset of `D_*` has compact closure, contained in `closure D_*`. -/
lemma isCompact_closure {V : Set E2} (hV : V ⊆ Ds) : IsCompact (closure V) :=
  (h.gen.graph.admissible.isBounded.subset (hV.trans h.subset)).isCompact_closure

omit hξ₀ hR in
/-- `h < 0` on `closure V` if `cos φ` is bounded away from zero on `V ⊂ D_*`. -/
lemma negOn_closure {V : Set E2} (hV : V ⊆ Ds)
    (hc : (∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) → ∃ c > 0, ∀ ξ ∈ V, c ≤ T.cosAt ℓ.toStdGraph i z ξ) :
    T.NegOn ℓ.toStdGraph t i z Ds (closure V) := by
  intro hcb x hx
  obtain ⟨c, hc0, hc⟩ := hc hcb
  have hr := T.radius_pos i
  have hne : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hG := h.gen.graph.contDiff x (closure_mono (hV.trans h.subset) hx)
  have h1 : Continuous (tanH (T.ctr i z) (T.radius i)) := by unfold tanH tanPerp tanS; fun_prop
  have hH : ContinuousAt (T.hAt ℓ.toStdGraph i z) x :=
    h1.continuousAt.comp (StdGraph.contDiffAt_phase hG).continuousAt
  have h2 : T.hAt ℓ.toStdGraph i z x ≤ -(T.radius i * c) ^ 2 := by
    refine le_of_tendsto (x := 𝓝[V] x) (hH.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h3 := hc y hy
    rw [cosAt, tanCos, le_inv_mul_iff₀ hr] at h3
    have h4 := Real.sqrt_pos.1 ((mul_pos hr hc0).trans_le h3)
    have h5 := pow_le_pow_left₀ (mul_pos hr hc0).le h3 2
    rw [Real.sq_sqrt h4.le] at h5
    rw [hAt]; linarith
  have := pow_pos (mul_pos hr hc0) 2
  linarith

/-- If `V ⊂ D_*`, with `h < 0` on `closure V` if the points of `D_*` collide, then `G_1` is the
restriction to `𝓕^u_G(V)` of one function which is `𝒞²` near each point of the closure of `𝓕^u_G(V)`. -/
lemma exists_C2_ext {V : Set E2} (hV : V ⊆ Ds) (hK : T.NegOn ℓ.toStdGraph t i z Ds (closure V)) :
    ∃ G₂ : E2 → ℝ, EqOn G₂ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G (T.Fu ℓ.toStdGraph t R ξ₀ '' V) ∧
      ∀ ζ ∈ closure (T.Fu ℓ.toStdGraph t R ξ₀ '' V), ContDiffAt ℝ 2 G₂ ζ := by
  obtain ⟨e, G₂, h1, -, -, h4, h5, -, h7, h8⟩ :=
    h.exists_diffeo hξ₀ hR (h.isCompact_closure hV) (closure_mono hV) hK
  refine ⟨G₂, ?_, fun ζ hζ => h7 ζ ?_⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [h8 ξ (hV hξ) (h1 (subset_closure hξ))]
    show _ = T.Fs ℓ.toStdGraph t R ξ₀ (T.Ups ℓ.toStdGraph t R ξ₀ Ds _)
    rw [h.Ups_Fu hξ₀ hR (hV hξ)]
  · have hc : IsCompact (e '' closure V) := (h.isCompact_closure hV).image_of_continuousOn
      fun x hx => (h5 x (.inr hx)).continuousWithinAt
    have h9 : T.Fu ℓ.toStdGraph t R ξ₀ '' V ⊆ e '' closure V := by
      rintro _ ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, subset_closure hξ, h4 (hV hξ)⟩
    obtain ⟨x, hx, rfl⟩ := closure_minimal h9 hc.isClosed hζ
    exact e.map_source (h1 hx)

end StarStep

/-- **Paper `lem:extension`** (extension to the boundary). Let `h : T.StarStep P ℓ t i z Ds` (`ℓ` a
generalized standard pair, `t` an admissible step, `D_* = Ds`, and `δ ≤ T.δgr c a b`, a positive
threshold depending only on the table and on the cone), and let `𝓕^u_G = T.Fu ℓ t R ξ₀` be in the chart
based at `ξ₀ ∈ D_*`. Let `K ⊂ closure D_*` be compact, with `h < 0` on `K` if the points of `D_*`
collide (`Table.NegOn`). Then `𝓕^u_G` has a continuous extension `F` to `D_* ∪ K` (unique, since
`K ⊂ closure D_*`), which is Lipschitz on `K` and satisfies the bound of Paper `lem:expansion` on
`D_* ∪ K`. Moreover there is one `𝒞¹` diffeomorphism `e` of a neighbourhood of `K` onto an open set,
with `𝒞¹` inverse, that coincides with `F`. -/
theorem extension (h : T.StarStep P ℓ t i z Ds) {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {K : Set E2} (hKc : IsCompact K)
    (hKs : K ⊆ closure Ds) (hK : T.NegOn ℓ.toStdGraph t i z Ds K) :
    0 < T.δgr P.toTableConst P.a P.b ∧
    ∃ F : E2 → E2, EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧ ContinuousOn F (Ds ∪ K) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L F K) ∧
      (∀ x ∈ Ds ∪ K, ∀ y ∈ Ds ∪ K, (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖) ∧
      ∃ e : OpenPartialHomeomorph E2 E2, K ⊆ e.source ∧ ContDiffOn ℝ 1 e e.source ∧
        ContDiffOn ℝ 1 e.symm e.target ∧ EqOn e F (e.source ∩ (Ds ∪ K)) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5, h6, -⟩ := h.exists_diffeo hξ₀ hR hKc hKs hK
  refine ⟨T.δgr_pos P.a_pos P.b_pos, e, h4, fun x hx => (h5 x hx).continuousWithinAt, ?_, h6, e,
    h1, h2, h3, fun _ _ => rfl⟩
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc fun x hx => ?_
  obtain ⟨L, u, hu, hL⟩ := (h2.contDiffAt (e.open_source.mem_nhds (h1 hx))).exists_lipschitzOnWith
  exact ⟨L, u, mem_nhdsWithin_of_mem_nhds hu, hL⟩

/-- **Paper `lem:E-images`** Let `h : T.StarStep P ℓ t i z Ds` and `(D_1, G_1)` the new graph in the chart
based at `ξ₀ ∈ D_*`, with `D_1 ⊂ 𝓕^u_G(D_*)`. If the points of `D_*` collide, assume that `cos φ ∘ Υ`
is bounded away from zero on `D_1`. Then `G_1 ∈ 𝒞²(closure D_1)`: there is one function `G₂`, `𝒞²` near
each point of `closure D_1` (hence in a neighbourhood of `closure D_1`), that coincides with `G_1` on
`D_1`. That `D_1` is open is not needed. -/
theorem E_images (h : T.StarStep P ℓ t i z Ds) {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2} (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) {D₁ : Set E2}
    (hD₁ : D₁ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds)
    (hc : (∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) →
      ∃ c > 0, ∀ ζ ∈ D₁, c ≤ T.cosAt ℓ.toStdGraph i z (T.Ups ℓ.toStdGraph t R ξ₀ Ds ζ)) :
    ∃ G₂ : E2 → ℝ, EqOn G₂ (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G D₁ ∧
      ∀ ζ ∈ closure D₁, ContDiffAt ℝ 2 G₂ ζ := by
  have hV : T.Ups ℓ.toStdGraph t R ξ₀ Ds '' D₁ ⊆ Ds := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact StarStep.Ups_mem (hD₁ hζ)
  have e : T.Fu ℓ.toStdGraph t R ξ₀ '' (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' D₁) = D₁ := by
    rw [image_image]
    exact (image_congr fun ζ hζ => StarStep.Fu_Ups (hD₁ hζ)).trans (image_id' _)
  have := h.exists_C2_ext hξ₀ hR hV (h.negOn_closure hV fun hcb => by
    obtain ⟨c, h0, h1⟩ := hc hcb
    exact ⟨c, h0, by rintro _ ⟨ζ, hζ, rfl⟩; exact h1 ζ hζ⟩)
  rwa [e] at this

end Table

end Billiard3D
