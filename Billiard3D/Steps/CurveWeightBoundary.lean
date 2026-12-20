module

public import Billiard3D.Steps.Crushing
public import Billiard3D.Steps.ImageExtension
public import Billiard3D.Steps.TangencyCut

/-!
# The weight of the curves in the boundary (Paper `sec:pieces`, "Extension to the boundary")

Setting as in `Crushing.lean`. Paper `eq:curve-weight` and the bounds of Paper `lem:crushing`, proved there
for `σ ⊂ D_*`, are extended to the Borel sets `σ ⊂ S`, contained in a countable union of Lipschitz
curves, where `S = T.starCl ℓ t i z D_*` is the set of the points of `closure D_*`, with `h < 0` if the
points of `D_*` collide:

* type N, `D_* = D_c`: `S = closure D ∩ {h < 0}` (`Table.starCl_Dc`);
* no collision (type N with `D_* = D_f`, type F): `S = closure D_*` (`Table.starCl_free`);
* type T: `S = closure D` (`Table.starCl_T`).

Proof, as in the paper: `S` is the increasing union of the compact sets `K_n = {h ≤ -1/(n+1)}` (`K_n = S` if
there are no collisions); near `K_n` the map `𝓕^u_G` extends to a `𝒞¹` diffeomorphism.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- The change of variables for a curve in the domain `N` of an injective `𝒞¹` map `F`, with the
density multiplied by `|det DF|⁻¹`. Here `Y` is the inverse of `F`. -/
lemma curve_weight_aux {F : E2 → E2} {N : Set E2} (hN : IsOpen N)
    (hF : ∀ x ∈ N, ContDiffAt ℝ 1 F x) (hd : ∀ x ∈ N, (fderiv ℝ F x).det ≠ 0) (hi : InjOn F N)
    {σ : Set E2} (hσ : MeasurableSet σ) (hσN : σ ⊆ N) (hσc : CurveCovered σ) {n : E2 → E2}
    (hn : IsUnitNormal σ n) {ρ : E2 → ℝ≥0∞} (hρ : Measurable (σ.indicator ρ)) {Y : E2 → E2}
    (hY : ∀ x ∈ σ, Y (F x) = x) :
    ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal (‖fderiv ℝ F x (rot90 (n x))‖ / |(fderiv ℝ F x).det|)
        ∂μH[1] := by
  classical
  obtain ⟨e, he, hes, -, he2⟩ := exists_diffeo_of_injOn hN hF hd hi
  have hl : ∀ x ∈ N, e.symm (F x) = x := fun x hx => by rw [← he]; exact e.left_inv (hes ▸ hx)
  have hmt : ∀ x ∈ N, F x ∈ e.target := fun x hx => by rw [← he]; exact e.map_source (hes ▸ hx)
  set q : E2 → ℝ≥0∞ := fun x =>
    σ.indicator ρ x * ENNReal.ofReal |(fderiv ℝ F x).det|⁻¹ with hq
  have hqm : Measurable q := by
    have h2 : Measurable fun y => |(fderiv ℝ F y).det| :=
      continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ F))
    exact hρ.mul h2.inv.ennreal_ofReal
  set g : E2 → ℝ≥0∞ := fun y => q (e.target.piecewise e.symm (fun _ => 0) y) with hg
  have hgm : Measurable g := hqm.comp (ContinuousOn.measurable_piecewise he2.continuousOn
    continuousOn_const e.open_target.measurableSet)
  have hgF : ∀ x ∈ σ, g (F x) = ρ x * ENNReal.ofReal |(fderiv ℝ F x).det|⁻¹ := fun x hx => by
    simp only [hg]
    rw [piecewise_eq_of_mem _ _ _ (hmt x (hσN hx)), hl x (hσN hx)]
    simp only [hq, indicator_of_mem hx]
  have himm : MeasurableSet (F '' σ) := hσ.image_of_continuousOn_injOn
    (fun x hx => (hF x (hσN hx)).continuousAt.continuousWithinAt) (hi.mono hσN)
  have e1 : ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ ∂μH[1] =
      ∫⁻ y in F '' σ, g y ∂μH[1] := by
    refine setLIntegral_congr_fun himm ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [hgF x hx, hY x hx]
  rw [e1, lintegral_image_normal hN hF hi hσ hσN hσc hn hgm]
  refine setLIntegral_congr_fun hσ fun x hx => ?_
  simp only [hgF x hx]
  rw [mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv,
    mul_comm _ |_|⁻¹]

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₀ : E2}

/-- The points of `closure D_*`, with `h < 0` if the points of `D_*` collide. -/
def starCl (T : Table) (W : StdGraph) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds : Set E2) : Set E2 :=
  {x ∈ closure Ds | (∃ ξ ∈ Ds, T.ColBy (W.phase ξ) t) → T.hAt W i z x < 0}

/-- The exhaustion of `starCl` by compact sets. -/
def starK (T : Table) (W : StdGraph) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds : Set E2) (n : ℕ) :
    Set E2 :=
  {x ∈ closure Ds | (∃ ξ ∈ Ds, T.ColBy (W.phase ξ) t) → T.hAt W i z x ≤ -(1 / ((n : ℝ) + 1))}

lemma starCl_free {W : StdGraph} (hF : ∀ ξ ∈ Ds, ¬ T.ColBy (W.phase ξ) t) :
    T.starCl W t i z Ds = closure Ds := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨ξ, hξ, hc⟩ => absurd hc (hF ξ hξ)⟩⟩

namespace StarStep

variable (h : T.StarStep P ℓ t i z Ds)
include h

lemma hAt_neg_of_col (hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) {ξ : E2} (hξ : ξ ∈ Ds) :
    T.hAt ℓ.toStdGraph i z ξ < 0 := by
  have h1 := (h.colPt_all hcb ξ hξ).cos_pos
  rw [cosAt, tanCos] at h1
  have h2 := Real.sqrt_pos.1 (pos_of_mul_pos_right h1 (inv_pos.2 (T.radius_pos i)).le)
  rw [hAt]; linarith

lemma subset_starCl : Ds ⊆ T.starCl ℓ.toStdGraph t i z Ds := fun _ hξ =>
  ⟨subset_closure hξ, fun hcb => h.hAt_neg_of_col hcb hξ⟩

lemma contDiffAt_G_of_mem_closure {x : E2} (hx : x ∈ closure Ds) : ContDiffAt ℝ 2 ℓ.G x :=
  h.gen.graph.contDiff x (closure_mono h.subset hx)

omit h in
lemma iUnion_starK : ⋃ n, T.starK ℓ.toStdGraph t i z Ds n = T.starCl ℓ.toStdGraph t i z Ds := by
  ext x
  simp only [mem_iUnion, starK, starCl, mem_ofPred_eq]
  constructor
  · rintro ⟨n, h1, h2⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨h1, fun hcb => by linarith [h2 hcb]⟩
  · rintro ⟨h1, h2⟩
    by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (h2 hcb))
      exact ⟨n, h1, fun _ => by linarith⟩
    · exact ⟨0, h1, fun k => absurd k hcb⟩

lemma isCompact_starK (n : ℕ) : IsCompact (T.starK ℓ.toStdGraph t i z Ds n) := by
  have hc : IsCompact (closure Ds) := h.isCompact_closure Subset.rfl
  by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
  · have e : T.starK ℓ.toStdGraph t i z Ds n =
        closure Ds ∩ T.hAt ℓ.toStdGraph i z ⁻¹' Iic (-(1 / ((n : ℝ) + 1))) := by
      ext x; exact ⟨fun k => ⟨k.1, k.2 hcb⟩, fun k => ⟨k.1, fun _ => k.2⟩⟩
    rw [e]
    exact hc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_hAt_closure h.gen).mono (closure_mono h.subset)) isClosed_closure isClosed_Iic)
      inter_subset_left
  · have e : T.starK ℓ.toStdGraph t i z Ds n = closure Ds := by
      ext x; exact ⟨fun k => k.1, fun k => ⟨k, fun hcb' => absurd hcb' hcb⟩⟩
    rw [e]; exact hc

variable (hξ₀ : ξ₀ ∈ Ds) (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
include hξ₀ hR

/-- One extension `F` of `𝓕^u_G` to `S = starCl`: it is `𝒞¹` near each point of `S`, with invertible
differential, and it satisfies the bound of Paper `lem:expansion` on `S`. -/
lemma exists_ext_starCl : ∃ F : E2 → E2, EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧
    (∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ContDiffAt ℝ 1 F x) ∧
    (∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ∀ y ∈ T.starCl ℓ.toStdGraph t i z Ds,
      (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖) ∧
    ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, (fderiv ℝ F x).det ≠ 0 := by
  set S := T.starCl ℓ.toStdGraph t i z Ds with hS
  have hν : 0 < (P.νe P.a)⁻¹ := inv_pos.2 (P.νe_pos P.a_pos)
  have hSD : Ds ⊆ S := h.subset_starCl
  obtain ⟨Φ, hΦ, hΦ1⟩ := h.exists_im_ext (K := S) (fun x hx => hx.1) fun hcb x hx => hx.2 hcb
  obtain ⟨F, hF⟩ : ∃ F : E2 → E2,
    F = fun ξ => projE (R.symm ((Φ ξ).1 - T.imPos ℓ.toStdGraph t ξ₀)) := ⟨_, rfl⟩
  have hFc : ∀ x ∈ S, ContDiffAt ℝ 1 F x := fun x hx => by
    rw [hF]
    exact projE.contDiff.contDiffAt.comp x (R.symm.contDiff.contDiffAt.comp x
      ((hΦ1 x (.inr hx)).self_of_nhds.1.fst.sub contDiffAt_const))
  have hFD : EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds := fun ξ hξ => by
    rw [hF]; simp only [Fu, hΦ ξ hξ, imPos]
  have hNe : ∀ x ∈ S, NeBot (𝓝[Ds] x) := fun x hx => mem_closure_iff_nhdsWithin_neBot.1 hx.1
  have hexp : ∀ x ∈ S, ∀ y ∈ S, (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖ := by
    intro x hx y hy
    have := hNe x hx
    have := hNe y hy
    have c1 : Tendsto F (𝓝[Ds] x) (𝓝 (F x)) :=
      (hFc x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c2 : Tendsto F (𝓝[Ds] y) (𝓝 (F y)) :=
      (hFc y hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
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
  refine ⟨F, hFD, hFc, hexp, fun x hx => ?_⟩
  have := hNe x hx
  refine det_ne_zero_of_le hν fun v => ?_
  have c1 := ((hFc x hx).continuousAt_fderiv one_ne_zero).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ds))
  have c2 : Tendsto (fun y => ‖fderiv ℝ F y v‖) (𝓝[Ds] x) (𝓝 ‖fderiv ℝ F x v‖) :=
    ((ContinuousLinearMap.apply ℝ E2 v).continuous.tendsto _ |>.comp c1).norm
  refine ge_of_tendsto c2 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine le_norm_fderiv ((hFc y (hSD hy)).differentiableAt one_ne_zero).hasFDerivAt ?_ v
  filter_upwards [h.isOpen.mem_nhds hy] with w hw using hexp y (hSD hy) w (hSD hw)

omit hξ₀ hR in
/-- Paper `eq:curve-weight` for the Borel sets `σ ⊂ S`, for an extension `F` as in `exists_ext_starCl`. -/
lemma curve_weight_of_ext {F : E2 → E2}
    (hFc : ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ContDiffAt ℝ 1 F x)
    (hexp : ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ∀ y ∈ T.starCl ℓ.toStdGraph t i z Ds,
      (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖)
    (hdet : ∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, (fderiv ℝ F x).det ≠ 0)
    {σ : Set E2} (hσ : MeasurableSet σ) (hσS : σ ⊆ T.starCl ℓ.toStdGraph t i z Ds)
    (hσc : CurveCovered σ) {n : E2 → E2} (hn : IsUnitNormal σ n) {ρ : E2 → ℝ≥0∞}
    (hρ : Measurable (σ.indicator ρ)) {Y : E2 → E2} (hY : ∀ x ∈ σ, Y (F x) = x) :
    ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ ∂μH[1] =
      ∫⁻ x in σ, ρ x * ENNReal.ofReal (‖fderiv ℝ F x (rot90 (n x))‖ / |(fderiv ℝ F x).det|)
        ∂μH[1] := by
  classical
  have hν : 0 < (P.νe P.a)⁻¹ := inv_pos.2 (P.νe_pos P.a_pos)
  have hinj : InjOn F (T.starCl ℓ.toStdGraph t i z Ds) := fun x hx y hy e => by
    have k := hexp x hx y hy
    rw [e, sub_self, norm_zero] at k
    have h0 : ‖y - x‖ ≤ 0 := by
      by_contra hc
      have := mul_pos hν (not_le.1 hc)
      linarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm
  have hKS : ∀ m, T.starK ℓ.toStdGraph t i z Ds m ⊆ T.starCl ℓ.toStdGraph t i z Ds := fun m => by
    rw [← iUnion_starK]; exact subset_iUnion _ m
  -- near each compact set `K_m`
  have hN : ∀ m, ∃ N, IsOpen N ∧ T.starK ℓ.toStdGraph t i z Ds m ⊆ N ∧
      (∀ x ∈ N, ContDiffAt ℝ 1 F x) ∧ (∀ x ∈ N, (fderiv ℝ F x).det ≠ 0) ∧ InjOn F N := by
    intro m
    obtain ⟨U, hU, hUi⟩ := (hinj.mono (hKS m)).exists_mem_nhdsSet (h.isCompact_starK m)
      (fun x hx => (hFc x (hKS m hx)).continuousAt) fun x hx => by
        have h1 := (hFc x (hKS m hx)).hasStrictFDerivAt_fderiv one_ne_zero
        rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _
          (hdet x (hKS m hx))] at h1
        exact ⟨_, h1.toOpenPartialHomeomorph F |>.open_source.mem_nhds
          h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph F).injOn⟩
    have hV : {ξ | ξ ∈ U ∧ ContDiffAt ℝ 1 F ξ ∧ (fderiv ℝ F ξ).det ≠ 0} ∈
        𝓝ˢ (T.starK ℓ.toStdGraph t i z Ds m) := by
      refine mem_nhdsSet_iff_forall.2 fun x hx => ?_
      have c1 : ContinuousAt (fun ξ => (fderiv ℝ F ξ).det) x :=
        ContinuousLinearMap.continuous_det.continuousAt.comp
          ((hFc x (hKS m hx)).continuousAt_fderiv one_ne_zero)
      filter_upwards [mem_nhdsSet_iff_forall.1 hU x hx, (hFc x (hKS m hx)).eventually (by simp),
        c1.eventually_ne (hdet x (hKS m hx))] with ξ a b c using ⟨a, b, c⟩
    obtain ⟨N, hNo, hKN, hN⟩ := mem_nhdsSet_iff_exists.1 hV
    exact ⟨N, hNo, hKN, fun x hx => (hN hx).2.1, fun x hx => (hN hx).2.2,
      hUi.mono fun x hx => (hN hx).1⟩
  -- the pieces
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set E2, V = fun m => σ ∩ disjointed (T.starK ℓ.toStdGraph t i z Ds) m :=
    ⟨_, rfl⟩
  have hVm : ∀ m, MeasurableSet (V m) := fun m => by
    rw [hV]
    exact hσ.inter (MeasurableSet.disjointed (fun j => (h.isCompact_starK j).measurableSet) m)
  have hVσ : ∀ m, V m ⊆ σ := fun m => by rw [hV]; exact inter_subset_left
  have hVK : ∀ m, V m ⊆ T.starK ℓ.toStdGraph t i z Ds m := fun m => by
    rw [hV]; exact inter_subset_right.trans (disjointed_subset _ m)
  have hVd : Pairwise (Function.onFun Disjoint V) := fun m m' hm => by
    rw [hV]
    exact (disjoint_disjointed (T.starK ℓ.toStdGraph t i z Ds) hm).mono inter_subset_right
      inter_subset_right
  have hVu : σ = ⋃ m, V m := by
    rw [hV, ← inter_iUnion, iUnion_disjointed, iUnion_starK, inter_eq_left.2 hσS]
  have hFu : F '' σ = ⋃ m, F '' V m := by rw [← image_iUnion, ← hVu]
  have hFm : ∀ m, MeasurableSet (F '' V m) := fun m => (hVm m).image_of_continuousOn_injOn
    (fun x hx => (hFc x (hσS (hVσ m hx))).continuousAt.continuousWithinAt)
    (hinj.mono ((hVσ m).trans hσS))
  have hFd : Pairwise (Function.onFun Disjoint fun m => F '' V m) := fun m m' hm => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rw [hinj (hσS (hVσ m' hy)) (hσS (hVσ m hx)) e] at hy
    exact disjoint_left.1 (hVd hm) hx hy
  rw [hFu, lintegral_iUnion hFm hFd]
  conv_rhs => rw [hVu, lintegral_iUnion hVm hVd]
  refine tsum_congr fun m => ?_
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := hN m
  refine curve_weight_aux n1 n3 n4 n5 (hVm m) ((hVK m).trans n2) (hσc.mono (hVσ m))
    (hn.mono (hVσ m)) ?_ fun x hx => hY x (hVσ m hx)
  have e : (V m).indicator ρ = (V m).indicator (σ.indicator ρ) := by
    rw [indicator_indicator, inter_eq_left.2 (hVσ m)]
  rw [e]
  exact hρ.indicator (hVm m)

end StarStep

/-! ## The set `S` in the three types of step -/

section Types

variable (h : T.StarStep P ℓ t i z Ds)
include h

/-- Type N, `D_* = D_c`: `S = closure D ∩ {h < 0}`. It contains the paper's `A^c = ∂D ∩ {h < 0}`. -/
lemma starCl_Dc (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hDs : Ds = T.Dc ℓ.toStdGraph i z) :
    T.starCl ℓ.toStdGraph t i z Ds = {x ∈ closure ℓ.D | T.hAt ℓ.toStdGraph i z x < 0} := by
  obtain ⟨ξ, hξ, hc⟩ := hN.1
  have hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t := by
    refine ⟨ξ, ?_, hc⟩
    rw [hDs, (one_obstacle_b h.const h.gen h.small₀ h.step ⟨ξ, hξ, hc⟩).1]
    exact ⟨hξ, hc⟩
  ext x
  refine ⟨fun k => ⟨closure_mono h.subset k.1, k.2 hcb⟩, fun k => ⟨?_, fun _ => k.2⟩⟩
  have hH : ContinuousAt (T.hAt ℓ.toStdGraph i z) x :=
    (contDiffAt_hAt (h.gen.graph.contDiff x k.1)).continuousAt
  rw [hDs]
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.1 k.1 _
    (Filter.inter_mem hU (hH.eventually_lt_const k.2))
  exact ⟨y, hy.1, hyD, hy.2⟩

/-- Type T: `S = closure D`. -/
lemma starCl_T (hT : T.TypeT ℓ.toStdGraph P.δ t i z) :
    T.starCl ℓ.toStdGraph t i z Ds = closure ℓ.D := by
  have hDs : Ds = ℓ.D := by
    have htc := T.types_cases ℓ.toStdGraph P.δ t i z
    rcases h.star with ⟨k, -⟩ | ⟨-, k⟩
    · tauto
    · exact k
  have hc := continuousOn_hAt_closure (T := T) (i := i) (z := z) h.gen
  have hbd : BddAbove (T.hAt ℓ.toStdGraph i z '' ℓ.D) :=
    ((h.gen.graph.admissible.isBounded.isCompact_closure.image_of_continuousOn
      hc).bddAbove).mono (image_mono subset_closure)
  ext x
  refine ⟨fun k => hDs ▸ k.1, fun k => ⟨hDs.symm ▸ k, fun _ => ?_⟩⟩
  have hne : NeBot (𝓝[ℓ.D] x) := mem_closure_iff_nhdsWithin_neBot.1 k
  have h1 : T.hAt ℓ.toStdGraph i z x ≤ -P.δ :=
    le_of_tendsto ((hc x k).mono_left (nhdsWithin_mono _ subset_closure)) (by
      filter_upwards [self_mem_nhdsWithin] with y hy using
        (le_csSup hbd ⟨y, hy, rfl⟩).trans hT.2.le)
  linarith [P.δ_pos]

end Types

/-- **Paper `sec:pieces` (part 1 of 3: the paragraph "Extension to the boundary")** Paper `eq:curve-weight`,
`eq:crushing-all` and `eq:crushing` up to the boundary. In the setting of `Table.crushing`, let
`S = T.starCl ℓ t i z D_*` be the set of the points of `closure D_*`, with `h < 0` if the points of `D_*`
collide (see `starCl_Dc`, `starCl_free`, `starCl_T` for the types of step). There is a map `F` that
coincides with `𝓕^u_G` on `D_*`, is `𝒞¹` near each point of `S`, and satisfies the bound of the paper
`lem:expansion` on `S` (on `S ⊂ closure D_*`, `F` and `DF` are determined by `𝓕^u_G`), such that:

* for `x ∈ S` and all unit vectors `t̂`, `DF(x)` is invertible and `‖DF(x) t̂‖ / |det DF(x)| ≤ ν`;
* if the step is of type N and `D_* = D_c`, then `‖DF(x) t̂‖ / |det DF(x)| ≤ ν |⟪t̂,ς̂_G(x)⟫| + C cos φ(x)`;
* for each Borel set `σ ⊂ S` contained in a countable union of Lipschitz curves, with unit normal `n`,
  hence unit tangent `t̂ = n^⊥`, each Borel `ρ ≥ 0` on `σ`, and the inverse `Υ` of `F`,
  `∫_{F(σ)} ρ∘Υ |det DΥ| dℋ¹ = ∫_σ ρ ‖DF t̂‖ / |det DF| dℋ¹`, with `det DΥ = (det DF∘Υ)⁻¹`. -/
theorem curve_weight_boundary (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ T.δcr P.toTableConst P.a P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hD : T.IsStar ℓ.toStdGraph P.δ t i z Ds) (hξ₀ : ξ₀ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀) :
    ∃ F : E2 → E2, EqOn F (T.Fu ℓ.toStdGraph t R ξ₀) Ds ∧
      (∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ContDiffAt ℝ 1 F x) ∧
      (∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ∀ y ∈ T.starCl ℓ.toStdGraph t i z Ds,
        (P.νe P.a)⁻¹ * ‖y - x‖ ≤ ‖F y - F x‖) ∧
      (∀ x ∈ T.starCl ℓ.toStdGraph t i z Ds, ∀ u : E2, ‖u‖ = 1 →
        ((fderiv ℝ F x).det ≠ 0 ∧ ‖fderiv ℝ F x u‖ / |(fderiv ℝ F x).det| ≤ P.νe P.a) ∧
        (T.TypeN ℓ.toStdGraph P.δ t i z → Ds = T.Dc ℓ.toStdGraph i z →
          ‖fderiv ℝ F x u‖ / |(fderiv ℝ F x).det| ≤
            P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z x⟫| +
              T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z x)) ∧
      ∀ σ : Set E2, MeasurableSet σ → σ ⊆ T.starCl ℓ.toStdGraph t i z Ds → CurveCovered σ →
        ∀ n : E2 → E2, IsUnitNormal σ n → ∀ ρ : E2 → ℝ≥0∞, Measurable (σ.indicator ρ) →
        ∀ Y : E2 → E2, (∀ x ∈ σ, Y (F x) = x) →
        ∫⁻ y in F '' σ, ρ (Y y) * ENNReal.ofReal |(fderiv ℝ F (Y y)).det|⁻¹ ∂μH[1] =
          ∫⁻ x in σ, ρ x * ENNReal.ofReal (‖fderiv ℝ F x (rot90 (n x))‖ / |(fderiv ℝ F x).det|)
            ∂μH[1] := by
  have h : T.StarStep P ℓ t i z Ds :=
    ⟨hP, hℓ, (hδ.trans (min_le_left _ _)).trans (min_le_left _ _), hs, hD⟩
  obtain ⟨F, f1, f2, f3, f4⟩ := h.exists_ext_starCl hξ₀ hR
  obtain ⟨-, -, hlaw⟩ := crushing hP hℓ hδ hs hD hξ₀ hR
  refine ⟨F, f1, f2, f3, fun x hx u hu => ?_, fun σ k1 k2 k3 n k4 ρ k5 Y k6 =>
    h.curve_weight_of_ext f2 f3 f4 k1 k2 k3 k4 k5 k6⟩
  have hne : NeBot (𝓝[Ds] x) := mem_closure_iff_nhdsWithin_neBot.1 hx.1
  have hG := h.contDiffAt_G_of_mem_closure hx.1
  have hfd : ∀ y ∈ Ds, fderiv ℝ F y = fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [h.isOpen.mem_nhds hy] with w hw using f1 hw)
  have c1 : Tendsto (fderiv ℝ F) (𝓝[Ds] x) (𝓝 (fderiv ℝ F x)) :=
    ((f2 x hx).continuousAt_fderiv one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun y => ‖fderiv ℝ F y u‖ / |(fderiv ℝ F y).det|) (𝓝[Ds] x)
      (𝓝 (‖fderiv ℝ F x u‖ / |(fderiv ℝ F x).det|)) :=
    (((ContinuousLinearMap.apply ℝ E2 u).continuous.tendsto _).comp c1).norm.div
      ((ContinuousLinearMap.continuous_det.tendsto _).comp c1).abs (abs_ne_zero.2 (f4 x hx))
  refine ⟨⟨f4 x hx, le_of_tendsto c2 ?_⟩, fun hN hDs => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hfd y hy]; exact (hlaw y hy u hu).1.2
  -- `ς̂_G` and `cos φ` are continuous at `x`
  have hNT := ((types hP hℓ h.small₀ hs).2 hN).1
  have hsing := (singularity hP hℓ hNT ((hδ.trans (min_le_left _ _)).trans (min_le_right _ _))).2.1.2.1
  have hH : ContDiffAt ℝ 1 (T.hAt ℓ.toStdGraph i z) x := contDiffAt_hAt hG
  have hgr : ContinuousAt (∇ (T.hAt ℓ.toStdGraph i z)) x :=
    (InnerProductSpace.toDual ℝ E2).symm.continuous.continuousAt.comp
      (hH.continuousAt_fderiv one_ne_zero)
  have hgr0 : ‖∇ (T.hAt ℓ.toStdGraph i z) x‖ ≠ 0 := by
    have : T.radius i / 2 ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) x‖ :=
      ge_of_tendsto (x := 𝓝[Ds] x) (hgr.norm.tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin] with y hy using hsing y (h.subset hy))
    linarith [T.radius_pos i]
  have c3 : ContinuousAt (T.unitNormal ℓ.toStdGraph i z) x := (hgr.norm.inv₀ hgr0).smul hgr
  have c4 : ContinuousAt (T.cosAt ℓ.toStdGraph i z) x := by
    have h1 : Continuous (tanCos (T.ctr i z) (T.radius i)) := by
      unfold tanCos tanH tanPerp tanS; fun_prop
    exact h1.continuousAt.comp (StdGraph.contDiffAt_phase hG).continuousAt
  have c5 : ContinuousAt (fun y => P.νe P.a * |⟪u, T.unitNormal ℓ.toStdGraph i z y⟫| +
      T.Ccr P.toTableConst P.a P.b * T.cosAt ℓ.toStdGraph i z y) x :=
    ((continuousAt_const.inner c3).abs.const_mul _).add (c4.const_mul _)
  refine le_of_tendsto_of_tendsto c2 (c5.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hfd y hy]
  exact ((hlaw y hy u hu).2 hN (hDs ▸ hy)).2

end Table

end Billiard3D
