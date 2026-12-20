module

public import Billiard3D.Steps.CurveCrossing
public import Billiard3D.StandardPairs.Domains
public import Billiard3D.StandardPairs.HoleFree
public import Billiard3D.Steps.ImageExtension
public import Mathlib.Analysis.Convex.Contractible

/-!
# The domains of the children (domain side of Paper `cor:children-graphs`)

`D ⊂ ℝ²` is admissible, hole-free and without slits; `g : ℝ² → ℝ` is continuous on `closure D`, `𝒞¹` on
`D`, and its gradient is transversal to a fixed unit vector `e` (`Transversal D g e`; in Paper `g = h`
and `e = ς̂_G(0)` for a step of type N).

* `slab D g b b' = {x ∈ D : b < g(x) < b'}`, with `b, b' ∈ [-∞,∞]`: the paper's `D_{b,b'}`.
* `Transversal.level_props`: `ℋ¹({g = b} ∩ D) ≤ 2 ℋ¹(∂D)`.
* `Transversal.slab_good`: the slabs are admissible, hole-free, without slits.
* `halfPlanes a r = {ζ : ⟪ζ, a j⟫ < r j for all j}`: the open convex sets bounded by finitely many
  lines.
* `Transversal.piece_good`: the connected components `V` of `{x ∈ slab : F(x) ∈ Q}`, `Q = halfPlanes a r`,
  are simply connected, admissible and have no slits. Here `F` is any `𝒞¹` map of the slab with
  `K ‖y - x‖ ≤ ‖F(y) - F(x)‖`, `K > 0`, and bounded image.
* `good_image`: these properties pass to the image under a map as in Paper `lem:domains` (e).
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-! ## Level sets -/

/-- `g` is continuous on `closure D`, `𝒞¹` on `D`, with gradient different from zero and close to the
direction of the unit vector `e`. -/
structure Transversal (D : Set E2) (g : E2 → ℝ) (e : E2) : Prop where
  cont : ContinuousOn g (closure D)
  diff : ∀ x ∈ D, ContDiffAt ℝ 1 g x
  norm_e : ‖e‖ = 1
  grad_ne : ∀ x ∈ D, ∇ g x ≠ 0
  le_inner : ∀ x ∈ D, 1 / 2 * ‖∇ g x‖ ≤ ⟪∇ g x, e⟫

/-- The paper's `D_{b,b'} = {x ∈ D : b < g(x) < b'}`, `-∞ ≤ b, b' ≤ ∞`. -/
def slab (D : Set E2) (g : E2 → ℝ) (b b' : EReal) : Set E2 :=
  {x ∈ D | b < (g x : EReal) ∧ (g x : EReal) < b'}

lemma slab_subset {D : Set E2} {g : E2 → ℝ} {b b' : EReal} : slab D g b b' ⊆ D := fun _ hx => hx.1

@[simp] lemma slab_bot_top (D : Set E2) (g : E2 → ℝ) : slab D g ⊥ ⊤ = D := by
  ext x; simp [slab]

lemma holeFree_empty : HoleFree (∅ : Set E2) := fun _ hx => hx.elim

namespace Transversal

variable {D : Set E2} {g : E2 → ℝ} {e : E2} (h : Transversal D g e)
include h

lemma fderiv_apply {x : E2} (hx : x ∈ D) (v : E2) : fderiv ℝ g x v = ⟪∇ g x, v⟫ := by
  have := ((h.diff x hx).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.fderiv
  rw [this]; rfl

lemma inner_pos {x : E2} (hx : x ∈ D) : 0 < ⟪∇ g x, e⟫ :=
  (by have := norm_pos_iff.2 (h.grad_ne x hx); positivity : 0 < 1 / 2 * ‖∇ g x‖).trans_le
    (h.le_inner x hx)

lemma isC1Curve (hD : IsOpen D) (b : ℝ) : IsC1Curve {x ∈ D | g x = b} :=
  isC1Curve_level (f := g) (b := b) fun x hx => ⟨h.diff x hx.1, h.grad_ne x hx.1, by
    filter_upwards [hD.mem_nhds hx.1] with y hy using ⟨fun k => k.2, fun k => ⟨hy, k⟩⟩⟩

lemma measurableSet_level (hD : IsOpen D) (b : ℝ) : MeasurableSet {x ∈ D | g x = b} := by
  have k := h.cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_singleton (x := b))
  have e : {x ∈ D | g x = b} = D ∩ (closure D ∩ g ⁻¹' {b}) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, subset_closure hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [e]
  exact hD.measurableSet.inter k.measurableSet

/-- The level sets `𝒮_b = {x ∈ D : g(x) = b}` are covered by countably many Lipschitz curves and
`ℋ¹(𝒮_b) ≤ 2 ℋ¹(∂D)` (Paper, proof of `cor:children-graphs`). -/
theorem level_props (hD : Admissible D) (b : ℝ) :
    CurveCovered {x ∈ D | g x = b} ∧ μH[1] {x ∈ D | g x = b} ≤ 2 * μH[1] (frontier D) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = {x ∈ D | g x = b} := ⟨_, rfl⟩
  have hc : CurveCovered S := hS ▸ (h.isC1Curve hD.isOpen b).curveCovered
  have hm : MeasurableSet S := hS ▸ h.measurableSet_level hD.isOpen b
  rw [← hS]
  refine ⟨hc, ?_⟩
  -- the normal
  obtain ⟨n, hn⟩ : ∃ n : E2 → E2, n = D.piecewise (fun x => ‖∇ g x‖⁻¹ • ∇ g x) fun _ => e := ⟨_, rfl⟩
  have hnD : ∀ x ∈ D, n x = ‖∇ g x‖⁻¹ • ∇ g x := fun x hx => by rw [hn, piecewise_eq_of_mem _ _ _ hx]
  have hnS : IsUnitNormal S n := by
    have hcont : ContinuousOn (fun x => ‖∇ g x‖⁻¹ • ∇ g x) D := by
      have hg : ContinuousOn (∇ g) D := fun x hx =>
        ((InnerProductSpace.toDual ℝ E2).symm.continuous.continuousAt.comp
          ((h.diff x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
      exact (hg.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (h.grad_ne x hx)).smul hg
    refine IsUnitNormal.of_level (h := g) (c := b) ?_ (fun x => ?_) (fun x hx => (hS ▸ hx).2)
      (fun x hx => (h.diff x (hS ▸ hx).1).differentiableAt one_ne_zero) fun x hx w hw => ?_
    · rw [hn]; exact hcont.measurable_piecewise continuousOn_const hD.isOpen.measurableSet
    · by_cases hx : x ∈ D
      · rw [hnD x hx, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.grad_ne x hx))]
      · rw [hn, piecewise_eq_of_notMem _ _ _ hx]; exact h.norm_e
    · have hx' : x ∈ D := (hS ▸ hx).1
      rw [hnD x hx', real_inner_smul_left, ← h.fderiv_apply hx', hw, mul_zero]
  have hw1 : ‖rot90 e‖ = 1 := (norm_rot90 e).trans h.norm_e
  have hew : ⟪e, rot90 e⟫ = 0 := by rw [real_inner_comm, inner_rot90_self]
  -- the crossings with the lines parallel to `e`
  have hle : ∀ r : ℝ, ∑' x : {x | x ∈ S ∧ ⟪x, rot90 e⟫ = r}, (1 : ℝ≥0∞) ≤
      ∑' x : {x | x ∈ frontier D ∧ ⟪x, rot90 e⟫ = r}, (1 : ℝ≥0∞) := fun r => by
    have := tsum_line_le (D := D) (S := S) (A := frontier D) (v := -e) (w := rot90 e)
      (g := fun x => g x - b) (ρ := fun _ => 1) (E := 1) hD.isOpen hD.isBounded
      (neg_ne_zero.2 (norm_ne_zero_iff.1 (by rw [h.norm_e]; norm_num)))
      (by rw [inner_neg_left, hew, neg_zero]) (h.cont.sub continuousOn_const)
      (fun x hx => ((h.diff x hx).differentiableAt one_ne_zero).sub_const b)
      (fun x hx => by
        rw [fderiv_sub_const, map_neg, h.fderiv_apply hx]; linarith [h.inner_pos hx])
      (fun x hx => ⟨(hS ▸ hx).1, sub_eq_zero.2 (hS ▸ hx).2⟩) (fun x hx _ => hx)
      (fun _ _ _ _ => by simp) r
    simpa using this
  obtain ⟨n', hn'⟩ := exists_isUnitNormal isClosed_frontier.measurableSet hD.curveCovered
  have k1 := hnS.crossing hm hc h.norm_e hw1 hew (g := fun _ => 1) measurable_const
  have k2 := hn'.crossing isClosed_frontier.measurableSet hD.curveCovered h.norm_e hw1 hew
    (g := fun _ => 1) measurable_const
  have k3 : ∫⁻ x in S, 1 * ‖⟪n x, e⟫‖ₑ ∂μH[1] ≤ μH[1] (frontier D) := by
    rw [k1]
    refine (lintegral_mono hle).trans ?_
    rw [← k2]
    calc ∫⁻ x in frontier D, 1 * ‖⟪n' x, e⟫‖ₑ ∂μH[1] ≤ ∫⁻ _ in frontier D, 1 ∂μH[1] := by
          refine lintegral_mono fun x => ?_
          rw [one_mul, ← eNorm_one (G := ℝ)]
          refine eNorm_le_iff_norm_le.2 ?_
          have := abs_real_inner_le_norm (n' x) e
          rw [hn'.norm_eq_one, h.norm_e, one_mul] at this
          simpa using this
      _ = _ := by simp
  have k4 : ENNReal.ofReal (1 / 2) * μH[1] S ≤ ∫⁻ x in S, 1 * ‖⟪n x, e⟫‖ₑ ∂μH[1] := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm fun x hx => ?_
    have hx' : x ∈ D := (hS ▸ hx).1
    rw [one_mul, hnD x hx', real_inner_smul_left, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    have h0 := norm_pos_iff.2 (h.grad_ne x hx')
    rw [le_inv_mul_iff₀ h0]
    linarith [h.le_inner x hx']
  have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc μH[1] S = 2 * (ENNReal.ofReal (1 / 2) * μH[1] S) := by rw [← mul_assoc, e2, one_mul]
    _ ≤ _ := by gcongr; exact k4.trans k3

/-- `g` is strictly increasing along the segments of `D` parallel to `e`. -/
lemma lt_of_segment {x : E2} {s : ℝ} (hs : 0 < s) (hx : segment ℝ x (x + s • e) ⊆ D) :
    g x < g (x + s • e) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) s, x + u • e ∈ D := fun u hu => hx <| by
    rw [segment_eq_image']
    refine ⟨u / s, ⟨div_nonneg hu.1 hs.le, (div_le_one hs).2 hu.2⟩, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs.ne']
  have hder : ∀ u ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ => g (x + u • e)) ⟪∇ g (x + u • e), e⟫ u := fun u hu => by
    have e1 : HasDerivAt (fun u : ℝ => x + u • e) e u := by
      simpa using ((hasDerivAt_id u).smul_const e).const_add x
    rw [← h.fderiv_apply (hmem u hu)]
    exact ((h.diff _ (hmem u hu)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u e1
  have hA : StrictMonoOn (fun u : ℝ => g (x + u • e)) (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hder u hu).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hder u (Ioo_subset_Icc_self hu)).deriv]
    exact h.inner_pos (hmem u (Ioo_subset_Icc_self hu))
  simpa using hA (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs

lemma isOpen_slab (hD : IsOpen D) (b b' : EReal) : IsOpen (slab D g b b') := by
  have hc : ContinuousOn (fun x => (g x : EReal)) D :=
    continuous_coe_real_ereal.comp_continuousOn (h.cont.mono subset_closure)
  exact hc.isOpen_inter_preimage hD (isOpen_Ioo (a := b) (b := b'))

/-- The slabs are hole-free (Paper, proof of `cor:children-graphs`, by `lem:hole-free`). -/
lemma holeFree_slab (hD : IsOpen D) (hf : HoleFree D) (b b' : EReal) :
    HoleFree (slab D g b b') := by
  have hc : ContinuousOn g D := h.cont.mono subset_closure
  have key := fun c => (holeFree_operations hD hD hf hf).2 e g h.norm_e hc
    (fun x s hs hx => h.lt_of_segment hs hx) c
  have h1 : HoleFree {x ∈ D | b < (g x : EReal)} := by
    induction b using EReal.rec with
    | bot => simpa using hf
    | coe c => simpa only [EReal.coe_lt_coe_iff] using (key c).2
    | top => simpa using holeFree_empty
  have h2 : HoleFree {x ∈ D | (g x : EReal) < b'} := by
    induction b' using EReal.rec with
    | bot => simpa using holeFree_empty
    | coe c => simpa only [EReal.coe_lt_coe_iff] using (key c).1
    | top => simpa using hf
  have o1 := h.isOpen_slab hD b ⊤
  have o2 := h.isOpen_slab hD ⊥ b'
  have e1 : slab D g b ⊤ = {x ∈ D | b < (g x : EReal)} := by ext; simp [slab]
  have e2 : slab D g ⊥ b' = {x ∈ D | (g x : EReal) < b'} := by ext; simp [slab]
  rw [e1] at o1
  rw [e2] at o2
  have := HoleFree.inter o1 o2 h1 h2
  convert this using 1
  ext x
  simp only [slab, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- The points of `D` on the boundary of a subset of a slab satisfy `b ≤ g ≤ b'`. -/
lemma le_of_mem_frontier {b b' : EReal} {V : Set E2} (hV : V ⊆ slab D g b b')
    {x : E2} (hx : x ∈ D) (hx' : x ∈ closure V) : b ≤ (g x : EReal) ∧ (g x : EReal) ≤ b' := by
  have hne : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx'
  have hc : Tendsto (fun x => (g x : EReal)) (𝓝[V] x) (𝓝 (g x : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.comp
      (h.diff x hx).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨ge_of_tendsto hc (by filter_upwards [self_mem_nhdsWithin] with y hy using (hV hy).2.1.le),
    le_of_tendsto hc (by filter_upwards [self_mem_nhdsWithin] with y hy using (hV hy).2.2.le)⟩

/-- The level set `{g = b}`, `b ∈ [-∞,∞]`, has finite length and is covered by curves. -/
lemma level_props_ereal (hD : Admissible D) (b : EReal) :
    CurveCovered {x ∈ D | (g x : EReal) = b} ∧ μH[1] {x ∈ D | (g x : EReal) = b} < ∞ := by
  have hemp : ∀ b : EReal, (∀ c : ℝ, (c : EReal) ≠ b) →
      CurveCovered {x ∈ D | (g x : EReal) = b} ∧ μH[1] {x ∈ D | (g x : EReal) = b} < ∞ := by
    intro b hb
    have : {x ∈ D | (g x : EReal) = b} = ∅ := by ext x; simp [hb]
    rw [this]
    exact ⟨CurveCovered.empty, by simp⟩
  induction b using EReal.rec with
  | bot => exact hemp _ fun c => EReal.coe_ne_bot c
  | coe c =>
    simp only [EReal.coe_eq_coe_iff]
    obtain ⟨h1, h2⟩ := h.level_props hD c
    exact ⟨h1, h2.trans_lt (ENNReal.mul_lt_top (by simp) hD.length_lt_top)⟩
  | top => exact hemp _ fun c => EReal.coe_ne_top c

end Transversal

/-- An open subset `V` of an admissible set `D`, whose boundary in `D` has finite length and is covered
by curves, is admissible. -/
lemma admissible_of_subset {D V S : Set E2} (hD : Admissible D) (hV : IsOpen V) (hVD : V ⊆ D)
    (hS : D ∩ frontier V ⊆ S) (hSc : CurveCovered S) (hSf : μH[1] S < ∞) : Admissible V := by
  have hsub : frontier V ⊆ frontier D ∪ S := fun x hx => by
    by_cases hxD : x ∈ D
    · exact .inr (hS ⟨hxD, hx⟩)
    · refine .inl ?_
      rw [hD.isOpen.frontier_eq]
      exact ⟨closure_mono hVD (frontier_subset_closure hx), hxD⟩
  exact ⟨hD.isBounded.subset hVD, hV, (measure_mono hsub).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hD.length_lt_top, hSf⟩)),
    (hD.curveCovered.union hSc).mono hsub⟩

namespace Transversal

variable {D : Set E2} {g : E2 → ℝ} {e : E2} (h : Transversal D g e)
include h

/-- Near a point of `{g = b}`, resp. `{g = b'}`, a subset of the slab lies on one side of a level set. -/
lemma one_side {b b' : EReal} {V : Set E2} (hV : V ⊆ slab D g b b') {x : E2} (hx : x ∈ D)
    (hb : (g x : EReal) = b ∨ (g x : EReal) = b') : ∃ g₀ : E2 → ℝ, DifferentiableAt ℝ g₀ x ∧
      ∇ g₀ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ V → g₀ y < g₀ x := by
  have hd := (h.diff x hx).differentiableAt one_ne_zero
  rcases hb with hb | hb
  · refine ⟨fun y => -g y, hd.neg, ?_, Eventually.of_forall fun y hy => ?_⟩
    · have : ∇ (fun y => -g y) x = -∇ g x := by
        rw [gradient, gradient, fderiv_fun_neg, map_neg]
      rw [this]
      exact neg_ne_zero.2 (h.grad_ne x hx)
    · have := (hV hy).2.1
      rw [← hb, EReal.coe_lt_coe_iff] at this
      linarith
  · refine ⟨g, hd, h.grad_ne x hx, Eventually.of_forall fun y hy => ?_⟩
    have := (hV hy).2.2
    rwa [← hb, EReal.coe_lt_coe_iff] at this

/-- Paper, end of the proof of `cor:children-graphs`: the slabs `D_{b,b'}` are admissible, hole-free and
have no slits. -/
theorem slab_good (hD : Admissible D) (hs : NoSlits D) (hf : HoleFree D) (b b' : EReal) :
    Admissible (slab D g b b') ∧ NoSlits (slab D g b b') ∧ HoleFree (slab D g b b') := by
  have ho := h.isOpen_slab hD.isOpen b b'
  have key : ∀ x ∈ D ∩ frontier (slab D g b b'), (g x : EReal) = b ∨ (g x : EReal) = b' := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨h1, h2⟩ := h.le_of_mem_frontier subset_rfl hx (frontier_subset_closure hx')
    by_contra hc
    rw [not_or] at hc
    rw [ho.frontier_eq] at hx'
    exact hx'.2 ⟨hx, lt_of_le_of_ne h1 (Ne.symm hc.1), lt_of_le_of_ne h2 hc.2⟩
  have p1 := h.level_props_ereal hD b
  have p2 := h.level_props_ereal hD b'
  refine ⟨admissible_of_subset hD ho slab_subset (S := {x ∈ D | (g x : EReal) = b} ∪
      {x ∈ D | (g x : EReal) = b'}) (fun x hx => ?_) (p1.1.union p2.1)
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨p1.2, p2.2⟩)),
    noSlits_of_level hs hD.isOpen slab_subset fun x hx => h.one_side subset_rfl hx.1 (key x hx),
    h.holeFree_slab hD.isOpen hf b b'⟩
  exact (key x hx).imp (fun k => ⟨hx.1, k⟩) fun k => ⟨hx.1, k⟩

end Transversal

/-! ## Lines and half planes -/

/-- The intersection of finitely many open half planes: an open convex set bounded by finitely many
lines. -/
def halfPlanes {ι : Type*} (a : ι → E2) (r : ι → ℝ) : Set E2 := {ζ | ∀ j, ⟪ζ, a j⟫ < r j}

lemma isOpen_halfPlanes {ι : Type*} [Finite ι] (a : ι → E2) (r : ι → ℝ) :
    IsOpen (halfPlanes a r) := by
  rw [halfPlanes, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

lemma convex_halfPlanes {ι : Type*} (a : ι → E2) (r : ι → ℝ) : Convex ℝ (halfPlanes a r) := by
  rw [halfPlanes, ofPred_forall]
  refine convex_iInter fun j => ?_
  have : {ζ : E2 | ⟪ζ, a j⟫ < r j} = {ζ : E2 | innerSL ℝ (a j) ζ < r j} := by
    ext ζ; simp [real_inner_comm]
  rw [this]
  exact convex_halfSpace_lt (innerSL ℝ (a j)).isLinear _

lemma holeFree_of_convex {Q : Set E2} (hQ : Convex ℝ Q) : HoleFree Q := fun x hx => by
  rw [hQ.isPreconnected.connectedComponentIn hx]
  have := hQ.contractibleSpace ⟨x, hx⟩
  exact (inferInstance : SimplyConnectedSpace Q)

/-- A line is covered by curves, and its bounded subsets have finite length. -/
lemma line_props {a : E2} (ha : a ≠ 0) (r B : ℝ) : CurveCovered {ζ : E2 | ⟪ζ, a⟫ = r} ∧
    μH[1] {ζ : E2 | ⟪ζ, a⟫ = r ∧ ‖ζ‖ ≤ B} < ∞ := by
  have ha0 := norm_pos_iff.2 ha
  obtain ⟨n, hn⟩ : ∃ n, n = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne']
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → E2, σ = fun t => (r / ‖a‖) • n + t • rot90 n := ⟨_, rfl⟩
  have hL : LipschitzWith 1 σ := LipschitzWith.of_dist_le_mul fun s t => by
    rw [hσ, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_rot90,
      hn1]
    simp
  have hmem : ∀ ζ : E2, ⟪ζ, a⟫ = r → σ ⟪rot90 n, ζ⟫ = ζ := fun ζ hζ => by
    have h1 : ⟪n, ζ - (r / ‖a‖) • n⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1, hn,
        real_inner_smul_left, real_inner_comm, hζ]
      field_simp; ring
    have h2 := eq_smul_rot90 hn1 h1
    have h3 : ⟪rot90 n, ζ - (r / ‖a‖) • n⟫ = ⟪rot90 n, ζ⟫ := by
      rw [inner_sub_right, real_inner_smul_right, inner_rot90_self]; ring
    rw [h3] at h2
    rw [hσ]
    simp only [← h2, add_sub_cancel]
  refine ⟨⟨fun _ => σ, fun _ => ⟨1, hL⟩, fun ζ hζ => mem_iUnion.2 ⟨0, _, hmem ζ hζ⟩⟩, ?_⟩
  have hsub : {ζ : E2 | ⟪ζ, a⟫ = r ∧ ‖ζ‖ ≤ B} ⊆ σ '' Icc (-B) B := fun ζ hζ => by
    refine ⟨_, ?_, hmem ζ hζ.1⟩
    have := abs_real_inner_le_norm (rot90 n) ζ
    rw [norm_rot90, hn1, one_mul] at this
    exact abs_le.1 (this.trans hζ.2)
  refine (measure_mono hsub).trans_lt ((hL.hausdorffMeasure_image_le zero_le_one _).trans_lt ?_)
  rw [hausdorffMeasure_real]
  simp

/-! ## The pieces -/

/-- An expanding `𝒞¹` map on an open set is a `𝒞¹` diffeomorphism onto an open set. -/
lemma exists_diffeo_of_expanding {F : E2 → E2} {S : Set E2} (hS : IsOpen S)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 1 F x) {K : ℝ} (hK : 0 < K)
    (hexp : ∀ x ∈ S, ∀ y ∈ S, K * ‖y - x‖ ≤ ‖F y - F x‖) :
    ∃ e : OpenPartialHomeomorph E2 E2, (∀ x, e x = F x) ∧ e.source = S ∧
      (∀ x ∈ S, (fderiv ℝ F x).det ≠ 0) ∧ LipschitzOnWith (Real.toNNReal K⁻¹) e.symm e.target := by
  have hd : ∀ x ∈ S, (fderiv ℝ F x).det ≠ 0 := fun x hx =>
    det_ne_zero_of_le hK (le_norm_fderiv ((hF x hx).differentiableAt one_ne_zero).hasFDerivAt
      (by filter_upwards [hS.mem_nhds hx] with y hy using hexp x hx y hy))
  obtain ⟨e, h1, h2, -, -⟩ := exists_diffeo_of_injOn hS hF hd
    (inverse_of_expanding hS hF hK hexp).1
  refine ⟨e, h1, h2, hd, LipschitzOnWith.of_dist_le_mul fun ζ hζ ζ' hζ' => ?_⟩
  have := hexp _ (h2 ▸ e.map_target hζ') _ (h2 ▸ e.map_target hζ)
  rw [← h1, ← h1, e.right_inv hζ, e.right_inv hζ'] at this
  rw [Real.coe_toNNReal _ (inv_pos.2 hK).le, dist_eq_norm, dist_eq_norm, le_inv_mul_iff₀ hK]
  exact this

/-- The preimage of a hole-free open set under an expanding map of a hole-free open set. -/
lemma holeFree_preimage {F : E2 → E2} {S Q : Set E2} (hS : IsOpen S) (hSf : HoleFree S)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 1 F x) {K : ℝ} (hK : 0 < K)
    (hexp : ∀ x ∈ S, ∀ y ∈ S, K * ‖y - x‖ ≤ ‖F y - F x‖) (hQ : IsOpen Q) (hQf : HoleFree Q) :
    HoleFree {x ∈ S | F x ∈ Q} := by
  obtain ⟨e, h1, h2, -, -⟩ := exists_diffeo_of_expanding hS hF hK hexp
  subst h2
  have t1 : HoleFree e.target := hSf.image e.toHomeomorphSourceTarget
  have t2 : HoleFree (Q ∩ e.target) := hQf.inter hQ e.open_target t1
  have hsub : {x ∈ e.source | F x ∈ Q} ⊆ e.source := fun x hx => hx.1
  have him : e '' {x ∈ e.source | F x ∈ Q} = Q ∩ e.target := by
    ext ζ
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h1 x ▸ hx.2, e.map_source hx.1⟩
    · exact fun hζ => ⟨e.symm ζ, ⟨e.map_target hζ.2, by rw [← h1, e.right_inv hζ.2]; exact hζ.1⟩,
        e.right_inv hζ.2⟩
  exact t2.image (e.homeomorphOfImageSubsetSource hsub him).symm

/-- A connected component of an open set is relatively closed in it. -/
lemma mem_component_of_mem_closure {S : Set E2} {x₀ x : E2} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hc : x ∈ closure (connectedComponentIn S x₀)) : x ∈ connectedComponentIn S x₀ := by
  have h1 : IsPreconnected (insert x (connectedComponentIn S x₀)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hc subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx₀))
    (insert_subset hx (connectedComponentIn_subset _ _)) (mem_insert _ _)

namespace Transversal

variable {D : Set E2} {g : E2 → ℝ} {e : E2} (h : Transversal D g e)
include h

/-- The domain side of Paper `cor:children-graphs`. Let `D` be admissible, hole-free and without slits,
`S = D_{b,b'}` a slab, `F : S → ℝ²` a `𝒞¹` map with `K ‖y-x‖ ≤ ‖F(y)-F(x)‖`, `K > 0`, and bounded image,
and `Q` an open convex set bounded by finitely many lines. Then each connected component `V` of
`S ∩ F⁻¹(Q)` is simply connected, admissible and has no slits. -/
theorem piece_good (hD : Admissible D) (hs : NoSlits D) (hf : HoleFree D) {b b' : EReal}
    {F : E2 → E2} (hF : ∀ x ∈ slab D g b b', ContDiffAt ℝ 1 F x) {K : ℝ} (hK : 0 < K)
    (hexp : ∀ x ∈ slab D g b b', ∀ y ∈ slab D g b b', K * ‖y - x‖ ≤ ‖F y - F x‖)
    (hb : Bornology.IsBounded (F '' slab D g b b')) {ι : Type*} [Finite ι] {a : ι → E2} {r : ι → ℝ}
    (ha : ∀ j, a j ≠ 0) {x₀ : E2} (hx₀ : x₀ ∈ slab D g b b') (hx₀' : F x₀ ∈ halfPlanes a r)
    {V : Set E2} (hV : V = connectedComponentIn {x ∈ slab D g b b' | F x ∈ halfPlanes a r} x₀) :
    IsSimplyConnected V ∧ Admissible V ∧ NoSlits V := by
  obtain ⟨-, -, hSf⟩ := h.slab_good hD hs hf b b'
  have hSo := h.isOpen_slab hD.isOpen b b'
  have hQo := isOpen_halfPlanes a r
  obtain ⟨S', hS'⟩ : ∃ S', S' = {x ∈ slab D g b b' | F x ∈ halfPlanes a r} := ⟨_, rfl⟩
  have hx₀S : x₀ ∈ S' := hS' ▸ ⟨hx₀, hx₀'⟩
  have hS'o : IsOpen S' := by
    rw [hS']
    exact ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt) hSo hQo
  have hS'f : HoleFree S' :=
    hS' ▸ holeFree_preimage hSo hSf hF hK hexp hQo (holeFree_of_convex (convex_halfPlanes a r))
  rw [← hS'] at hV
  have hVo : IsOpen V := hV ▸ hS'o.connectedComponentIn
  have hVS' : V ⊆ S' := hV ▸ connectedComponentIn_subset _ _
  have hVS : V ⊆ slab D g b b' := fun x hx => (hS' ▸ hVS' hx).1
  have hVQ : ∀ x ∈ V, F x ∈ halfPlanes a r := fun x hx => (hS' ▸ hVS' hx).2
  have hVD : V ⊆ D := hVS.trans slab_subset
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := exists_diffeo_of_expanding hSo hF hK hexp
  -- the points of `D ∩ ∂V`
  obtain ⟨A, hA⟩ : ∃ A : ι → Set E2, A = fun j => {x ∈ slab D g b b' | ⟪F x, a j⟫ = r j} := ⟨_, rfl⟩
  have key : ∀ x ∈ D ∩ frontier V, ((g x : EReal) = b ∨ (g x : EReal) = b') ∨ ∃ j, x ∈ A j := by
    rintro x ⟨hx, hx'⟩
    by_contra hc
    rw [not_or, not_or, not_exists] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have hcl := frontier_subset_closure hx'
    obtain ⟨h1, h2⟩ := h.le_of_mem_frontier hVS hx hcl
    have hxS : x ∈ slab D g b b' := ⟨hx, lt_of_le_of_ne h1 (Ne.symm c1), lt_of_le_of_ne h2 c2⟩
    have hne : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hxQ : F x ∈ halfPlanes a r := fun j => by
      refine lt_of_le_of_ne ?_ fun hj => c3 j (by rw [hA]; exact ⟨hxS, hj⟩)
      have : Tendsto (fun y => ⟪F y, a j⟫) (𝓝[V] x) (𝓝 ⟪F x, a j⟫) :=
        (((hF x hxS).continuousAt).inner continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto this (by
        filter_upwards [self_mem_nhdsWithin] with y hy using (hVQ y hy j).le)
    rw [hVo.frontier_eq] at hx'
    refine hx'.2 ?_
    rw [hV] at hcl ⊢
    exact mem_component_of_mem_closure hx₀S (hS' ▸ ⟨hxS, hxQ⟩) hcl
  -- the sides of `Q`
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  have hAj : ∀ j, CurveCovered (A j) ∧ μH[1] (A j) < ∞ := fun j => by
    obtain ⟨l1, l2⟩ := line_props (ha j) (r j) B
    have hsub : A j ⊆ E.symm '' ({ζ | ⟪ζ, a j⟫ = r j ∧ ‖ζ‖ ≤ B} ∩ E.target) := fun x hx => by
      rw [hA] at hx
      have hxE : x ∈ E.source := hE2 ▸ hx.1
      refine ⟨E x, ⟨⟨by rw [hE1]; exact hx.2, by rw [hE1]; exact hB _ ⟨x, hx.1, rfl⟩⟩,
        E.map_source hxE⟩, E.left_inv hxE⟩
    have hL := hE4.mono (inter_subset_right (s := {ζ : E2 | ⟪ζ, a j⟫ = r j ∧ ‖ζ‖ ≤ B}))
    refine ⟨((l1.mono (B := {ζ : E2 | ⟪ζ, a j⟫ = r j ∧ ‖ζ‖ ≤ B} ∩ E.target)
      fun ζ hζ => hζ.1.1).image hL).mono hsub,
      (measure_mono hsub).trans_lt ((hL.hausdorffMeasure_image_le zero_le_one).trans_lt ?_)⟩
    refine ENNReal.mul_lt_top (by simp) ((measure_mono inter_subset_left).trans_lt l2)
  have p1 := h.level_props_ereal hD b
  have p2 := h.level_props_ereal hD b'
  have hcov : CurveCovered (⋃ j, A j) := by
    cases nonempty_fintype ι
    have : ∀ s : Finset ι, CurveCovered (⋃ j ∈ s, A j) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using CurveCovered.empty
      | insert j s _ ih => rw [Finset.set_biUnion_insert]; exact (hAj j).1.union ih
    simpa using this Finset.univ
  have hfin : μH[1] (⋃ j, A j) < ∞ := by
    cases nonempty_fintype ι
    refine (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => (hAj j).2)
  refine ⟨?_, admissible_of_subset hD hVo hVD (S := ({x ∈ D | (g x : EReal) = b} ∪
      {x ∈ D | (g x : EReal) = b'}) ∪ ⋃ j, A j) (fun x hx => ?_) ((p1.1.union p2.1).union hcov)
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨(measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨p1.2, p2.2⟩), hfin⟩)),
    noSlits_of_level hs hD.isOpen hVD fun x hx => ?_⟩
  · rw [hV]; exact hS'f x₀ hx₀S
  · rcases key x hx with (k | k) | ⟨j, k⟩
    exacts [.inl (.inl ⟨hx.1, k⟩), .inl (.inr ⟨hx.1, k⟩), .inr (mem_iUnion.2 ⟨j, k⟩)]
  · rcases key x hx with k | ⟨j, k⟩
    · exact h.one_side hVS hx.1 k
    · rw [hA] at k
      have hd := ((hF x k.1).differentiableAt one_ne_zero).hasFDerivAt
      have hd' : HasFDerivAt (fun y => ⟪a j, F y⟫) (innerSL ℝ (a j) ∘L fderiv ℝ F x) x :=
        (innerSL ℝ (a j)).hasFDerivAt.comp x hd
      refine ⟨fun y => ⟪a j, F y⟫, hd'.differentiableAt, fun h0 => ?_,
        Eventually.of_forall fun y hy => ?_⟩
      · rw [gradient, LinearIsometryEquiv.map_eq_zero_iff, hd'.fderiv] at h0
        obtain ⟨v, hv⟩ := ((fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero
          (hE3 x k.1)).surjective (a j)
        have h1 := congrArg (fun L : E2 →L[ℝ] ℝ => L v) h0
        have h2 : fderiv ℝ F x v = a j := hv
        simp only [ContinuousLinearMap.comp_apply, h2, innerSL_apply_apply, zero_apply] at h1
        exact ha j (inner_self_eq_zero.1 h1)
      · have := hVQ y hy j
        have k2 : ⟪F x, a j⟫ = r j := k.2
        show ⟪a j, F y⟫ < ⟪a j, F x⟫
        rw [real_inner_comm, real_inner_comm (F x), k2]
        exact this

end Transversal

/-- The good properties of a domain pass to its image under a map as in Paper `lem:domains` (e), which is a
homeomorphism. -/
theorem good_image {V : Set E2} (hV : IsSimplyConnected V) (ha : Admissible V) (hs : NoSlits V)
    {e : OpenPartialHomeomorph E2 E2} (he : closure V ⊆ e.source)
    (he1 : ContDiffOn ℝ 1 e e.source) (he2 : ContDiffOn ℝ 1 e.symm e.target) :
    IsSimplyConnected (e '' V) ∧ Admissible (e '' V) ∧ NoSlits (e '' V) := by
  have hVs : V ⊆ e.source := subset_closure.trans he
  have hc : ContinuousOn e (closure V) := e.continuousOn.mono he
  have hi : InjOn e (closure V) := e.injOn.mono he
  have ho : IsOpen (e '' V) := e.isOpen_image_of_subset_source ha.isOpen hVs
  have hl : LocalDiffeo V e := fun x hx =>
    ⟨e, he (frontier_subset_closure hx), he1, he2, fun _ _ => rfl⟩
  refine ⟨?_, admissible_image ha hc hi ho hl, noSlits_image ha hs hc hi ho hl⟩
  have h1 := (holeFree_of_isSimplyConnected hV).image (e.homeomorphOfImageSubsetSource hVs rfl)
  have h2 : IsPreconnected (e '' V) :=
    hV.isPathConnected.isConnected.isPreconnected.image _ (hc.mono subset_closure)
  obtain ⟨x, hx⟩ := hV.nonempty
  have := h1 (e x) ⟨x, hx, rfl⟩
  rwa [h2.connectedComponentIn ⟨x, hx, rfl⟩] at this

end Billiard3D
