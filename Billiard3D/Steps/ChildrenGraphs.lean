module

public import Billiard3D.Steps.ChildDomains
public import Billiard3D.Steps.ImageExtension
public import Billiard3D.Steps.TangencyCut

/-!
# The graphs of the children (Paper `cor:children-graphs`)

Setting as in `ImageStep.lean`: `h : T.StarStep P ℓ t i z Ds`. A child is given, as in the paper
`def:cutting-rule`, by

* a block `D_{b,b'} = {ξ ∈ D : b < h(ξ) < b'} ⊂ D_*`, `-∞ ≤ b, b' ≤ ∞` (`Table.IsBlock`): `D_{b,b'} = D` for
  a step of type F or T, and `b' < 0` for a step of type N in which the points of `D_*` collide;
* a map `F` (in the paper, `𝓕^u_G` in the reference chart) and an open convex set `Q` bounded by finitely many
  lines (`halfPlanes a r`);
* a connected component `V` of `D_{b,b'} ∩ F⁻¹(Q)` (`Table.piece`); it corresponds to the component
  `F(V)` of `F(D_{b,b'}) ∩ Q` (`image_component`), which is the paper's `U` in the reference chart.

In the chart based at a point `ξ₀ ∈ V`, the paper's `U` is `𝓕^u_G(V)`, with `𝓕^u_G = T.Fu ℓ t R ξ₀`.
`F` is here any `𝒞¹` map of `D_*` with `K ‖ξ'-ξ‖ ≤ ‖F(ξ')-F(ξ)‖`, `K > 0`, and bounded image.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- An expanding map sends the connected components of `S ∩ F⁻¹(Q)` onto those of `F(S) ∩ Q`. -/
lemma image_component {F : E2 → E2} {S Q : Set E2} (hS : IsOpen S)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 1 F x) {K : ℝ} (hK : 0 < K)
    (hexp : ∀ x ∈ S, ∀ y ∈ S, K * ‖y - x‖ ≤ ‖F y - F x‖) {x₀ : E2} (hx₀ : x₀ ∈ S)
    (hx₀' : F x₀ ∈ Q) :
    F '' connectedComponentIn {x ∈ S | F x ∈ Q} x₀ = connectedComponentIn (F '' S ∩ Q) (F x₀) := by
  obtain ⟨e, h1, h2, -, -⟩ := exists_diffeo_of_expanding hS hF hK hexp
  have he : (e : E2 → E2) = F := funext h1
  subst he h2
  have hsub := connectedComponentIn_subset {x ∈ e.source | e x ∈ Q} x₀
  have hsub' := connectedComponentIn_subset (e '' e.source ∩ Q) (e x₀)
  have hm : x₀ ∈ {x ∈ e.source | e x ∈ Q} := ⟨hx₀, hx₀'⟩
  have hm' : e x₀ ∈ e '' e.source ∩ Q := ⟨⟨x₀, hx₀, rfl⟩, hx₀'⟩
  refine Subset.antisymm ?_ ?_
  · refine (isPreconnected_connectedComponentIn.image e
      (e.continuousOn.mono fun x hx => (hsub hx).1)).subset_connectedComponentIn
      ⟨x₀, mem_connectedComponentIn hm, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, (hsub hx).1, rfl⟩, (hsub hx).2⟩
  · have ht : connectedComponentIn (e '' e.source ∩ Q) (e x₀) ⊆ e.target := fun ζ hζ => by
      rw [← e.image_source_eq_target]; exact (hsub' hζ).1
    have k := (isPreconnected_connectedComponentIn.image e.symm
      (e.symm.continuousOn.mono ht)).subset_connectedComponentIn
      (F := {x ∈ e.source | e x ∈ Q}) (x := x₀) ⟨e x₀, mem_connectedComponentIn hm', e.left_inv hx₀⟩ (by
        rintro _ ⟨ζ, hζ, rfl⟩
        exact ⟨e.map_target (ht hζ), by rw [e.right_inv (ht hζ)]; exact (hsub' hζ).2⟩)
    exact fun ζ hζ => ⟨e.symm ζ, k ⟨ζ, hζ, rfl⟩, e.right_inv (ht hζ)⟩

/-- The function `⟪·,e⟫`, used when there is no tangency. -/
lemma transversal_inner (D : Set E2) {e : E2} (he : ‖e‖ = 1) :
    Transversal D (fun x => ⟪e, x⟫) e := by
  have hg : ∀ x : E2, ∇ (fun x : E2 => ⟪e, x⟫) x = e := fun x => by
    have : HasFDerivAt (fun x : E2 => ⟪e, x⟫) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
    rw [gradient, this.fderiv]
    exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e
  refine ⟨by fun_prop, fun x _ => contDiffAt_const.inner ℝ contDiffAt_id, he, fun x _ => ?_, fun x _ => ?_⟩
  · rw [hg, ← norm_ne_zero_iff, he]; norm_num
  · rw [hg, he, real_inner_self_eq_norm_sq, he]; norm_num

/-! ## Graphs that coincide locally -/

namespace StdGraph

variable {W W' : StdGraph} {ζ : E2} (hG : W.G =ᶠ[𝓝 ζ] W'.G)
  (hc : W.center = W'.center) (hr : W.rot = W'.rot)
include hG

lemma gradient_congr : ∇ W.G ζ = ∇ W'.G ζ := by rw [gradient, gradient, hG.fderiv_eq]

include hc hr

lemma pos_congr : W.pos ζ = W'.pos ζ := by rw [pos, pos, hc, hr, hG.self_of_nhds]

omit hc in
lemma vel_congr : W.vel ζ = W'.vel ζ := by
  rw [vel, vel, varpi, varpi, N, N, gradient_congr hG, hr]

omit hc in
lemma B_congr : W.B ζ = W'.B ζ := by
  have h1 : ∇ W.G =ᶠ[𝓝 ζ] ∇ W'.G := by
    filter_upwards [hG.eventuallyEq_nhds] with x hx using gradient_congr hx
  have h2 : W.hess ζ = W'.hess ζ := by rw [hess, hess, h1.fderiv_eq]
  rw [B, B, vel_congr hG hr, hess3, hess3, h2, hr, N, N, gradient_congr hG]

end StdGraph

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2}

/-- `D_{b,b'} = {ξ ∈ D : b < h(ξ) < b'}`, `-∞ ≤ b, b' ≤ ∞`, with the conditions of the paper, proof of
`cor:children-graphs`: `D_{b,b'} ⊂ D_*`; `D_{b,b'} = D` if the step is of type F or T; `b' < 0` if it is of
type N and the points of `D_*` collide. -/
structure IsBlock (T : Table) (W : StdGraph) (δ t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds : Set E2)
    (b b' : EReal) : Prop where
  sub : slab W.D (T.hAt W i z) b b' ⊆ Ds
  full : (T.TypeF W t ∨ T.TypeT W δ t i z) → slab W.D (T.hAt W i z) b b' = W.D
  neg : T.TypeN W δ t i z → (∃ ξ ∈ Ds, T.ColBy (W.phase ξ) t) → b' < 0

/-- The connected component `V` of `D_{b,b'} ∩ F⁻¹(Q)` that contains `ξ₀`, `Q = halfPlanes a r`. -/
def piece (T : Table) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (b b' : EReal) (F : E2 → E2)
    {ι : Type*} (a : ι → E2) (r : ι → ℝ) (ξ₀ : E2) : Set E2 :=
  connectedComponentIn {ξ ∈ slab W.D (T.hAt W i z) b b' | F ξ ∈ halfPlanes a r} ξ₀

/-- The threshold for `δ` in Paper `cor:children-graphs`; it depends only on the table, `a`, `b`, `Z`
and `γ`. -/
def δch (T : Table) (c : TableConst) (a b Z γ : ℝ) : ℝ := min (T.δgr c a b) (T.δcut c b Z γ)

lemma δch_pos {c : TableConst} {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ : 0 ≤ Z) :
    0 < T.δch c a b Z γ := lt_min (T.δgr_pos ha hb) (T.δcut_pos hb hZ)

/-- For a step of type N and `δ` small, `⟪∇h, ς̂_G(0)⟫ ≥ ½ ‖∇h‖ > 0` on `D`. -/
lemma transversal_hAt (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hN : T.NearTangent P.toTableConst ℓ.toStdGraph P.b P.δ i z)
    (hδ : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ) :
    Transversal ℓ.D (T.hAt ℓ.toStdGraph i z) (T.normal₀ ℓ.toStdGraph i z) := by
  have hδ' := hδ.trans (min_le_left _ _)
  have hs := singularity hP hℓ hN hδ'
  have hr := T.radius_pos i
  have h0 : ∀ ξ ∈ ℓ.D, 0 < ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := fun ξ hξ => by
    linarith [hs.2.1.2.1 ξ hξ]
  have he := (theta_delta hP hℓ hN hδ').1
  refine ⟨continuousOn_hAt_closure hℓ, fun ξ hξ => contDiffAt_hAt (hℓ.graph.contDiffAt_of_mem hξ), he,
    fun ξ hξ => norm_pos_iff.1 (h0 ξ hξ), fun ξ hξ => ?_⟩
  have h1 := (norm_sub_normal₀_le (T := T) (i := i) (z := z) ℓ.toStdGraph hξ).trans
    (thetaD_le_half hP hℓ hN hδ)
  have h2' : |⟪T.unitNormal ℓ.toStdGraph i z ξ - T.normal₀ ℓ.toStdGraph i z,
      T.normal₀ ℓ.toStdGraph i z⟫| ≤ 1 / 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact h1)
  have h2 := abs_le.1 h2'
  rw [inner_sub_left, real_inner_self_eq_norm_sq, he, unitNormal, real_inner_smul_left] at h2
  have h3 : 1 / 2 ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖⁻¹ *
      ⟪∇ (T.hAt ℓ.toStdGraph i z) ξ, T.normal₀ ℓ.toStdGraph i z⟫ := by linarith [h2.1]
  rw [le_inv_mul_iff₀ (h0 ξ hξ)] at h3
  linarith

/-- The last claim of Paper `cor:children-graphs` (proof): for a step of type N and `δ` small, each
`D_{b,b'}`, in particular `D_f = D_{0,∞}` and `D_c = D_{-∞,0}`, is admissible, hole-free and has no
slits. -/
theorem blocks_good (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ T.δch P.toTableConst P.a P.b P.Z P.γ)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z) (hN : T.TypeN ℓ.toStdGraph P.δ t i z) :
    (∀ b b' : EReal, Admissible (slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b') ∧
      NoSlits (slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b') ∧
      HoleFree (slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b')) ∧
    slab ℓ.D (T.hAt ℓ.toStdGraph i z) 0 ⊤ = T.Dm ℓ.toStdGraph i z ∧
    slab ℓ.D (T.hAt ℓ.toStdGraph i z) ⊥ 0 = T.Dc ℓ.toStdGraph i z := by
  have hδ₀ : P.δ ≤ P.δ₀ P.b := (hδ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h1 := transversal_hAt hP hℓ ((types hP hℓ hδ₀ hs).2 hN).1 (hδ.trans (min_le_right _ _))
  refine ⟨fun b b' => h1.slab_good hℓ.graph.admissible hℓ.graph.noSlits
    (holeFree_of_isSimplyConnected hℓ.graph.simplyConnected) b b', ?_, ?_⟩
  · ext ξ; simp [slab, Dm]
  · ext ξ; simp [slab, Dc]

lemma piece_subset {W : StdGraph} {b b' : EReal} {F : E2 → E2} {ι : Type*} {a : ι → E2} {r : ι → ℝ}
    {ξ₀ : E2} : T.piece W i z b b' F a r ξ₀ ⊆ slab W.D (T.hAt W i z) b b' :=
  fun _ hx => (connectedComponentIn_subset _ _ hx).1

section Piece

variable (h : T.StarStep P ℓ t i z Ds) (hδ : P.δ ≤ T.δch P.toTableConst P.a P.b P.Z P.γ)
  {b b' : EReal} (hb : T.IsBlock ℓ.toStdGraph P.δ t i z Ds b b')
include h hb

/-- `h < 0` on `closure V` if the points of `D_*` collide, for each `V ⊂ D_{b,b'}`. -/
lemma IsBlock.negOn {V : Set E2} (hV : V ⊆ slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b') :
    T.NegOn ℓ.toStdGraph t i z Ds (closure V) := by
  intro hcb x hx
  have hc := continuousOn_hAt_closure (T := T) (i := i) (z := z) h.gen
  have hVD : closure V ⊆ closure ℓ.D := closure_mono (hV.trans slab_subset)
  obtain ⟨c, hc0, hcV⟩ : ∃ c < 0, ∀ ξ ∈ V, T.hAt ℓ.toStdGraph i z ξ ≤ c := by
    have hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t := let ⟨ξ, h1, h2⟩ := hcb; ⟨ξ, h.subset h1, h2⟩
    rcases lt_or_ge (sSup (T.hAt ℓ.toStdGraph i z '' ℓ.D)) (-P.δ) with k | k
    · have hbd : BddAbove (T.hAt ℓ.toStdGraph i z '' ℓ.D) :=
        ((h.gen.graph.admissible.isBounded.isCompact_closure.image_of_continuousOn
          hc).bddAbove).mono (image_mono subset_closure)
      exact ⟨-P.δ, by linarith [P.δ_pos], fun ξ hξ =>
        (le_csSup hbd ⟨ξ, (hV hξ).1, rfl⟩).trans k.le⟩
    · obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (hb.neg ⟨hcol, k⟩ hcb)
      exact ⟨c, by exact_mod_cast h2, fun ξ hξ => by
        exact_mod_cast ((hV hξ).2.2.trans h1).le⟩
  have hne : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact (le_of_tendsto ((hc x (hVD hx)).mono_left (nhdsWithin_mono _ (hV.trans
    (slab_subset.trans subset_closure)))) (by
      filter_upwards [self_mem_nhdsWithin] with y hy using hcV y hy)).trans_lt hc0

variable {F : E2 → E2} (hF : ∀ ξ ∈ Ds, ContDiffAt ℝ 1 F ξ) {K : ℝ} (hK : 0 < K)
  (hexp : ∀ ξ ∈ Ds, ∀ ξ' ∈ Ds, K * ‖ξ' - ξ‖ ≤ ‖F ξ' - F ξ‖) (hFb : Bornology.IsBounded (F '' Ds))
  {ι : Type*} [Finite ι] {a : ι → E2} {r : ι → ℝ} (ha : ∀ j, a j ≠ 0) {ξ₀ : E2}
  (hξ₀ : ξ₀ ∈ slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b') (hξ₀' : F ξ₀ ∈ halfPlanes a r)
include hδ hF hK hexp hFb ha hξ₀ hξ₀'

/-- Paper `cor:children-graphs`, the domain `V = Υ(U)`: it is simply connected, admissible and has no
slits. -/
theorem piece_props : IsSimplyConnected (T.piece ℓ.toStdGraph i z b b' F a r ξ₀) ∧
    Admissible (T.piece ℓ.toStdGraph i z b b' F a r ξ₀) ∧
    NoSlits (T.piece ℓ.toStdGraph i z b b' F a r ξ₀) := by
  have hD := h.gen.graph.admissible
  have hs := h.gen.graph.noSlits
  have hf := holeFree_of_isSimplyConnected h.gen.graph.simplyConnected
  by_cases hN : T.TypeN ℓ.toStdGraph P.δ t i z
  · have hN' := ((types h.const h.gen h.small₀ h.step).2 hN).1
    exact (transversal_hAt h.const h.gen hN' (hδ.trans (min_le_right _ _))).piece_good hD hs hf
      (fun x hx => hF x (hb.sub hx)) hK (fun x hx y hy => hexp x (hb.sub hx) y (hb.sub hy))
      (hFb.subset (image_mono hb.sub)) ha hξ₀ hξ₀' rfl
  · have hFT : T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z := by
      by_cases hcol : ∃ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t
      · exact .inr ⟨hcol, not_le.1 fun k => hN ⟨hcol, k⟩⟩
      · exact .inl fun ξ hξ hc => hcol ⟨ξ, hξ, hc⟩
    have e1 := hb.full hFT
    have hsub : ℓ.D ⊆ Ds := e1 ▸ hb.sub
    have k := (transversal_inner ℓ.D (e := EuclideanSpace.single 0 1) (by simp)).piece_good hD hs hf (b := ⊥) (b' := ⊤) (F := F)
      (by rw [slab_bot_top]; exact fun x hx => hF x (hsub hx)) hK
      (by rw [slab_bot_top]; exact fun x hx y hy => hexp x (hsub hx) y (hsub hy))
      (by rw [slab_bot_top]; exact hFb.subset (image_mono hsub)) ha (r := r) (x₀ := ξ₀)
      (by rw [slab_bot_top]; exact hξ₀.1) hξ₀' rfl
    rw [slab_bot_top] at k
    rw [piece, e1]
    exact k

end Piece

/-- **Paper `cor:children-graphs` (partial: the size condition `sup_U ‖𝐆_U - q_{G_U}‖ < δ`, which Paper
derives from the cutting rule, is the hypothesis `hsize`; and the pieces are described by the data
`b, b', F, Q` instead of by Paper `def:cutting-rule`, with `F` any map with the properties of `𝓕^u_G` in the
reference chart)**

Let `Z ≥ Z_♭ = T.Zflat c a b γ` and `δ ≤ T.δch c a b Z γ`, a positive threshold depending only on the
table, on the cone, on `Z` and `γ`. Let `ℓ` be a generalized standard pair, descendant of a ready
initial-standard pair `ℓ₀`, `t` an admissible step for `ℓ` and `D_* = Ds`. Let

* `D_{b,b'} = {b < h < b'} ⊂ D_*` be a block (`Table.IsBlock`),
* `F : D_* → ℝ²` be `𝒞¹`, with `K ‖ξ'-ξ‖ ≤ ‖F(ξ')-F(ξ)‖`, `K > 0`, and bounded image,
* `Q = halfPlanes a r` be an open convex set bounded by finitely many lines,
* `V` be the connected component of `D_{b,b'} ∩ F⁻¹(Q)` that contains `ξ₀`,
* `U = 𝓕^u_G(V)` and `G_U` be the paper's `U` and `G_1` in the chart based at `ξ₀`.

Then there is a graph `W_U = (U, G_U)`, with centre `q(t,ξ₀)` and rotation `R`, which belongs to the class
`Γ` of Paper `eq:sp_manif` (for the table `T`): `U` is open, `0 ∈ U`, `U` is admissible, simply connected and
without slits, `G_U ∈ 𝒞²(closure U)`, `G_U(0) = 0`, `∇G_U(0) = 0`, `‖B_{G_U}‖_{𝒞^γ(U)} ≤ Z`, and the leaf
`𝔾_U(U) = Φ_t(𝔾(V))` is monotone and satisfies `eq:SC`. (As a function on `ℝ²`, `W_U.G` is a `𝒞²`
extension of `G_1|_U` near `closure U`.) -/
theorem children_graphs {ℓ₀ : StdPair} {s : ℝ} (hP : T.IsConst P.toTableConst)
    (hZ : T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z)
    (hδ : P.δ ≤ T.δch P.toTableConst P.a P.b P.Z P.γ)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr₀ : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (hd : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsGenStdPairOf T ℓ)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z) (hD : T.IsStar ℓ.toStdGraph P.δ t i z Ds)
    {b b' : EReal} (hb : T.IsBlock ℓ.toStdGraph P.δ t i z Ds b b')
    {F : E2 → E2} (hF : ∀ ξ ∈ Ds, ContDiffAt ℝ 1 F ξ) {K : ℝ} (hK : 0 < K)
    (hexp : ∀ ξ ∈ Ds, ∀ ξ' ∈ Ds, K * ‖ξ' - ξ‖ ≤ ‖F ξ' - F ξ‖) (hFb : Bornology.IsBounded (F '' Ds))
    {ι : Type*} [Finite ι] {a : ι → E2} {r : ι → ℝ} (ha : ∀ j, a j ≠ 0) {ξ₀ : E2}
    (hξ₀ : ξ₀ ∈ slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b') (hξ₀' : F ξ₀ ∈ halfPlanes a r)
    {V : Set E2} (hV : V = T.piece ℓ.toStdGraph i z b b' F a r ξ₀)
    {R : E3 ≃ₗᵢ[ℝ] E3} (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₀)
    (hsize : ∃ δ' < P.δ, ∀ ξ ∈ V, ‖T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ₀‖ ≤ δ') :
    0 < T.δch P.toTableConst P.a P.b P.Z P.γ ∧
    (ξ₀ ∈ V ∧ IsSimplyConnected V ∧ Admissible V ∧ NoSlits V) ∧
    ∃ WU : StdGraph, WU.D = T.Fu ℓ.toStdGraph t R ξ₀ '' V ∧
      EqOn WU.G (T.imGraph ℓ.toStdGraph t R ξ₀ Ds).G WU.D ∧
      WU.center = T.imPos ℓ.toStdGraph t ξ₀ ∧ WU.rot = R ∧
      (∀ ξ ∈ V, WU.phase (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = T.flow t (ℓ.phase ξ)) ∧
      WU.leaf = T.flow t '' (ℓ.phase '' V) ∧ WU ∈ P.ΓOf T := by
  have h : T.StarStep P ℓ t i z Ds := ⟨hP, hℓ, hδ.trans (min_le_left _ _), hs, hD⟩
  have hgood := piece_props h hδ hb hF hK hexp hFb ha hξ₀ hξ₀'
  have hVs : V ⊆ slab ℓ.D (T.hAt ℓ.toStdGraph i z) b b' := hV ▸ piece_subset
  rw [← hV] at hgood
  have hVD : V ⊆ Ds := hVs.trans hb.sub
  have hξV : ξ₀ ∈ V := by rw [hV]; exact mem_connectedComponentIn ⟨hξ₀, hξ₀'⟩
  have hξD : ξ₀ ∈ Ds := hVD hξV
  have hneg := hb.negOn h hVs
  -- the domain
  obtain ⟨e, -, e1, e2, e3, e4, -⟩ :=
    (h.chartStep hξD hR).exists_diffeo (h.isCompact_closure hVD) (closure_mono hVD) hneg
  have hU := good_image hgood.1 hgood.2.1 hgood.2.2 e1 e2 e3
  rw [(e4.mono hVD).image_eq] at hU
  -- the function
  obtain ⟨G₂, g1, g2⟩ := (h.chartStep hξD hR).exists_C2_ext hVD hneg
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = T.imGraph ℓ.toStdGraph t R ξ₀ Ds := ⟨_, rfl⟩
  obtain ⟨WU, hWU⟩ : ∃ WU : StdGraph, WU = { W₁ with D := T.Fu ℓ.toStdGraph t R ξ₀ '' V, G := G₂ } :=
    ⟨_, rfl⟩
  have eD : WU.D = T.Fu ℓ.toStdGraph t R ξ₀ '' V := by rw [hWU]
  have eG : WU.G = G₂ := by rw [hWU]
  have ec : WU.center = W₁.center := by rw [hWU]
  have er : WU.rot = W₁.rot := by rw [hWU]
  have hUo : IsOpen WU.D := eD ▸ hU.2.1.isOpen
  have hUsub : WU.D ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' Ds := eD ▸ image_mono hVD
  have hev : ∀ ζ ∈ WU.D, WU.G =ᶠ[𝓝 ζ] W₁.G := fun ζ hζ => by
    filter_upwards [hUo.mem_nhds hζ] with y hy
    rw [eG, hW₁]; exact g1 (eD ▸ hy)
  have hph : ∀ ξ ∈ V, WU.phase (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = T.flow t (ℓ.phase ξ) := fun ξ hξ => by
    have hζ : T.Fu ℓ.toStdGraph t R ξ₀ ξ ∈ WU.D := eD ▸ ⟨ξ, hξ, rfl⟩
    have k : WU.phase (T.Fu ℓ.toStdGraph t R ξ₀ ξ) = W₁.phase (T.Fu ℓ.toStdGraph t R ξ₀ ξ) :=
      Prod.ext (StdGraph.pos_congr (hev _ hζ) ec er) (StdGraph.vel_congr (hev _ hζ) er)
    rw [k, hW₁, h.imGraph_phase hξD hR (hUsub hζ), h.Ups_Fu hξD hR (hVD hξ)]
  have hleaf : WU.leaf = T.flow t '' (ℓ.phase '' V) := by
    rw [StdGraph.leaf, eD, image_image, image_image]
    exact image_congr hph
  have h0 : (0 : E2) ∈ WU.D := by rw [eD]; exact ⟨ξ₀, hξV, Fu_base ..⟩
  have hgr := image_graph h hξD hR hW₁ rfl rfl
  have ecc : W₁.center = T.imPos ℓ.toStdGraph t ξ₀ := by rw [hW₁]; rfl
  have hdist : ∃ δ' < P.δ, ∀ ζ ∈ WU.D, ‖WU.pos ζ - WU.center‖ ≤ δ' := by
    obtain ⟨δ', k1, k2⟩ := hsize
    refine ⟨δ', k1, fun ζ hζ => ?_⟩
    rw [eD] at hζ
    obtain ⟨ξ, hξ, rfl⟩ := hζ
    rw [show WU.pos _ = T.imPos ℓ.toStdGraph t ξ from congrArg Prod.fst (hph ξ hξ), ec, ecc]
    exact k2 ξ hξ
  have hhol : WU.holderNorm P.γ WU.B ≤ ENNReal.ofReal P.Z := by
    have k := ((h.chartStep hξD hR).graph_regularity hZ hUsub (W₁ := { W₁ with D := WU.D }) (by rw [hW₁])
      (fun ζ hζ => by
        obtain ⟨δ', k1, k2⟩ := hdist
        have := k2 ζ hζ
        rw [StdGraph.pos_congr (hev ζ hζ) ec er, ec] at this
        exact this.trans_lt k1)).2
    rw [StdGraph.holderNorm_le_iff P.Z_pos.le] at k ⊢
    obtain ⟨A, H, k1, k2, k3, k4, k5⟩ := k
    refine ⟨A, H, k1, k2, k3, fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
    · rw [StdGraph.B_congr (hev ζ hζ) er]; exact k4 ζ hζ
    · rw [StdGraph.B_congr (hev ζ hζ) er, StdGraph.B_congr (hev ζ' hζ') er,
        StdGraph.pos_congr (hev ζ hζ) ec er, StdGraph.pos_congr (hev ζ' hζ') ec er]
      exact k5 ζ hζ ζ' hζ'
  have hchild : T.IsChild P ℓ t { toStdGraph := WU, ρ := fun _ => 0 } := by
    refine ⟨hℓ, fun ζ hζ => ?_, i, z, Ds, hs, hD, ?_⟩
    · show ContDiffAt ℝ 2 WU.G ζ
      rw [eG]
      exact g2 ζ (subset_closure (eD ▸ hζ))
    · show WU.leaf ⊆ _
      rw [hleaf]
      exact image_mono (image_mono hVD)
  refine ⟨T.δch_pos P.a_pos P.b_pos P.Z_pos.le, ⟨hξV, hgood⟩, WU, eD, ?_, ec.trans ecc,
    by rw [er, hW₁]; rfl, hph, hleaf, ?_, ?_⟩
  · rw [eD, eG]; exact g1
  · exact
      { admissible := eD ▸ hU.2.1
        simplyConnected := eD ▸ hU.1
        noSlits := eD ▸ hU.2.2
        zero_mem := h0
        contDiff := fun ζ hζ => by rw [eG]; exact g2 ζ (eD ▸ hζ)
        G_zero := (hev 0 h0).self_of_nhds.trans hgr.2.2.2.1.2.2.1
        grad_zero := (StdGraph.gradient_congr (hev 0 h0)).trans hgr.2.2.2.1.2.2.2
        dist_lt' := hdist
        holder_B := hhol
        cone := (history hP h.small₀ h₀ hr₀ (hd.child hchild)).2 }
  · intro ζ hζ
    rw [StdGraph.pos_congr (hev ζ hζ) ec er, hW₁]
    exact h.imGraph_inConfig ζ (hUsub hζ)

/-! ## The data of Paper `def:cutting-rule` -/

section Data

/-- In time `t` the points move at most by `t`. -/
lemma StarStep.norm_imPos_sub_le (h : T.StarStep P ℓ t i z Ds) {ξ : E2} (hξ : ξ ∈ Ds) :
    ‖T.imPos ℓ.toStdGraph t ξ - ℓ.pos ξ‖ ≤ t := by
  have ht := h.t_nonneg
  by_cases hcb : ∃ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t
  · have hc := h.colPt_all hcb ξ hξ
    obtain ⟨H, h1, -, -, h2⟩ := hc.hit
    have hp : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
    have hτ : 0 ≤ H.τ := by rw [h1]; linarith [hc.le_tau, P.τmin_pos]
    have hs : 0 ≤ t - H.τ := by rw [h1]; linarith [hc.le_s, P.τmin_pos]
    have e1 : T.imPos ℓ.toStdGraph t ξ - ℓ.pos ξ =
        H.τ • (ℓ.phase ξ).2 + (t - H.τ) • H.pout := by
      rw [imPos, h2, Hit.state, Hit.point, show ℓ.pos ξ = (ℓ.phase ξ).1 from rfl]
      simp only [add_assoc, add_sub_cancel_left]
    rw [e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, hp, H.norm_pout (T.radius_pos i) hp, Real.norm_of_nonneg hτ,
      Real.norm_of_nonneg hs]
    ring
  · have k : T.flow t (ℓ.phase ξ) = flow0 t (ℓ.phase ξ) := flow_eq_flow0 fun hc => hcb ⟨ξ, hξ, hc⟩
    have e1 : T.imPos ℓ.toStdGraph t ξ - ℓ.pos ξ = t • ℓ.vel ξ := by
      rw [imPos, k]; exact add_sub_cancel_left _ _
    rw [e1, norm_smul, ℓ.norm_vel ξ, mul_one, Real.norm_of_nonneg ht]

/-- `𝓕^u_G(D_*)` is bounded, in the chart based at any point `ξ₁`, with any rotation. -/
lemma StarStep.isBounded_Fu (h : T.StarStep P ℓ t i z Ds) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ₁ : E2) :
    Bornology.IsBounded (T.Fu ℓ.toStdGraph t R ξ₁ '' Ds) := by
  refine isBounded_iff_forall_norm_le.2
    ⟨t + 2 * P.δ + ‖ℓ.pos 0 - T.imPos ℓ.toStdGraph t ξ₁‖, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have h1 := h.norm_imPos_sub_le hξ
  have h2 := (h.gen.graph.norm_pos_sub_lt (h.subset hξ) h.gen.graph.zero_mem).le
  have e : T.imPos ℓ.toStdGraph t ξ - T.imPos ℓ.toStdGraph t ξ₁ =
      (T.imPos ℓ.toStdGraph t ξ - ℓ.pos ξ) + (ℓ.pos ξ - ℓ.pos 0) +
        (ℓ.pos 0 - T.imPos ℓ.toStdGraph t ξ₁) := by abel
  refine (norm_projE_le _).trans ?_
  rw [R.symm.norm_map, e]
  exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add h1 h2)) _)

/-- The map `F = 𝓕^u_G`, in the chart based at a point `ξ₁ ∈ D_*`, satisfies the hypotheses of
`Table.children_graphs`, with `K = ν⁻¹`. -/
lemma StarStep.Fu_props (h : T.StarStep P ℓ t i z Ds) {R : E3 ≃ₗᵢ[ℝ] E3} {ξ₁ : E2} (hξ₁ : ξ₁ ∈ Ds)
    (hR : R e3 = T.imVel ℓ.toStdGraph t ξ₁) :
    (∀ ξ ∈ Ds, ContDiffAt ℝ 1 (T.Fu ℓ.toStdGraph t R ξ₁) ξ) ∧ 0 < (P.νe P.a)⁻¹ ∧
    (∀ ξ ∈ Ds, ∀ ξ' ∈ Ds, (P.νe P.a)⁻¹ * ‖ξ' - ξ‖ ≤
      ‖T.Fu ℓ.toStdGraph t R ξ₁ ξ' - T.Fu ℓ.toStdGraph t R ξ₁ ξ‖) ∧
    Bornology.IsBounded (T.Fu ℓ.toStdGraph t R ξ₁ '' Ds) :=
  ⟨fun _ hξ => h.contDiffAt_Fu hξ, inv_pos.2 (P.νe_pos P.a_pos),
    fun _ hξ _ hξ' => h.expansion_bound hξ₁ hR hξ hξ', h.isBounded_Fu R ξ₁⟩

variable {W : StdGraph} {ξ : E2}

/-- `c < cos φ` if and only if `h < -(κ⁻¹c)²`, for `c ≥ 0`. -/
lemma lt_cosAt_iff {c : ℝ} (hc : 0 ≤ c) :
    c < T.cosAt W i z ξ ↔ T.hAt W i z ξ < -(T.radius i * c) ^ 2 := by
  have hr := T.radius_pos i
  rw [cosAt, tanCos, hAt, lt_inv_mul_iff₀ hr, Real.lt_sqrt (by positivity)]
  constructor <;> intro k <;> linarith

/-- `cos φ < c` if and only if `h > -(κ⁻¹c)²`, for `c > 0`. -/
lemma cosAt_lt_iff {c : ℝ} (hc : 0 < c) :
    T.cosAt W i z ξ < c ↔ -(T.radius i * c) ^ 2 < T.hAt W i z ξ := by
  have hr := T.radius_pos i
  rw [cosAt, tanCos, hAt, inv_mul_lt_iff₀ hr, Real.sqrt_lt' (by positivity)]
  constructor <;> intro k <;> linarith

/-- The points between two consecutive cuts `cos φ = c'`, `cos φ = c`, `0 < c' < c`, of `D_c` form the
set `D_{b,b'}` with `b = -(κ⁻¹c)²`, `b' = -(κ⁻¹c')² < 0`. -/
lemma slab_cos_eq {c c' : ℝ} (hc' : 0 < c') (hc : 0 < c) :
    slab W.D (T.hAt W i z) ((-(T.radius i * c) ^ 2 : ℝ) : EReal) ((-(T.radius i * c') ^ 2 : ℝ) : EReal) =
      {ξ ∈ T.Dc W i z | c' < T.cosAt W i z ξ ∧ T.cosAt W i z ξ < c} := by
  ext ξ
  simp only [slab, Dc, mem_ofPred_eq, EReal.coe_lt_coe_iff, lt_cosAt_iff hc'.le, cosAt_lt_iff hc]
  have : 0 < (T.radius i * c') ^ 2 := by have := T.radius_pos i; positivity
  exact ⟨fun k => ⟨⟨k.1, by linarith [k.2.2]⟩, k.2.2, k.2.1⟩, fun k => ⟨k.1.1, k.2.2, k.2.1⟩⟩

/-- The points beyond the first cut: `{cos φ > c'} = D_{-∞,b'}` with `b' = -(κ⁻¹c')² < 0`. -/
lemma slab_cos_eq_bot {c' : ℝ} (hc' : 0 < c') :
    slab W.D (T.hAt W i z) ⊥ ((-(T.radius i * c') ^ 2 : ℝ) : EReal) =
      {ξ ∈ T.Dc W i z | c' < T.cosAt W i z ξ} := by
  ext ξ
  simp only [slab, Dc, mem_ofPred_eq, EReal.coe_lt_coe_iff, lt_cosAt_iff hc'.le, EReal.bot_lt_coe,
    true_and]
  have : 0 < (T.radius i * c') ^ 2 := by have := T.radius_pos i; positivity
  exact ⟨fun k => ⟨⟨k.1, by linarith [k.2]⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩

/-- In a step of type N, `D_* = D_c`, each `D_{b,b'}` with `b' < 0` is a block. -/
lemma isBlock_Dc {δ : ℝ} (hN : T.TypeN W δ t i z) {b b' : EReal} (hb' : b' < 0) :
    T.IsBlock W δ t i z (T.Dc W i z) b b' where
  sub := fun ξ hξ => ⟨hξ.1, by exact_mod_cast hξ.2.2.trans hb'⟩
  full := fun k => by have := T.types_cases W δ t i z; tauto
  neg := fun _ _ => hb'

/-- In a step of type N, `D_* = D_f = D_{0,∞}` is a block. -/
lemma isBlock_Dm (h : T.StarStep P ℓ t i z (T.Dm ℓ.toStdGraph i z))
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) :
    T.IsBlock ℓ.toStdGraph P.δ t i z (T.Dm ℓ.toStdGraph i z) 0 ⊤ where
  sub := fun ξ hξ => ⟨hξ.1, by exact_mod_cast hξ.2.1⟩
  full := fun k => by have := T.types_cases ℓ.toStdGraph P.δ t i z; tauto
  neg := fun _ hcb => by
    obtain ⟨ξ, hξ, hc⟩ := hcb
    have h1 : ξ ∈ {ξ ∈ ℓ.D | T.ColBy (ℓ.phase ξ) t} := ⟨hξ.1, hc⟩
    rw [← (one_obstacle_b h.const h.gen h.small₀ h.step ⟨ξ, hξ.1, hc⟩).1] at h1
    exact absurd hξ.2 (not_lt.2 h1.2.le)

/-- In a step of type F or T, `D_* = D = D_{-∞,∞}` is a block. -/
lemma isBlock_univ {δ : ℝ} (hFT : T.TypeF W t ∨ T.TypeT W δ t i z) :
    T.IsBlock W δ t i z W.D ⊥ ⊤ where
  sub := slab_subset
  full := fun _ => slab_bot_top _ _
  neg := fun hN => by have := T.types_cases W δ t i z; tauto

end Data

end Table

end Billiard3D
