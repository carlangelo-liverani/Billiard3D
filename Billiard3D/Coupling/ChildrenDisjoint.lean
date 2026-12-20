module

public import Billiard3D.Coupling.FlatPairs
public import Billiard3D.WStep.WStep

/-!
# The map `𝓕_♭` is injective, and the children of a pair are disjoint

The points of `ℓ^♭` are `Φ_{s_♭}(w)`, with `w` a state just after a collision. On such points `𝓕_♭`
is injective. The leaves of the pairs of the family `Φ_t ℓ` of Paper `def:cutting-rule` are disjoint.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair}

lemma Adm.hasCol (hT : T.Adm P) {w : E3 × E3} (hw : w ∈ T.MPos) : T.HasCol w :=
  (hT.const.flight w (M_subset_Omega (MPos_subset_M hw))).1

lemma Adm.le_tau1 (hT : T.Adm P) {w : E3 × E3} (hw : w ∈ T.MPos) : P.τmin ≤ T.tau1 w :=
  hT.const.sep.le_tau1 (MPos_subset_M hw) (hT.hasCol hw)

lemma Adm.iterate_F_mem (hT : T.Adm P) {w : E3 × E3} (hw : w ∈ T.MPos) (k : ℕ) :
    T.F^[k] w ∈ T.MPos := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact F_mem_MPos (MPos_subset_M ih) (hT.hasCol ih)

lemma _root_.Billiard3D.TableConst.four_sf (c : TableConst) : c.τmin = 4 * c.sf := by
  unfold TableConst.sf; ring

lemma Adm.not_colBy (hT : T.Adm P) {w : E3 × E3} (hw : w ∈ T.MPos) {u : ℝ} (hu : u < P.τmin) :
    ¬ T.ColBy w u := hT.const.sep.not_colBy (MPos_subset_M hw) hu

/-- `𝓕_♭^k ∘ Φ_{s_♭} = Φ_{s_♭} ∘ 𝓕^k`. -/
lemma Adm.iterate_Fb (hT : T.Adm P) {w : E3 × E3} (hw : w ∈ T.MPos) (k : ℕ) :
    (T.Fb P.sf)^[k] (flow0 P.sf w) = flow0 P.sf (T.F^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := hT.iterate_F_mem hw k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hT.const.sep.Fb_flow0 P.sf_pos.le P.sf_lt_τmin (MPos_subset_M h) (hT.hasCol h)

lemma flow0_inj {u : ℝ} {x y : E3 × E3} (h : flow0 u x = flow0 u y) : x = y := by
  have h2 : x.2 = y.2 := (Prod.ext_iff.1 h).2
  have h1 : x.1 + u • x.2 = y.1 + u • y.2 := (Prod.ext_iff.1 h).1
  rw [h2] at h1
  exact Prod.ext (add_right_cancel h1) h2

lemma Adm.F_inj (hT : T.Adm P) {w w' : E3 × E3} (hw : w ∈ T.MPos) (hw' : w' ∈ T.MPos)
    (h : T.F w = T.F w') : w = w' := by
  have h1 := (F_star_F hw (hT.hasCol hw)).2.2
  have h2 := (F_star_F hw' (hT.hasCol hw')).2.2
  rw [h, h2] at h1
  rw [← star_star (MPos_subset_M hw), ← h1, star_star (MPos_subset_M hw')]

/-- `𝓕_♭` is injective on the points whose last contact is a collision. -/
lemma Adm.iterate_Fb_inj (hT : T.Adm P) {w w' : E3 × E3} (hw : w ∈ T.MPos) (hw' : w' ∈ T.MPos)
    {k : ℕ} (h : (T.Fb P.sf)^[k] (flow0 P.sf w) = (T.Fb P.sf)^[k] (flow0 P.sf w')) : w = w' := by
  rw [hT.iterate_Fb hw, hT.iterate_Fb hw'] at h
  have h := flow0_inj h
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    have h := hT.F_inj (hT.iterate_F_mem hw k) (hT.iterate_F_mem hw' k) h
    exact ih (by rw [h]) h

/-- The point of `Σ_♭` of a point of the leaf. -/
lemma HasPast.base {ℓ : StdPair} (h : T.HasPast P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D) :
    ∃ w ∈ T.MPos, T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf w ∧
      ℓ.phase ξ = flow0 (T.back (ℓ.phase ξ)) w ∧ ¬ T.ColBy w (T.back (ℓ.phase ξ)) ∧
      P.sf ≤ T.back (ℓ.phase ξ) := by
  obtain ⟨w, Θ, hw⟩ := h.past ξ hξ
  exact ⟨w, hw.mem, (hw.flat P.sf_pos).1, hw.eq, hw.free, hw.le⟩

/-- `𝓕_♭^k` is injective on the points of the pairs. -/
lemma IsPair.eq_of_iterate₂ (hT : T.Adm P) (h : T.IsPair P ℓ) (h' : T.IsPair P ℓ') {ξ ξ' : E2}
    (hξ : ξ ∈ ℓ.D) (hξ' : ξ' ∈ ℓ'.D) {k : ℕ} (he : (T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ) =
      (T.Fb P.sf)^[k] (T.xf P.sf ℓ'.toStdGraph ξ')) :
    T.xf P.sf ℓ.toStdGraph ξ = T.xf P.sf ℓ'.toStdGraph ξ' := by
  obtain ⟨w, hw, e, -⟩ := (h.hasPast hT).base hξ
  obtain ⟨w', hw', e', -⟩ := (h'.hasPast hT).base hξ'
  rw [e, e'] at he ⊢
  rw [hT.iterate_Fb_inj hw hw' he]

/-- The chart `ξ ↦ π_♭(𝔾(ξ))` is injective. -/
lemma IsPair.eq_of_xf_eq (_hT : T.Adm P) (h : T.IsPair P ℓ) {ξ ζ : E2} (hξ : ξ ∈ ℓ.D)
    (hζ : ζ ∈ ℓ.D) (he : T.xf P.sf ℓ.toStdGraph ξ = T.xf P.sf ℓ.toStdGraph ζ) : ξ = ζ := by
  have k := (h.std.isGen.graph.C2bound P.a_pos hξ hζ).1.1
  have hK := StdGraph.two_le_Cab P.a P.b
  have e : ℓ.vel ξ = ℓ.vel ζ := congrArg Prod.snd he
  rw [e, sub_self, norm_zero, inv_mul_le_iff₀ (by linarith), mul_zero] at k
  exact sub_eq_zero.1 (norm_le_zero_iff.1 k)

variable (T) in
/-- The pairs of the family have disjoint images on `Σ_♭`. -/
def DisjFlat (P : Params) (𝒢 : Coll) : Prop := ∀ j j', j ≠ j' → ∀ ξ ∈ (𝒢.pair j).D,
  ∀ ζ ∈ (𝒢.pair j').D, T.xf P.sf (𝒢.pair j).toStdGraph ξ ≠ T.xf P.sf (𝒢.pair j').toStdGraph ζ

lemma StarStep.disjoint_image {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds A B : Set E2}
    (h : T.StarStep P ℓ t i z Ds) (hA : A ⊆ Ds) (hB : B ⊆ ℓ.D) (hd : Disjoint A B) :
    Disjoint (T.flow t '' (ℓ.phase '' A)) (T.flow t '' (ℓ.phase '' B)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ ⟨_, ⟨ζ, hζ, rfl⟩, e⟩
  obtain rfl := h.eq_of_flow_eq (hA hξ) (hB hζ) e
  exact disjoint_left.1 hd hξ hζ

/-- The sets `Υ(U)` of two different components are disjoint. -/
lemma Ups_disjoint {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2} {ξ₀ : E2}
    {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)} (h : T.RefStep P ℓ t i z Ds ξ₀ R)
    (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b) (hS : T.IsPieces P ℓ t i z Ds ξ₀ R 𝒟 𝒮)
    {U U' : components 𝒮} (hne : U ≠ U') :
    Disjoint (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U') := by
  have hc := (pieces_cutting h hδ hS).2
  refine disjoint_left.2 ?_
  rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', e⟩
  have h1 := hc.1.subset U U.2 hζ
  have h2 := hc.1.subset U' U'.2 hζ'
  have e1 : ζ' = ζ := by rw [← StarStep.Fu_Ups h1, ← StarStep.Fu_Ups h2, e]
  subst e1
  exact disjoint_left.1 (hc.1.disjoint U.2 U'.2 fun e => hne (Subtype.ext e)) hζ hζ'

/-- The leaves of the pairs of `Φ_t ℓ` are disjoint. -/
theorem IsImageFamily.disjoint {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} {𝒟 : T.CutData P} {𝒢 : Coll}
    (h : T.IsImageFamily P ℓ t i z 𝒟 𝒢) (j j' : 𝒢.ι) (hne : j ≠ j') :
    Disjoint (𝒢.pair j).leaf (𝒢.pair j').leaf := by
  obtain ⟨-, -, -, ⟨-, ξ₀, R, 𝒮c, 𝒮m, h1, h2, hδ, hSc, hSm, chc, chm, f, f1, rfl⟩ |
    ⟨-, ξ₀, R, 𝒮, h1, hδ, hS, ch, f, f1, rfl⟩⟩ := h
  · have hcm : Disjoint (T.Dc ℓ.toStdGraph i z) (T.Dm ℓ.toStdGraph i z) :=
      disjoint_left.2 fun x h1 h2 => lt_asymm h1.2 h2.2
    have e1 : ∀ U, (f ⟨true, U⟩).leaf = T.flow t '' (ℓ.phase '' _) := fun U =>
      ((f1 ⟨true, U⟩).leaf_eq (sideColl_props h1 hδ hSc chc U rfl).2.1.1).trans
        (sideColl_props h1 hδ hSc chc U rfl).2.2.2.1.1
    have e2 : ∀ U, (f ⟨false, U⟩).leaf = T.flow t '' (ℓ.phase '' _) := fun U =>
      ((f1 ⟨false, U⟩).leaf_eq (sideColl_props h2 hδ hSm chm U rfl).2.1.1).trans
        (sideColl_props h2 hδ hSm chm U rfl).2.2.2.1.1
    have s1 := fun U => (Ups_component h1 hδ hSc U).2.1
    have s2 := fun U => (Ups_component h2 hδ hSm U).2.1
    obtain ⟨_ | _, U⟩ := j <;> obtain ⟨_ | _, U'⟩ := j'
    · change Disjoint (f ⟨false, U⟩).leaf (f ⟨false, U'⟩).leaf
      rw [e2, e2]
      exact h2.st.disjoint_image (s2 U) ((s2 U').trans h2.st.subset)
        (Ups_disjoint h2 hδ hSm fun e => hne (by rw [e]))
    · change Disjoint (f ⟨false, U⟩).leaf (f ⟨true, U'⟩).leaf
      rw [e1, e2]
      exact h2.st.disjoint_image (s2 U) ((s1 U').trans h1.st.subset)
        (hcm.symm.mono (s2 U) (s1 U'))
    · change Disjoint (f ⟨true, U⟩).leaf (f ⟨false, U'⟩).leaf
      rw [e1, e2]
      exact h1.st.disjoint_image (s1 U) ((s2 U').trans h2.st.subset) (hcm.mono (s1 U) (s2 U'))
    · change Disjoint (f ⟨true, U⟩).leaf (f ⟨true, U'⟩).leaf
      rw [e1, e1]
      exact h1.st.disjoint_image (s1 U) ((s1 U').trans h1.st.subset)
        (Ups_disjoint h1 hδ hSc fun e => hne (by rw [e]))
  · have e1 : ∀ U, (f U).leaf = T.flow t '' (ℓ.phase '' _) := fun U =>
      ((f1 U).leaf_eq (sideColl_props h1 hδ hS ch U rfl).2.1.1).trans
        (sideColl_props h1 hδ hS ch U rfl).2.2.2.1.1
    have s1 := fun U => (Ups_component h1 hδ hS U).2.1
    have key : ∀ U U' : (sideColl h1 hδ hS ch).ι, U ≠ U' → Disjoint (f U).leaf (f U').leaf :=
        fun U U' hn => by
      rw [e1, e1]
      exact h1.st.disjoint_image (s1 U) (s1 U') (Ups_disjoint h1 hδ hS hn)
    exact key j j' hne

end Table

end Billiard3D
