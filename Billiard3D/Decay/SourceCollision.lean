module

public import Billiard3D.Coupling.Counts
public import Billiard3D.Decay.CapGraph

/-!
# The first collision of the descendants of an initial-standard pair (proof of Paper `lem:sources`)

* `Table.IsPre`: a standard pair that descends from a ready initial-standard pair; its points may
  have no collision after the starting time of the ancestor, and its front may be focused in the
past.
* `Table.first_collision`: the descendants produced by the step of the first collision are a family
  of pairs, with the measure `(𝓕_♭)_* μ^♭`, and going back the distances do not increase.
* `exists_counts`: Paper `lem:counts`, together with the bound of `W` for this first collision.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {t : ℝ} {ξ ζ : E2} {x : E3 × E3}

/-- A standard pair that descends from a ready initial-standard pair. -/
structure IsPre (T : Table) (P : Params) (ℓ : StdPair) : Prop where
  std : P.IsStdPairOf T ℓ
  desc : ∃ ℓ₀ s, P.IsInitialPairOf T ℓ₀ ∧ T.IsReady P.toTableConst ℓ₀.toStdGraph ∧
    T.Descends P ℓ₀ s ℓ

lemma IsPair.isPre (h : T.IsPair P ℓ) : T.IsPre P ℓ :=
  ⟨h.std, let ⟨ℓ₀, s, h1, h2, h3, _⟩ := h.desc; ⟨ℓ₀, s, h1, h2, h3⟩⟩

lemma IsPre.ready (hT : T.Adm P) (h : T.IsPre P ℓ) : T.IsReady P.toTableConst ℓ.toStdGraph := by
  obtain ⟨ℓ₀, s, -, hr, hd⟩ := h.desc
  cases hd with
  | refl => exact hr
  | child _ hc =>
    obtain ⟨i, z, Ds, hs, hD, hl⟩ := hc.sub
    have hsub := (hD.dichotomy hT.const hc.gen hT.small hs).1
    exact IsStep.isReady hc.gen ⟨i, z, hs⟩ (hl.trans (image_mono (image_mono hsub)))

lemma IsPre.child (h : T.IsPre P ℓ) (hc : T.IsChild P ℓ t ℓ') (hs : P.IsStdPairOf T ℓ') :
    T.IsPre P ℓ' :=
  ⟨hs, let ⟨ℓ₀, s, h1, h2, h3⟩ := h.desc; ⟨ℓ₀, s + t, h1, h2, h3.child hc⟩⟩

/-- If the points collide in the step, the child is a pair. -/
lemma IsPre.child_col (hT : T.Adm P) (h : T.IsPre P ℓ) (hc : T.IsChild P ℓ t ℓ')
    (hs : P.IsStdPairOf T ℓ')
    (hcol : ∀ ζ ∈ ℓ'.D, ∀ ξ ∈ ℓ.D, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) → T.ColBy (ℓ.phase ξ) t) :
    T.IsPair P ℓ' := by
  obtain ⟨ℓ₀, s, h1, h2, h3⟩ := h.desc
  have ht : 0 ≤ t := P.sf_pos.le.trans hc.step_pos
  refine ⟨hs, ℓ₀, s + t, h1, h2, h3.child hc, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  obtain ⟨ξ, hξ, e⟩ := hc.origin hT hζ
  have hcb := hcol ζ hζ ξ hξ e
  -- the points of `ℓ` come from those of `ℓ₀`
  have key : ∀ {s : ℝ} {ℓ : StdPair}, T.Descends P ℓ₀ s ℓ → ∀ ξ ∈ ℓ.D, ∃ η ∈ ℓ₀.D,
      ℓ.phase ξ = T.flow s (ℓ₀.phase η) := by
    intro s ℓ hd
    induction hd with
    | refl => exact fun ξ hξ => ⟨ξ, hξ, (flow_zero _).symm⟩
    | child hd' hc' ih =>
      intro ξ hξ
      obtain ⟨ξ₁, k1, k2⟩ := hc'.origin hT hξ
      obtain ⟨η, k3, k4⟩ := ih ξ₁ k1
      exact ⟨η, k3, by rw [k2, k4, flow_add_const hT.const (x := ℓ₀.phase η) (ℓ₀.norm_vel η)
        hd'.nonneg (P.sf_pos.le.trans hc'.step_pos)]⟩
  obtain ⟨η, hη, e'⟩ := key h3 ξ hξ
  have e2 : T.flow (s + t) (ℓ₀.phase η) = T.flow t (T.flow s (ℓ₀.phase η)) :=
    flow_add_const hT.const (x := ℓ₀.phase η) (ℓ₀.norm_vel η) h3.nonneg ht
  refine ⟨ℓ₀.phase η, ℓ₀.mem_leaf hη, ?_, by rw [e2, ← e', ← e]⟩
  by_contra hno
  have hno' : ¬ T.ColBy (ℓ₀.phase η) s := fun k => hno (k.mono (by linarith))
  rw [e', flow_eq_flow0 hno'] at hcb
  obtain ⟨⟨r, i, z, hr⟩, hle⟩ := hcb
  obtain ⟨j, v, hk⟩ := isCol_tau1 ⟨r, i, z, hr⟩
  have h0 := h3.nonneg
  rw [isCol_flow0 h0 hk.1] at hk
  have := not_colBy_iff.1 hno j v _ hk
  linarith

/-! ## The last collision -/

/-- A point that is neither at a collision nor had one in the last `s_♭` was, a time `u ≥ s_♭`
before, just after a collision. -/
lemma exists_pastAt (hT : T.Adm P) (hx : x ∈ T.Omega) (hn : ¬ T.ColNow x)
    (hr : ∀ i z r, T.IsCol (x.1, -x.2) i z r → P.sf ≤ r) :
    ∃ w u, T.PastAt x (Uop u 0) P.sf w u 0 := by
  have htan : ∀ i z, ‖x.1 - T.ctr i z‖ = T.radius i → ⟪x.2, x.1 - T.ctr i z⟫ = 0 :=
    fun i z h => not_not.1 fun h0 => hn ⟨i, z, h, h0⟩
  have hxr : (x.1, -x.2) ∈ T.Omega := ⟨hx.1, by simpa using hx.2.1, fun i z h => by
    have := htan i z h
    simp only [inner_neg_left, this, neg_zero, le_refl]⟩
  have hc := (hT.const.flight _ hxr).1
  obtain ⟨u, hu⟩ : ∃ u, u = T.tau1 (x.1, -x.2) := ⟨_, rfl⟩
  obtain ⟨i, z, hk⟩ := isCol_tau1 hc
  rw [← hu] at hk
  have hle := hr i z u hk
  obtain ⟨k0, k1, k2⟩ := hk
  simp only at k1 k2
  have e1 : x.1 + u • -x.2 = x.1 - u • x.2 := by module
  rw [e1] at k1 k2
  refine ⟨(x.1 - u • x.2, x.2), u, ⟨hx.2.1, i, z, k1, ?_⟩, hle, ?_, ?_, by simp, by simp, by simp,
    rfl⟩
  · rw [inner_neg_left] at k2
    exact neg_lt_zero.1 k2
  · rw [not_colBy_iff]
    intro j v r hr'
    by_contra hlt
    push Not at hlt
    obtain ⟨m0, m1, m2⟩ := hr'
    simp only at m1 m2
    have e2 : x.1 - u • x.2 + r • x.2 = x.1 + (u - r) • -x.2 := by module
    rw [e2] at m1 m2
    rcases eq_or_lt_of_le hlt with rfl | hlt
    · rw [sub_self, zero_smul, add_zero] at m1 m2
      exact hn ⟨j, v, m1, m2.ne⟩
    · have := contact_tangent (u := u - r) hxr (by linarith)
        (fun h => by have := h.2; rw [← hu] at this; linarith) m1
      simp only [inner_neg_left] at this
      linarith
  · refine Prod.ext ?_ rfl
    simp [flow0]

lemma IsPre.mem_Omega (hT : T.Adm P) (h : T.IsPre P ℓ) (hξ : ξ ∈ ℓ.D) : ℓ.phase ξ ∈ T.Omega :=
  h.std.isGen.mem_Omega (h.ready hT).not_colNow hξ

lemma IsPre.past (hT : T.Adm P) (h : T.IsPre P ℓ) (hξ : ξ ∈ ℓ.D) :
    ∃ w u, T.PastAt (ℓ.phase ξ) (Uop u 0) P.sf w u 0 :=
  exists_pastAt hT (h.mem_Omega hT hξ) ((h.ready hT).not_colNow ξ hξ) ((h.ready hT).past ξ hξ)

lemma IsPre.xf_mem (hT : T.Adm P) (h : T.IsPre P ℓ) (hξ : ξ ∈ ℓ.D) :
    T.xf P.sf ℓ.toStdGraph ξ ∈ T.Sigma P.sf := by
  obtain ⟨w, u, hw⟩ := h.past hT hξ
  have hM := MPos_subset_M hw.mem
  rw [show T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf w from hw.piFlat_eq P.sf_pos]
  exact ⟨w, hM, hT.const.sep.flow_eq P.sf_lt_τmin hM⟩

/-- A step, on the section `Σ_♭`. -/
theorem IsPre.flat_child (hT : T.Adm P) (h : T.IsPre P ℓ) (hc : T.IsChild P ℓ t ℓ')
    (hξ : ξ ∈ ℓ.D) (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) :
    (¬ T.ColBy (ℓ.phase ξ) t → T.xf P.sf ℓ'.toStdGraph ζ = T.xf P.sf ℓ.toStdGraph ξ) ∧
    (T.ColBy (ℓ.phase ξ) t →
      T.xf P.sf ℓ'.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) := by
  have hs0 := P.sf_pos
  have hτ := P.τmin_pos
  have ht : 0 ≤ t := hs0.le.trans hc.step_pos
  obtain ⟨w, u, hw⟩ := h.past hT hξ
  have hu := hs0.le.trans hw.le
  have f1 : T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf w := hw.piFlat_eq hs0
  constructor
  · intro hno
    have g1 := (hw.free_flight hs0.le ht hno).piFlat_eq hs0
    rw [← flow_eq_flow0 hno, ← he] at g1
    exact g1.trans f1.symm
  · intro hcb
    obtain ⟨i, z, Ds, hs, -, -⟩ := hc.sub
    obtain ⟨-, -, k3, k4⟩ := hs.col ξ hξ (hcb.mono (by linarith))
    have hn : ¬ T.ColBy (T.F (ℓ.phase ξ)) (t - T.tau1 (ℓ.phase ξ)) := fun h' =>
      k4 (h'.mono (by linarith))
    have hm : T.F (ℓ.phase ξ) ∈ T.MPos := post_mem_MPos hcb.1 (ℓ.norm_vel ξ)
    have e1 : ℓ'.phase ζ = flow0 (t - T.tau1 (ℓ.phase ξ)) (T.F (ℓ.phase ξ)) := by
      rw [he]; exact (flow_of_colBy (n := 0) hcb hn).trans (flow_eq_flow0 hn)
    have hw' : T.PastAt (ℓ'.phase ζ) (Uop (t - T.tau1 (ℓ.phase ξ)) 0) P.sf (T.F (ℓ.phase ξ))
        (t - T.tau1 (ℓ.phase ξ)) 0 :=
      ⟨hm, by change P.τmin / 4 ≤ _; linarith, hn, e1, by simp, by simp, by simp, rfl⟩
    have g1 : T.xf P.sf ℓ'.toStdGraph ζ = flow0 P.sf (T.F (ℓ.phase ξ)) := hw'.piFlat_eq hs0
    have hwc := (hT.const.flight _ (M_subset_Omega (MPos_subset_M hw.mem))).1
    have hn' : ¬ T.ColBy w P.sf := fun k => hw.free (k.mono hw.le)
    have e3 := post_flow0 hu hw.free hwc
    rw [← hw.eq] at e3
    have n4 : T.F (T.xf P.sf ℓ.toStdGraph ξ) = T.F (ℓ.phase ξ) := by
      rw [f1]; exact (post_flow0 hs0.le hn' hwc).trans e3.symm
    rw [g1, Fb, n4, hT.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M hm)]

/-! ## Measures -/

lemma measurable_piFlat (s : ℝ) : Measurable (T.piFlat s) := by
  have m2 := measurable_tau1 (T := T)
  unfold piFlat flow0 back
  fun_prop

lemma IsPre.ae_sigma (hT : T.Adm P) (h : T.IsPre P ℓ) :
    ∀ᵐ x ∂(T.flatMeas P.sf ℓ), x ∈ T.Sigma P.sf := by
  rw [flatMeas, ae_map_iff (p := (· ∈ T.Sigma P.sf)) (measurable_piFlat _).aemeasurable
    hT.measurableSet_sigma]
  filter_upwards [h.std.toIsGenStdPair.ae_leaf]
  rintro _ ⟨ξ, hξ, rfl⟩
  exact h.xf_mem hT hξ

/-- As `Table.IsPair.flatMeas_step`. -/
theorem IsPre.flatMeas_step (hT : T.Adm P) (h : T.IsPre P ℓ) {𝒢 : Coll} (hG : P.IsGenFamily 𝒢)
    (hs : T.IsStep P.toTableConst ℓ.toStdGraph t)
    (hm : 𝒢.meas = Measure.map (T.flow t) ℓ.meas)
    (hc : ∀ j, T.IsChild P ℓ t (𝒢.pair j)) {A : 𝒢.ι → Coll} {φ : 𝒢.ι → E3 × E3 → E3 × E3}
    (hφ : ∀ j, AEMeasurable (φ j) (T.flatMeas P.sf (𝒢.pair j)))
    (hA : ∀ j, T.flatMeasColl P.sf (A j) = Measure.map (φ j) (T.flatMeas P.sf (𝒢.pair j)))
    (he : ∀ j, ∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
      φ j (T.xf P.sf (𝒢.pair j).toStdGraph ζ) = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) :
    T.flatMeasColl P.sf (𝒢.bind A) = Measure.map (T.Fb P.sf) (T.flatMeas P.sf ℓ) := by
  classical
  have := 𝒢.countable
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E3 × E3 → E3 × E3, ∀ y, ∀ h : ∃ ξ ∈ ℓ.D, y = T.flow t (ℓ.phase ξ),
      Ψ y = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph h.choose) :=
    ⟨fun y => if h : ∃ ξ ∈ ℓ.D, y = T.flow t (ℓ.phase ξ) then
      T.Fb P.sf (T.xf P.sf ℓ.toStdGraph h.choose) else y, fun y h => dite_eq_left h⟩
  have k1 : ∀ j, ∀ y ∈ (𝒢.pair j).leaf, Ψ y = φ j (T.piFlat P.sf y) := by
    rintro j _ ⟨ζ, hζ, rfl⟩
    have hex := (hc j).origin hT hζ
    rw [hΨ _ hex]
    exact (he j ζ hζ _ hex.choose_spec.1 hex.choose_spec.2).symm
  have hfl := hs.aemeasurable_flow h.std.isGen
  have hpi : ∀ j, AEMeasurable (T.piFlat P.sf) (𝒢.pair j).meas := fun j =>
    (measurable_piFlat _).aemeasurable
  have k2 : ∀ᵐ y ∂𝒢.meas, ∃ j, y ∈ (𝒢.pair j).leaf := by
    rw [Coll.meas, Measure.ae_sum_iff]
    exact fun j => Measure.ae_smul_measure ((hG.pair j).ae_leaf.mono fun y hy => ⟨j, hy⟩) _
  have k3 : ∀ j, Ψ =ᵐ[(𝒢.pair j).meas] φ j ∘ T.piFlat P.sf := fun j =>
    (hG.pair j).ae_leaf.mono fun y hy => k1 j y hy
  have hφ' : ∀ j, AEMeasurable (φ j ∘ T.piFlat P.sf) (𝒢.pair j).meas := fun j =>
    (hφ j).comp_aemeasurable (hpi j)
  have hΨm : AEMeasurable Ψ 𝒢.meas := by
    rw [Coll.meas, aemeasurable_sum_measure_iff]
    exact fun j => ((hφ' j).congr (k3 j).symm).smul_measure _
  have k4 : T.Fb P.sf ∘ T.piFlat P.sf =ᵐ[ℓ.meas] Ψ ∘ T.flow t := by
    rw [hm] at k2
    filter_upwards [ae_of_ae_map hfl k2, h.std.toIsGenStdPair.ae_leaf]
    rintro _ ⟨j, ζ, hζ, e⟩ ⟨ξ, hξ, rfl⟩
    have := k1 j _ ⟨ζ, hζ, e⟩
    rw [Function.comp_apply, Function.comp_apply, this, ← e]
    exact (he j ζ hζ ξ hξ e).symm
  rw [flatMeasColl_bind, flatMeas, AEMeasurable.map_map_of_aemeasurable
    (hT.aemeasurable_Fb (h.ae_sigma hT)).1 (measurable_piFlat _).aemeasurable,
    Measure.map_congr k4, ← AEMeasurable.map_map_of_aemeasurable (hm ▸ hΨm) hfl, ← hm, Coll.meas,
    Measure.map_sum (by rwa [Coll.meas] at hΨm)]
  refine congrArg _ (funext fun j => ?_)
  rw [Measure.map_smul _ ((hφ' j).congr (k3 j).symm), hA, flatMeas,
    AEMeasurable.map_map_of_aemeasurable (hφ j) (hpi j),
    Measure.map_congr (k3 j)]

/-! ## The first collision -/

variable (T) in
/-- As `Table.StepW`, for the descendants of the ready initial-standard pairs. -/
def StepPre (P : Params) (w : WParams) (θ C : ℝ) : Prop := ∀ ℓ, T.IsPre P ℓ → ∃ (t : ℝ) (𝒢 : Coll),
  T.IsStep P.toTableConst ℓ.toStdGraph t ∧ P.IsGenFamily 𝒢 ∧
  (∀ j, P.IsStdPairOf T (𝒢.pair j) ∧ T.IsChild P ℓ t (𝒢.pair j)) ∧
  𝒢.meas = Measure.map (T.flow t) ℓ.meas ∧
  𝒢.W w ≤ ENNReal.ofReal θ * ENNReal.ofReal (w.pairW ℓ) + ENNReal.ofReal C ∧
  (∀ j, P.lc (𝒢.pair j) ≤ T.lcOne P) ∧
  ∀ j j', j ≠ j' → Disjoint (𝒢.pair j).leaf (𝒢.pair j').leaf

variable (T) in
/-- The points of `ℓ'^♭` are images under `𝓕_♭` of points of `ℓ^♭`; going back, the distances do not
increase. -/
def ComesFrom (P : Params) (ℓ ℓ' : StdPair) : Prop := ∃ X : E2 → E2, ∀ ζ ∈ ℓ'.D, X ζ ∈ ℓ.D ∧
  T.xf P.sf ℓ'.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (X ζ)) ∧
  ∀ ζ' ∈ ℓ'.D, ‖ℓ.pos (X ζ) - ℓ.pos (X ζ')‖ ≤ ‖ℓ'.pos ζ - ℓ'.pos ζ'‖

/-- The points of a child, followed back in one step. -/
lemma IsChild.exists_origin (hT : T.Adm P) (hc : T.IsChild P ℓ t ℓ') :
    ∃ X : E2 → E2, ∀ ζ ∈ ℓ'.D, X ζ ∈ ℓ.D ∧ ℓ'.phase ζ = T.flow t (ℓ.phase (X ζ)) ∧
      ∀ ζ' ∈ ℓ'.D, ‖ℓ.pos (X ζ) - ℓ.pos (X ζ')‖ ≤ ‖ℓ'.pos ζ - ℓ'.pos ζ'‖ := by
  obtain ⟨i, z, Ds, hst, hsub⟩ := hc.exists_starStep hT
  choose! X hX hXe using hsub
  refine ⟨X, fun ζ hζ => ⟨hst.subset (hX ζ hζ), hXe ζ hζ, fun ζ' hζ' => ?_⟩⟩
  obtain ⟨⟨-, n1⟩, n2⟩ := separation_star hst.const hst.gen hst.small₀ hst.step hst.star
  have := n2 _ (hX ζ' hζ') _ (hX ζ hζ)
  rw [show T.imPos ℓ.toStdGraph t (X ζ) = ℓ'.pos ζ from (congrArg Prod.fst (hXe ζ hζ)).symm,
    show T.imPos ℓ.toStdGraph t (X ζ') = ℓ'.pos ζ' from
      (congrArg Prod.fst (hXe ζ' hζ')).symm] at this
  exact this.trans (mul_le_of_le_one_left (norm_nonneg _) n1.le)

/-- The family of the descendants produced by the step of their first collision, if at most `g`
steps are needed. -/
theorem first_collision (hT : T.Adm P) {w : WParams} {θ C : ℝ} (hθ : θ ≤ 1)
    (hW : T.StepPre P w θ C) (g : ℕ) : ∀ ℓ, T.IsPre P ℓ →
      (∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) ≤ g * P.sf) → ∃ 𝒜 : Coll, P.IsGenFamily 𝒜 ∧
      (∀ j, T.IsPair P (𝒜.pair j)) ∧
      T.flatMeasColl P.sf 𝒜 = Measure.map (T.Fb P.sf) (T.flatMeas P.sf ℓ) ∧
      𝒜.W w ≤ ENNReal.ofReal (w.pairW ℓ) + g * ENNReal.ofReal C ∧
      ∀ j, T.ComesFrom P ℓ (𝒜.pair j) := by
  have hθ' : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.2 hθ
  induction g with
  | zero =>
    intro ℓ h hg
    have h0 := h.std.graph.zero_mem
    have h1 := tau1_pos (hT.const.flight _ (h.mem_Omega hT h0)).1
    have h2 := hg 0 h0
    simp only [Nat.cast_zero, zero_mul] at h2
    linarith
  | succ g ih =>
    intro ℓ h hg
    obtain ⟨t, 𝒢, g0, g1, g2, g3, g4, -⟩ := hW ℓ h
    have key : ∀ j, ∃ (A : Coll) (φ : E3 × E3 → E3 × E3), P.IsGenFamily A ∧
        (∀ i, T.IsPair P (A.pair i)) ∧ AEMeasurable φ (T.flatMeas P.sf (𝒢.pair j)) ∧
        T.flatMeasColl P.sf A = Measure.map φ (T.flatMeas P.sf (𝒢.pair j)) ∧
        (∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
          φ (T.xf P.sf (𝒢.pair j).toStdGraph ζ) = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        A.W w ≤ ENNReal.ofReal (w.pairW (𝒢.pair j)) + g * ENNReal.ofReal C ∧
        ∀ i, T.ComesFrom P ℓ (A.pair i) := by
      intro j
      obtain ⟨hstd, hc⟩ := g2 j
      obtain ⟨X, hX⟩ := hc.exists_origin hT
      rcases hc.cases hT with hn | hcol
      · have hp := h.child hc hstd
        have hx : ∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
            T.xf P.sf (𝒢.pair j).toStdGraph ζ = T.xf P.sf ℓ.toStdGraph ξ := fun ζ hζ ξ hξ e =>
          (h.flat_child hT hc hξ e).1 (hn ζ hζ ξ hξ e)
        obtain ⟨A, a1, a2, a3, a4, a5⟩ := ih (𝒢.pair j) hp fun ζ hζ => by
          obtain ⟨ξ, hξ, e⟩ := hc.origin hT hζ
          have k := hn ζ hζ ξ hξ e
          have ht := hc.step_pos
          have h1 := hg ξ hξ
          push_cast at h1
          rw [e, flow_eq_flow0 k, tau1_flow0 (P.sf_pos.le.trans ht) k
            (hT.const.flight _ (h.mem_Omega hT hξ)).1]
          linarith
        refine ⟨A, T.Fb P.sf, a1, a2, (hT.aemeasurable_Fb (hp.ae_sigma hT)).1, a3,
          fun ζ hζ ξ hξ e => by rw [hx ζ hζ ξ hξ e], a4, fun i => ?_⟩
        obtain ⟨Y, hY⟩ := a5 i
        refine ⟨fun ζ => X (Y ζ), fun ζ hζ => ?_⟩
        obtain ⟨y1, y2, y3⟩ := hY ζ hζ
        obtain ⟨x1, x2, x3⟩ := hX _ y1
        exact ⟨x1, by rw [y2, hx _ y1 _ x1 x2],
          fun ζ' hζ' => (x3 _ (hY ζ' hζ').1).trans (y3 ζ' hζ')⟩
      · have hp := h.child_col hT hc hstd hcol
        have hx : ∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
            T.xf P.sf (𝒢.pair j).toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) :=
          fun ζ hζ ξ hξ e => (h.flat_child hT hc hξ e).2 (hcol ζ hζ ξ hξ e)
        refine ⟨.single (𝒢.pair j), id, ⟨fun _ => hstd.toIsGenStdPair, ?_⟩, fun _ => hp,
          aemeasurable_id, ?_, hx, ?_, fun _ => ⟨X, fun ζ hζ => ?_⟩⟩
        · exact Coll.mass_eq_one_iff.1 (Coll.sum_single (𝒢.pair j) fun _ => 1)
        · rw [flatMeasColl_single, Measure.map_id]
        · rw [Coll.W_single]
          exact le_self_add
        · obtain ⟨x1, x2, x3⟩ := hX ζ hζ
          exact ⟨x1, hx ζ hζ _ x1 x2, x3⟩
    choose A φ b1 b2 b3 b4 b5 b6 b7 using key
    refine ⟨𝒢.bind A, g1.bind b1, fun x => b2 x.1 x.2,
      h.flatMeas_step hT g1 g0 g3 (fun j => (g2 j).2) b3 b4 b5, ?_, fun x => b7 x.1 x.2⟩
    have hmass : ∑' j, ENNReal.ofReal (𝒢.p j) = 1 := by
      rw [← g1.mass_eq_one]
      exact tsum_congr fun j => (mul_one _).symm
    calc (𝒢.bind A).W w = ∑' j, ENNReal.ofReal (𝒢.p j) * (A j).W w := Coll.W_bind _ _
      _ ≤ ∑' j, ENNReal.ofReal (𝒢.p j) *
          (ENNReal.ofReal (w.pairW (𝒢.pair j)) + g * ENNReal.ofReal C) := by
        gcongr with j; exact b6 j
      _ = 𝒢.W w + g * ENNReal.ofReal C := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
        rfl
      _ ≤ _ := by
        refine (add_le_add_left (g4.trans
          (add_le_add_left (mul_le_of_le_one_left' hθ') _)) _).trans (le_of_eq ?_)
        push_cast
        ring

lemma StepPre.stepW {w : WParams} {θ C : ℝ} (h : T.StepPre P w θ C) : T.StepW P w θ C :=
  fun ℓ hℓ => h ℓ hℓ.isPre

end Table

/-- As `exists_stepW`, for the descendants of the ready initial-standard pairs. -/
lemma exists_stepPre (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (θ C : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ C ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → T.StepPre P w θ (C * P.δ⁻¹) := by
  obtain ⟨w, θ, hθ, h⟩ := T.W_step c ha
  have hC : 0 ≤ 12 * (1 + w.Λ) := mul_nonneg (by norm_num) w.one_add_Λ_pos.le
  refine ⟨w, θ, _, hθ, hC, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ hℓ => ?_⟩
  obtain ⟨ℓ₀, s, d1, d2, d3⟩ := hℓ.desc
  obtain ⟨t, ⟨i, z, ht⟩, -⟩ := Table.step_exists hT.const hℓ.std.isGen hT.small (hℓ.ready hT)
  obtain ⟨_, 𝒢, hI, g4⟩ :=
    k P hP hδ hT.const hT.Z_ge hT.c_ge ℓ₀ ℓ s t i z d1 d2 d3 hℓ.std ht
  obtain ⟨g1, g2, g3, -⟩ := id hI
  refine ⟨t, 𝒢, ⟨i, z, ht⟩, g1, g2, g3, g4.trans ?_, hI.lc_le hℓ.std,
    hI.disjoint⟩
  rw [← ENNReal.ofReal_mul hθ.1.le]
  exact ENNReal.ofReal_add_le

/-- What `Table.first_collision` gives, with `W(𝒜) ≤ W(ℓ) + C₁`. -/
def Table.FirstCollision (T : Table) (P : Params) (w : WParams) (C₁ : ℝ) : Prop :=
  ∀ ℓ, T.IsPre P ℓ → ∃ 𝒜 : Coll, P.IsGenFamily 𝒜 ∧ (∀ j, T.IsPair P (𝒜.pair j)) ∧
    T.flatMeasColl P.sf 𝒜 = Measure.map (T.Fb P.sf) (T.flatMeas P.sf ℓ) ∧
    𝒜.W w ≤ ENNReal.ofReal (w.pairW ℓ) + ENNReal.ofReal C₁ ∧
    ∀ j, T.ComesFrom P ℓ (𝒜.pair j)

/-- The conclusion of Paper `lem:counts` (`counts`), together with the first collision of the
descendants of the ready initial-standard pairs, with the same weights. -/
theorem counts_first (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      (∀ 𝒢 : Coll, P.IsGenFamily 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
        ∃ 𝒜 : ℕ → Coll, 𝒜 0 = 𝒢 ∧ T.Evolution P w k₀ C₀ 𝒜) ∧
      T.FirstCollision P w (C₀ * P.δ⁻¹) := by
  obtain ⟨w, θ, C, hθ, hC, h⟩ := exists_stepPre T c ha
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hθ.2
  have hk₀ : θ ^ (k₁ + 1) ≤ 1 / 2 := (pow_le_pow_of_le_one hθ.1.le hθ.2.le k₁.le_succ).trans hk₁.le
  obtain ⟨g, hg⟩ := exists_nat_ge (c.τmax / c.sf)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  refine ⟨w, k₁ + 1, g * C / (1 - θ) + 1, by omega, by positivity, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  refine ⟨δ₀, hδ₀, fun P hP hδ hT => ?_⟩
  have hgP : P.τmax ≤ g * P.sf := by
    have hc : P.toTableConst = c := hP.1.trans h1
    rw [hc]
    exact (div_le_iff₀ c.sf_pos).1 hg
  have hW := k P hP hδ hT
  refine ⟨fun 𝒢 g1 g2 => hT.exists_evolution hθ hC hW.stepW hk₀ hgP g1 g2, fun ℓ hℓ => ?_⟩
  obtain ⟨𝒜, a1, a2, a3, a4, a5⟩ := T.first_collision hT hθ.2.le hW g ℓ hℓ fun ξ hξ =>
    (hT.const.flight _ (hℓ.mem_Omega hT hξ)).2.trans hgP
  refine ⟨𝒜, a1, a2, a3, a4.trans (add_le_add le_rfl ?_), a5⟩
  have hδ0 := inv_pos.2 P.δ_pos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg g)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hδ0.le
  have : (g : ℝ) * C ≤ g * C / (1 - θ) :=
    le_div_self (by positivity) h1θ (by linarith [hθ.1])
  linarith

end Billiard3D
