module

public import Billiard3D.Coupling.ChildrenDisjoint
public import Billiard3D.Setting.BilliardMeasure

/-!
# The family produced by one collision (Paper `lem:counts`)

For a pair `ℓ`, the children are evolved, each with its own step, until the step in which they
collide (`Table.one_collision`). The result is a family of pairs `𝒜` with `μ^♭_𝒜 = (𝓕_♭)_* μ^♭_ℓ`
and `W(𝒜) ≤ θ W(ℓ) + g C`, where `g` bounds the number of the generations.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' ℓ'' : StdPair} {s s' t : ℝ}

/-! ## Descendants and ancestors -/

lemma IsChild.step_pos (h : T.IsChild P ℓ t ℓ') : P.sf ≤ t := by
  obtain ⟨i, z, Ds, hs, -⟩ := h.sub
  exact hs.le_t

lemma Descends.nonneg (h : T.Descends P ℓ s ℓ') : 0 ≤ s := by
  induction h with
  | refl => exact le_rfl
  | child _ h' ih => linarith [h'.step_pos, P.sf_pos]

/-- A descendant of a descendant is a descendant. -/
lemma Descends.trans (h : T.Descends P ℓ s ℓ') (h' : T.Descends P ℓ' s' ℓ'') :
    T.Descends P ℓ (s + s') ℓ'' := by
  induction h' with
  | refl => simpa using h
  | child _ hc ih => rw [← add_assoc]; exact ih.child hc

lemma Adm.small (hT : T.Adm P) : P.δ ≤ P.δ₀ P.b :=
  ((hT.δ_le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)

lemma flow_add_const (hP : T.IsConst P.toTableConst) {x : E3 × E3} (hp : ‖x.2‖ = 1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : T.flow (s + t) x = T.flow t (T.flow s x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((s + t) / P.τmin)
  exact flow_add hs ht ⟨n, hP.gapBound.settled hp ((div_lt_iff₀ P.τmin_pos).1 hn)⟩

lemma isAncestor_refl (ℓ : StdPair) : T.IsAncestor P 0 ℓ ℓ :=
  ⟨0, .refl, fun ζ hζ => ⟨ζ, hζ, (flow_zero _).symm, rfl⟩⟩

/-- An ancestor of an ancestor is an ancestor, and the numbers of collisions add up. -/
lemma IsAncestor.trans (hP : T.IsConst P.toTableConst) {N M : ℕ} (h : T.IsAncestor P N ℓ ℓ')
    (h' : T.IsAncestor P M ℓ' ℓ'') : T.IsAncestor P (N + M) ℓ ℓ'' := by
  obtain ⟨s, hd, h⟩ := h
  obtain ⟨s', hd', h'⟩ := h'
  refine ⟨s + s', hd.trans hd', fun ζ hζ => ?_⟩
  obtain ⟨ξ', hξ', e1, e2⟩ := h' ζ hζ
  obtain ⟨ξ, hξ, e3, e4⟩ := h ξ' hξ'
  refine ⟨ξ, hξ, ?_, ?_⟩
  · rw [e1, e3, flow_add_const hP (x := ℓ.phase ξ) (ℓ.norm_vel ξ) hd.nonneg hd'.nonneg]
  · rw [e2, e4, add_comm N M]
    exact (Function.iterate_add_apply _ M N _).symm

/-- A pair is ready. -/
lemma IsPair.ready (hT : T.Adm P) (h : T.IsPair P ℓ) : T.IsReady P.toTableConst ℓ.toStdGraph := by
  obtain ⟨ℓ₀, s, -, hr, hd, -⟩ := h.desc
  cases hd with
  | refl => exact hr
  | child _ hc =>
    obtain ⟨i, z, Ds, hs, hD, hl⟩ := hc.sub
    have hsub := (hD.dichotomy hT.const hc.gen hT.small hs).1
    exact IsStep.isReady hc.gen ⟨i, z, hs⟩ (hl.trans (image_mono (image_mono hsub)))

/-! ## The points of a child -/

/-- Two points with the same image under `Φ_t`, the second of which collides before the time `t`,
and does not collide again: then also the first one collides. -/
lemma colBy_of_flow_eq {x y : E3 × E3} (hx : x ∈ T.Omega) (hy : y ∈ T.Omega) (ht : 0 < t)
    (hc : T.ColBy y t) (hlt : T.tau1 y < t) (hn : ¬ T.ColBy (T.F y) (t - T.tau1 y))
    (e : T.flow t x = T.flow t y) : T.ColBy x t := by
  by_contra hx'
  have e2 : flow0 t x = flow0 (t - T.tau1 y) (T.F y) := by
    rw [← flow_eq_flow0 hx', e]
    exact (flow_of_colBy (n := 0) hc hn).trans (flow_eq_flow0 hn)
  have k := (ready_point hx ht le_rfl (by simpa using hx')).2.1
  obtain ⟨-, i, z, h1, h2⟩ := post_mem_MPos hc.1 hy.2.1
  change ‖(T.F y).1 - T.ctr i z‖ = T.radius i at h1
  change 0 < ⟪(T.F y).2, (T.F y).1 - T.ctr i z⟫ at h2
  have e3 : (flow0 (t - T.tau1 y) (T.F y)).1 +
      (t - T.tau1 y) • (-(flow0 (t - T.tau1 y) (T.F y)).2) - T.ctr i z = (T.F y).1 - T.ctr i z := by
    simp [flow0]
  have := k i z (t - T.tau1 y) (by
    rw [e2]
    refine ⟨by linarith, ?_, ?_⟩
    · change ‖(flow0 (t - T.tau1 y) (T.F y)).1 +
        (t - T.tau1 y) • (-(flow0 (t - T.tau1 y) (T.F y)).2) - T.ctr i z‖ = _
      rw [e3, h1]
    · change ⟪-(flow0 (t - T.tau1 y) (T.F y)).2, (flow0 (t - T.tau1 y) (T.F y)).1 +
        (t - T.tau1 y) • (-(flow0 (t - T.tau1 y) (T.F y)).2) - T.ctr i z⟫ < 0
      rw [e3, inner_neg_left]
      exact neg_lt_zero.2 h2)
  linarith [tau1_pos hc.1]

/-- The points of a child come from points of the pair. -/
lemma IsChild.origin (hT : T.Adm P) (hc : T.IsChild P ℓ t ℓ') {ζ : E2} (hζ : ζ ∈ ℓ'.D) :
    ∃ ξ ∈ ℓ.D, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) := by
  obtain ⟨i, z, Ds, hs, hD, hl⟩ := hc.sub
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, e⟩ := hl (ℓ'.mem_leaf hζ)
  exact ⟨ξ, (hD.dichotomy hT.const hc.gen hT.small hs).1 hξ, e.symm⟩

/-- The points of a child either all collide in the step or none of them does. -/
lemma IsChild.cases (hT : T.Adm P) (hc : T.IsChild P ℓ t ℓ') :
    (∀ ζ ∈ ℓ'.D, ∀ ξ ∈ ℓ.D, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) → ¬ T.ColBy (ℓ.phase ξ) t) ∨
    (∀ ζ ∈ ℓ'.D, ∀ ξ ∈ ℓ.D, ℓ'.phase ζ = T.flow t (ℓ.phase ξ) → T.ColBy (ℓ.phase ξ) t) := by
  obtain ⟨i, z, Ds, hs, hD, hl⟩ := hc.sub
  have hτ := P.τmin_pos
  have ht : 0 < t := by linarith [hs.le_t]
  have hΩ : ∀ ξ ∈ ℓ.D, ℓ.phase ξ ∈ T.Omega := fun ξ hξ => hc.gen.mem_Omega hs.not_colNow hξ
  have key : ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D, T.flow t (ℓ.phase ξ) = T.flow t (ℓ.phase ξ') →
      T.ColBy (ℓ.phase ξ') t → T.ColBy (ℓ.phase ξ) t := fun ξ hξ ξ' hξ' e h => by
    obtain ⟨-, -, k3, k4⟩ := hs.col ξ' hξ' (h.mono (by linarith))
    exact colBy_of_flow_eq (hΩ ξ hξ) (hΩ ξ' hξ') ht h (by linarith)
      (fun h' => k4 (h'.mono (by linarith))) e
  obtain ⟨hsub, h | h⟩ := hD.dichotomy hT.const hc.gen hT.small hs
  · refine .inl fun ζ hζ ξ hξ e hcol => ?_
    obtain ⟨_, ⟨ξ', hξ', rfl⟩, e'⟩ := hl (ℓ'.mem_leaf hζ)
    exact h ξ' hξ' (key ξ' (hsub hξ') ξ hξ (e'.trans e) hcol)
  · refine .inr fun ζ hζ ξ hξ e => ?_
    obtain ⟨_, ⟨ξ', hξ', rfl⟩, e'⟩ := hl (ℓ'.mem_leaf hζ)
    exact key ξ hξ ξ' (hsub hξ') (e.symm.trans e'.symm) (h ξ' hξ')

/-! ## Measures on `Σ_♭` -/

/-- On `Σ_♭`, `𝓕_♭ = Φ_s ∘ 𝓕` with a free flight `Φ_s`, and `𝓕_♭` maps `Σ_♭` to itself. -/
lemma Adm.Fb_eq (hT : T.Adm P) {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) :
    T.Fb P.sf x = flow0 P.sf (T.F x) ∧ T.Fb P.sf x ∈ T.Sigma P.sf := by
  have h0 := P.sf_pos
  have hs : P.sf < P.τmin := by have := P.τmin_pos; unfold TableConst.sf; linarith
  have hΩ := sigma_subset_Omega (T := T) h0.le hx
  have hF : T.F x ∈ T.M := MPos_subset_M (post_mem_MPos (hT.const.flight x hΩ).1 hΩ.2.1)
  exact ⟨hT.const.sep.flow_eq hs hF, ⟨_, hF, rfl⟩⟩

lemma Adm.measurableSet_sigma (hT : T.Adm P) : MeasurableSet (T.Sigma P.sf) := by
  have hs : P.sf < P.τmin := by have := P.τmin_pos; unfold TableConst.sf; linarith
  exact (hT.const.sep.isClosed_sigma hs).measurableSet

/-- `𝓕_♭` is a.e. measurable for the measures on `Σ_♭`, and the image is a measure on `Σ_♭`. -/
lemma Adm.aemeasurable_Fb (hT : T.Adm P) {μ : Measure (E3 × E3)}
    (hμ : ∀ᵐ x ∂μ, x ∈ T.Sigma P.sf) : AEMeasurable (T.Fb P.sf) μ ∧
      ∀ᵐ x ∂(Measure.map (T.Fb P.sf) μ), x ∈ T.Sigma P.sf := by
  have h : AEMeasurable (T.Fb P.sf) μ := by
    refine ⟨fun x => flow0 P.sf (T.F x), ?_, hμ.mono fun x hx => (hT.Fb_eq hx).1⟩
    have := measurable_F (T := T)
    unfold flow0
    fun_prop
  exact ⟨h, (ae_map_iff (p := (· ∈ T.Sigma P.sf)) h hT.measurableSet_sigma).2
    (hμ.mono fun x hx => (hT.Fb_eq hx).2)⟩

/-- `μ^♭_ℓ` is a measure on `Σ_♭`. -/
lemma IsPair.ae_sigma (hT : T.Adm P) (h : T.IsPair P ℓ) :
    ∀ᵐ x ∂(T.flatMeas P.sf ℓ), x ∈ T.Sigma P.sf := by
  obtain ⟨-, h2, h3⟩ := h.flatMeas_eq hT
  rw [h3, ae_map_iff (p := (· ∈ T.Sigma P.sf)) h2 hT.measurableSet_sigma]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem h.std.graph.isOpen.measurableSet] with ξ hξ
  exact (h.flat_point hT hξ).2.2.1

/-- `μ_ℓ` is a measure on the leaf. -/
lemma _root_.Billiard3D.Params.IsGenStdPair.ae_leaf (h : P.IsGenStdPair ℓ) :
    ∀ᵐ y ∂ℓ.meas, y ∈ ℓ.leaf := by
  have hD := h.graph.isOpen.measurableSet
  have hm : MeasurableSet ℓ.leaf := hD.image_of_continuousOn_injOn
    (h.graph.continuousOn_phase.mono subset_closure) ℓ.phase_injective.injOn
  rw [StdPair.meas, ae_map_iff (p := (· ∈ ℓ.leaf)) h.aemeasurable_phase hm]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem hD] with ξ hξ using ℓ.mem_leaf hξ

/-- The map `Φ_t` of a step of `ℓ` is a.e. measurable for `μ_ℓ`. -/
lemma IsStep.aemeasurable_flow (hs : T.IsStep P.toTableConst ℓ.toStdGraph t)
    (h : P.IsGenStdPairOf T ℓ) : AEMeasurable (T.flow t) ℓ.meas := by
  classical
  obtain ⟨i, z, hs⟩ := hs
  have hτ := P.τmin_pos
  have m1 := measurable_F (T := T)
  have m2 := measurable_tau1 (T := T)
  refine ⟨fun x => if T.ColBy x t then flow0 (t - T.tau1 x) (T.F x) else flow0 t x,
    Measurable.ite (measurableSet_hasCol.inter (measurableSet_le m2 measurable_const)) ?_ ?_,
    h.toIsGenStdPair.ae_leaf.mono ?_⟩
  · unfold flow0; fun_prop
  · unfold flow0; fun_prop
  · rintro _ ⟨ξ, hξ, rfl⟩
    by_cases hc : T.ColBy (ℓ.phase ξ) t
    · have hn : ¬ T.ColBy (T.F (ℓ.phase ξ)) (t - T.tau1 (ℓ.phase ξ)) := fun h' =>
        (hs.col ξ hξ (hc.mono (by linarith))).2.2.2 (h'.mono (by linarith))
      simp only [ite_eq_left hc]
      exact (flow_of_colBy (n := 0) hc hn).trans (flow_eq_flow0 hn)
    · simp only [ite_eq_right hc]
      exact flow_eq_flow0 hc

lemma flatMeasColl_bind (s : ℝ) (𝒢 : Coll) (A : 𝒢.ι → Coll) : T.flatMeasColl s (𝒢.bind A) =
    Measure.sum fun i => ENNReal.ofReal (𝒢.p i) • T.flatMeasColl s (A i) := by
  ext S hS
  have e : ∀ 𝒢' : Coll, T.flatMeasColl s 𝒢' S = 𝒢'.sum fun ℓ => T.flatMeas s ℓ S := fun 𝒢' => by
    rw [flatMeasColl, Measure.sum_apply _ hS]; rfl
  rw [e, Coll.sum_bind, Measure.sum_apply _ hS]
  refine tsum_congr fun i => ?_
  rw [smul_apply, smul_eq_mul, e]

lemma flatMeasColl_single (s : ℝ) (ℓ : StdPair) :
    T.flatMeasColl s (Coll.single ℓ) = T.flatMeas s ℓ := by
  ext S hS
  rw [flatMeasColl, Measure.sum_apply _ hS]
  exact Coll.sum_single ℓ fun ℓ => T.flatMeas s ℓ S

/-- The measures on `Σ_♭` in a step. Let `𝒢` be the family of the children of `ℓ`, and let the maps
`φ_j` be such that `φ_j(π_♭(Φ_t x)) = 𝓕_♭(π_♭ x)` for the points of the leaf of `ℓ` that are mapped
to the `j`-th child. If the child `ℓ_j` is replaced by a family with measure
`(φ_j)_* μ^♭_{ℓ_j}`, the result is a family with measure `(𝓕_♭)_* μ^♭_ℓ`. -/
theorem IsPair.flatMeas_step (hT : T.Adm P) (h : T.IsPair P ℓ) {𝒢 : Coll} (hG : P.IsGenFamily 𝒢)
    (hs : T.IsStep P.toTableConst ℓ.toStdGraph t)
    (hm : 𝒢.meas = Measure.map (T.flow t) ℓ.meas) (hp : ∀ j, T.IsPair P (𝒢.pair j))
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
    ((hp j).flatMeas_eq hT).1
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
    (hT.aemeasurable_Fb (h.ae_sigma hT)).1 (h.flatMeas_eq hT).1, Measure.map_congr k4,
    ← AEMeasurable.map_map_of_aemeasurable (hm ▸ hΨm) hfl, ← hm, Coll.meas,
    Measure.map_sum (by rwa [Coll.meas] at hΨm)]
  refine congrArg _ (funext fun j => ?_)
  rw [Measure.map_smul _ ((hφ' j).congr (k3 j).symm), hA, flatMeas,
    AEMeasurable.map_map_of_aemeasurable (hφ j) (hpi j),
    Measure.map_congr (k3 j)]

/-! ## One collision -/

/-- The log-Hölder constants of the pairs of `Φ_t ℓ` are at most `Table.lcOne`. -/
lemma IsImageFamily.lc_le {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} {𝒟 : T.CutData P} {𝒢 : Coll}
    (hℓ : P.IsStdPairOf T ℓ) (h : T.IsImageFamily P ℓ t i z 𝒟 𝒢) (j : 𝒢.ι) :
    P.lc (𝒢.pair j) ≤ T.lcOne P := by
  have k1 := Real.rpow_nonneg (P.νs_pos P.a_pos).le P.γ
  have k2 := Params.IsGenStdPair.lc_nonneg P ℓ
  have k3 := T.Cjac_pos (c := P.toTableConst) P.b_pos
  have k4 := P.Z_pos
  have k5 := Clog_nonneg (c := P.toTableConst) P.b_pos
  have key : ∀ ℓ' : StdPair, P.logHolder ℓ' ≤ ENNReal.ofReal (P.νs P.a ^ P.γ * P.lc ℓ +
      (T.Cjac P.toTableConst P.b + P.Clog P.b) * (1 + P.Z)) → P.lc ℓ' ≤ T.lcOne P := fun ℓ' h' => by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h').trans ?_
    have := mul_le_mul_of_nonneg_left hℓ.toIsStdPair.lc_le k1
    unfold lcOne
    linarith
  obtain ⟨-, g2, -, ⟨-, ξ₀, R, 𝒮c, 𝒮m, h1, h2, hδ, hSc, hSm, chc, chm, f, f1, rfl⟩ |
    ⟨-, ξ₀, R, 𝒮, h1, hδ, hS, ch, f, f1, rfl⟩⟩ := h
  · obtain ⟨_ | _, U⟩ := j
    · exact key _ (children_gen_of_graph hδ h2 hSm chm U (f1 ⟨false, U⟩) (g2 ⟨false, U⟩).1.isGen.mem_Γ).2
    · exact key _ (children_gen_of_graph hδ h1 hSc chc U (f1 ⟨true, U⟩) (g2 ⟨true, U⟩).1.isGen.mem_Γ).2
  · exact key _ (children_gen_of_graph hδ h1 hS ch j (f1 j) (g2 j).1.isGen.mem_Γ).2

variable (T) in
/-- What `prop:W-step` gives for each pair: a step `t` and a family of standard children, with
measure `(Φ_t)_* μ_ℓ`, `W ≤ θ W(ℓ) + C`, log-Hölder constants at most `Table.lcOne` and disjoint
leaves. -/
def StepW (P : Params) (w : WParams) (θ C : ℝ) : Prop := ∀ ℓ, T.IsPair P ℓ → ∃ (t : ℝ) (𝒢 : Coll),
  T.IsStep P.toTableConst ℓ.toStdGraph t ∧ P.IsGenFamily 𝒢 ∧
  (∀ j, P.IsStdPairOf T (𝒢.pair j) ∧ T.IsChild P ℓ t (𝒢.pair j)) ∧
  𝒢.meas = Measure.map (T.flow t) ℓ.meas ∧
  𝒢.W w ≤ ENNReal.ofReal θ * ENNReal.ofReal (w.pairW ℓ) + ENNReal.ofReal C ∧
  (∀ j, P.lc (𝒢.pair j) ≤ T.lcOne P) ∧
  ∀ j j', j ≠ j' → Disjoint (𝒢.pair j).leaf (𝒢.pair j').leaf

/-- The family of the descendants of `ℓ` produced by the step of their first collision, if at most
`g` steps are needed: the collision times of the points of the leaf are at most `g s_♭`. -/
theorem one_collision (hT : T.Adm P) {w : WParams} {θ C : ℝ} (hθ : θ ≤ 1)
    (hW : T.StepW P w θ C) (g : ℕ) : ∀ ℓ, T.IsPair P ℓ →
      (∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) ≤ g * P.sf) → ∃ 𝒜 : Coll, P.IsGenFamily 𝒜 ∧
      (∀ j, T.IsPair P (𝒜.pair j)) ∧
      T.flatMeasColl P.sf 𝒜 = Measure.map (T.Fb P.sf) (T.flatMeas P.sf ℓ) ∧
      𝒜.W w ≤ ENNReal.ofReal θ * ENNReal.ofReal (w.pairW ℓ) + g * ENNReal.ofReal C ∧
      (∀ j, T.IsAncestor P 1 ℓ (𝒜.pair j) ∧ P.lc (𝒜.pair j) ≤ T.lcOne P) ∧ T.DisjFlat P 𝒜 := by
  have hθ' : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.2 hθ
  have hΩ : ∀ {ℓ}, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ℓ.phase ξ ∈ T.Omega := fun h ξ hξ =>
    h.std.isGen.mem_Omega (h.ready hT).not_colNow hξ
  induction g with
  | zero =>
    intro ℓ h hg
    have h0 := h.std.graph.zero_mem
    have h1 := tau1_pos (hT.const.flight _ (hΩ h 0 h0)).1
    have h2 := hg 0 h0
    simp only [Nat.cast_zero, zero_mul] at h2
    linarith
  | succ g ih =>
    intro ℓ h hg
    obtain ⟨t, 𝒢, g0, g1, g2, g3, g4, g5, g6⟩ := hW ℓ h
    have hp : ∀ j, T.IsPair P (𝒢.pair j) := fun j => h.child (g2 j).2 (g2 j).1
    have key : ∀ j, ∃ (A : Coll) (φ : E3 × E3 → E3 × E3), P.IsGenFamily A ∧
        (∀ i, T.IsPair P (A.pair i)) ∧ AEMeasurable φ (T.flatMeas P.sf (𝒢.pair j)) ∧
        T.flatMeasColl P.sf A = Measure.map φ (T.flatMeas P.sf (𝒢.pair j)) ∧
        (∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
          φ (T.xf P.sf (𝒢.pair j).toStdGraph ζ) = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        A.W w ≤ ENNReal.ofReal (w.pairW (𝒢.pair j)) + g * ENNReal.ofReal C ∧
        (∀ i, T.IsAncestor P 1 ℓ (A.pair i) ∧ P.lc (A.pair i) ≤ T.lcOne P) ∧ T.DisjFlat P A ∧
        ∀ i, ∀ ζ ∈ (A.pair i).D, ∃ ξ ∈ (𝒢.pair j).D, T.xf P.sf (A.pair i).toStdGraph ζ =
          φ (T.xf P.sf (𝒢.pair j).toStdGraph ξ) := by
      intro j
      obtain ⟨hstd, hc⟩ := g2 j
      have hd : T.Descends P ℓ t (𝒢.pair j) := by simpa using Descends.refl.child hc
      rcases hc.cases hT with hn | hcol
      · have hx : ∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
            T.xf P.sf (𝒢.pair j).toStdGraph ζ = T.xf P.sf ℓ.toStdGraph ξ := fun ζ hζ ξ hξ e => by
          rcases h.flat_child hT hc hstd.isGen hζ hξ e with k | k
          · exact k.2.1
          · exact absurd k.1 (hn ζ hζ ξ hξ e)
        obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := ih (𝒢.pair j) (hp j) fun ζ hζ => by
          obtain ⟨ξ, hξ, e⟩ := hc.origin hT hζ
          have k := hn ζ hζ ξ hξ e
          have ht := hc.step_pos
          have h1 := hg ξ hξ
          push_cast at h1
          rw [e, flow_eq_flow0 k, tau1_flow0 (P.sf_pos.le.trans ht) k
            (hT.const.flight _ (hΩ h ξ hξ)).1]
          linarith
        refine ⟨A, T.Fb P.sf, a1, a2, (hT.aemeasurable_Fb ((hp j).ae_sigma hT)).1, a3,
          fun ζ hζ ξ hξ e => by rw [hx ζ hζ ξ hξ e],
          a4.trans (add_le_add_left (mul_le_of_le_one_left' hθ') _), fun i => ?_, a6,
          fun i ζ hζ => let ⟨ξ, hξ, _, e⟩ := (a5 i).1.choose_spec.2 ζ hζ; ⟨ξ, hξ, e⟩⟩
        have hanc : T.IsAncestor P 0 ℓ (𝒢.pair j) := ⟨t, hd, fun ζ hζ => by
          obtain ⟨ξ, hξ, e⟩ := hc.origin hT hζ
          exact ⟨ξ, hξ, e, hx ζ hζ ξ hξ e⟩⟩
        exact ⟨by simpa using hanc.trans hT.const (a5 i).1, (a5 i).2⟩
      · have hx : ∀ ζ ∈ (𝒢.pair j).D, ∀ ξ ∈ ℓ.D, (𝒢.pair j).phase ζ = T.flow t (ℓ.phase ξ) →
            T.xf P.sf (𝒢.pair j).toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) :=
          fun ζ hζ ξ hξ e => by
            rcases h.flat_child hT hc hstd.isGen hζ hξ e with k | k
            · exact absurd (hcol ζ hζ ξ hξ e) k.1
            · exact k.2.1
        refine ⟨.single (𝒢.pair j), id, ⟨fun _ => hstd.toIsGenStdPair, ?_⟩, fun _ => hp j,
          aemeasurable_id, ?_, hx, ?_, fun _ => ⟨⟨t, hd, fun ζ hζ => ?_⟩, g5 j⟩,
          fun _ _ hne => absurd (Subsingleton.elim (α := Unit) _ _) hne,
          fun _ ζ hζ => ⟨ζ, hζ, rfl⟩⟩
        · exact Coll.mass_eq_one_iff.1 (Coll.sum_single (𝒢.pair j) fun _ => 1)
        · rw [flatMeasColl_single, Measure.map_id]
        · rw [Coll.W_single]
          exact le_self_add
        · obtain ⟨ξ, hξ, e⟩ := hc.origin hT hζ
          exact ⟨ξ, hξ, e, hx ζ hζ ξ hξ e⟩
    choose A φ b1 b2 b3 b4 b5 b6 b7 b8 b9 using key
    refine ⟨𝒢.bind A, g1.bind b1, fun x => b2 x.1 x.2,
      h.flatMeas_step hT g1 g0 g3 hp (fun j => (g2 j).2) b3 b4 b5, ?_, fun x => b7 x.1 x.2, ?_⟩
    rotate_left
    · rintro ⟨x, x'⟩ ⟨y, y'⟩ hne ξ hξ ζ hζ he
      by_cases hx : x = y
      · subst hx
        exact b8 x x' y' (fun e => hne (by rw [e])) ξ hξ ζ hζ he
      · obtain ⟨ξ₁, hξ₁, e1⟩ := b9 x x' ξ hξ
        obtain ⟨ζ₁, hζ₁, e2⟩ := b9 y y' ζ hζ
        obtain ⟨ξ₂, hξ₂, f1⟩ := (g2 x).2.origin hT hξ₁
        obtain ⟨ζ₂, hζ₂, f2⟩ := (g2 y).2.origin hT hζ₁
        have e3 : (T.Fb P.sf)^[1] (T.xf P.sf ℓ.toStdGraph ξ₂) =
            (T.Fb P.sf)^[1] (T.xf P.sf ℓ.toStdGraph ζ₂) := by
          rw [Function.iterate_one, ← b5 x ξ₁ hξ₁ ξ₂ hξ₂ f1, ← b5 y ζ₁ hζ₁ ζ₂ hζ₂ f2, ← e1, ← e2]
          exact he
        have e4 := h.eq_of_xf_eq hT hξ₂ hζ₂ (h.eq_of_iterate₂ hT h hξ₂ hζ₂ e3)
        refine disjoint_left.1 (g6 x y hx) ((𝒢.pair x).mem_leaf hξ₁) ?_
        rw [f1, e4, ← f2]
        exact (𝒢.pair y).mem_leaf hζ₁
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
        refine (add_le_add_left g4 _).trans (le_of_eq ?_)
        push_cast
        ring

end Table

end Billiard3D
