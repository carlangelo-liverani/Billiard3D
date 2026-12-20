module

public import Billiard3D.CLT.Defs
public import Billiard3D.Decay.WeightedFamily

/-!
# Images of weighted families and next obstacles (auxiliary results for Paper `lem:CLT-cond`)

* `Table.IsAncestor.chain_next`: the points of a pair, followed back to an ancestor, have the same
  next obstacle at each collision in between;
* `Table.Evolution.push_meas`: the image under `𝓕_♭^n` of `g μ^♭_𝒢`, `g` Borel, on the descendants.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ ℓ' : StdPair}

/-- The next collision on `Σ_♭` is that of the point of the leaf. -/
private lemma HasPast.isCol_xf (hT : T.Adm P) (h : T.HasPast P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D)
    {i : Fin T.k} {z : Fin 3 → ℤ} (hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ))) :
    T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) := by
  obtain ⟨w, hw, e1, e2, hn, hle⟩ := h.base hξ
  have hs := P.sf_pos.le
  rw [e2, isCol_tau1_flow0 (hs.trans hle) hn (hT.hasCol hw)] at hc
  rw [e1, isCol_tau1_flow0 hs (fun k => hn (k.mono hle)) (hT.hasCol hw)]
  exact hc

/-- The points of a descendant, followed back to `ℓ₀`, have the same next obstacles. -/
private lemma Descends.chain_next (hT : T.Adm P) (h₀ : T.HasPast P ℓ₀) {s : ℝ}
    (hd : T.Descends P ℓ₀ s ℓ) (hℓ : P.IsGenStdPairOf T ℓ) : T.HasPast P ℓ ∧
      ∃ (n : ℕ) (Y : E2 → E2), (∀ ζ ∈ ℓ.D, Y ζ ∈ ℓ₀.D ∧
        T.xf P.sf ℓ.toStdGraph ζ = (T.Fb P.sf)^[n] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) ∧
        ℓ.phase ζ = T.flow s (ℓ₀.phase (Y ζ))) ∧
      ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, ∀ i < n, T.SameNext
        ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)))
        ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ'))) := by
  induction hd with
  | refl =>
    exact ⟨h₀, 0, id, fun ζ hζ => ⟨hζ, rfl, (flow_zero _).symm⟩,
      fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @child s t ℓ ℓ' hd hc ih =>
    obtain ⟨hp, n, Y, hY, hN⟩ := ih hc.gen
    obtain ⟨hp', ht, X, hX, -⟩ := hc.exists_back hT hp hℓ
    have hτ := P.τmin_pos
    have hph : ∀ ζ ∈ ℓ'.D, ℓ'.phase ζ = T.flow (s + t) (ℓ₀.phase (Y (X ζ))) := fun ζ hζ => by
      rw [(hX ζ hζ).2, (hY _ (hX ζ hζ).1).2.2, flow_add_const hT.const (x := ℓ₀.phase _)
        (ℓ₀.norm_vel _) hd.time_nonneg ht]
    rcases hc.cases hT with hno | hco
    · refine ⟨hp', n, fun ζ => Y (X ζ), fun ζ hζ => ⟨(hY _ (hX ζ hζ).1).1, ?_, hph ζ hζ⟩,
        fun ζ hζ ζ' hζ' => hN _ (hX ζ hζ).1 _ (hX ζ' hζ').1⟩
      rcases hp.flat_child hT hc hℓ hζ (hX ζ hζ).1 (hX ζ hζ).2 with ⟨-, k, -⟩ | ⟨k, -⟩
      · exact k.trans (hY _ (hX ζ hζ).1).2.1
      · exact absurd k (hno ζ hζ _ (hX ζ hζ).1 (hX ζ hζ).2)
    · obtain ⟨i, z, Ds, hst, -⟩ := hc.exists_starStep hT
      have hcol : ∀ ζ ∈ ℓ'.D, T.IsCol ((T.Fb P.sf)^[n] (T.xf P.sf ℓ₀.toStdGraph (Y (X ζ)))) i z
          (T.tau1 ((T.Fb P.sf)^[n] (T.xf P.sf ℓ₀.toStdGraph (Y (X ζ))))) := fun ζ hζ => by
        have hx := (hX ζ hζ).1
        rw [← (hY _ hx).2.1]
        exact hp.isCol_xf hT hx
          (hst.step.col _ hx ((hco ζ hζ _ hx (hX ζ hζ).2).mono (by linarith))).1
      refine ⟨hp', n + 1, fun ζ => Y (X ζ), fun ζ hζ => ⟨(hY _ (hX ζ hζ).1).1, ?_, hph ζ hζ⟩,
        fun ζ hζ ζ' hζ' j hj => ?_⟩
      · rcases hp.flat_child hT hc hℓ hζ (hX ζ hζ).1 (hX ζ hζ).2 with ⟨k, -⟩ | ⟨-, k, -⟩
        · exact absurd (hco ζ hζ _ (hX ζ hζ).1 (hX ζ hζ).2) k
        · rw [k, (hY _ (hX ζ hζ).1).2.1, Function.iterate_succ_apply']
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact hN _ (hX ζ hζ).1 _ (hX ζ' hζ').1 j hlt
        · exact ⟨i, z, hcol ζ hζ, hcol ζ' hζ'⟩

/-- The points of a pair, followed back to an ancestor `N` collisions before, have the same next
obstacle, in the lift, at each of the times `0,…,N-1`. -/
theorem IsAncestor.chain_next (hT : T.Adm P) {N : ℕ} (h₀ : T.IsPair P ℓ₀) (hℓ : T.IsPair P ℓ)
    (h : T.IsAncestor P N ℓ₀ ℓ) : ∃ Y : E2 → E2, T.BackTo P N Y ℓ₀ ℓ ∧
      ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, ∀ i < N, T.SameNext
        ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)))
        ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ'))) := by
  obtain ⟨Y, hY⟩ := h.chain hT h₀ hℓ
  obtain ⟨s, hd, hor⟩ := h
  obtain ⟨-, n, Z, hZ, hnx⟩ := hd.chain_next hT (h₀.hasPast hT) hℓ.std.isGen
  have hΩ : ∀ ξ ∈ ℓ₀.D, ℓ₀.phase ξ ∈ T.Omega := fun ξ hξ => by
    obtain ⟨w, hw, -, e, hn, hle⟩ := (h₀.hasPast hT).base hξ
    rw [e]
    exact flow0_mem_Omega (M_subset_Omega (MPos_subset_M hw)) (P.sf_pos.le.trans hle) hn
  have hN : ∀ ζ ∈ ℓ.D, T.xf P.sf ℓ.toStdGraph ζ =
      (T.Fb P.sf)^[N] (T.xf P.sf ℓ₀.toStdGraph (Z ζ)) := fun ζ hζ => by
    obtain ⟨ξ, hξ, e1, e2⟩ := hor ζ hζ
    have := ℓ₀.phase_injective (hT.flow_inj (hΩ ξ hξ) (hΩ _ (hZ ζ hζ).1) hd.time_nonneg
      (e1.symm.trans (hZ ζ hζ).2.2))
    rw [← this, e2]
  have hYZ : ∀ ζ ∈ ℓ.D, Y ζ = Z ζ := fun ζ hζ =>
    h₀.eq_of_xf_eq hT (hY ζ hζ).1 (hZ ζ hζ).1 (h₀.eq_of_iterate hT (hY ζ hζ).1 (hZ ζ hζ).1
      ((hY ζ hζ).2.1.symm.trans (hN ζ hζ)))
  obtain rfl : n = N := by
    rcases lt_trichotomy n N with hlt | heq | hgt
    · refine (hℓ.not_periodic hT (p := N - n) (by omega) fun ζ hζ => ?_).elim
      conv_lhs => rw [(hZ ζ hζ).2.1]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hN ζ hζ]
    · exact heq
    · refine (hℓ.not_periodic hT (p := n - N) (by omega) fun ζ hζ => ?_).elim
      conv_lhs => rw [hN ζ hζ]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, (hZ ζ hζ).2.1]
  refine ⟨Y, hY, fun ζ hζ ζ' hζ' i hi => ?_⟩
  rw [hYZ ζ hζ, hYZ ζ' hζ']
  exact hnx ζ hζ ζ' hζ' i hi

/-- `Table.IsPair.exists_density` for a function `g` on the phase space, only Borel. -/
private lemma IsPair.exists_density_meas (hT : T.Adm P) (h : T.IsPair P ℓ) (n : ℕ)
    {g : E3 × E3 → ℝ} (hg : Measurable g) : ∃ D : E3 × E3 → ℝ, Measurable D ∧
      ∀ ξ ∈ ℓ.D, D ((T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ)) =
        g (T.xf P.sf ℓ.toStdGraph ξ) := by
  have := h.std.isGen.graph.measurableSet.standardBorel
  have hx : Measurable fun ξ : ℓ.D => T.xf P.sf ℓ.toStdGraph ξ :=
    (continuousOn_iff_continuous_domRestrict.1 (h.continuousOn_xf hT)).measurable
  have e : ∀ ξ ∈ ℓ.D, (T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) =
      (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) := fun ξ hξ =>
    iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin
      (h.flat_point hT hξ).2.2.1 n
  have hm : Measurable fun ξ : ℓ.D => (T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) :=
    (measurable_Fbs.iterate n).comp hx
  have hi : Function.Injective fun ξ : ℓ.D => (T.Fbs P.sf)^[n] (T.xf P.sf ℓ.toStdGraph ξ) := by
    intro ξ ζ he
    simp only [e ξ ξ.2, e ζ ζ.2] at he
    exact Subtype.ext (h.injOn_xf hT ξ.2 ζ.2 (h.eq_of_iterate hT ξ.2 ζ.2 he))
  obtain ⟨D, hD, hD'⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (hg.comp hx) fun _ => ⟨0⟩
  refine ⟨D, hD, fun ξ hξ => ?_⟩
  rw [← e ξ hξ]
  exact congrFun hD' ⟨ξ, hξ⟩

/-- The image of `g μ^♭_𝒢` under `𝓕_♭^n` is `∑ p_j g(x_{π j} ∘ Y_j) μ^♭_{ℓ_j}`, over the
descendants, where `Y_j` is the map to the ancestor; the points of `ℓ_j` have the same past. -/
theorem Evolution.push_meas (hT : T.Adm P) {w : WParams} {k₀ : ℕ} {C₀ : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₀ 𝒜) (n : ℕ) {g : E3 × E3 → ℝ} (hg : Measurable g) :
    ∃ (π : (𝒜 n).ι → (𝒜 0).ι) (Y : (𝒜 n).ι → E2 → E2),
      (∀ j, T.BackTo P n (Y j) ((𝒜 0).pair (π j)) ((𝒜 n).pair j)) ∧
      (∀ j, ∀ ζ ∈ ((𝒜 n).pair j).D, ∀ ζ' ∈ ((𝒜 n).pair j).D, ∀ i < n, T.SameNext
        ((T.Fb P.sf)^[i] (T.xf P.sf ((𝒜 0).pair (π j)).toStdGraph (Y j ζ)))
        ((T.Fb P.sf)^[i] (T.xf P.sf ((𝒜 0).pair (π j)).toStdGraph (Y j ζ')))) ∧
      Measure.map (T.Fb P.sf)^[n]
          ((T.flatMeasColl P.sf (𝒜 0)).withDensity fun x => ENNReal.ofReal (g x)) =
        T.wMeas P (𝒜 n) fun j ζ => g (T.xf P.sf ((𝒜 0).pair (π j)).toStdGraph (Y j ζ)) := by
  have hsp := hE.split 0 n
  rw [zero_add] at hsp
  obtain ⟨π, hπ, hm, -⟩ := hsp
  have hp := hE.pairs 0
  choose Y hY hnx using fun j => (hπ j).chain_next hT (hp (π j)) (hE.pairs n j)
  choose D hD hDd using fun i => (hp i).exists_density_meas hT n hg
  refine ⟨π, Y, hY, hnx, ?_⟩
  have := (𝒜 0).countable
  have e0 : ((T.flatMeasColl P.sf (𝒜 0)).withDensity fun x => ENNReal.ofReal (g x)) =
      T.wMeas P (𝒜 0) fun i ξ => g (T.xf P.sf ((𝒜 0).pair i).toStdGraph ξ) := by
    rw [flatMeasColl, withDensity_sum, wMeas]
    refine congrArg _ (funext fun i => ?_)
    rw [withDensity_smul_measure, (hp i).flatW_eq hT hg fun _ _ => rfl]
  have hae := ae_sigma_wMeas hT hp fun i ξ => g (T.xf P.sf ((𝒜 0).pair i).toStdGraph ξ)
  rw [e0]
  unfold wMeas at hae ⊢
  rw [Measure.map_sum (hT.iterate_Fb_ae hae n).1, ← sum_fiber π]
  refine congrArg _ (funext fun i => ?_)
  rw [Measure.map_smul _ (hT.iterate_Fb_ae ((hp i).ae_sigma_flatW hT _) n).1,
    (hp i).map_flatW hT (hD i) (hDd i), ← withDensity_smul_measure, ← hm i, withDensity_sum]
  refine congrArg _ (funext fun j => ?_)
  obtain ⟨j, rfl⟩ := j
  rw [withDensity_smul_measure, (hE.pairs n j).flatW_eq hT (hD (π j)) fun ζ hζ => ?_]
  rw [(hY j ζ hζ).2.1]
  exact hDd _ _ (hY j ζ hζ).1

end Table

end Billiard3D
