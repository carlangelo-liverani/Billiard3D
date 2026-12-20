module

public import Billiard3D.WStep.CollidingSide
public import Billiard3D.WStep.FreeSide
public import Billiard3D.WStep.LayerCuts

/-!
# One step contracts `W` (Paper `lem:cut-contribution`, `prop:W-step`)

* `Table.cut_contribution`: the offset can be chosen so that the cuts of the two sides of a step of type N
  weigh at most `C δ^{1-2γ} 𝔓(A^c) + 4√2 δ⁻¹`.
* `Table.new_boundary`: Paper `lem:cut-contribution`, for all the types of steps.
* `Table.type_N`, `Table.type_FT`: the estimate of `W(Φ_t ℓ)` in the three types of step (Paper `sec:W-proof`).
* `Table.W_step`: Paper `prop:W-step`.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- `𝒢` is the family `Φ_t ℓ` of Paper `def:cutting-rule`, for the data `𝒟`, up to the values of `G_U` outside the
domains: a family of standard pairs, children of `ℓ`, with measure `(Φ_t)_* μ_ℓ`, whose pairs are the pairs
`ℓ_U` of `Table.sideColl`, on the two sides in type N and on `D` in types F, T. -/
def IsImageFamily (T : Table) (P : Params) (ℓ : StdPair) (t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ)
    (𝒟 : T.CutData P) (𝒢 : Coll) : Prop :=
  P.IsGenFamily 𝒢 ∧ (∀ j, P.IsStdPairOf T (𝒢.pair j) ∧ T.IsChild P ℓ t (𝒢.pair j)) ∧
  𝒢.meas = Measure.map (T.flow t) ℓ.meas ∧
  ((T.TypeN ℓ.toStdGraph P.δ t i z ∧ ∃ (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒮c 𝒮m : Set (Set E2))
      (h1 : T.RefStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R)
      (h2 : T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R)
      (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
      (hSc : T.IsPieces P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮c)
      (hSm : T.IsPieces P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮m)
      (chc : T.Charts ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮c)
      (chm : T.Charts ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮m)
      (f : ((sideColl h1 hδ hSc chc).union (sideColl h2 hδ hSm chm)).ι → StdPair),
      (∀ j, (((sideColl h1 hδ hSc chc).union (sideColl h2 hδ hSm chm)).pair j).SameOn (f j)) ∧
      𝒢 = ((sideColl h1 hδ hSc chc).union (sideColl h2 hδ hSm chm)).withPairs f) ∨
   ((T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z) ∧ ∃ (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3)
      (𝒮 : Set (Set E2)) (h : T.RefStep P ℓ t i z ℓ.D ξ₀ R) (hδ : P.δ ≤ T.δsq P.toTableConst P.a P.b)
      (hS : T.IsPieces P ℓ t i z ℓ.D ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t ℓ.D ξ₀ R 𝒮)
      (f : (sideColl h hδ hS ch).ι → StdPair), (∀ j, ((sideColl h hδ hS ch).pair j).SameOn (f j)) ∧
      𝒢 = (sideColl h hδ hS ch).withPairs f))

/-- The weight of the cuts in `D'_c` is at most the sum of the weights of the curves `{c = c_k}` and of the
straight grid. -/
lemma lintegral_cuts_tang_le {A : Set E2} {f : E2 → ℝ} {c : ℕ → ℝ} (hc : StrictAnti c)
    (hc0 : Tendsto c atTop (𝓝 0)) (hf : ∀ ζ ∈ A, 0 < f ζ) {a : E2} {l : ℝ} (hl : 0 < l) (ρ : E2 → ℝ≥0∞) :
    ∫⁻ y in A \ ⋃₀ tangPieces A f c a l, ρ y ∂μH[1] ≤
      ∑' k, ∫⁻ y in {ζ ∈ A | f ζ = c k}, ρ y ∂μH[1] + ∫⁻ y in A ∩ gridLines a l, ρ y ∂μH[1] := by
  have hsub : A \ ⋃₀ tangPieces A f c a l ⊆ (⋃ k, {ζ ∈ A | f ζ = c k}) ∪ A ∩ gridLines a l := by
    rw [cuts_tang hc hc0 hf hl]
    rintro ζ ⟨hζ, ⟨k, hk⟩ | h⟩
    · exact .inl (mem_iUnion.2 ⟨k, hζ, hk⟩)
    · exact .inr ⟨hζ, h⟩
  exact (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add (lintegral_iUnion_le _ _) le_rfl))

/-- The weight of the cuts of a step of type N, for Paper `lem:cut-contribution` (`Table.new_boundary`), without
the factor `2 (1 + C δ)` of Paper `lem:child-weight` (`eq:new-weight`).
There are `C`, `δ₀`, which do not depend on `δ`, such that, for `δ ≤ δ₀`, the offset of the straight grid can be
chosen so that the cuts in `D'_c` and those in `D'_f` together weigh at most
`C δ^{1-2γ} 𝔓(A^c) + 4√2 δ⁻¹`. (Types F and T: `grid_cuts_one`.) -/
theorem cut_contribution (T : Table) (P₀ : Params) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ (ℓ : StdPair) (t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3), P.IsStdPairOf T ℓ →
      T.RefStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R →
      T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R → T.TypeN ℓ.toStdGraph P.δ t i z →
      ∃ (𝒟 : T.CutData P) (𝒮c 𝒮m : Set (Set E2)),
        T.IsPieces P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮c ∧
        T.IsPieces P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮m ∧
        T.cutW ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮c + T.cutW ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮m ≤
          ENNReal.ofReal (C * P.δ ^ (1 - 2 * P.γ) * ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) +
            4 * √2 * P.δ⁻¹) := by
  obtain ⟨C, hC, δ₀, hδ₀, key⟩ := RefStep.layer_cuts T P₀
  refine ⟨C, hC, δ₀, hδ₀, fun P hP hδ ℓ t i z ξ₀ R hℓ hc hm hN => ?_⟩
  have hδ0 := P.δ_pos
  have hl := l₀_pos hδ0
  have hg := hℓ.isGen
  obtain ⟨c, hcs, -⟩ := existsUnique_isLayerSeq (γ := P.γ) (δ := P.δ) (by linarith [P.γ_lt]) hδ0
  obtain ⟨J, hJ⟩ : ∃ J, J = T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dc ℓ.toStdGraph i z := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = fun ζ => T.cosAt ℓ.toStdGraph i z
    (T.Ups ℓ.toStdGraph t R ξ₀ (T.Dc ℓ.toStdGraph i z) ζ) := ⟨_, rfl⟩
  have hsum := key P hP hδ ℓ t i z ξ₀ R hℓ hc hN c hcs J f _ hJ hf rfl
  have hJo : IsOpen J := hJ ▸ hc.diffeo.2.1
  have hJm : IsOpen (T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dm ℓ.toStdGraph i z) := hm.diffeo.2.1
  have hdisj : Disjoint (T.Dc ℓ.toStdGraph i z) (T.Dm ℓ.toStdGraph i z) :=
    disjoint_left.2 fun x h1 h2 => lt_asymm h1.2 h2.2
  obtain ⟨-, a, ha, hgrid⟩ := hc.grid_cuts hm hdisj hJo.measurableSet hJm.measurableSet
    hJ.subset subset_rfl
  have ha' : ∀ i, a i ∈ Ico 0 (l₀ P.δ) := fun i => by
    fin_cases i
    · exact ha.1
    · exact ha.2
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : T.CutData P, 𝒟 = ⟨c, a, hcs, ha'⟩ := ⟨_, rfl⟩
  have hpos : ∀ ζ ∈ J, 0 < f ζ := fun ζ hζ => by
    rw [hf]
    rw [hJ] at hζ
    exact (colPt hc.st.const hc.st.gen hc.st.small₀ hc.st.step hN.1 (StarStep.Ups_mem hζ)).cos_pos
  have hlim : Tendsto c atTop (𝓝 0) := by
    obtain ⟨C, -, hs⟩ := sum_layers P.γ_pos P.γ_lt
    exact ((hs P.δ hδ0 (by linarith [hc.st.const.two_δ_le i])).2 c hcs).2.1
  refine ⟨𝒟, tangPieces J f c a (l₀ P.δ),
    straightPieces a (l₀ P.δ) (T.Fu ℓ.toStdGraph t R ξ₀ '' T.Dm ℓ.toStdGraph i z),
    .inl ⟨hN, rfl, by rw [h𝒟, hJ, hf]⟩, .inr ⟨.inl ⟨hN, rfl⟩, by rw [h𝒟]⟩, ?_⟩
  have e1 := lintegral_cuts_tang_le (a := a) hcs.strictAnti hlim hpos hl
    fun ζ => ENNReal.ofReal ((T.imPair t R ξ₀ (T.Dc ℓ.toStdGraph i z) ℓ).ρ ζ)
  have hA0 := hg.bdryOn_nonneg (isCurve_Ac (T := T) (i := i) (z := z) hg)
  have hp := Real.rpow_nonneg hδ0.le (1 - 2 * P.γ)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold cutW
  rw [← hJ, cuts_straight hl]
  refine (add_le_add_left e1 _).trans ?_
  rw [add_assoc]
  exact add_le_add hsum hgrid

/-- `ϱ_δ → 1` and `θ_δ → 0` as `δ → 0`, uniformly in the pair. -/
lemma exists_rho_small (T : Table) (P₀ : Params) {G A η σ : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → ∀ θ, 0 ≤ θ →
      θ ≤ 2 * T.Cn P.toTableConst P.b * (1 + P.Z) * P.δ ^ P.γ →
      P.rhoD θ * (1 + G + A * θ) ≤ 1 + G + η ∧ 2 * θ ≤ σ := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * T.Cn P₀.toTableConst P₀.b * (1 + P₀.Z) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have := T.Cn_nonneg (c := P₀.toTableConst) P₀.b_pos
    have := P₀.Z_pos
    rw [hK]; positivity
  have hγ := P₀.γ_pos
  have t1 : Tendsto (fun x : ℝ => x ^ P₀.γ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 P₀.γ (.inr hγ.le)).tendsto
    rw [Real.zero_rpow hγ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun x : ℝ => (2 * x) ^ P₀.γ) (𝓝[>] 0) (𝓝 0) := by
    have := t1.const_mul (2 ^ P₀.γ)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.mul_rpow two_pos.le (le_of_lt hx)]
  have t3 : Tendsto (fun x : ℝ => Real.exp (P₀.c * (2 * x) ^ P₀.γ) * (1 - K * x ^ P₀.γ)⁻¹ *
      (1 + G + A * (K * x ^ P₀.γ))) (𝓝[>] 0) (𝓝 (1 + G)) := by
    have e1 := (Real.continuous_exp.tendsto _).comp (t2.const_mul P₀.c)
    have e2 := ((t1.const_mul K).const_sub 1).inv₀ (by norm_num)
    have e3 := (((t1.const_mul K).const_mul A).const_add (1 + G))
    simpa using (e1.mul e2).mul e3
  have h1 := (t3.eventually_lt_const (show 1 + G < 1 + G + η by linarith)).and
    ((t1.const_mul K).eventually_lt_const (show K * 0 < min 1 (σ / 2) by
      rw [mul_zero]; exact lt_min one_pos (half_pos hσ)))
  obtain ⟨δ₁, hδ₁, h2⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h1
  refine ⟨δ₁ / 2, half_pos hδ₁, fun P hP hδ θ hθ0 hθ => ?_⟩
  have hδ0 := P.δ_pos
  obtain ⟨k1, k2⟩ := h2 ⟨hδ0, by linarith⟩
  obtain ⟨e1, -, e3, e4, e5, e6⟩ := hP
  rw [e1, e3, e4, e5, ← hK] at hθ
  obtain ⟨k3, k4⟩ := lt_min_iff.1 k2
  refine ⟨le_trans ?_ k1.le, by linarith⟩
  rw [Params.rhoD, Params.distE, e5, e6]
  have h3 : 0 < 1 - K * P.δ ^ P₀.γ := by linarith
  gcongr

/-- `(21/10) (4√2) ≤ 12`: the constant of the grid in Paper `lem:cut-contribution`. -/
lemma grid_const_le {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) : M * (21 / 10) * (4 * √2 * x) ≤ 12 * M * x := by
  have h : √2 ≤ 1.415 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have := mul_le_mul_of_nonneg_right h (mul_nonneg hM hx)
  have := mul_nonneg hM hx
  linarith

/-- `∑_U P_U^{new}` of Paper `eq:old-new`, over the children that come from `D_* = Ds`, i.e. over the connected
components `U` of the pieces `𝒮`. Here `P_U^{new} = ∫_{∂V_U ∩ D_*} ρ ‖T_U t̂‖ / |det T_U| dℋ¹`, with `V_U = Υ(U)`,
`t̂` its unit tangent and `T_U` the differential of `𝓕^u_G` in the chart of the child, based at `Υ(ζ_U)`. -/
def newW (T : Table) (ℓ : StdPair) (t : ℝ) (Ds : Set E2) (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3) (𝒮 : Set (Set E2))
    (ch : T.Charts ℓ t Ds ξ₀ R 𝒮) : ℝ≥0∞ :=
  ∑' U : components 𝒮, ∫⁻ x in frontier (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U) ∩ Ds, ENNReal.ofReal (ℓ.ρ x) *
    cwt (T.Fu ℓ.toStdGraph t (ch.rot U) (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)))
      (Billiard3D.unitNormal (frontier (T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U))) x ∂μH[1]

/-- Paper `lem:child-weight` (`eq:new-weight`), with the constant `21/10`. -/
lemma SideStep.newW_le {T : Table} {ℓ₀ ℓ : StdPair} {P : Params} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
    {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}
    (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (hq : (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) ≤ 21 / 20) :
    T.newW ℓ t Ds ξ₀ R 𝒮 ch ≤ ENNReal.ofReal (21 / 10) * T.cutW ℓ t Ds ξ₀ R 𝒮 := by
  choose F hF using fun U => (h.child_ref ch U).2.chartStep.exists_ext
  have hDo := h.ref.st.isOpen
  refine le_trans (le_of_eq ?_) ((h.sum_new ch (fun _ => rfl) hF).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _))
  refine tsum_congr fun U => setLIntegral_congr_fun
    (isClosed_frontier.measurableSet.inter hDo.measurableSet) fun x hx => ?_
  have e : fderiv ℝ (F U) x = fderiv ℝ (T.Fu ℓ.toStdGraph t (ch.rot U)
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U))) x := Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [hDo.mem_nhds hx.2] with w hw using (hF U).eqOn hw)
  simp only [cwt, e, h.ref.st.gen.ρbar_eq (h.ref.st.subset hx.2)]

/-- **Paper `lem:cut-contribution`** (The contribution of the cuts.) Let `ℓ` be a standard pair, descendant of a
ready initial-standard pair, and `t` an admissible step for `ℓ`, of any type. The offset `a ∈ [0,l₀)²`, which is
part of the data `𝒟` of the cutting rule, can be chosen so that the sum of `P_U^{new}` over all the children of
`ℓ` is at most `ε 𝔓(ℓ) + 12 δ⁻¹`, where `ε` is as small as we like if `δ ≤ δ₀(ε)`: this is the `o(1)` of the
paper, uniform in `ℓ` and `t`. In type N the children come from the pieces `𝒮c` of `D'_c` and `𝒮m` of `D'_f`
(Paper `def:cutting-rule`), in types F and T from the pieces `𝒮` of `𝓕^u_G(D)`. The reference chart can be based
at any point `ξ₀` of `D`, in particular at `0`, and the charts of the children are arbitrary. -/
theorem new_boundary (T : Table) (P₀ : Params) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.IsConst P.toTableConst →
      T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z →
      T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ), P.IsInitialPairOf T ℓ₀ → T.IsReady P.toTableConst ℓ₀.toStdGraph →
      T.Descends P ℓ₀ s ℓ → P.IsStdPairOf T ℓ → T.IsStepOn P.toTableConst ℓ.toStdGraph t i z →
      ∀ (ξ₀ : E2) (R : E3 ≃ₗᵢ[ℝ] E3), ξ₀ ∈ ℓ.D → R e3 = T.imVel ℓ.toStdGraph t ξ₀ →
      ∃ 𝒟 : T.CutData P,
        (T.TypeN ℓ.toStdGraph P.δ t i z ∧ ∃ 𝒮c 𝒮m : Set (Set E2),
          T.IsPieces P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮c ∧
          T.IsPieces P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒟 𝒮m ∧
          ∀ (chc : T.Charts ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮c)
            (chm : T.Charts ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮m),
            T.newW ℓ t (T.Dc ℓ.toStdGraph i z) ξ₀ R 𝒮c chc + T.newW ℓ t (T.Dm ℓ.toStdGraph i z) ξ₀ R 𝒮m chm ≤
              ENNReal.ofReal (ε * ℓ.bdry + 12 * P.δ⁻¹)) ∨
        ((T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z) ∧ ∃ 𝒮 : Set (Set E2),
          T.IsPieces P ℓ t i z ℓ.D ξ₀ R 𝒟 𝒮 ∧ ∀ ch : T.Charts ℓ t ℓ.D ξ₀ R 𝒮,
            T.newW ℓ t ℓ.D ξ₀ R 𝒮 ch ≤ ENNReal.ofReal (ε * ℓ.bdry + 12 * P.δ⁻¹)) := by
  obtain ⟨C, hC, δ₁, hδ₁, kcut⟩ := cut_contribution T P₀
  obtain ⟨δ₂, hδ₂, kfree⟩ := exists_freeSmall T P₀ ⟨1, le_rfl⟩ one_pos
  have he : 0 < 1 - 2 * P₀.γ := by linarith [P₀.γ_lt]
  obtain ⟨δ₄, h₄⟩ : ∃ δ₄, δ₄ = (ε / (21 / 10 * C)) ^ (1 / (1 - 2 * P₀.γ)) := ⟨_, rfl⟩
  have hδ₄ : 0 < δ₄ := by rw [h₄]; positivity
  have hstd : 0 < T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ := δstd_pos P₀.a_pos P₀.b_pos P₀.Z_pos.le
  refine ⟨min (min δ₁ δ₂) (min δ₄ (T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ)),
    by positivity, fun P hP hδ hT hZ hc ℓ₀ ℓ s t i z h₀ hr₀ hd hℓ hst ξ₀ R hξ₀ hR => ?_⟩
  have d1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq := (kfree P hP (hδ.trans ((min_le_left _ _).trans (min_le_right _ _)))).dist_le
  have d4 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d5 : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ := by
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := hP
    rw [e1, e2, e3, e4, e5]; exact hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ0 := P.δ_pos
  have hg := hℓ.isGen
  have hδ2 : P.δ ≤ T.δgr P.toTableConst P.a P.b := (d5.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ3 := (d5.trans (min_le_left _ _)).trans T.δsq_le_ref
  have hb0 : 0 ≤ ℓ.bdry := hg.bdry_nonneg
  have hgr := grid_const_le zero_le_one (inv_pos.2 hδ0).le
  by_cases hN : T.TypeN ℓ.toStdGraph P.δ t i z
  · have r1 : T.RefStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) ξ₀ R :=
      ⟨⟨hT, hg, hδ2, hst, .inl ⟨hN, .inl rfl⟩⟩, hδ3, hξ₀, hR⟩
    have r2 : T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) ξ₀ R :=
      ⟨⟨hT, hg, hδ2, hst, .inl ⟨hN, .inr rfl⟩⟩, hδ3, hξ₀, hR⟩
    obtain ⟨𝒟, 𝒮c, 𝒮m, s1, s2, hcuts⟩ := kcut P hP d1 ℓ t i z ξ₀ R hℓ r1 r2 hN
    refine ⟨𝒟, .inl ⟨hN, 𝒮c, 𝒮m, s1, s2, fun c1 c2 => ?_⟩⟩
    have S1 : T.SideStep P ℓ₀ s ℓ t i z _ ξ₀ R 𝒟 𝒮c := ⟨hZ, hc, d5, h₀, hr₀, hd, hℓ, r1, s1⟩
    have S2 : T.SideStep P ℓ₀ s ℓ t i z _ ξ₀ R 𝒟 𝒮m := ⟨hZ, hc, d5, h₀, hr₀, hd, hℓ, r2, s2⟩
    have hA0 := hg.bdryOn_nonneg (isCurve_Ac (T := T) (i := i) (z := z) hg)
    have hAn0 := hg.bdryOn_nonneg (isCurve_An (T := T) (i := i) (z := z) hg)
    have hsum := (bdryOn_Ac_add_An (T := T) (i := i) (z := z) hg).1
    have hpow : 21 / 10 * (C * P.δ ^ (1 - 2 * P.γ)) ≤ ε := by
      have hγ : P.γ = P₀.γ := hP.2.2.2.2.1
      have h5 := Real.rpow_le_rpow hδ0.le d4 he.le
      rw [h₄, ← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one,
        le_div_iff₀ (by positivity)] at h5
      rw [hγ]; linarith
    refine (add_le_add (S1.newW_le c1 hq) (S2.newW_le c2 hq)).trans ?_
    rw [← mul_add]
    refine (mul_le_mul_right hcuts _).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q2 := mul_le_mul_of_nonneg_right hpow hA0
    have q4 := mul_le_mul_of_nonneg_left (show ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) ≤ ℓ.bdry by linarith) hε.le
    linear_combination q2 + q4 + hgr
  · have hFT : T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z := by
      have := T.types_cases ℓ.toStdGraph P.δ t i z
      tauto
    have r1 : T.RefStep P ℓ t i z ℓ.D ξ₀ R := ⟨⟨hT, hg, hδ2, hst, .inr ⟨hFT, rfl⟩⟩, hδ3, hξ₀, hR⟩
    obtain ⟨a, ha, hgrid⟩ := grid_cuts_one r1.chartStep
    have ha' : ∀ i, a i ∈ Ico 0 (l₀ P.δ) := fun i => by
      fin_cases i
      · exact ha.1
      · exact ha.2
    obtain ⟨c, hcs, -⟩ := existsUnique_isLayerSeq (γ := P.γ) (δ := P.δ) (by linarith [P.γ_lt]) hδ0
    obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : T.CutData P, 𝒟 = ⟨c, a, hcs, ha'⟩ := ⟨_, rfl⟩
    have hS : T.IsPieces P ℓ t i z ℓ.D ξ₀ R 𝒟
        (straightPieces a (l₀ P.δ) (T.Fu ℓ.toStdGraph t R ξ₀ '' ℓ.D)) :=
      .inr ⟨.inr ⟨hFT, rfl⟩, by rw [h𝒟]⟩
    refine ⟨𝒟, .inr ⟨hFT, _, hS, fun ch => ?_⟩⟩
    have S1 : T.SideStep P ℓ₀ s ℓ t i z _ ξ₀ R 𝒟 _ := ⟨hZ, hc, d5, h₀, hr₀, hd, hℓ, r1, hS⟩
    have hcut : T.cutW ℓ t ℓ.D ξ₀ R (straightPieces a (l₀ P.δ) (T.Fu ℓ.toStdGraph t R ξ₀ '' ℓ.D)) ≤
        ENNReal.ofReal (4 * √2 * P.δ⁻¹) := by
      unfold cutW
      rw [cuts_straight (l₀_pos hδ0)]
      exact hgrid
    refine (S1.newW_le ch hq).trans ((mul_le_mul_right hcut _).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hε.le hb0])

/-- Paper `sec:W-proof`, steps of type N. For each `ε > 0` and each `Λ` there is `δ₀ > 0` such that, if
`δ ≤ δ₀` and the step is of type N, the offset of the straight grid can be chosen so that `Φ_t ℓ` is a family
of standard pairs, children of `ℓ`, with
`W(Φ_t ℓ) ≤ [ν ϱ_δ (1 + 2 Λ^{-1/2} + 2 Λ θ_δ) + ε] W(ℓ) + 12 (1 + Λ) δ⁻¹`. -/
theorem type_N (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.IsConst P.toTableConst →
      T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z →
      T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ), P.IsInitialPairOf T ℓ₀ → T.IsReady P.toTableConst ℓ₀.toStdGraph →
      T.Descends P ℓ₀ s ℓ → P.IsStdPairOf T ℓ → T.IsStepOn P.toTableConst ℓ.toStdGraph t i z →
      T.TypeN ℓ.toStdGraph P.δ t i z →
      ∃ (𝒟 : T.CutData P) (𝒢 : Coll), T.IsImageFamily P ℓ t i z 𝒟 𝒢 ∧
        𝒢.W w ≤ ENNReal.ofReal ((P.νe P.a * (P.rhoD (T.thetaD ℓ.toStdGraph i z) *
          (1 + 2 * w.Λ ^ (-(1 / 2) : ℝ) + 2 * w.Λ * T.thetaD ℓ.toStdGraph i z)) + ε) * w.pairW ℓ +
            12 * (1 + w.Λ) * P.δ⁻¹) := by
  obtain ⟨C, hC, δ₁, hδ₁, kcut⟩ := cut_contribution T P₀
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨δ₂, hδ₂, kcol⟩ := colliding_side T P₀ w hε3
  obtain ⟨δ₃, hδ₃, kmis⟩ := missing_side T P₀ w hε3
  obtain ⟨δ₅, hδ₅, kρ⟩ := exists_rho_small T P₀ (G := 0) (A := 0) (η := 1) le_rfl le_rfl one_pos
    (Real.rpow_pos_of_pos w.Λ_pos (-(1 / 2)))
  obtain ⟨M, hMd⟩ : ∃ M, M = (1 + w.Λ) * (21 / 10) := ⟨_, rfl⟩
  have hM : 0 < M := by have := w.one_add_Λ_pos; rw [hMd]; positivity
  have he : 0 < 1 - 2 * P₀.γ := by linarith [P₀.γ_lt]
  obtain ⟨δ₄, h₄⟩ : ∃ δ₄, δ₄ = (ε / 3 / (M * C)) ^ (1 / (1 - 2 * P₀.γ)) := ⟨_, rfl⟩
  have hδ₄ : 0 < δ₄ := by rw [h₄]; positivity
  have hstd : 0 < T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ := δstd_pos P₀.a_pos P₀.b_pos P₀.Z_pos.le
  refine ⟨min (min (min δ₁ δ₅) δ₂) (min (min δ₃ δ₄) (T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ)),
    by positivity, fun P hP hδ hT hZ hc ℓ₀ ℓ s t i z h₀ hr₀ hd hℓ hst hN => ?_⟩
  have d1 := hδ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have d6 := hδ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have d2 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := hδ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have d4 := hδ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have d5 : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ := by
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := hP
    rw [e1, e2, e3, e4, e5]; exact hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ0 := P.δ_pos
  have hg := hℓ.isGen
  have hδ1 := d5.trans (min_le_left _ _)
  have hδ2 : P.δ ≤ T.δgr P.toTableConst P.a P.b := (d5.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ3 := hδ1.trans T.δsq_le_ref
  have hδc : P.δ ≤ T.δcut P.toTableConst P.b P.Z P.γ := (d5.trans (min_le_right _ _)).trans (min_le_right _ _)
  have k1 : T.StarStep P ℓ t i z (T.Dc ℓ.toStdGraph i z) := ⟨hT, hg, hδ2, hst, .inl ⟨hN, .inl rfl⟩⟩
  have k2 : T.StarStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) := ⟨hT, hg, hδ2, hst, .inl ⟨hN, .inr rfl⟩⟩
  obtain ⟨R, r1⟩ := k1.exists_refStep hδ3 hℓ.graph.zero_mem
  have r2 : T.RefStep P ℓ t i z (T.Dm ℓ.toStdGraph i z) 0 R := ⟨k2, hδ3, hℓ.graph.zero_mem, r1.rot⟩
  obtain ⟨𝒟, 𝒮c, 𝒮m, s1, s2, hcuts⟩ := kcut P hP d1 ℓ t i z 0 R hℓ r1 r2 hN
  obtain ⟨c1⟩ := exists_charts r1 hδ1 s1
  obtain ⟨c2⟩ := exists_charts r2 hδ1 s2
  have S1 : T.SideStep P ℓ₀ s ℓ t i z _ 0 R 𝒟 𝒮c := ⟨hZ, hc, d5, h₀, hr₀, hd, hℓ, r1, s1⟩
  have S2 : T.SideStep P ℓ₀ s ℓ t i z _ 0 R 𝒟 𝒮m := ⟨hZ, hc, d5, h₀, hr₀, hd, hℓ, r2, s2⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := children_family_N hZ hc d5 h₀ hr₀ hd hℓ hN r1 r2 s1 s2 c1 c2 rfl
  refine ⟨𝒟, _, ⟨f3, f2, f4, .inl ⟨hN, 0, R, _, _, r1, r2, hδ1, s1, s2, c1, c2, f, f1, rfl⟩⟩, ?_⟩
  -- a unit vector orthogonal to `ς̂_G(0)`
  have hNT := ((T.types hT hg k1.small₀ hst).2 hN).1
  have hδt := hδc.trans (min_le_left _ _)
  have hn1 := (theta_delta hT hg hNT hδt).1
  obtain ⟨u', hu', hun⟩ : ∃ u' : E2, ‖u'‖ = 1 ∧ ⟪T.normal₀ ℓ.toStdGraph i z, u'⟫ = 0 :=
    ⟨rot90 (T.normal₀ ℓ.toStdGraph i z), (norm_rot90 _).trans hn1, by
      rw [real_inner_comm, inner_rot90_self]⟩
  obtain ⟨u₀, hu₀, hmin, -⟩ := w.exists_pairW_eq hg.toIsGenStdPair
  have e1 := kcol P hP d2 ℓ₀ ℓ s t i z 0 R 𝒟 𝒮c S1 c1 hN u' hu' hun
  have e2 := kmis P hP d3 ℓ₀ ℓ s t i z 0 R 𝒟 𝒮m S2 c2 hN u₀ hu₀
  have hone := one_cut hT hℓ hNT hδc w (kρ P hP d6 _ (T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph)
    (theta_delta hT hg hNT hδt).2.2).2 hu₀ hmin hu' hun
  have hAc := isCurve_Ac (T := T) (i := i) (z := z) hg
  have hAn := isCurve_An (T := T) (i := i) (z := z) hg
  have hS := (dir_projection hT hℓ hNT hδc).2.2.1
  have hA0 := hg.bdryOn_nonneg hAc
  have hA0' := hg.dirBdryOn_nonneg hAc u'
  have hAn0 := hg.bdryOn_nonneg hAn
  have hAn0' := hg.dirBdryOn_nonneg hAn u₀
  have hS0 := hg.bdryOn_nonneg hS
  have hS0' := hg.dirBdryOn_nonneg hS u₀
  have hsum := (bdryOn_Ac_add_An (T := T) (i := i) (z := z) hg).1
  have hν := (P.νe_pos P.a_pos).le
  have hΛ := w.Λ_pos
  have hb0 : 0 ≤ ℓ.bdry := hg.bdry_nonneg
  have hbW := w.bdry_le_pairW hg.toIsGenStdPair
  have hpow : M * (C * P.δ ^ (1 - 2 * P.γ)) ≤ ε / 3 := by
    have hγ : P.γ = P₀.γ := hP.2.2.2.2.1
    have h5 := Real.rpow_le_rpow hδ0.le d4 he.le
    rw [h₄, ← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one,
      le_div_iff₀ (by positivity)] at h5
    rw [hγ]; linarith
  have hp := Real.rpow_nonneg hδ0.le (1 - 2 * P.γ)
  have hgr := grid_const_le w.one_add_Λ_pos.le (inv_pos.2 hδ0).le
  rw [Coll.withPairs_W f1 w, Coll.W_union]
  rw [← hMd] at e1 e2 hgr
  refine (add_le_add e1 e2).trans ?_
  rw [add_add_add_comm, ← mul_add]
  refine (add_le_add_right (mul_le_mul_right hcuts _) _).trans ?_
  rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have q1 := mul_le_mul_of_nonneg_left hone hν
  have q2 := mul_le_mul_of_nonneg_right hpow hA0
  have q3 := mul_le_mul_of_nonneg_left (show ℓ.bdryOn (T.Ac ℓ.toStdGraph i z) ≤ w.pairW ℓ by linarith) hε.le
  have q4 := mul_le_mul_of_nonneg_left hbW hε.le
  linear_combination q1 + q2 + (2 / 3) * q3 + (1 / 3) * q4 + hgr

/-- Paper `sec:W-proof`, steps of type F and T. For each `ε > 0` there is `δ₀ > 0` such that, if `δ ≤ δ₀` and
the step is of type F or T, the offset of the straight grid can be chosen so that `Φ_t ℓ` is a family of
standard pairs, children of `ℓ`, with `W(Φ_t ℓ) ≤ (ν + ε) W(ℓ) + 12 (1 + Λ) δ⁻¹`. -/
theorem type_FT (T : Table) (P₀ : Params) (w : WParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.IsConst P.toTableConst →
      T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z →
      T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k)
      (z : Fin 3 → ℤ), P.IsInitialPairOf T ℓ₀ → T.IsReady P.toTableConst ℓ₀.toStdGraph →
      T.Descends P ℓ₀ s ℓ → P.IsStdPairOf T ℓ → T.IsStepOn P.toTableConst ℓ.toStdGraph t i z →
      T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z →
      ∃ (𝒟 : T.CutData P) (𝒢 : Coll), T.IsImageFamily P ℓ t i z 𝒟 𝒢 ∧
        𝒢.W w ≤ ENNReal.ofReal ((P.νe P.a + ε) * w.pairW ℓ + 12 * (1 + w.Λ) * P.δ⁻¹) := by
  obtain ⟨δ₁, hδ₁, kFT⟩ := FT_side T P₀ w hε
  have hstd : 0 < T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ := δstd_pos P₀.a_pos P₀.b_pos P₀.Z_pos.le
  refine ⟨min δ₁ (T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ), by positivity,
    fun P hP hδ hT hZ hc ℓ₀ ℓ s t i z h₀ hr₀ hd hℓ hst hFT => ?_⟩
  have d1 := hδ.trans (min_le_left _ _)
  have d5 : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ := by
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := hP
    rw [e1, e2, e3, e4, e5]; exact hδ.trans (min_le_right _ _)
  have hδ0 := P.δ_pos
  have hg := hℓ.isGen
  have hδ1 := d5.trans (min_le_left _ _)
  have hδ2 : P.δ ≤ T.δgr P.toTableConst P.a P.b := (d5.trans (min_le_right _ _)).trans (min_le_left _ _)
  have k1 : T.StarStep P ℓ t i z ℓ.D := ⟨hT, hg, hδ2, hst, .inr ⟨hFT, rfl⟩⟩
  obtain ⟨R, r1⟩ := k1.exists_refStep (hδ1.trans T.δsq_le_ref) hℓ.graph.zero_mem
  obtain ⟨a, ha, hgrid⟩ := grid_cuts_one r1.chartStep
  have ha' : ∀ i, a i ∈ Ico 0 (l₀ P.δ) := fun i => by
    fin_cases i
    · exact ha.1
    · exact ha.2
  obtain ⟨c, hcs, -⟩ := existsUnique_isLayerSeq (γ := P.γ) (δ := P.δ) (by linarith [P.γ_lt]) hδ0
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : T.CutData P, 𝒟 = ⟨c, a, hcs, ha'⟩ := ⟨_, rfl⟩
  have hS : T.IsPieces P ℓ t i z ℓ.D 0 R 𝒟 (straightPieces a (l₀ P.δ) (T.Fu ℓ.toStdGraph t R 0 '' ℓ.D)) :=
    .inr ⟨.inr ⟨hFT, rfl⟩, by rw [h𝒟]⟩
  obtain ⟨ch⟩ := exists_charts r1 hδ1 hS
  have S1 : T.SideStep P ℓ₀ s ℓ t i z _ 0 R 𝒟 _ := ⟨hZ, hc, d5, h₀, hr₀, hd, hℓ, r1, hS⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := children_family_FT hZ hc d5 h₀ hr₀ hd hℓ r1 hS ch rfl
  refine ⟨𝒟, _, ⟨f3, f2, f4, .inr ⟨hFT, 0, R, _, r1, hδ1, hS, ch, f, f1, rfl⟩⟩, ?_⟩
  have hcut : T.cutW ℓ t ℓ.D 0 R (straightPieces a (l₀ P.δ) (T.Fu ℓ.toStdGraph t R 0 '' ℓ.D)) ≤
      ENNReal.ofReal (4 * √2 * P.δ⁻¹) := by
    unfold cutW
    rw [cuts_straight (l₀_pos hδ0)]
    exact hgrid
  have hW0 := w.pairW_nonneg hg.toIsGenStdPair
  have hbW := mul_le_mul_of_nonneg_left (w.bdry_le_pairW hg.toIsGenStdPair) hε.le
  have hb0 : 0 ≤ ℓ.bdry := hg.bdry_nonneg
  have hν := (P.νe_pos P.a_pos).le
  have hΛ := w.one_add_Λ_pos
  have hgr := grid_const_le hΛ.le (inv_pos.2 hδ0).le
  rw [Coll.withPairs_W f1 w]
  refine (kFT P hP d1 ℓ₀ ℓ s t i z 0 R 𝒟 _ S1 ch).trans ?_
  refine (add_le_add_right (mul_le_mul_right hcut _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Paper `prop:W-step`** There are `Λ ≥ 1` (the only parameter of `W`) and `θ ∈ (0,1)`, depending only on
the table constants and on the cone, such that the following holds. Let `Z ≥ Z_♭`, `𝔠 ≥ 𝔠_♭`. For `δ` small
enough (`δ ≤ δ₀`, with `δ₀` depending on all the other parameters), for every standard pair `ℓ`, descendant of
a ready initial-standard pair, and every admissible step `t` for `ℓ`, the offset of the cutting rule can be
chosen so that `Φ_t ℓ` is a family of standard pairs, children of `ℓ`, with
`W(Φ_t ℓ) ≤ θ W(ℓ) + C δ⁻¹`, `C = 12 (1 + Λ)`. As in the paper, `Λ = 64 (1-ν)⁻²` and `θ = (1+ν)/2`. -/
theorem W_step (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧ ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a →
      ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.IsConst P.toTableConst →
      T.Zflat P.toTableConst P.a P.b P.γ ≤ P.Z → T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
      ∀ (ℓ₀ ℓ : StdPair) (s t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ),
      P.IsInitialPairOf T ℓ₀ → T.IsReady P.toTableConst ℓ₀.toStdGraph →
      T.Descends P ℓ₀ s ℓ → P.IsStdPairOf T ℓ → T.IsStepOn P.toTableConst ℓ.toStdGraph t i z →
      ∃ (𝒟 : T.CutData P) (𝒢 : Coll), T.IsImageFamily P ℓ t i z 𝒟 𝒢 ∧
        𝒢.W w ≤ ENNReal.ofReal (θ * w.pairW ℓ + 12 * (1 + w.Λ) * P.δ⁻¹) := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = c.νe a := ⟨_, rfl⟩
  have hν0 : 0 < ν := hν ▸ c.νe_pos ha
  have hν1 : ν < 1 := hν ▸ c.νe_lt_one ha
  have hd0 : 0 < 1 - ν := by linarith
  -- `Λ = 64 (1-ν)⁻²`, so that `2 Λ^{-1/2} = (1-ν)/4`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ((1 - ν) / 8) ^ (-2 : ℝ) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ :=
    hΛ ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hΛσ : Λ ^ (-(1 / 2) : ℝ) = (1 - ν) / 8 := by
    rw [hΛ, ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨w, hw⟩ : ∃ w : WParams, w = ⟨Λ, hΛ1⟩ := ⟨_, rfl⟩
  have w1 : w.Λ ^ (-(1 / 2) : ℝ) = (1 - ν) / 8 := by rw [hw]; exact hΛσ
  have hε : 0 < (1 - ν) / 8 := by positivity
  refine ⟨w, (1 + ν) / 2, ⟨by linarith, by linarith⟩, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₁, hδ₁, kN⟩ := type_N T P₀ w hε
  obtain ⟨δ₂, hδ₂, kFT⟩ := type_FT T P₀ w hε
  obtain ⟨δ₃, hδ₃, kρ⟩ := exists_rho_small T P₀ (G := 2 * ((1 - ν) / 8)) (A := 2 * w.Λ) (by positivity)
    (mul_nonneg two_pos.le w.Λ_pos.le) hε one_pos
  have hstd : 0 < T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ := δstd_pos P₀.a_pos P₀.b_pos P₀.Z_pos.le
  refine ⟨min (min δ₁ δ₂) (min δ₃ (T.δstd P₀.toTableConst P₀.a P₀.b P₀.Z P₀.γ)), by positivity,
    fun P hP hδ hT hZ hc ℓ₀ ℓ s t i z h₀ hr₀ hdes hℓ hst => ?_⟩
  have d1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hνP : P.νe P.a = ν := by
    show P.toTableConst.νe P.a = ν
    rw [hP.1, hP.2.1, h1, h2, hν]
  have hW0 := w.pairW_nonneg hℓ.isGen.toIsGenStdPair
  by_cases hN : T.TypeN ℓ.toStdGraph P.δ t i z
  · obtain ⟨𝒟, 𝒢, g3, g4⟩ := kN P hP d1 hT hZ hc ℓ₀ ℓ s t i z h₀ hr₀ hdes hℓ hst hN
    refine ⟨𝒟, 𝒢, g3, g4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have d5 : P.δ ≤ T.δstd P.toTableConst P.a P.b P.Z P.γ := by
      obtain ⟨e1, e2, e3, e4, e5, -⟩ := hP
      rw [e1, e2, e3, e4, e5]; exact hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hδ₀ : P.δ ≤ P.δ₀ P.b :=
      ((d5.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδt : P.δ ≤ T.δtg P.toTableConst P.b :=
      ((d5.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hNT := ((T.types hT hℓ.isGen hδ₀ hst).2 hN).1
    have k := (kρ P hP d3 _ (T.thetaD_nonneg (i := i) (z := z) ℓ.toStdGraph)
      (theta_delta hT hℓ.isGen hNT hδt).2.2).1
    have k' := mul_le_mul_of_nonneg_left k hν0.le
    rw [w1, hνP]
    refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ hW0) _
    have h5 : ν * (1 + 2 * ((1 - ν) / 8) + (1 - ν) / 8) ≤ ν + 3 * ((1 - ν) / 8) := by nlinarith
    linarith
  · have hFT : T.TypeF ℓ.toStdGraph t ∨ T.TypeT ℓ.toStdGraph P.δ t i z := by
      have := T.types_cases ℓ.toStdGraph P.δ t i z
      tauto
    obtain ⟨𝒟, 𝒢, g3, g4⟩ := kFT P hP d2 hT hZ hc ℓ₀ ℓ s t i z h₀ hr₀ hdes hℓ hst hFT
    refine ⟨𝒟, 𝒢, g3, g4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [hνP]
    refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ hW0) _
    linarith

end Table

end Billiard3D
