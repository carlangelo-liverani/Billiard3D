module

public import Billiard3D.FirstEncounter.FirstShift
public import Billiard3D.Setting.SingularMeasure

/-!
# Good points and good cells (proof of Paper `prop:first`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

lemma isometry_tshift (v : Fin 3 → ℤ) : Isometry (tshift v) := Isometry.of_dist_eq fun x y => by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  exact Prod.ext (add_sub_add_right_eq_sub _ _ _) rfl

lemma norm_tshift_sub (v : Fin 3 → ℤ) (x y : E3 × E3) : ‖tshift v x - tshift v y‖ = ‖x - y‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, (isometry_tshift v).dist_eq]

lemma tshift_tshift (v w : Fin 3 → ℤ) (x : E3 × E3) : tshift v (tshift w x) = tshift (w + v) x :=
  Prod.ext (by simp only [tshift, lattice_add]; abel) rfl

lemma tshift_zero (x : E3 × E3) : tshift 0 x = x :=
  Prod.ext (by simp only [tshift, lattice_zero, add_zero]) rfl

lemma tshift_neg_self (v : Fin 3 → ℤ) (x : E3 × E3) : tshift (-v) (tshift v x) = x := by
  rw [tshift_tshift, add_neg_cancel, tshift_zero]

lemma tshift_self_neg (v : Fin 3 → ℤ) (x : E3 × E3) : tshift v (tshift (-v) x) = x := by
  rw [tshift_tshift, neg_add_cancel, tshift_zero]

lemma isPeriodic_of_invariant {A : Set (E3 × E3)} (h : ∀ v, ∀ x ∈ A, tshift v x ∈ A) :
    IsPeriodic A := fun v x => ⟨fun hx => by
  have := h (-v) _ hx; rwa [tshift_neg_self] at this, h v x⟩

/-- The neighbourhoods of a periodic set are periodic. -/
lemma isPeriodic_cthickening {A : Set (E3 × E3)} (h : ∀ v, ∀ x ∈ A, tshift v x ∈ A) (r : ℝ) :
    IsPeriodic (cthickening r A) := fun v x => by
  have e : tshift v '' A = A := by
    refine Subset.antisymm ?_ fun x hx => ⟨tshift (-v) x, h _ x hx, tshift_self_neg v x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h v x hx
  have e2 : infEDist (tshift v x) A = infEDist x A := by
    conv_lhs => rw [← e]
    exact infEDist_image (isometry_tshift v)
  show infEDist _ _ ≤ _ ↔ infEDist _ _ ≤ _
  rw [e2]

namespace Table

variable {T : Table} {τmin s : ℝ}

/-- `𝓕_♭` as a measurable map: the free flight `Φ_s` after `𝓕`. -/
def Fbs (T : Table) (s : ℝ) (z : E3 × E3) : E3 × E3 := flow0 s (T.F z)

/-- `𝓕_♭^{-j}` as a measurable map. -/
def Fbsinv (T : Table) (s : ℝ) (j : ℕ) (z : E3 × E3) : E3 × E3 :=
  T.starb s ((T.Fbs s)^[j] (T.starb s z))

lemma measurable_Fbs : Measurable (T.Fbs s) := (continuous_flow0 s).measurable.comp measurable_F

lemma measurable_Fbsinv (j : ℕ) : Measurable (T.Fbsinv s j) :=
  (measurable_starb s).comp ((measurable_Fbs.iterate j).comp (measurable_starb s))

lemma Fbs_tshift (v : Fin 3 → ℤ) (x : E3 × E3) : T.Fbs s (tshift v x) = tshift v (T.Fbs s x) := by
  rw [Fbs, Fbs, F_tshift, flow0_tshift]

lemma starb_tshift (v : Fin 3 → ℤ) (x : E3 × E3) :
    T.starb s (tshift v x) = tshift v (T.starb s x) := by
  have key : ∀ q, T.nrm (q + lattice v) = T.nrm q := fun q => by
    by_cases h : ∃ iz : Fin T.k × (Fin 3 → ℤ), ‖q - T.ctr iz.1 iz.2‖ = T.radius iz.1
    · obtain ⟨⟨i, w⟩, h⟩ := h
      exact nrm_add_lattice h v
    · have h' : ¬ ∃ iz : Fin T.k × (Fin 3 → ℤ),
          ‖q + lattice v - T.ctr iz.1 iz.2‖ = T.radius iz.1 := by
        rintro ⟨⟨i, w⟩, h'⟩
        refine h ⟨(i, w - v), ?_⟩
        have e := tshift_sub_ctr (T := T) v q i (w - v)
        rw [sub_add_cancel] at e
        show ‖q - T.ctr i (w - v)‖ = T.radius i
        rw [← e]
        exact h'
      rw [nrm, nrm, dite_eq_right h, dite_eq_right h']
  have e : ∀ y, T.star (tshift v y) = tshift v (T.star y) := fun y => by
    refine Prod.ext rfl ?_
    show (2 * ⟪y.2, T.nrm (y.1 + lattice v)⟫) • T.nrm (y.1 + lattice v) - y.2 = _
    rw [key]
    rfl
  rw [starb, flow0_tshift, e, flow0_tshift, starb]

section

variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)

include hT hg h0 hs

lemma iterate_Fbs_eq {z : E3 × E3} (hz : z ∈ T.Sigma s) (j : ℕ) :
    (T.Fbs s)^[j] z = (T.Fb s)^[j] z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Fb_eqOn hT hg h0 hs (Fb_iterate_mem hT hg h0 hs hz j), Fbs]

lemma Fbsinv_eq {z : E3 × E3} (hz : z ∈ T.Sigma s) (j : ℕ) : T.Fbsinv s j z = T.Fbinv s j z := by
  rw [Fbsinv, Fbinv, iterate_Fbs_eq hT hg h0 hs (starb_mem hg hs hz)]

/-- `μ^♭` is invariant under `𝓕_♭^{-j}`. -/
lemma muFlat_preimage_Fbsinv {A : Set (E3 × E3)} (hA : MeasurableSet A) (hper : IsPeriodic A)
    (j : ℕ) : T.muFlat s (T.Fbsinv s j ⁻¹' A) = T.muFlat s A := by
  have key : ∀ j, ∀ B, MeasurableSet B → IsPeriodic B →
      T.muFlat s ((T.Fbs s)^[j] ⁻¹' B) = T.muFlat s B := fun j => by
    induction j with
    | zero => exact fun B _ _ => rfl
    | succ j ih =>
      intro B hB hBp
      have e : (T.Fbs s)^[j + 1] ⁻¹' B = (T.Fbs s)^[j] ⁻¹' (T.Fbs s ⁻¹' B) := by
        rw [Function.iterate_succ', preimage_comp]
      rw [e, ih _ (measurable_Fbs hB) fun v x => by
        rw [mem_preimage, Fbs_tshift, hBp v, mem_preimage],
        ← muFlat_preimage_Fb hg hs hT h0.le hB hBp]
      refine measure_congr ?_
      filter_upwards [ae_muFlat_sigma hg hs] with z hz
      show T.Fbs s z ∈ B ↔ T.Fb s z ∈ B
      rw [Fb_eqOn hT hg h0 hs hz, Fbs]
  have hB := measurable_starb (T := T) s hA
  have e : T.Fbsinv s j ⁻¹' A = T.starb s ⁻¹' ((T.Fbs s)^[j] ⁻¹' (T.starb s ⁻¹' A)) := rfl
  rw [e, muFlat_preimage_starb hg hs ((measurable_Fbs.iterate j) hB), key j _ hB fun v x => by
    rw [mem_preimage, starb_tshift, hper v, mem_preimage], muFlat_preimage_starb hg hs hA]

/-- The maps `𝓕_♭^{-j}`, `j ≤ N`, are uniformly continuous far from `𝔖_N`. -/
theorem exists_eps_Fbinv (N : ℕ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) : ∃ ε > 0, ∀ z ∈ T.Sigma s,
    (∀ w ∈ T.Sing s N, σ ≤ ‖z - w‖) → ∀ x ∈ T.Sigma s, ‖x - z‖ ≤ ε →
    x ∈ T.RegB s N ∧ ∀ j ≤ N, ‖T.Fbinv s j x - T.Fbinv s j z‖ ≤ r := by
  have hreg : ∀ z ∈ T.Sigma s, (∀ w ∈ T.Sing s N, σ ≤ ‖z - w‖) → ∀ x ∈ T.Sigma s,
      ‖x - z‖ < σ → x ∈ T.RegB s N := fun z hz h x hx hxz => by
    by_contra hn
    have := h x ⟨hx, hn⟩
    rw [norm_sub_rev] at this
    exact absurd hxz (not_lt.2 this)
  obtain ⟨A, hA⟩ : ∃ A, A = {z ∈ T.Sigma s | ∀ w ∈ T.Sing s N, σ ≤ ‖z - w‖} := ⟨_, rfl⟩
  have hAc : IsClosed A := by
    have e : A = T.Sigma s ∩ ⋂ w ∈ T.Sing s N, {z | σ ≤ ‖z - w‖} := by
      rw [hA]; ext z; simp
    rw [e]
    exact (hg.isClosed_sigma hs).inter (isClosed_biInter fun w _ =>
      isClosed_le continuous_const (by fun_prop))
  have hinv : ∀ v, ∀ z ∈ A, tshift v z ∈ A := fun v z hz => by
    rw [hA] at hz ⊢
    refine ⟨hg.sigma_tshift hs hz.1, fun w hw => ?_⟩
    have := hz.2 _ (sing_tshift hT hg h0 hs N (-v) w hw)
    rwa [← norm_tshift_sub v, tshift_self_neg] at this
  have hAp : ∀ z ∈ A, ‖z.2‖ = 1 := fun z hz => by
    rw [hA] at hz
    exact (sigma_subset_Omega h0.le hz.1).2.1
  obtain ⟨K, hKA, hK, hKo⟩ := (compact_mod_lattice hAc hAp hinv).1
  have hloc : ∀ z : K, ∃ δ > 0, ∀ x ∈ T.Sigma s, x ∈ ball (z : E3 × E3) δ → ∀ j ≤ N,
      dist (T.Fbinv s j x) (T.Fbinv s j z) < r / 2 := fun z => by
    have hz := hKA z.2
    rw [hA] at hz
    have hc := (regB_continuous hT hg h0 hs (hreg z hz.1 hz.2 z hz.1 (by simpa using hσ))).2
    have h1 : ∀ᶠ x in 𝓝[T.Sigma s] (z : E3 × E3), ∀ j ∈ Finset.range (N + 1),
        dist (T.Fbinv s j x) (T.Fbinv s j z) < r / 2 :=
      (Finset.eventually_all _).2 fun j hj =>
        (hc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (ball_mem_nhds _ (half_pos hr))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨δ, hδ, fun x hx hxz j hj => h2 ⟨hxz, hx⟩ j (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))⟩
  choose d hd hdF using hloc
  obtain ⟨ε, hε, hL⟩ := lebesgue_number_lemma_of_metric (c := fun z : K => ball (z : E3 × E3) (d z))
    hK (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hd _)⟩
  refine ⟨min ε σ / 2, by positivity, fun z hz hfar x hx hxz => ?_⟩
  have hlt : min ε σ / 2 < min ε σ := half_lt_self (lt_min hε hσ)
  refine ⟨hreg z hz hfar x hx (hxz.trans_lt (hlt.trans_le (min_le_right _ _))), fun j hj => ?_⟩
  obtain ⟨v, hv⟩ := hKo z (hA ▸ ⟨hz, hfar⟩)
  obtain ⟨c, hc⟩ := hL _ hv
  have hz' := hg.sigma_tshift hs (v := v) hz
  have hx' := hg.sigma_tshift hs (v := v) hx
  have k1 := hdF c _ hz' (hc (mem_ball_self hε)) j hj
  have k2 := hdF c _ hx' (hc (by
    rw [mem_ball, dist_eq_norm, norm_tshift_sub]
    exact hxz.trans_lt (hlt.trans_le (min_le_left _ _)))) j hj
  rw [← norm_tshift_sub v, ← Fbinv_tshift hT hg h0 hs hx, ← Fbinv_tshift hT hg h0 hs hz,
    ← dist_eq_norm]
  linarith [dist_triangle_right (T.Fbinv s j (tshift v x)) (T.Fbinv s j (tshift v z))
    (T.Fbinv s j c)]

end

/-- The set `𝔊` of the good points (proof of Paper `prop:first`): the points far from `𝔖_N` whose last
`N` collisions are far from the tangencies. -/
def goodSet (T : Table) (s : ℝ) (N : ℕ) (σ : ℝ) (τ : ℕ → ℝ) : Set (E3 × E3) :=
  {z ∈ T.Sigma s | (∀ w ∈ T.Sing s N, σ ≤ ‖z - w‖) ∧
    ∀ j ∈ Finset.Icc 1 N, ∀ w ∈ T.Sing s (-1), τ j ≤ ‖T.Fbinv s j z - w‖}

/-- The measure of the complement of `𝔊`. -/
theorem exists_goodSet (hT : T.FiniteHorizon) : ∃ C : ℝ, 0 < C ∧ ∀ τmin s, T.SepBound τmin →
    0 < s → s < τmin → ∀ (N : ℕ) (τ : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 N, 0 < τ j) →
    C * ∑ j ∈ Finset.Icc 1 N, τ j ≤ 1 / 4 →
    ∃ σ > 0, T.muFlat s (T.goodSet s N σ τ)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
  obtain ⟨C, hC, hlin⟩ := muFlat_cthickening_sing hT
  refine ⟨C, hC, fun τmin s hg h0 hs N τ hτ hsum => ?_⟩
  have h1 := (tendsto_muFlat_sing hT hg h0 hs N).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), T.muFlat s (cthickening r (T.Sing s N)) <
      ENNReal.ofReal (1 / 4) := h1.eventually_lt_const (by simp)
  obtain ⟨σ, hσ, hσ0⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨σ, hσ0, ?_⟩
  have hsub : (T.goodSet s N σ τ)ᶜ ⊆ (T.Sigma s)ᶜ ∪ (cthickening σ (T.Sing s N) ∪
      ⋃ j ∈ Finset.Icc 1 N, (T.Fbsinv s j ⁻¹' cthickening (τ j) (T.Sing s (-1)))) := by
    intro z hz
    by_cases hzS : z ∈ T.Sigma s
    · right
      have hfar : ∀ (A : Set (E3 × E3)) (r : ℝ) (y : E3 × E3), y ∉ cthickening r A →
          ∀ w ∈ A, r ≤ ‖y - w‖ := fun A r y hy w hw => by
        by_contra hlt
        refine hy (mem_cthickening_of_dist_le y w r A hw ?_)
        rw [dist_eq_norm]; exact (not_le.1 hlt).le
      by_contra hn
      rw [mem_union, not_or] at hn
      have hn2 : ∀ j ∈ Finset.Icc 1 N, T.Fbinv s j z ∉ cthickening (τ j) (T.Sing s (-1)) :=
        fun j hj h => hn.2 (mem_iUnion₂.2 ⟨j, hj, by
          rw [mem_preimage, Fbsinv_eq hT hg h0 hs hzS]; exact h⟩)
      exact hz ⟨hzS, hfar _ _ _ hn.1, fun j hj => hfar _ _ _ (hn2 j hj)⟩
    · exact Or.inl hzS
  have hnull : T.muFlat s (T.Sigma s)ᶜ = 0 := ae_muFlat_sigma hg hs
  calc T.muFlat s (T.goodSet s N σ τ)ᶜ ≤ 0 + (ENNReal.ofReal (1 / 4) +
        ∑ j ∈ Finset.Icc 1 N, ENNReal.ofReal (C * τ j)) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hnull.le
          ((measure_union_le _ _).trans (add_le_add hσ.le ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun j hj => ?_))))))
        rw [muFlat_preimage_Fbsinv hT hg h0 hs isClosed_cthickening.measurableSet
          (isPeriodic_cthickening (sing_tshift hT hg h0 hs (-1)) _)]
        exact hlin τmin s hg h0 hs _ (hτ j hj)
    _ ≤ ENNReal.ofReal (1 / 2) := by
        rw [zero_add, ← ENNReal.ofReal_sum_of_nonneg fun j hj => (mul_pos hC (hτ j hj)).le,
          ← ENNReal.ofReal_add (by norm_num)
            (Finset.sum_nonneg fun j hj => (mul_pos hC (hτ j hj)).le), ← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end Table

/-- A good cell: the cells that meet `G` have measure at least `1/2`, so in one of them a measure of
mass at most `c/8` is at most `c/4` times `μ`. -/
lemma exists_cell {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    {𝒬 : Finset (Set X)} (hm : ∀ Q ∈ 𝒬, MeasurableSet Q)
    (hd : (𝒬 : Set (Set X)).PairwiseDisjoint id) {G : Set X} (hG : G ⊆ ⋃ Q ∈ 𝒬, Q)
    (hGm : μ Gᶜ ≤ ENNReal.ofReal (1 / 2)) {c : ℝ} (hc : 0 < c)
    (hν : ν univ ≤ ENNReal.ofReal (c / 8)) :
    ∃ Q ∈ 𝒬, (Q ∩ G).Nonempty ∧ μ Q ≠ 0 ∧ ν Q ≤ ENNReal.ofReal (c / 4) * μ Q := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨𝒬', h𝒬'⟩ : ∃ 𝒬', 𝒬' = 𝒬.filter fun Q => (Q ∩ G).Nonempty ∧ μ Q ≠ 0 := ⟨_, rfl⟩
  have hsub : 𝒬' ⊆ 𝒬 := h𝒬' ▸ Finset.filter_subset _ _
  have h1 : μ G ≤ ∑ Q ∈ 𝒬', μ Q := by
    have : G ⊆ ⋃ Q ∈ 𝒬.filter fun Q => (Q ∩ G).Nonempty, Q := fun x hx => by
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 (hG hx)
      exact mem_iUnion₂.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, x, hxQ, hx⟩, hxQ⟩
    refine (measure_mono this).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [h𝒬', ← Finset.filter_filter, Finset.sum_filter_ne_zero]
  have h2 : ENNReal.ofReal (1 / 2) ≤ μ G := by
    have k : (1 : ℝ≥0∞) ≤ μ G + ENNReal.ofReal (1 / 2) := by
      rw [← measure_univ (μ := μ), ← union_compl_self G]
      exact (measure_union_le _ _).trans (by gcongr)
    have e : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [e] at k
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 k
  have hne : 𝒬'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at h1
    exact absurd (h2.trans h1) (by simp)
  have h3 : ∑ Q ∈ 𝒬', ENNReal.ofReal (c / 4) * μ Q < ∑ Q ∈ 𝒬', ν Q :=
    ENNReal.sum_lt_sum_of_nonempty hne fun Q hQ => by
      have h := Finset.mem_filter.1 (h𝒬' ▸ hQ)
      exact hn Q h.1 h.2.1 h.2.2
  have h4 : ∑ Q ∈ 𝒬', ν Q ≤ ν univ := by
    have e : ν (⋃ Q ∈ 𝒬', id Q) = ∑ Q ∈ 𝒬', ν (id Q) :=
      measure_biUnion_finset (hd.subset (by exact_mod_cast hsub)) fun Q hQ => hm Q (hsub hQ)
    exact e.ge.trans (measure_mono (subset_univ _))
  rw [← Finset.mul_sum] at h3
  have h5 : ENNReal.ofReal (c / 8) ≤ ENNReal.ofReal (c / 4) * ∑ Q ∈ 𝒬', μ Q := by
    calc ENNReal.ofReal (c / 8) = ENNReal.ofReal (c / 4) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ _ := by gcongr; exact h2.trans h1
  exact absurd ((h3.trans_le h4).trans_le hν) (not_lt.2 h5)

end Billiard3D
