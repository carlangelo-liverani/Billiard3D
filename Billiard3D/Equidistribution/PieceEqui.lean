module

public import Billiard3D.Equidistribution.BackToPair
public import Billiard3D.Equidistribution.FamilyTools
public import Billiard3D.Equidistribution.Mixing

/-!
# The equidistribution of one piece (Paper `sec:proof-E`, `eq:piece-equi`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

/-- A density of the small motions, supported in the ball of radius `θ` around the identity. -/
lemma exists_motion_density {θ : ℝ} (hθ : 0 < θ) : ∃ W : E3 × ℍ → ℝ, Continuous W ∧
    HasCompactSupport W ∧ ∫⁻ t, ENNReal.ofReal (W t) = 1 ∧ ∀ t, 0 < W t → ‖t - (0, 1)‖ ≤ θ := by
  obtain ⟨f, hf⟩ : ∃ f : E3 × ℍ → ℝ, f = fun t => max 0 (θ - ‖t - (0, 1)‖) := ⟨_, rfl⟩
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hf0 : ∀ t, 0 ≤ f t := fun t => by rw [hf]; exact le_max_left _ _
  have hfs : ∀ t, 0 < f t → ‖t - (0, 1)‖ ≤ θ := fun t ht => by
    rw [hf] at ht
    rcases lt_max_iff.1 ht with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have hfcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall ((0, 1) : E3 × ℍ) θ) fun t ht => ?_
    by_contra h
    exact ht (mem_closedBall_iff_norm.2 (hfs t (lt_of_le_of_ne (hf0 t) (Ne.symm h))))
  have hint := hfc.integrable_of_hasCompactSupport (μ := volume) hfcs
  have hI : 0 < ∫ t, f t := by
    refine hfc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfcs hf0 (x := (0, 1)) ?_
    rw [hf]
    simp only [sub_self, norm_zero, sub_zero]
    exact (lt_max_of_lt_right hθ).ne'
  refine ⟨fun t => (∫ t, f t)⁻¹ * f t, continuous_const.mul hfc, hfcs.mul_left, ?_, fun t ht => hfs t ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun t => mul_nonneg (inv_pos.2 hI).le (hf0 t)), integral_const_mul,
      inv_mul_cancel₀ hI.ne', ENNReal.ofReal_one]
  · exact (mul_pos_iff_of_pos_left (inv_pos.2 hI)).1 ht

lemma smLaw_eq (W : E3 × ℍ → ℝ) (c : E3) (x : E3 × E3) {S : Set (E3 × E3)} (hS : MeasurableSet S) :
    smLaw W c x S = ∫⁻ t, S.indicator 1 (move c t x) * ENNReal.ofReal (W t) := by
  rw [smLaw, ← lintegral_indicator (measurableSet_move c x hS)]
  refine lintegral_congr fun t => ?_
  by_cases h : move c t x ∈ S
  · rw [indicator_of_mem (show t ∈ {t | move c t x ∈ S} from h), indicator_of_mem h, Pi.one_apply,
      one_mul]
  · rw [indicator_of_notMem (show t ∉ {t | move c t x ∈ S} from h), indicator_of_notMem h, zero_mul]

/-- The average over the motions and the integral over the piece are exchanged. -/
lemma smear_le (ν : Measure E2) [SFinite ν] {φ : E2 → E3 × E3} (hφ : AEMeasurable φ ν) {g : E2 → ℝ}
    (hg : AEMeasurable g ν) (hg1 : ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ν ≤ 1) {W : E3 × ℍ → ℝ}
    (hW : Continuous W) (hW1 : ∫⁻ t, ENNReal.ofReal (W t) = 1) (c : E3) {S : Set (E3 × E3)}
    (hS : MeasurableSet S) {A R ε : ℝ≥0∞} (h1 : ∀ᵐ ξ ∂ν, A ≤ smLaw W c (φ ξ) S + ε)
    (h2 : ∀ t, 0 < W t → ∫⁻ ξ, S.indicator 1 (move c t (φ ξ)) * ENNReal.ofReal (g ξ) ∂ν ≤ R) :
    (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ν) * A ≤ R + ε := by
  obtain ⟨φ', hφ'm, hφ'⟩ := hφ
  obtain ⟨g', hg'm, hg'⟩ := hg
  have hg1' : ∫⁻ ξ, ENNReal.ofReal (g' ξ) ∂ν ≤ 1 := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hg1
    filter_upwards [hg'] with ξ h; rw [h]
  have e1 : ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ν = ∫⁻ ξ, ENNReal.ofReal (g' ξ) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg'] with ξ h; rw [h]
  have hm2 : Measurable fun z : E2 × (E3 × ℍ) => S.indicator (1 : E3 × E3 → ℝ≥0∞) (move c z.2 (φ' z.1)) :=
    (measurable_one.indicator hS).comp (measurable_move.comp (f := fun z : E2 × (E3 × ℍ) =>
      (z.2, (c, φ' z.1))) (measurable_snd.prodMk (measurable_const.prodMk (hφ'm.comp measurable_fst))))
  have hgm : Measurable fun ξ => ENNReal.ofReal (g' ξ) := hg'm.ennreal_ofReal
  have hWm : Measurable fun t => ENNReal.ofReal (W t) := hW.measurable.ennreal_ofReal
  have hm3 : Measurable fun z : E2 × (E3 × ℍ) => ENNReal.ofReal (g' z.1) *
      (S.indicator (1 : E3 × E3 → ℝ≥0∞) (move c z.2 (φ' z.1)) * ENNReal.ofReal (W z.2)) :=
    (hgm.comp measurable_fst).mul (hm2.mul (hWm.comp measurable_snd))
  rw [e1, ← lintegral_mul_const _ hgm]
  calc ∫⁻ ξ, ENNReal.ofReal (g' ξ) * A ∂ν
      ≤ ∫⁻ ξ, ((∫⁻ t, ENNReal.ofReal (g' ξ) *
          (S.indicator 1 (move c t (φ' ξ)) * ENNReal.ofReal (W t))) + ENNReal.ofReal (g' ξ) * ε) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [h1, hφ'] with ξ k1 k2
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← smLaw_eq W c _ hS, ← mul_add, ← k2]
        exact mul_le_mul_right k1 _
    _ = (∫⁻ t, ∫⁻ ξ, ENNReal.ofReal (g' ξ) *
          (S.indicator 1 (move c t (φ' ξ)) * ENNReal.ofReal (W t)) ∂ν) +
          (∫⁻ ξ, ENNReal.ofReal (g' ξ) ∂ν) * ε := by
        rw [lintegral_add_right _ (hgm.mul_const _), lintegral_mul_const _ hgm,
          lintegral_lintegral_swap hm3.aemeasurable]
    _ ≤ (∫⁻ t, R * ENNReal.ofReal (W t)) + 1 * ε := by
        refine add_le_add (lintegral_mono fun t => ?_) (mul_le_mul_left hg1' _)
        by_cases ht : 0 < W t
        · have k := h2 t ht
          calc _ = (∫⁻ ξ, S.indicator 1 (move c t (φ ξ)) * ENNReal.ofReal (g ξ) ∂ν) *
                ENNReal.ofReal (W t) := by
                rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
                refine lintegral_congr_ae ?_
                filter_upwards [hφ', hg'] with ξ a1 a2
                rw [a1, a2]; ring
            _ ≤ _ := mul_le_mul_left k _
        · simp [ENNReal.ofReal_of_nonpos (not_lt.1 ht)]
    _ = R + ε := by rw [lintegral_const_mul _ hWm, hW1, mul_one, one_mul]

lemma move_tshift (c : E3) (t : E3 × ℍ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    move (c + lattice v) t (tshift v x) = tshift v (move c t x) := by
  unfold move tshift
  refine Prod.ext ?_ rfl
  show c + lattice v + t.1 + rotq t.2 (x.1 + lattice v - (c + lattice v)) =
    c + t.1 + rotq t.2 (x.1 - c) + lattice v
  rw [add_sub_add_right_eq_sub]; abel

namespace Table

variable {T : Table} {P : Params}

lemma tanS_tshift (v : Fin 3 → ℤ) (x : E3 × E3) (i : Fin T.k) (w : Fin 3 → ℤ) :
    tanS (T.ctr i (w + v)) (tshift v x) = tanS (T.ctr i w) x := by
  unfold tanS
  show ⟪x.1 + lattice v - T.ctr i (w + v), x.2⟫ = _
  rw [T.tshift_sub_ctr]

lemma tanH_tshift (v : Fin 3 → ℤ) (x : E3 × E3) (i : Fin T.k) (w : Fin 3 → ℤ) (r : ℝ) :
    tanH (T.ctr i (w + v)) r (tshift v x) = tanH (T.ctr i w) r x := by
  have e : (tshift v x).1 - T.ctr i (w + v) = x.1 - T.ctr i w := T.tshift_sub_ctr v x.1 i w
  unfold tanH tanPerp
  rw [tanS_tshift, e]
  rfl

lemma hitO_tshift (s : ℝ) (v : Fin 3 → ℤ) (x : E3 × E3) (i : Fin T.k) (w : Fin 3 → ℤ) :
    T.hitO s (i, w + v) (tshift v x) = tshift v (T.hitO s (i, w) x) := by
  unfold hitO
  rw [← flow0_tshift]
  congr 1
  show bounceAt (T.ctr i (w + v)) (T.radius i) (tshift v x) =
    tshift v (bounceAt (T.ctr i w) (T.radius i) x)
  have e : ∀ y : E3, x.1 + lattice v + y - T.ctr i (w + v) = x.1 + y - T.ctr i w := fun y => by
    have := T.tshift_sub_ctr v (x.1 + y) i w
    rw [← this]; congr 1; abel
  unfold bounceAt
  rw [tanS_tshift, tanH_tshift]
  generalize -tanS (T.ctr i w) x - √(-tanH (T.ctr i w) (T.radius i) x) = A
  have e1 : (tshift v x).1 = x.1 + lattice v := rfl
  have e2 : (tshift v x).2 = x.2 := rfl
  rw [e1, e2, e (A • x.2)]
  refine Prod.ext ?_ rfl
  show x.1 + lattice v + A • x.2 = x.1 + A • x.2 + lattice v
  abel

/-- Finitely many obstacles are near. -/
lemma finite_ctr_near (T : Table) (R : ℝ) :
    {a : Fin T.k × (Fin 3 → ℤ) | ‖T.ctr a.1 a.2‖ ≤ R}.Finite := by
  refine (Set.finite_iUnion fun i : Fin T.k =>
    (finite_lattice_near (-T.center i) R).image (Prod.mk i)).subset ?_
  rintro ⟨i, v⟩ h
  refine mem_iUnion.2 ⟨i, v, ?_, rfl⟩
  show ‖lattice v - -T.center i‖ ≤ R
  rw [sub_neg_eq_add, add_comm]
  exact h

/-- The law of the moved states does not change if all is translated by a vector of the lattice. -/
lemma smLaw_tshift (W : E3 × ℍ → ℝ) (s : ℝ) (v : Fin 3 → ℤ) (c : E3) (x : E3 × E3) (i : Fin T.k)
    (w : Fin 3 → ℤ) {S : Set (E3 × E3)} (hS : IsPeriodic S) :
    smLaw W (c + lattice v) (tshift v x) (T.hitO s (i, w + v) ⁻¹' S) =
      smLaw W c x (T.hitO s (i, w) ⁻¹' S) := by
  have e : {t | move (c + lattice v) t (tshift v x) ∈ T.hitO s (i, w + v) ⁻¹' S} =
      {t | move c t x ∈ T.hitO s (i, w) ⁻¹' S} := by
    ext t
    show T.hitO s (i, w + v) (move (c + lattice v) t (tshift v x)) ∈ S ↔
      T.hitO s (i, w) (move c t x) ∈ S
    rw [move_tshift, hitO_tshift]
    exact hS _ _
  unfold smLaw
  rw [e]

/-- The set of the normalised data. -/
lemma isCompact_data :
    IsCompact {y : E3 × (E3 × E3) | ‖y.1‖ ≤ 2 ∧ ‖y.2.1 - y.1‖ ≤ 1 ∧ ‖y.2.2‖ = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c1 : IsClosed {y : E3 × (E3 × E3) | ‖y.1‖ ≤ 2} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {y : E3 × (E3 × E3) | ‖y.2.1 - y.1‖ ≤ 1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {y : E3 × (E3 × E3) | ‖y.2.2‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter c3)
  · refine (Metric.isBounded_closedBall (x := (0 : E3 × (E3 × E3))) (r := 3)).subset ?_
    rintro ⟨c, x⟩ ⟨h1, h2, h3⟩
    replace h1 : ‖c‖ ≤ 2 := h1
    replace h2 : ‖x.1 - c‖ ≤ 1 := h2
    replace h3 : ‖x.2‖ = 1 := h3
    rw [mem_closedBall_zero_iff]
    refine max_le (by show ‖c‖ ≤ 3; linarith) (max_le ?_ (by show ‖x.2‖ ≤ 3; linarith))
    show ‖x.1‖ ≤ 3
    have := norm_le_norm_add_norm_sub' x.1 c
    linarith

/-- The centre is carried near the origin. -/
lemma exists_centre (c : E3) : ∃ v : Fin 3 → ℤ, ‖c + lattice v‖ ≤ 2 := by
  obtain ⟨z, hz⟩ := exists_lattice_near c
  refine ⟨-z, ?_⟩
  have ez : lattice (-z) = -lattice z := by
    have := lattice_add z (-z)
    rw [add_neg_cancel, lattice_zero] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  rwa [ez, ← sub_eq_add_neg]

/-- The motions of the states that are near their centre, with the obstacle near the centre: the
uniformity of `average_mix`, without the normalisation of the centre. -/
lemma average_mix' (hT : T.Adm P) (hmix : T.Mixing) {W : E3 × ℍ → ℝ} (hW : Continuous W)
    (hWc : HasCompactSupport W) (hW1 : ∫⁻ t, ENNReal.ofReal (W t) = 1) (ℬ : Finset (Set (E3 × E3)))
    (hℬ : ∀ B ∈ ℬ, MeasurableSet B ∧ IsPeriodic B) (K : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B ∈ ℬ, ∀ a : Fin T.k × (Fin 3 → ℤ), ∀ (c : E3) (x : E3 × E3),
      ‖T.ctr a.1 a.2 - c‖ ≤ K → ‖x.1 - c‖ ≤ 1 → ‖x.2‖ = 1 →
      (∀ t, 0 < W t → move c t x ∈ T.meetsO a) →
      T.muFlat P.sf B ≤ smLaw W c x (T.hitO P.sf a ⁻¹' ((T.Fbs P.sf)^[n] ⁻¹' B)) + ε := by
  refine (average_mix hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hmix hW hWc
    hW1 ℬ hℬ (T.finite_ctr_near (K + 2)).toFinset isCompact_data (fun y hy => hy.2.2) hε).mono
      fun n hn => ?_
  rintro B hB ⟨i, w⟩ c x hc hx hx1 hm
  obtain ⟨v, hv⟩ := exists_centre c
  have hctr : T.ctr i (w + v) = (T.ctr i w - c) + (c + lattice v) := by
    rw [ctr, ctr, lattice_add]; abel
  have k1 : (i, w + v) ∈ (T.finite_ctr_near (K + 2)).toFinset := by
    rw [Finite.mem_toFinset]
    show ‖T.ctr i (w + v)‖ ≤ K + 2
    rw [hctr]
    exact (norm_add_le _ _).trans (add_le_add hc hv)
  have k2 : ‖x.1 + lattice v - (c + lattice v)‖ ≤ 1 := by rwa [add_sub_add_right_eq_sub]
  have k3 : ∀ t, 0 < W t → move (c + lattice v) t (tshift v x) ∈ T.meetsO (i, w + v) :=
    fun t ht => by
    show tanH (T.ctr i (w + v)) (T.radius i) (move (c + lattice v) t (tshift v x)) < 0
    rw [move_tshift, tanH_tshift]
    exact hm t ht
  have k := hn B hB (i, w + v) k1 (c + lattice v, tshift v x) ⟨hv, k2, hx1⟩ k3
  rwa [smLaw_tshift W P.sf v c x i w (isPeriodic_preimage_iterate_Fbs (hℬ B hB).2 n)] at k

lemma ReadyPiece.isPre {σ r : ℝ} {ℓ : StdPair} (h : T.ReadyPiece P σ r ℓ) : T.IsPre P ℓ :=
  ⟨h.init.isStdPairOf, ℓ, 0, h.init, h.ready, .refl⟩

/-- The average over the motions, for one piece. -/
lemma piece_smear (hT : T.Adm P) {ℓ : StdPair} (hstd : P.IsGenStdPair ℓ) (hpre : T.IsPre P ℓ)
    {g : E2 → ℝ} {H : ℝ} (hH : 0 ≤ H) (hg01 : ∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1)
    (hgH : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖) {W : E3 × ℍ → ℝ} (hW : Continuous W)
    (hW1 : ∫⁻ t, ENNReal.ofReal (W t) = 1) {a : Fin T.k × (Fin 3 → ℤ)}
    (ha : ∀ ξ ∈ ℓ.D, T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.hitO P.sf a (ℓ.phase ξ)) {N : ℕ}
    {Q Qm : Set (E3 × E3)} (hQm : MeasurableSet Qm) {A e₁ e₂ : ℝ≥0∞}
    (h1 : ∀ ξ ∈ ℓ.D, A ≤ smLaw W ℓ.center (ℓ.phase ξ)
      (T.hitO P.sf a ⁻¹' ((T.Fbs P.sf)^[N] ⁻¹' Qm)) + e₂)
    (h2 : ∀ t, 0 < W t → ∫⁻ ξ, Qm.indicator 1 ((T.Fbs P.sf)^[N] (T.hitO P.sf a
        (move ℓ.center t (ℓ.phase ξ)))) * ENNReal.ofReal (g ξ) ∂ℓ.chartMeas ≤
      (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[N] (T.hitO P.sf a (ℓ.phase ξ))) *
        ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) + e₁) :
    (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) * A ≤
      (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[N + 1] (T.xf P.sf ℓ.toStdGraph ξ)) *
        ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) + e₁ + e₂ := by
  have hrhs : ∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[N + 1] (T.xf P.sf ℓ.toStdGraph ξ)) *
      ENNReal.ofReal (g ξ) ∂ℓ.chartMeas =
      ∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[N] (T.hitO P.sf a (ℓ.phase ξ))) *
        ENNReal.ofReal (g ξ) ∂ℓ.chartMeas := by
    refine lintegral_congr_ae ?_
    filter_upwards [hstd.ae_chartMeas] with ξ hξ
    have e : T.Fbs P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.hitO P.sf a (ℓ.phase ξ) := by
      rw [← ha ξ hξ]
      exact iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin
        (hpre.xf_mem hT hξ) 1
    rw [Function.iterate_succ_apply, e]
  rw [hrhs]
  have hDm := hstd.graph.measurableSet
  have hgc : ContinuousOn g ℓ.D := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨H, hH⟩) fun ξ hξ ζ hζ => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm]
    exact hgH ξ hξ ζ hζ
  have hac : ℓ.chartMeas ≪ volume.restrict ℓ.D := withDensity_absolutelyContinuous _ _
  have hprob : ℓ.chartMeas univ = 1 := hstd.chartMeas_univ
  have : IsFiniteMeasure ℓ.chartMeas := ⟨by rw [hprob]; exact ENNReal.one_lt_top⟩
  have hSm : MeasurableSet (T.hitO P.sf a ⁻¹' ((T.Fbs P.sf)^[N] ⁻¹' Qm)) :=
    measurable_hitO _ _ ((measurable_Fbs.iterate N) hQm)
  refine smear_le ℓ.chartMeas hstd.aemeasurable_phase ((hgc.aemeasurable hDm).mono_ac hac) ?_ hW hW1
    ℓ.center hSm ?_ h2
  · rw [← hprob, ← lintegral_one]
    refine lintegral_mono_ae ?_
    filter_upwards [hstd.ae_chartMeas] with ξ hξ
    exact ENNReal.ofReal_le_one.2 (hg01 ξ hξ).2
  · filter_upwards [hstd.ae_chartMeas] with ξ hξ
    exact h1 ξ hξ

/-- **Paper `lem:average`** Let `W` be a continuous probability density on the motions, which vanishes for
`‖t - 1‖ > θ`, with `θ` and the radius of the pieces small, depending on `σ`. For finitely many Borel sets
`B` of `Σ_♭` and `ε > 0` there is `n₀` such that, for every `n ≥ n₀`, every ready piece and every point of
it, the law of `𝓕_♭^n(Ψ(g x))`, when the motion `g` has the density `W`, gives to `B` at least the mass
`μ^♭(B) - ε`. Here `a` is the obstacle of the next collision, and `Ψ = hitO a` near the piece. -/
theorem average_ready (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hmix : T.Mixing) {σ : ℝ} (hσ : 0 < σ) : ∃ θ > 0, ∃ r₁ > 0, ∀ W : E3 × ℍ → ℝ, Continuous W →
      HasCompactSupport W → ∫⁻ t, ENNReal.ofReal (W t) = 1 → (∀ t, 0 < W t → ‖t - (0, 1)‖ ≤ θ) →
      ∀ ℬ : Finset (Set (E3 × E3)), (∀ B ∈ ℬ, MeasurableSet B ∧ IsPeriodic B) → ∀ ε > 0,
      ∃ n₀ : ℕ, ∀ r, 0 < r → r ≤ r₁ → ∀ ℓ : StdPair, T.ReadyPiece P σ r ℓ →
        ∃ a : Fin T.k × (Fin 3 → ℤ),
          (∀ ξ ∈ ℓ.D, T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.hitO P.sf a (ℓ.phase ξ)) ∧
          ∀ n ≥ n₀, ∀ B ∈ ℬ, ∀ ξ ∈ ℓ.D, T.muFlat P.sf B ≤ smLaw W ℓ.center (ℓ.phase ξ)
            (T.hitO P.sf a ⁻¹' ((T.Fbs P.sf)^[n] ⁻¹' B)) + ENNReal.ofReal ε := by
  obtain ⟨K, -, c₀, -, r₁, hr₁, θ, hθ, hrot⟩ := rotated_pairs hT hc hσ
  refine ⟨θ, hθ, r₁, hr₁, fun W hW hWc hW1 hWθ ℬ hℬ ε hε => ?_⟩
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1
    (average_mix' hT hmix hW hWc hW1 ℬ hℬ K (ENNReal.ofReal_pos.2 hε))
  refine ⟨n₀, fun r hr hr0 ℓ hℓ => ?_⟩
  obtain ⟨a, ha, hFa, hrot⟩ := hrot hr hr0 hℓ
  refine ⟨a, hFa, fun n hn B hB ξ hξ => h₀ n hn B hB a ℓ.center (ℓ.phase ξ) ha ?_ (ℓ.norm_vel ξ)
    fun t ht => ((hrot t (hWθ t ht)).1 ξ hξ).1⟩
  exact (hℓ.init.graph.dist_lt hξ).le.trans
    (by linarith [hT.const.two_δ_le (P := P) a.1, P.δ_pos])

/-- **Paper `lem:back`** (The piece follows the moved pieces.) For a ready piece `ℓ` of radius `r` and a
function `g` with values in `[0,1]`, Lipschitz constant `H` and support in the disc of radius `κ r` (in the
paper `g = φ_c`): for each `ω > 0` there is `θ > 0`, independent of the piece, such that, for the motions with
`‖t - 1‖ ≤ θ`, the mass that the moved piece gives to `Q^-` after `n` collisions is at most the mass that the
piece gives to `Q`, plus `ω`, if the `ϑ^n`-neighbourhood of `Q^-` in `Σ_♭` is in `Q`. -/
theorem piece_follows (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ →
    T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 0 < C₀ → T.Evolves P w k₀ C₀ →
    ∀ σ > 0, ∃ κ > 0, ∃ r₁ > 0, ∀ r, 0 < r → r ≤ r₁ → ∀ H > 0, ∀ ω > 0, ∃ θ > 0,
    ∀ ℓ : StdPair, T.ReadyPiece P σ r ℓ → ∃ a : Fin T.k × (Fin 3 → ℤ),
      (∀ ξ ∈ ℓ.D, T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.hitO P.sf a (ℓ.phase ξ)) ∧
      ∀ t : E3 × ℍ, ‖t - (0, 1)‖ ≤ θ → ∀ g : E2 → ℝ, (∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1) →
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖) → (∀ ξ ∈ ℓ.D, κ * r ≤ ‖ξ‖ → g ξ = 0) →
      ∀ (n : ℕ) (Q Qm : Set (E3 × E3)), MeasurableSet Q → MeasurableSet Qm →
      (∀ x ∈ Qm, ∀ y ∈ T.Sigma P.sf, ‖x - y‖ ≤ P.th ^ n → y ∈ Q) →
      ∫⁻ ξ, Qm.indicator 1 ((T.Fbs P.sf)^[n] (T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)))) *
          ENNReal.ofReal (g ξ) ∂ℓ.chartMeas ≤
        (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[n] (T.hitO P.sf a (ℓ.phase ξ))) *
          ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) + ENNReal.ofReal ω := by
  obtain ⟨δ₀, hδ₀, hback⟩ := back_to_pair T P₀
  refine ⟨δ₀, hδ₀, fun P hP hδ hT hc w k₀ C₀ hC₀ hev σ hσ => ?_⟩
  obtain ⟨K, hK, c₀, hc₀, r₁, hr₁, θ₁, hθ₁, hrot⟩ := rotated_pairs hT hc hσ
  obtain ⟨κ, hκ, -, R₀, hR₀, hback⟩ := hback P hP hδ hT w k₀ C₀ hC₀ hev K hK
  refine ⟨κ, hκ, min r₁ R₀, by positivity, fun r hr hrr H hH ω hω => ?_⟩
  obtain ⟨θ₂, hθ₂, hback⟩ := hback c₀ hc₀ r hr (hrr.trans (min_le_right _ _)) H hH ω hω
  refine ⟨min θ₁ θ₂, lt_min hθ₁ hθ₂, fun ℓ hℓ => ?_⟩
  obtain ⟨a, -, hFa, hrot⟩ := hrot hr (hrr.trans (min_le_left _ _)) hℓ
  obtain ⟨-, ℓo, Yo, mo, ho⟩ := hrot (0, 1) (by rw [sub_self, norm_zero]; exact hθ₁.le)
  refine ⟨a, hFa, fun t ht g hg01 hgH hg0 n Q Qm hQ hQm hQQ => ?_⟩
  obtain ⟨q1, ℓt, Y, m, q2⟩ := hrot t (ht.trans (min_le_left _ _))
  exact hback ℓ a t ℓt ℓo Y Yo m mo hℓ.init.toIsInitialPair q2 ho (ht.trans (min_le_right _ _))
    (fun ξ hξ => (q1 ξ hξ).2.2) g hg01 hgH hg0 n Q Qm hQ hQm hQQ

/-- **Paper `eq:piece-equi`** For `n ≥ N` the image of the measure `g μ_ℓ` of a piece gives to each
`Q ∈ 𝒬` nearly the mass `μ^♭(Q^-) ∫ g dμ_ℓ`. The time `N` depends only on the size of the piece, on the
constant `H` of `g`, on the sets `Q`, on `d` and on the error `ω`. -/
theorem piece_equi (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ →
    T.Adm P → 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → T.Mixing →
    ∀ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ → 0 < C₀ → T.Evolves P w k₀ C₀ →
    ∀ σ > 0, ∃ κ > 0, ∃ r₁ > 0, ∀ r, 0 < r → r ≤ r₁ → ∀ H > 0, ∀ ω > 0,
    ∀ 𝒬 : Finset (Set (E3 × E3)), (∀ Q ∈ 𝒬, MeasurableSet Q ∧ IsPeriodic Q) → ∀ d > 0,
    ∃ N : ℕ, ∀ ℓ : StdPair, T.ReadyPiece P σ r ℓ → ∀ g : E2 → ℝ, (∀ ξ ∈ ℓ.D, 0 ≤ g ξ ∧ g ξ ≤ 1) →
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |g ξ - g ζ| ≤ H * ‖ξ - ζ‖) → (∀ ξ ∈ ℓ.D, κ * r ≤ ‖ξ‖ → g ξ = 0) →
      ∀ n ≥ N, ∀ Q ∈ 𝒬, (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) * T.muFlat P.sf (innerSet (T.Sigma P.sf) Q d) ≤
        (∫⁻ ξ, Q.indicator 1 ((T.Fbs P.sf)^[n + 1] (T.xf P.sf ℓ.toStdGraph ξ)) *
          ENNReal.ofReal (g ξ) ∂ℓ.chartMeas) + ENNReal.ofReal ω := by
  obtain ⟨δ₀, hδ₀, hback⟩ := back_to_pair T P₀
  refine ⟨δ₀, hδ₀, fun P hP hδ hT hc hmix w k₀ C₀ _ hC₀ hev σ hσ => ?_⟩
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨K, hK, c₀, hc₀, r₁, hr₁, θ₁, hθ₁, hrot⟩ := rotated_pairs hT hc hσ
  obtain ⟨κ, hκ, -, R₀, hR₀, hback⟩ := hback P hP hδ hT w k₀ C₀ hC₀ hev K hK
  refine ⟨κ, hκ, min r₁ R₀, by positivity, fun r hr hrr H hH ω hω 𝒬 h𝒬 d hd => ?_⟩
  obtain ⟨θ₂, hθ₂, hback⟩ := hback c₀ hc₀ r hr (hrr.trans (min_le_right _ _)) H hH (ω / 2)
    (by positivity)
  obtain ⟨W, hW, hWc, hW1, hWθ⟩ := exists_motion_density (lt_min hθ₁ hθ₂)
  have hper := isPeriodic_sigma hg hs
  classical
  have hev1 := average_mix' hT hmix hW hWc hW1 (𝒬.image fun Q => innerSet (T.Sigma P.sf) Q d)
    (fun B hB => by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hB
      exact ⟨measurableSet_innerSet (h𝒬 Q hQ).1 d, isPeriodic_innerSet hper (h𝒬 Q hQ).2 d⟩) K
    (ENNReal.ofReal_pos.2 (by positivity : 0 < ω / 2))
  have hev2 : ∀ᶠ n : ℕ in atTop, P.th ^ n ≤ d :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one P.th_pos.le P.th_lt_one).eventually_le_const hd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev1.and hev2)
  refine ⟨N₀, fun ℓ hℓ g hg01 hgH hg0 N hN Q hQ => ?_⟩
  obtain ⟨hN1, hN2⟩ := hN₀ N hN
  obtain ⟨a, ha, hFa, hrot⟩ := hrot hr (hrr.trans (min_le_left _ _)) hℓ
  have hstd : P.IsGenStdPair ℓ := hℓ.init.isStdPairOf.isGen.toIsGenStdPair
  obtain ⟨-, ℓo, Yo, mo, ho⟩ := hrot (0, 1) (by rw [sub_self, norm_zero]; exact hθ₁.le)
  have hQm := measurableSet_innerSet (A := T.Sigma P.sf) (h𝒬 Q hQ).1 d
  have key := piece_smear hT hstd hℓ.isPre hH.le hg01 hgH hW hW1 hFa (N := N) (Q := Q) hQm
    (A := T.muFlat P.sf (innerSet (T.Sigma P.sf) Q d)) (e₂ := ENNReal.ofReal (ω / 2))
    (e₁ := ENNReal.ofReal (ω / 2)) (fun ξ hξ => by
      refine hN1 _ (Finset.mem_image_of_mem _ hQ) a ℓ.center (ℓ.phase ξ) ha ?_ (ℓ.norm_vel ξ)
        fun t ht => ((hrot t ((hWθ t ht).trans (min_le_left _ _))).1 ξ hξ).1
      exact (hℓ.init.graph.dist_lt hξ).le.trans
        (by linarith [hT.const.two_δ_le (P := P) a.1, P.δ_pos])) (fun t ht => by
      obtain ⟨q1, ℓt, Y, m, q2⟩ := hrot t ((hWθ t ht).trans (min_le_left _ _))
      exact hback ℓ a t ℓt ℓo Y Yo m mo hℓ.init.toIsInitialPair q2 ho
        ((hWθ t ht).trans (min_le_right _ _)) (fun ξ hξ => (q1 ξ hξ).2.2) g hg01 hgH hg0 N Q _
        (h𝒬 Q hQ).1 hQm fun x hx y hy hxy => mem_of_innerSet hN2 hx hy hxy)
  rwa [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at key

end Table

end Billiard3D
