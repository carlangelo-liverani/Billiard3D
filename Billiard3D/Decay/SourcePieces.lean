module

public import Billiard3D.Decay.SourceCollision
public import Billiard3D.Decay.SourceSplit
public import Billiard3D.Decay.Reweight

/-!
# The pieces of a source front (proof of Paper `lem:sources`)

* `Table.IsPre.push`: the image under `𝓕_♭` of `e μ^♭_ℓ`, on the descendants of `ℓ` after the first
  collision;
* `capPair_bdry_le`: the boundary of a convex piece with constant density;
* `Table.mem_srcDir_iff`, `Table.srcPt_holder`: the directions of a source are a cap, and
  `p ↦ π_♭(z,p)` is `½`-Hölder;
* `exists_capPieces`: the partition of a cap.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair}

/-! ## Weights on a pair before its first collision -/

lemma IsPre.flatMeas_map (h : T.IsPre P ℓ) : AEMeasurable (T.xf P.sf ℓ.toStdGraph) ℓ.chartMeas ∧
    T.flatMeas P.sf ℓ = Measure.map (T.xf P.sf ℓ.toStdGraph) ℓ.chartMeas := by
  have m : AEMeasurable ℓ.phase ℓ.chartMeas := h.std.toIsGenStdPair.aemeasurable_phase
  have m' : AEMeasurable (T.piFlat P.sf) (Measure.map ℓ.phase ℓ.chartMeas) :=
    (measurable_piFlat _).aemeasurable
  refine ⟨(measurable_piFlat _).comp_aemeasurable m, ?_⟩
  rw [flatMeas, show ℓ.meas = Measure.map ℓ.phase ℓ.chartMeas from rfl,
    AEMeasurable.map_map_of_aemeasurable m' m]
  rfl

lemma IsPre.flatW_eq (h : T.IsPre P ℓ) {e : E3 × E3 → ℝ} (he : Measurable e) :
    T.flatW P ℓ (fun ξ => e (T.xf P.sf ℓ.toStdGraph ξ)) =
      (T.flatMeas P.sf ℓ).withDensity fun x => ENNReal.ofReal (e x) := by
  rw [flatW, h.flatMeas_map.2, ← map_withDensity_comp h.flatMeas_map.1 he.ennreal_ofReal]

/-- A function on `ℓ^♭`, read on `𝓕_♭(ℓ^♭)`. -/
lemma IsPre.exists_density (hT : T.Adm P) (h : T.IsPre P ℓ)
    (hi : InjOn (T.xf P.sf ℓ.toStdGraph) ℓ.D) {e : E3 × E3 → ℝ} (he : Measurable e) :
    ∃ D : E3 × E3 → ℝ, Measurable D ∧
      ∀ ξ ∈ ℓ.D, D (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) = e (T.xf P.sf ℓ.toStdGraph ξ) := by
  have := h.std.isGen.graph.measurableSet.standardBorel
  have e1 : ∀ ξ ∈ ℓ.D, T.Fbs P.sf (T.xf P.sf ℓ.toStdGraph ξ) =
      T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) := fun ξ hξ => by
    simpa using iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin
      (h.xf_mem hT hξ) 1
  have hx : Measurable fun ξ : ℓ.D => T.xf P.sf ℓ.toStdGraph ξ :=
    (measurable_piFlat _).comp (continuousOn_iff_continuous_domRestrict.1
      (h.std.isGen.graph.continuousOn_phase.mono subset_closure)).measurable
  have hm : Measurable fun ξ : ℓ.D => T.Fbs P.sf (T.xf P.sf ℓ.toStdGraph ξ) :=
    measurable_Fbs.comp hx
  have hj : Function.Injective fun ξ : ℓ.D => T.Fbs P.sf (T.xf P.sf ℓ.toStdGraph ξ) := by
    intro ξ ζ heq
    simp only [e1 ξ ξ.2, e1 ζ ζ.2] at heq
    obtain ⟨w, u, hw⟩ := h.past hT ξ.2
    obtain ⟨w', u', hw'⟩ := h.past hT ζ.2
    have k1 : T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf w := hw.piFlat_eq P.sf_pos
    have k2 : T.xf P.sf ℓ.toStdGraph ζ = flow0 P.sf w' := hw'.piFlat_eq P.sf_pos
    refine Subtype.ext (hi ξ.2 ζ.2 ?_)
    rw [k1, k2] at heq ⊢
    rw [hT.iterate_Fb_inj (k := 1) hw.mem hw'.mem heq]
  obtain ⟨D, hD, hD'⟩ := (hm.measurableEmbedding hj).exists_measurable_extend
    (he.comp hx) fun _ => ⟨0⟩
  refine ⟨D, hD, fun ξ hξ => ?_⟩
  rw [← e1 ξ hξ]
  exact congrFun hD' ⟨ξ, hξ⟩

/-- The image of `e μ^♭_ℓ` under `𝓕_♭`. -/
theorem IsPre.push (hT : T.Adm P) (h : T.IsPre P ℓ) (hi : InjOn (T.xf P.sf ℓ.toStdGraph) ℓ.D)
    {𝒜 : Coll} (h1 : ∀ j, T.IsPair P (𝒜.pair j))
    (h2 : T.flatMeasColl P.sf 𝒜 = Measure.map (T.Fb P.sf) (T.flatMeas P.sf ℓ))
    {X : 𝒜.ι → E2 → E2} (hX : ∀ j, ∀ ζ ∈ (𝒜.pair j).D, X j ζ ∈ ℓ.D ∧
      T.xf P.sf (𝒜.pair j).toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (X j ζ)))
    {e : E3 × E3 → ℝ} (he : Measurable e) :
    Measure.map (T.Fb P.sf) (T.flatW P ℓ fun ξ => e (T.xf P.sf ℓ.toStdGraph ξ)) =
      Measure.sum fun j => ENNReal.ofReal (𝒜.p j) •
        T.flatW P (𝒜.pair j) fun ζ => e (T.xf P.sf ℓ.toStdGraph (X j ζ)) := by
  obtain ⟨D, hD, hDe⟩ := h.exists_density hT hi he
  have hm := (hT.aemeasurable_Fb (h.ae_sigma hT)).1
  have hae : ∀ᵐ x ∂(T.flatMeas P.sf ℓ), D (T.Fb P.sf x) = e x := by
    obtain ⟨D', hD'm, hD'⟩ : ∃ D' : E3 × E3 → ℝ, Measurable D' ∧
        (fun x => D (T.Fb P.sf x)) =ᵐ[T.flatMeas P.sf ℓ] D' :=
      ⟨_, (hD.comp_aemeasurable hm).measurable_mk, (hD.comp_aemeasurable hm).ae_eq_mk⟩
    have k1 := hD'
    rw [h.flatMeas_map.2] at k1
    have k2 := ae_of_ae_map h.flatMeas_map.1 k1
    refine hD'.trans ?_
    rw [h.flatMeas_map.2]
    refine (ae_map_iff h.flatMeas_map.1 (measurableSet_eq_fun hD'm he)).2 ?_
    filter_upwards [k2, h.std.isGen.ae_chartMeas] with ξ hξ hξD
    rw [← hξ]
    exact hDe ξ hξD
  rw [h.flatW_eq he, show (T.flatMeas P.sf ℓ).withDensity (fun x => ENNReal.ofReal (e x)) =
      (T.flatMeas P.sf ℓ).withDensity fun x => (fun y => ENNReal.ofReal (D y)) (T.Fb P.sf x) from
      withDensity_congr_ae (hae.mono fun x hx => by simp only [hx]),
    map_withDensity_comp hm hD.ennreal_ofReal, ← h2, flatMeasColl, withDensity_sum]
  refine congrArg _ (funext fun j => ?_)
  rw [withDensity_smul_measure, (h1 j).flatW_eq hT hD fun ζ hζ => ?_]
  rw [(hX j ζ hζ).2]
  exact hDe _ (hX j ζ hζ).1

end Table

/-! ## The boundary of a convex piece -/

lemma capPair_bdry_le {s : ℝ} {z : E3} {R : E3 ≃ₗᵢ[ℝ] E3} {D : Set E2} {P : Params} {C : ℝ}
    (hC : 0 ≤ C) (h : P.IsGenStdPair (capPair s z R D)) (hD : 0 < volume.real D)
    (hf : μH[1] (frontier D) ≤ ENNReal.ofReal C) :
    (capPair s z R D).bdry ≤ (volume.real D)⁻¹ * C := by
  have hρ : ∀ x ∈ frontier D, (capPair s z R D).ρbar x = (volume.real D)⁻¹ := fun x hx => by
    have hx' : x ∈ closure (capPair s z R D).D := frontier_subset_closure hx
    have hne : NeBot (𝓝[(capPair s z R D).D] x) := mem_closure_iff_nhdsWithin_neBot.1 hx'
    exact tendsto_nhds_unique (h.tendsto_ρbar hx') tendsto_const_nhds
  have hm : MeasurableSet (frontier D) := isClosed_frontier.measurableSet
  change ∫ x in frontier D, (capPair s z R D).ρbar x ∂μH[1] ≤ _
  rw [setIntegral_congr_fun hm hρ, setIntegral_const, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hD).le
  exact ENNReal.toReal_le_of_le_ofReal hC hf

/-! ## The directions of a source -/

namespace Table

variable {T : Table} {s d : ℝ} {i : Fin T.k} {n p p' : E3}

/-- `c_* = t_* / (r_i + d)`, `t_*² = 2 r_i d + d²`. -/
def srcCos (T : Table) (d : ℝ) (i : Fin T.k) : ℝ :=
  √(2 * T.radius i * d + d ^ 2) / (T.radius i + d)

lemma srcCos_mem (hd : 0 < d) (i : Fin T.k) : 0 < T.srcCos d i ∧ T.srcCos d i < 1 := by
  have hr := T.radius_pos i
  have h1 : 0 < 2 * T.radius i * d + d ^ 2 := by positivity
  refine ⟨div_pos (Real.sqrt_pos.2 h1) (by positivity), (div_lt_one (by positivity)).2 ?_⟩
  exact (Real.sqrt_lt' (by positivity)).2 (by nlinarith)

lemma neg_tanH_src (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) :
    -tanH (T.ctr i 0) (T.radius i) (T.ctr i 0 + (T.radius i + d) • n, p) =
      ((T.radius i + d) * ⟪n, p⟫) ^ 2 - (2 * T.radius i * d + d ^ 2) ∧
    tanS (T.ctr i 0) (T.ctr i 0 + (T.radius i + d) • n, p) = (T.radius i + d) * ⟪n, p⟫ := by
  have h1 : tanS (T.ctr i 0) (T.ctr i 0 + (T.radius i + d) • n, p) =
      (T.radius i + d) * ⟪n, p⟫ := by
    rw [tanS, add_sub_cancel_left, real_inner_smul_left]
  refine ⟨?_, h1⟩
  rw [tanH_eq (y := (T.ctr i 0 + (T.radius i + d) • n, p)) hp, h1]
  simp only [add_sub_cancel_left]
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The directions of a source are a spherical cap. -/
lemma mem_srcDir_iff (hd : 0 < d) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) :
    p ∈ T.srcDir d i n ↔ T.srcCos d i < ⟪n, p⟫ := by
  have hr := T.radius_pos i
  have h1 : 0 < 2 * T.radius i * d + d ^ 2 := by positivity
  have h2 := (neg_tanH_src (T := T) (i := i) (d := d) hn hp).1
  have h3 := Real.sq_sqrt h1.le
  have h4 := Real.sqrt_pos.2 h1
  rw [srcCos, div_lt_iff₀ (by positivity)]
  change 0 < ⟪p, n⟫ ∧ tanH (T.ctr i 0) (T.radius i) _ < 0 ↔ _
  rw [real_inner_comm n p]
  constructor
  · rintro ⟨h5, h6⟩
    have h7 : 2 * T.radius i * d + d ^ 2 < ((T.radius i + d) * ⟪n, p⟫) ^ 2 := by linarith
    rw [mul_comm ⟪n, p⟫]
    exact (Real.sqrt_lt' (by positivity)).2 h7
  · intro h5
    have h6 : 0 < ⟪n, p⟫ := by
      by_contra h
      push Not at h
      nlinarith
    refine ⟨h6, ?_⟩
    have h7 := (Real.sqrt_lt' (by positivity)).1 (h5.trans_eq (mul_comm _ _))
    linarith

lemma abs_sqrt_sub_sqrt_le (a b : ℝ) : |√a - √b| ≤ √|a - b| := by
  have key : ∀ a b : ℝ, √a - √b ≤ √|a - b| := fun a b => by
    rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rcases le_or_gt 0 b with hb | hb
    · have h1 := Real.sq_sqrt (abs_nonneg (a - b))
      have h2 := Real.sq_sqrt hb
      nlinarith [le_abs_self (a - b), Real.sqrt_nonneg |a - b|, Real.sqrt_nonneg b]
    · have h1 := Real.sq_sqrt (abs_nonneg (a - b))
      nlinarith [le_abs_self (a - b), Real.sqrt_nonneg |a - b|, Real.sqrt_nonneg b]
  refine abs_sub_le_iff.2 ⟨key a b, ?_⟩
  rw [abs_sub_comm]; exact key b a

/-- `p ↦ π_♭(z,p)` is `½`-Hölder. -/
lemma srcPt_holder (hs : 0 ≤ s) (hd : 0 < d) (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    (h : p ∈ T.srcDir d i n) (h' : p' ∈ T.srcDir d i n) :
    ‖T.srcPt s d i n p - T.srcPt s d i n p'‖ ≤
      (2 * (3 * (T.radius i + d) + s) + 2) * √‖p - p'‖ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = T.radius i + d := ⟨_, rfl⟩
  have hr := T.radius_pos i
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * T.radius i * d + d ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = ‖p - p'‖ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = √t := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have hu0 : 0 ≤ u := hu ▸ Real.sqrt_nonneg _
  have hu2 : u ^ 2 = t := by rw [hu, Real.sq_sqrt ht0]
  have ht2 : t ≤ 2 := by
    rw [ht]; exact (norm_sub_le _ _).trans (by rw [hp, hp']; norm_num)
  have hu1 : u ≤ 2 := by nlinarith
  have htu : t ≤ 2 * u := by nlinarith
  have key : ∀ q : E3, ‖q‖ = 1 → q ∈ T.srcDir d i n → 0 < ρ * ⟪n, q⟫ ∧ ρ * ⟪n, q⟫ ≤ ρ ∧
      √((ρ * ⟪n, q⟫) ^ 2 - c) ≤ ρ * ⟪n, q⟫ ∧ T.srcPt s d i n q =
        (T.ctr i 0 + ρ • n + (s - ρ * ⟪n, q⟫ + √((ρ * ⟪n, q⟫) ^ 2 - c)) • q, q) := by
    intro q hq hqs
    have k0 : 0 < ⟪n, q⟫ := by rw [real_inner_comm]; exact hqs.1
    have k1 : ⟪n, q⟫ ≤ 1 := by
      have := real_inner_le_norm n q
      rwa [hn, hq, one_mul] at this
    have k2 : 0 < ρ * ⟪n, q⟫ := by positivity
    refine ⟨k2, by nlinarith, Real.sqrt_le_iff.2 ⟨k2.le, by linarith⟩, ?_⟩
    obtain ⟨k3, k4⟩ := neg_tanH_src (T := T) (i := i) (d := d) hn hq
    rw [srcPt, exitAt, k3, k4, ← hρ, ← hc]
    refine Prod.ext ?_ rfl
    simp only [flow0]
    module
  obtain ⟨a1, a2, a3, a4⟩ := key p hp h
  obtain ⟨b1, b2, b3, b4⟩ := key p' hp' h'
  obtain ⟨S, hS⟩ : ∃ S, S = ρ * ⟪n, p⟫ := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = ρ * ⟪n, p'⟫ := ⟨_, rfl⟩
  rw [← hS] at a1 a2 a3 a4
  rw [← hS'] at b1 b2 b3 b4
  have hSS : |S - S'| ≤ ρ * t := by
    rw [hS, hS', ← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos hρ0, ht]
    have := abs_real_inner_le_norm n (p - p')
    rw [hn, one_mul] at this
    gcongr
  have hVV : |√(S ^ 2 - c) - √(S' ^ 2 - c)| ≤ 2 * ρ * u := by
    refine (abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have e : S ^ 2 - c - (S' ^ 2 - c) = (S - S') * (S + S') := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < S + S')]
    calc |S - S'| * (S + S') ≤ ρ * t * (2 * ρ) := by gcongr; linarith
      _ ≤ (2 * ρ * u) ^ 2 := by rw [mul_pow, hu2]; nlinarith [mul_nonneg (sq_nonneg ρ) ht0]
  have hb : |s - S' + √(S' ^ 2 - c)| ≤ s + ρ := by
    have := Real.sqrt_nonneg (S' ^ 2 - c)
    rw [abs_le]; constructor <;> linarith
  rw [a4, b4, ← ht, ← hu]
  refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
  · have e : ((T.ctr i 0 + ρ • n + (s - S + √(S ^ 2 - c)) • p, p) -
        (T.ctr i 0 + ρ • n + (s - S' + √(S' ^ 2 - c)) • p', p') : E3 × E3).1 =
        ((S' - S) + (√(S ^ 2 - c) - √(S' ^ 2 - c))) • p +
          (s - S' + √(S' ^ 2 - c)) • (p - p') := by
      simp only [Prod.fst_sub]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, ← ht]
    have h1 := abs_add_le (S' - S) (√(S ^ 2 - c) - √(S' ^ 2 - c))
    rw [abs_sub_comm S' S] at h1
    have h2 : |s - S' + √(S' ^ 2 - c)| * t ≤ (s + ρ) * (2 * u) := by gcongr
    have h3 : ρ * t ≤ ρ * (2 * u) := by gcongr
    rw [← hρ]
    nlinarith
  · simp only [Prod.snd_sub]
    rw [← ht]
    have : 0 ≤ (T.radius i + d + s) * u := by positivity
    nlinarith [mul_nonneg hρ0.le hu0]

end Table

/-! ## The partition of a cap -/

/-- A spherical cap is cut in boundedly many convex pieces of small diameter. -/
theorem exists_capPieces {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (c : ℝ) (n : E3), 0 ≤ c →
    ∃ (J : Type) (_ : Fintype J) (Q : J → Set E3) (R : J → E3 ≃ₗᵢ[ℝ] E3) (H : J → Set (E3 × ℝ)),
      Fintype.card J ≤ N ∧
      (∀ j, Q j = hemis (H j) ∧ (H j).Finite ∧ (∀ x ∈ H j, 0 ≤ x.2) ∧ R j e3 ∈ Q j ∧
        ∀ p ∈ Q j, c < ⟪n, p⟫ ∧ (‖p‖ = 1 → ‖p - R j e3‖ ≤ η)) ∧
      ∀ f : E3 → ℝ≥0∞, Measurable f → ∫⁻ p in {p | c < ⟪n, p⟫}, f p ∂area =
        ∑ j, ∫⁻ p in Q j, f p ∂area := by
  classical
  obtain ⟨F, hF0, hF⟩ := exists_cuts hη
  refine ⟨F.powerset.card, fun c n hc => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset E3 → Set (E3 × ℝ), H = fun σ : Finset E3 => insert (n, c)
      (((fun e => (e, (0 : ℝ))) '' (σ : Set E3)) ∪
        ((fun e => (-e, (0 : ℝ))) '' ((F \ σ : Finset E3) : Set E3))) := ⟨_, rfl⟩
  have hmem : ∀ σ p, p ∈ hemis (H σ) ↔
      c < ⟪n, p⟫ ∧ (∀ e ∈ σ, 0 < ⟪e, p⟫) ∧ ∀ e ∈ F, e ∉ σ → ⟪e, p⟫ < 0 := by
    intro σ p
    rw [hH]
    simp only [hemis, mem_ofPred_eq, forall_mem_insert, mem_union, or_imp, forall_and,
      forall_mem_image, Finset.mem_coe, Finset.mem_sdiff, inner_neg_left, neg_pos, and_imp]
  have hfin : ∀ σ, (H σ).Finite := fun σ => by
    rw [hH]
    exact (((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert _
  have hpos : ∀ σ, ∀ x ∈ H σ, 0 ≤ x.2 := fun σ x hx => by
    rw [hH] at hx
    rcases hx with rfl | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
    exacts [hc, le_rfl, le_rfl]
  obtain ⟨J, hJ⟩ : ∃ J, J = {σ : F.powerset // ∃ p ∈ hemis (H σ), ‖p‖ = 1} := ⟨_, rfl⟩
  subst hJ
  choose q hq hq1 using fun σ : {σ : F.powerset // ∃ p ∈ hemis (H σ), ‖p‖ = 1} => σ.2
  choose R hR using fun σ => exists_rot (hq1 σ)
  refine ⟨_, inferInstance, fun σ => hemis (H σ.1), R, fun σ => H σ.1, ?_, fun σ =>
    ⟨rfl, hfin _, hpos _, by rw [hR]; exact hq σ, fun p hp => ?_⟩, fun f hf => ?_⟩
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_coe _).le
  · have h1 := (hmem _ _).1 hp
    refine ⟨h1.1, fun hpn => ?_⟩
    rw [hR]
    have h2 := (hmem _ _).1 (hq σ)
    refine hF p (q σ) hpn (hq1 σ) fun e he h0 => ?_
    by_cases h3 : e ∈ (σ.1 : Finset E3)
    · exact (h2.2.1 e h3).le
    · exact absurd h0 (not_lt.2 (h1.2.2 e he h3).le)
  · have hQm : ∀ σ : {σ : F.powerset // ∃ p ∈ hemis (H σ), ‖p‖ = 1},
        MeasurableSet (hemis (H σ.1)) := fun σ => (isOpen_hemis (hfin _)).measurableSet
    have hm : MeasurableSet {p : E3 | c < ⟪n, p⟫} := measurableSet_lt measurable_const (by fun_prop)
    simp_rw [← lintegral_indicator hm, fun σ => (lintegral_indicator (hQm σ) f (μ := area)).symm]
    rw [← lintegral_finsetSum _ fun σ _ => hf.indicator (hQm σ)]
    refine lintegral_congr_ae ?_
    have hgc : ∀ᵐ p ∂area, ∀ e ∈ F, ⟪e, p⟫ ≠ 0 :=
      (ae_ball_iff F.countable_toSet).2 fun e he => measure_mono_null
        (fun p hp => not_not.1 hp) (area_great_circle (hF0 e he))
    filter_upwards [ae_area, hgc] with p hp hne
    by_cases h : c < ⟪n, p⟫
    · rw [indicator_of_mem (show p ∈ {p : E3 | c < ⟪n, p⟫} from h)]
      obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = F.filter fun e => 0 < ⟪e, p⟫ := ⟨_, rfl⟩
      have h0 : p ∈ hemis (H σ₀) := (hmem _ _).2 ⟨h, fun e he => by
        rw [hσ₀] at he; exact (Finset.mem_filter.1 he).2, fun e he he' => by
        rw [hσ₀, Finset.mem_filter] at he'
        exact lt_of_le_of_ne (not_lt.1 fun h' => he' ⟨he, h'⟩) (hne e he)⟩
      have hsub : σ₀ ∈ F.powerset := by
        rw [hσ₀]; exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
      rw [Finset.sum_eq_single (⟨⟨σ₀, hsub⟩, p, h0, hp⟩ :
        {σ : F.powerset // ∃ p ∈ hemis (H σ), ‖p‖ = 1}), indicator_of_mem h0]
      · intro σ _ hσ
        refine indicator_of_notMem (fun hpσ => hσ ?_) _
        obtain ⟨-, k1, k2⟩ := (hmem _ _).1 hpσ
        refine Subtype.ext (Subtype.ext (Finset.ext fun e => ?_))
        change e ∈ (σ.1 : Finset E3) ↔ e ∈ σ₀
        rw [hσ₀, Finset.mem_filter]
        constructor
        · exact fun he => ⟨Finset.mem_powerset.1 σ.1.2 he, k1 e he⟩
        · rintro ⟨he, h'⟩
          by_contra he'
          exact absurd h' (not_lt.2 (k2 e he he').le)
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · rw [indicator_of_notMem (show p ∉ {p : E3 | c < ⟪n, p⟫} from h)]
      refine (Finset.sum_eq_zero fun σ _ => indicator_of_notMem (fun hpσ => h ?_) _).symm
      exact ((hmem _ _).1 hpσ).1

end Billiard3D
