module

public import Billiard3D.Decay.Decay
public import Billiard3D.Decay.SourceClasses

/-!
# Sources (Paper `lem:sources`)

`𝒵` is the union of the spheres of radius `r_i + d` concentric with the obstacles `(i,0)`, with the
area times the normalizing constant of `μ`. The measure `g μ^♭` is the integral over `𝒵` of the
measures `m_z ν_z` of `Table.source_cls`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

lemma measurable_of_fin {k : ℕ} {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {F : Fin k × α → β} (hF : ∀ i, Measurable fun a => F (i, a)) : Measurable F :=
  measurable_from_prod_countable_right hF

lemma measurable_of_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F G : α → β}
    (hF : Measurable F) (h : ∀ a, F a = G a) : Measurable G := (funext h : F = G) ▸ hF

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ C₁ B : ℝ}

/-- The function `z ↦ σ_z(f)` is measurable, by Fubini's theorem. -/
lemma measurable_source (T : Table) (s d : ℝ) (i : Fin T.k) {g : E3 × E3 → ℝ} (hg : Measurable g)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun n => ∫⁻ p in T.srcDir d i n, f (T.srcPt s d i n p) *
      ENNReal.ofReal (g (T.srcPt s d i n p) * ⟪n, p⟫) ∂area := by
  have h1 : Measurable fun x : E3 × E3 => T.srcPt s d i x.1 x.2 := T.measurable_srcPt i
  have hS : MeasurableSet {x : E3 × E3 | x.2 ∈ T.srcDir d i x.1} :=
    (measurableSet_lt (f := fun _ : E3 × E3 => (0 : ℝ)) (g := fun x : E3 × E3 => ⟪x.2, x.1⟫)
      measurable_const (by fun_prop)).inter
      ((measurableSet_meets (c := T.ctr i 0) (r := T.radius i)).preimage
        (by fun_prop : Measurable fun x : E3 × E3 => (T.ctr i 0 + (T.radius i + d) • x.1, x.2)))
  have h2 : Measurable fun x : E3 × E3 => f (T.srcPt s d i x.1 x.2) *
      ENNReal.ofReal (g (T.srcPt s d i x.1 x.2) * ⟪x.1, x.2⟫) :=
    (hf.comp h1).mul ((hg.comp h1).mul (by fun_prop)).ennreal_ofReal
  have h3 := (h2.indicator hS).lintegral_prod_right' (ν := area)
  refine measurable_of_eq h3 fun n => ?_
  have hn : MeasurableSet (T.srcDir d i n) := hS.preimage (measurable_prodMk_left (x := n))
  rw [← lintegral_indicator hn]
  rfl

/-- `𝒵`, with its measure. -/
def srcMeas (T : Table) (d : ℝ) : Measure (Fin T.k × sphere (0 : E3) 1) :=
  Measure.sum fun i => ((T.cellMeasure univ)⁻¹ * ENNReal.ofReal ((T.radius i + d) ^ 2)) •
    (volume : Measure E3).toSphere.map (Prod.mk i)

lemma lintegral_srcMeas (T : Table) (d : ℝ) {F : Fin T.k × sphere (0 : E3) 1 → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z ∂(T.srcMeas d) = (T.cellMeasure univ)⁻¹ *
      ∑ i, ENNReal.ofReal ((T.radius i + d) ^ 2) *
        ∫⁻ n, F (i, n) ∂(volume : Measure E3).toSphere := by
  rw [srcMeas, lintegral_sum_measure, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF measurable_prodMk_left, mul_assoc]

lemma isFiniteMeasure_srcMeas (hT : T.FiniteHorizon) (d : ℝ) : IsFiniteMeasure (T.srcMeas d) := by
  refine ⟨?_⟩
  rw [← lintegral_one, T.lintegral_srcMeas d measurable_const]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (cell_ne_zero hT)))
    (ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [lintegral_one]
  exact measure_lt_top _ _

/-- `g μ^♭ = ∫ σ_z dλ(z)`. -/
lemma lintegral_muFlat_srcMeas (hT : T.Adm P) {d : ℝ} (hd : 0 < d) {g : E3 × E3 → ℝ}
    (hg : Measurable g) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x * ENNReal.ofReal (g x) ∂(T.muFlat P.sf) =
      ∫⁻ z, ∫⁻ p in T.srcDir d z.1 z.2, f (T.srcPt P.sf d z.1 z.2 p) *
        ENNReal.ofReal (g (T.srcPt P.sf d z.1 z.2 p) * ⟪(z.2 : E3), p⟫) ∂area ∂(T.srcMeas d) := by
  have hm := fun i => T.measurable_source P.sf d i hg hf
  rw [lintegral_muFlat_sources hT.const.sep P.sf_lt_τmin hd
      (f := fun x => f x * ENNReal.ofReal (g x)) (hf.mul hg.ennreal_ofReal),
    T.lintegral_srcMeas d (measurable_of_fin fun i => (hm i).comp measurable_subtype_coe)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← lintegral_area (hm i)]
  refine lintegral_congr fun n => ?_
  have hS : MeasurableSet (T.srcDir d i n) :=
    (measurableSet_lt (f := fun _ => (0 : ℝ)) (g := fun p : E3 => ⟪p, n⟫) measurable_const
      (by fun_prop)).inter ((measurableSet_meets (c := T.ctr i 0) (r := T.radius i)).preimage
        (by fun_prop : Measurable fun p : E3 => (T.ctr i 0 + (T.radius i + d) • n, p)))
  refine setLIntegral_congr_fun hS fun p hp => ?_
  have h1 : 0 < ⟪p, n⟫ := hp.1
  change f _ * ENNReal.ofReal (g _) * ENNReal.ofReal ⟪p, n⟫ = _
  rw [mul_assoc, ← ENNReal.ofReal_mul' h1.le, real_inner_comm]

lemma exists_srcDist (T : Table) (P : Params) :
    ∃ d > 0, ∀ i, 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2 := by
  have hs := P.sf_pos
  obtain ⟨d, hd, h⟩ := exists_pos_le_fin fun i : Fin T.k =>
    (by have := T.radius_pos i; positivity : 0 < min 1 (P.sf ^ 2 / (2 * T.radius i + 1)))
  refine ⟨d, hd, fun i => ?_⟩
  have h1 := (h i).trans (min_le_left _ _)
  have h2 := (h i).trans (min_le_right _ _)
  have hr := T.radius_pos i
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

/-- The decomposition into sources: the conclusion of Paper `lem:sources` for a table whose pairs
evolve and are ready after one collision. -/
theorem sources_of_first (hT : T.Adm P) (hev : T.Evolves P w k₀ C₀) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀)
    (hB : 2 * C₀ ≤ B) (hN : k₀ ≤ Nc) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hC₁ : 0 ≤ C₁) (hfc : T.FirstCollision P w C₁) (hZ : 2 * P.sf⁻¹ ≤ P.Z)
    (hδ : (2 * P.δ) ^ (1 - P.γ) ≤ P.sf / 2) : T.Sources P w B Nc := by
  intro L hL
  have hL0 : 0 < L := by linarith
  have hgs := hT.const.sep
  have hs := P.sf_lt_τmin
  have hSg := hT.measurableSet_sigma
  have hae := ae_muFlat_sigma (T := T) hgs hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hgs hs hT.const.finiteHorizon
  obtain ⟨CR, hCR, hreg⟩ := regular T P w hk₀ hC₀ hB
  have hreg' : T.RegularB P w B CR := (hreg P ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hT hc hev).2
  obtain ⟨d, hd, hds⟩ := T.exists_srcDist P
  obtain ⟨r, hr⟩ := source_cls hT hev hk₀ hC₀ hB hN hCR hreg' hC₁ hfc hZ hδ hd hds hL
  refine ⟨r, fun g _ hgb hgl => ?_⟩
  -- a measurable version of `g`
  obtain ⟨g', hg'⟩ : ∃ g', g' = (T.Sigma P.sf).indicator g := ⟨_, rfl⟩
  have e0 : ∀ x ∈ T.Sigma P.sf, g' x = g x := fun x hx => by rw [hg', indicator_of_mem hx]
  have hgc : ContinuousOn g (T.Sigma P.sf) := by
    have : LipschitzOnWith L.toNNReal g (T.Sigma P.sf) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0.le]; exact hgl x hx y hy
    exact this.continuousOn
  have hgm : Measurable g' := by
    refine measurable_of_restrict_of_restrict_compl hSg ?_ ?_
    · have : (T.Sigma P.sf).domRestrict g' = (T.Sigma P.sf).domRestrict g :=
        funext fun x => e0 x x.2
      rw [this]
      exact (continuousOn_iff_continuous_domRestrict.1 hgc).measurable
    · have : (T.Sigma P.sf)ᶜ.domRestrict g' = fun _ => 0 := funext fun x => by
        rw [domRestrict_apply, hg', indicator_of_notMem x.2]
      rw [this]; exact measurable_const
  have hgb' : ∀ x ∈ T.Sigma P.sf, L⁻¹ ≤ g' x ∧ g' x ≤ L := fun x hx => by
    rw [e0 x hx]; exact hgb x hx
  have hz := fun z : Fin T.k × sphere (0 : E3) 1 => hr g' hgm hgb'
    (fun x hx y hy => by rw [e0 x hx, e0 y hy]; exact hgl x hx y hy) z.1 z.2
    (mem_sphere_zero_iff_norm.1 z.2.2)
  choose m hm ν hν hI using hz
  have hνp : ∀ z, IsProbabilityMeasure (ν z) := fun z => (hν z).1
  -- the functions `z ↦ m_z ν_z(f)`
  have hΦm : ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
      Measurable fun z => ENNReal.ofReal (m z) * ∫⁻ x, f x ∂(ν z) := fun f hf => by
    refine measurable_of_eq (measurable_of_fin fun i =>
      (T.measurable_source P.sf d i hgm hf).comp measurable_subtype_coe) fun z => hI z f hf
  have hΦ : ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x * ENNReal.ofReal (g' x) ∂(T.muFlat P.sf) =
        ∫⁻ z, ENNReal.ofReal (m z) * ∫⁻ x, f x ∂(ν z) ∂(T.srcMeas d) := fun f hf => by
    rw [lintegral_muFlat_srcMeas hT hd hgm hf]
    exact lintegral_congr fun z => hI z f hf
  have hmm' : Measurable fun z => ENNReal.ofReal (m z) := by
    refine measurable_of_eq (hΦm (fun _ => 1) measurable_const) fun z => ?_
    have := hνp z
    rw [lintegral_one, measure_univ, mul_one]
  have hmm : Measurable m := measurable_of_eq hmm'.ennreal_toReal fun z =>
    ENNReal.toReal_ofReal (hm z).le
  refine ⟨_, inferInstance, T.srcMeas d, m, ν, hm, hν,
    ⟨isFiniteMeasure_srcMeas hT.const.finiteHorizon d, hmm, fun E hE => ?_⟩,
    fun h M hhm _ hhM => ?_⟩
  · refine measurable_of_eq
      (hmm'.inv.mul (hΦm (E.indicator fun _ => 1) (measurable_const.indicator hE))) fun z => ?_
    have h1 : ENNReal.ofReal (m z) ≠ 0 := (ENNReal.ofReal_pos.2 (hm z)).ne'
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [lintegral_indicator_const hE, one_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel h1 ENNReal.ofReal_ne_top, one_mul]
  -- the integrals of the nonnegative functions `u ≤ K`
  have key : ∀ (u : E3 × E3 → ℝ) (K : ℝ), Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ K) →
      Integrable (fun z => m z * ∫ x, u x ∂(ν z)) (T.srcMeas d) ∧
        ∫ x, u x * g' x ∂(T.muFlat P.sf) = ∫ z, m z * ∫ x, u x ∂(ν z) ∂(T.srcMeas d) :=
    fun u K hu h0 hK => by
    have e1 : ∀ z, m z * ∫ x, u x ∂(ν z) =
        (ENNReal.ofReal (m z) * ∫⁻ x, ENNReal.ofReal (u x) ∂(ν z)).toReal := fun z => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm z).le,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hu.aestronglyMeasurable]
    have e2 : ∫⁻ x, ENNReal.ofReal (u x * g' x) ∂(T.muFlat P.sf) =
        ∫⁻ z, ENNReal.ofReal (m z) * ∫⁻ x, ENNReal.ofReal (u x) ∂(ν z) ∂(T.srcMeas d) := by
      rw [← hΦ _ hu.ennreal_ofReal]
      exact lintegral_congr fun x => ENNReal.ofReal_mul (h0 x)
    have hg0 : ∀ᵐ x ∂(T.muFlat P.sf), 0 ≤ g' x ∧ g' x ≤ L := hae.mono fun x hx =>
      ⟨(inv_pos.2 hL0).le.trans (hgb' x hx).1, (hgb' x hx).2⟩
    have e3 : ∫⁻ x, ENNReal.ofReal (u x * g' x) ∂(T.muFlat P.sf) ≠ ∞ := by
      refine ((lintegral_mono_ae (g := fun _ => ENNReal.ofReal (K * L)) ?_).trans_lt ?_).ne
      · filter_upwards [hg0] with x hx
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (hK x) hx.2 hx.1 ((h0 x).trans (hK x)))
      · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
    have e4 := (hΦm _ hu.ennreal_ofReal).aemeasurable (μ := T.srcMeas d)
    have e5 := e2 ▸ e3
    simp only [e1]
    refine ⟨integrable_toReal_of_lintegral_ne_top e4 e5, ?_⟩
    rw [integral_toReal e4 (ae_lt_top' e4 e5), ← e2]
    refine integral_eq_lintegral_of_nonneg_ae ?_ (hu.mul hgm).aestronglyMeasurable
    filter_upwards [hg0] with x hx
    exact mul_nonneg (h0 x) hx.1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hhM 0)
  obtain ⟨a1, a2⟩ := key (fun x => h x + M) (2 * M) (hhm.add_const M)
    (fun x => by have := abs_le.1 (hhM x); linarith) fun x => by have := abs_le.1 (hhM x); linarith
  obtain ⟨b1, b2⟩ := key (fun _ => M) M measurable_const (fun _ => hM) fun _ => le_rfl
  have hi : ∀ z, Integrable h (ν z) := fun z => by
    have := hνp z
    exact Integrable.of_bound hhm.aestronglyMeasurable M (Eventually.of_forall hhM)
  have e1 : ∀ z, m z * ∫ x, h x ∂(ν z) = m z * ∫ x, (h x + M) ∂(ν z) - m z * ∫ _, M ∂(ν z) :=
    fun z => by
      have := hνp z
      rw [integral_add (hi z) (integrable_const M)]; ring
  have hgi : Integrable g' (T.muFlat P.sf) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable L (hae.mono fun x hx => ?_)
    have h1 := hgb' x hx
    have h2 := inv_pos.2 hL0
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact h1.2
  have hhg : Integrable (fun x => h x * g' x) (T.muFlat P.sf) :=
    hgi.bdd_mul hhm.aestronglyMeasurable (Eventually.of_forall hhM)
  simp only [e1]
  refine ⟨a1.sub b1, ?_⟩
  rw [integral_sub a1 b1, ← a2, ← b2]
  have e2 : ∫ x, h x * g x ∂(T.muFlat P.sf) = ∫ x, h x * g' x ∂(T.muFlat P.sf) :=
    integral_congr_ae (hae.mono fun x hx => by simp only [e0 x hx])
  have e3 : Integrable (fun x => (h x + M) * g' x) (T.muFlat P.sf) :=
    (hhg.add (hgi.const_mul M)).congr (Eventually.of_forall fun x => (add_mul _ _ _).symm)
  rw [e2, ← integral_sub e3 (hgi.const_mul M)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

end Table

/-- **Paper `lem:sources`** (with Paper `lem:counts`, which gives the constants `w`, `k₀`, `C₀` of the
classes `𝒰_r`.) If `δ` is small, `𝔠 ≥ 2𝔠_♭` and `Z ≥ 2 s_♭⁻¹`, then for every `g` on `Σ_♭` with
`L⁻¹ ≤ g ≤ L` and Lipschitz constant at most `L` the measure `g μ^♭` is an integral of measures
`m_z ν_z`, with `ν_z ∈ 𝒰_{r_L}`: see `Table.Sources`. -/
theorem sources (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → 2 * P.sf⁻¹ ≤ P.Z →
      T.Evolves P w k₀ C₀ ∧
        ∀ (B : ℝ) (Nc : ℕ), 2 * C₀ ≤ B → k₀ ≤ Nc → T.Sources P w B Nc := by
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := counts_first T c ha
  refine ⟨w, k₀, C₀, hk₀, hC₀, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  have hs := P₀.sf_pos
  have hγ : 0 < 1 - P₀.γ := by have := P₀.γ_lt; linarith
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁, δ₁ = (P₀.sf / 2) ^ (1 - P₀.γ)⁻¹ / 2 := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by
    have := Real.rpow_pos_of_pos (half_pos hs) (1 - P₀.γ)⁻¹
    rw [hδ₁]; positivity
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁0, fun P hP hδ hT hc hZ => ?_⟩
  obtain ⟨k1, k2⟩ := k P hP (hδ.trans (min_le_left _ _)) hT
  refine ⟨k1, fun B Nc hB hN => Table.sources_of_first hT k1 hk₀ hC₀ hB hN hc ?_ k2 hZ ?_⟩
  · have := P.δ_pos; positivity
  · have h3 : 2 * P.δ ≤ (P₀.sf / 2) ^ (1 - P₀.γ)⁻¹ := by
      have := hδ.trans (min_le_right _ _); rw [hδ₁] at this; linarith
    have h4 : P.sf = P₀.sf := by rw [hP.1]
    rw [hP.2.2.2.2.1, h4]
    have h5 : 0 ≤ 2 * P.δ := by have := P.δ_pos; positivity
    refine (Real.rpow_le_rpow h5 h3 hγ.le).trans_eq ?_
    rw [← Real.rpow_mul (half_pos hs).le, inv_mul_cancel₀ hγ.ne', Real.rpow_one]

/-- Paper `thm:decay` from the conclusion of `prop:two-families`, the hypothesis `Table.TwoFamilies`; see
`decay_equi`. -/
theorem decay_of_twoFamilies (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → 2 * P.sf⁻¹ ≤ P.Z →
      ∀ (B : ℝ) (Nc : ℕ), 2 * C₀ ≤ B → k₀ ≤ Nc → T.TwoFamilies P w B Nc →
      ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
          |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
            C * F * G * θ ^ n := by
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := sources T c ha
  refine ⟨w, k₀, C₀, hk₀, hC₀, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  exact ⟨δ₀, hδ₀, fun P hP hδ hT hc hZ B Nc hB hN h2f α hα hα1 =>
    Table.decay hT h2f ((k P hP hδ hT hc hZ).2 B Nc hB hN) hα hα1⟩

end Billiard3D
