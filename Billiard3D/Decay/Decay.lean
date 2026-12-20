module

public import Billiard3D.Decay.Classes
public import Billiard3D.Decay.DecayCore

/-!
# The decay of correlations from two families and sources (Paper `sec:proof-main`)

* `Table.TwoFamilies`, `Table.Sources`: the conclusions of Paper `prop:two-families` and `lem:sources`;
* `Table.decay_flat`: the decay of correlations for `𝓕_♭`, `μ^♭`, from these two;
* `Table.decay`: the same for `𝓕`, `μ`.

A function on `Σ_♭` or on `𝓜` is a `ℤ³`-periodic function on the lift, and only its values on
`Σ_♭`, or `𝓜`, matter. The condition `‖f‖_α ≤ F` is written `|f| ≤ F`, `|f(x) - f(y)| ≤ F ‖x -
y‖^α`; the two differ by a factor 2. The norm of `E3 × E3` is equivalent to the Euclidean one.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `|f| ≤ F` and `|f(x) - f(y)| ≤ F ‖x - y‖^α` on `S`, for a periodic function `f`. -/
structure HolderOn (S : Set (E3 × E3)) (α F : ℝ) (f : E3 × E3 → ℝ) : Prop where
  periodic : ∀ v x, f (tshift v x) = f x
  bound : ∀ x ∈ S, |f x| ≤ F
  holder : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ F * ‖x - y‖ ^ α

lemma HolderOn.continuousOn {S : Set (E3 × E3)} {α F : ℝ} {f : E3 × E3 → ℝ} (hα : 0 < α)
    (h : HolderOn S α F f) : ContinuousOn f S := by
  intro y hy
  have h1 : Tendsto (fun x => F * ‖x - y‖ ^ α) (𝓝[S] y) (𝓝 0) := by
    have h2 : Tendsto (fun x : E3 × E3 => x) (𝓝[S] y) (𝓝 y) := nhdsWithin_le_nhds
    have := ((h2.sub_const y).norm.rpow_const (p := α) (Or.inr hα.le)).const_mul F
    simpa [Real.zero_rpow hα.ne'] using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h1)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq]
  exact h.holder x hx y hy

namespace Table

variable {T : Table} {P : Params} {w : WParams} {Nc : ℕ} {B : ℝ}

/-- The conclusion of Paper `prop:two-families`. -/
def TwoFamilies (T : Table) (P : Params) (w : WParams) (B : ℝ) (Nc : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (r n : ℕ),
    ∀ ν ∈ T.cls P w B Nc r, ∀ ν' ∈ T.cls P w B Nc r, ∀ (f : E3 × E3 → ℝ) (F : ℝ),
      HolderOn (T.Sigma P.sf) α F f →
      |∫ x, f ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, f ((T.Fb P.sf)^[n] x) ∂ν'| ≤
        C * F * θ ^ ((n : ℝ) - r * Nc)

/-- The conclusion of Paper `lem:sources`: `g μ^♭ = ∫ m_z ν_z dλ(z)`, tested on the bounded periodic
functions. -/
def Sources (T : Table) (P : Params) (w : WParams) (B : ℝ) (Nc : ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ r : ℕ, ∀ g : E3 × E3 → ℝ, (∀ v x, g (tshift v x) = g x) →
    (∀ x ∈ T.Sigma P.sf, L⁻¹ ≤ g x ∧ g x ≤ L) →
    (∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |g x - g y| ≤ L * ‖x - y‖) →
    ∃ (𝒵 : Type) (_ : MeasurableSpace 𝒵) (lam : Measure 𝒵) (m : 𝒵 → ℝ)
      (ν : 𝒵 → Measure (E3 × E3)), (∀ z, 0 < m z) ∧ (∀ z, ν z ∈ T.cls P w B Nc r) ∧
      (IsFiniteMeasure lam ∧ Measurable m ∧ ∀ E, MeasurableSet E → Measurable fun z => ν z E) ∧
      ∀ (h : E3 × E3 → ℝ) (M : ℝ), Measurable h → (∀ v x, h (tshift v x) = h x) →
        (∀ x, |h x| ≤ M) → Integrable (fun z => m z * ∫ x, h x ∂(ν z)) lam ∧
          ∫ x, h x * g x ∂(T.muFlat P.sf) = ∫ z, m z * ∫ x, h x ∂(ν z) ∂lam

lemma infConv_periodic {S : Set (E3 × E3)} (hS : ∀ v, ∀ x ∈ S, tshift v x ∈ S) {c : ℝ}
    {g : E3 × E3 → ℝ} (hg : ∀ v x, g (tshift v x) = g x) (v : Fin 3 → ℤ) (x : E3 × E3) :
    infConv S c g (tshift v x) = infConv S c g x := by
  have h0 : ∀ y : E3 × E3, tshift v (tshift (-v) y) = y := fun y => by
    rw [tshift_tshift, neg_add_cancel, tshift_zero]
  refine (Function.Surjective.iInf_congr (fun y : S => (⟨tshift v y, hS v y y.2⟩ : S))
    (fun y => ⟨⟨tshift (-v) y, hS _ y y.2⟩, Subtype.ext (h0 y)⟩) fun y => ?_).symm
  simp only [hg, (isometry_tshift v).dist_eq]

/-- `∫ f ∘ 𝓕_♭^n dμ^♭ = ∫ f dμ^♭`. -/
lemma integral_iterate_Fb (hT : T.Adm P) {f : E3 × E3 → ℝ} (hf : Measurable f)
    (hper : ∀ v x, f (tshift v x) = f x) (n : ℕ) :
    ∫ x, f ((T.Fb P.sf)^[n] x) ∂(T.muFlat P.sf) = ∫ x, f x ∂(T.muFlat P.sf) := by
  have hg := hT.const.sep
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hg hs
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    obtain ⟨F, hF⟩ : ∃ F : E3 × E3 → ℝ, F = fun x => f ((T.Fbs P.sf)^[n] x) := ⟨_, rfl⟩
    have hFm : Measurable F := hF ▸ hf.comp (measurable_Fbs.iterate n)
    have hFp : ∀ v x, F (tshift v x) = F x := fun v x => by
      have : ∀ k, (T.Fbs P.sf)^[k] (tshift v x) = tshift v ((T.Fbs P.sf)^[k] x) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, Fbs_tshift,
            Function.iterate_succ_apply']
      rw [hF]; simp only [this, hper]
    have e : ∀ x ∈ T.Sigma P.sf, F x = f ((T.Fb P.sf)^[n] x) := fun x hx => by
      rw [hF]; simp only
      rw [iterate_Fbs_eq hT.const.finiteHorizon hg P.sf_pos hs hx]
    obtain ⟨k1, k2⟩ := hT.aemeasurable_Fb hae
    have e1 : ∫ x, f ((T.Fb P.sf)^[n + 1] x) ∂(T.muFlat P.sf) =
        ∫ x, F (T.Fb P.sf x) ∂(T.muFlat P.sf) := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only [Function.iterate_succ_apply]
      exact (e _ (hT.Fb_eq hx).2).symm
    have e2 : ∫ x, f ((T.Fb P.sf)^[n] x) ∂(T.muFlat P.sf) = ∫ x, F x ∂(T.muFlat P.sf) :=
      integral_congr_ae (hae.mono fun x hx => (e x hx).symm)
    have e3 : Measure.map F (Measure.map (T.Fb P.sf) (T.muFlat P.sf)) =
        Measure.map F (T.muFlat P.sf) := by
      ext A hA
      rw [Measure.map_apply hFm hA, Measure.map_apply hFm hA,
        Measure.map_apply_of_aemeasurable k1 (hFm hA),
        muFlat_preimage_Fb hg hs hT.const.finiteHorizon P.sf_pos.le (hFm hA) fun v x => by
          rw [mem_preimage, hFp, mem_preimage]]
    have e4 : ∀ μ : Measure (E3 × E3), ∫ x, F x ∂μ = ∫ y, y ∂(Measure.map F μ) := fun μ =>
      (integral_map (f := fun y : ℝ => y) hFm.aemeasurable aestronglyMeasurable_id).symm
    rw [e1, e2, ← integral_map k1 hFm.aestronglyMeasurable, e4, e3, ← e4]

/-- The decay of correlations for `𝓕_♭` and `μ^♭`. -/
theorem decay_flat (hT : T.Adm P) (h2 : T.TwoFamilies P w B Nc) (hS : T.Sources P w B Nc) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) : ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn (T.Sigma P.sf) α F f →
        HolderOn (T.Sigma P.sf) α G g → ∀ n : ℕ,
        |∫ x, f ((T.Fb P.sf)^[n] x) * g x ∂(T.muFlat P.sf) -
          (∫ x, f x ∂(T.muFlat P.sf)) * ∫ x, g x ∂(T.muFlat P.sf)| ≤ C * F * G * θ ^ n := by
  have hg := hT.const.sep
  have hs := P.sf_lt_τmin
  have hSg := hT.measurableSet_sigma
  have hae := ae_muFlat_sigma (T := T) hg hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hg hs hT.const.finiteHorizon
  have hSgt : ∀ v, ∀ x ∈ T.Sigma P.sf, tshift v x ∈ T.Sigma P.sf := fun v x hx =>
    hg.sigma_tshift hs hx
  obtain ⟨C₂, hC₂, θ, hθ, hθ1, h2⟩ := h2 α hα hα1
  obtain ⟨r, hr⟩ := hS 3 (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * C₂ * θ ^ (-((r : ℝ) * Nc)) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; have := Real.rpow_pos_of_pos hθ (-((r : ℝ) * Nc)); positivity
  refine ⟨D + 2, by linarith, θ ^ (α / 2), Real.rpow_pos_of_pos hθ _,
    Real.rpow_lt_one hθ.le hθ1 (by linarith), fun f g F G hf hg' n => ?_⟩
  obtain ⟨x₀, hx₀⟩ : (T.Sigma P.sf).Nonempty := hae.exists
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hf.bound x₀ hx₀)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hg'.bound x₀ hx₀)
  -- a measurable version of `f`
  obtain ⟨f', hf'⟩ : ∃ f', f' = (T.Sigma P.sf).indicator f := ⟨_, rfl⟩
  have e0 : ∀ x ∈ T.Sigma P.sf, f' x = f x := fun x hx => by rw [hf', indicator_of_mem hx]
  have hSgi : ∀ v x, tshift v x ∈ T.Sigma P.sf ↔ x ∈ T.Sigma P.sf := fun v x =>
    ⟨fun h => by
      have := hSgt (-v) _ h
      rwa [tshift_tshift, add_neg_cancel, tshift_zero] at this, hSgt v x⟩
  have hfm : Measurable f' := by
    refine measurable_of_restrict_of_restrict_compl hSg ?_ ?_
    · have : (T.Sigma P.sf).domRestrict f' = (T.Sigma P.sf).domRestrict f :=
        funext fun x => e0 x x.2
      rw [this]
      exact (continuousOn_iff_continuous_domRestrict.1 (hf.continuousOn hα)).measurable
    · have : (T.Sigma P.sf)ᶜ.domRestrict f' = fun _ => 0 := funext fun x => by
        rw [domRestrict_apply, hf', indicator_of_notMem x.2]
      rw [this]; exact measurable_const
  have hfp : ∀ v x, f' (tshift v x) = f' x := fun v x => by
    rw [hf']
    by_cases hx : x ∈ T.Sigma P.sf
    · rw [indicator_of_mem hx, indicator_of_mem (hSgt v x hx), hf.periodic]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hSgi v x).1 hx)]
  have hfb : ∀ x, |f' x| ≤ F := fun x => by
    by_cases hx : x ∈ T.Sigma P.sf
    · rw [e0 x hx]; exact hf.bound x hx
    · rw [hf', indicator_of_notMem hx, abs_zero]; exact hF0
  obtain ⟨h, hh⟩ : ∃ h : E3 × E3 → ℝ, h = fun x => f' ((T.Fbs P.sf)^[n] x) := ⟨_, rfl⟩
  have hhm : Measurable h := hh ▸ hfm.comp (measurable_Fbs.iterate n)
  have hhp : ∀ v x, h (tshift v x) = h x := fun v x => by
    have : ∀ k, (T.Fbs P.sf)^[k] (tshift v x) = tshift v ((T.Fbs P.sf)^[k] x) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Fbs_tshift,
          Function.iterate_succ_apply']
    rw [hh]; simp only [this, hfp]
  have hhb : ∀ x, |h x| ≤ F := fun x => by rw [hh]; exact hfb _
  have e1 : ∀ x ∈ T.Sigma P.sf, h x = f ((T.Fb P.sf)^[n] x) := fun x hx => by
    rw [hh]; simp only
    rw [iterate_Fbs_eq hT.const.finiteHorizon hg P.sf_pos hs hx]
    exact e0 _ (Fb_iterate_mem hT.const.finiteHorizon hg P.sf_pos hs hx n)
  have e2 : ∫ x, h x ∂(T.muFlat P.sf) = ∫ x, f x ∂(T.muFlat P.sf) := by
    have i1 : ∫ x, h x ∂(T.muFlat P.sf) = ∫ x, f' ((T.Fb P.sf)^[n] x) ∂(T.muFlat P.sf) := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      rw [hh]; simp only
      rw [iterate_Fbs_eq hT.const.finiteHorizon hg P.sf_pos hs hx]
    rw [i1, integral_iterate_Fb hT hfm hfp]
    exact integral_congr_ae (hae.mono e0)
  have e3 : ∫ x, f ((T.Fb P.sf)^[n] x) * g x ∂(T.muFlat P.sf) =
      ∫ x, h x * g x ∂(T.muFlat P.sf) :=
    integral_congr_ae (hae.mono fun x hx => by simp only [e1 x hx])
  rw [e3, ← e2]
  rcases hG0.eq_or_lt with hG | hG
  · have hz : ∀ᵐ x ∂(T.muFlat P.sf), g x = 0 := hae.mono fun x hx => by
      have := hg'.bound x hx
      rw [← hG] at this
      exact abs_nonpos_iff.1 this
    have z1 : ∫ x, h x * g x ∂(T.muFlat P.sf) = 0 :=
      (integral_congr_ae (hz.mono fun x hx => by simp only [hx, mul_zero])).trans
        (integral_zero _ _)
    have z2 : ∫ x, g x ∂(T.muFlat P.sf) = 0 := (integral_congr_ae hz).trans (integral_zero _ _)
    rw [z1, z2, ← hG]; simp
  -- Steps 1-3
  obtain ⟨l, hl, hlb⟩ := cov_rate (θ := θ) (C := D * F) (H := F) hθ hθ1 (by positivity) hα1 n
  refine (cov_le_of_lipschitz (S := T.Sigma P.sf) (K := fun g => ∀ v x, g (tshift v x) = g x)
    (b := D * F * θ ^ n) hSg hae (fun g c hg v x => by simp only [hg])
    (fun g c hg => infConv_periodic hSgt hg) hhm.aestronglyMeasurable (ae_of_all _ hhb) ?_ hα hα1
    hg'.periodic hG hg'.bound (fun x hx y hy => by
      rw [dist_eq_norm]; exact hg'.holder x hx y hy) hl).trans ?_
  · intro k hk hk1 hk2
    obtain ⟨𝒵, _, lam, m, ν, m1, m2, -, m3⟩ := hr k hk (fun x hx =>
      ⟨le_trans (by norm_num) (hk1 x hx).1, (hk1 x hx).2⟩) fun x hx y hy => by
        have := hk2 x hx y hy
        rw [dist_eq_norm] at this
        linarith [norm_nonneg (x - y)]
    obtain ⟨𝒵', _, lam', m', ν', n1, n2, -, n3⟩ := hr (fun _ => 1) (fun _ _ => rfl)
      (fun _ _ => by norm_num) fun x _ y _ => by
        rw [sub_self, abs_zero]; positivity
    obtain ⟨a1, a2⟩ := m3 h F hhm hhp hhb
    obtain ⟨a3, a4⟩ := n3 h F hhm hhp hhb
    obtain ⟨a5, a6⟩ := m3 (fun _ => 1) 1 measurable_const (fun _ _ => rfl) fun _ => by simp
    obtain ⟨a7, a8⟩ := n3 (fun _ => 1) 1 measurable_const (fun _ _ => rfl) fun _ => by simp
    have p1 : ∀ z, ∫ _, (1 : ℝ) ∂(ν z) = 1 := fun z => by
      have := (m2 z).1; simp
    have p2 : ∀ z, ∫ _, (1 : ℝ) ∂(ν' z) = 1 := fun z => by
      have := (n2 z).1; simp
    simp only [p1, mul_one, one_mul] at a5 a6
    simp only [p2, mul_one, integral_const, probReal_univ, smul_eq_mul] at a7 a8
    simp only [mul_one] at a4
    have hkc : ∫ x, k x ∂(T.muFlat P.sf) ≤ 3 := by
      have := norm_integral_le_of_norm_le_const (μ := T.muFlat P.sf) (f := k) (C := 3)
        (hae.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hk1 x hx).1])]; exact (hk1 x hx).2)
      rw [probReal_univ, mul_one] at this
      exact (le_abs_self _).trans this
    have hcong : ∀ ν ∈ T.cls P w B Nc r,
        ∫ x, h x ∂ν = ∫ x, f ((T.Fb P.sf)^[n] x) ∂ν := fun ν hν =>
      integral_congr_ae (hν.2.1.mono e1)
    have key := cov_le_of_sources (lam := lam) (lam' := lam') (m := m) (m' := m')
      (A := fun z => ∫ x, h x ∂(ν z)) (A' := fun z => ∫ x, h x ∂(ν' z))
      (b := C₂ * F * θ ^ ((n : ℝ) - r * Nc)) (fun z => (m1 z).le) (fun z => (n1 z).le) a5 a7 a1 a3
      a8.symm fun z z' => by
        simp only [hcong _ (m2 z), hcong _ (n2 z')]
        exact h2 r n _ (m2 z) _ (n2 z') f F hf
    rw [← a2, ← a4, ← a6] at key
    refine key.trans ?_
    have hθn : θ ^ ((n : ℝ) - r * Nc) = θ ^ (-((r : ℝ) * Nc)) * θ ^ n := by
      rw [← Real.rpow_natCast θ n, ← Real.rpow_add hθ]; congr 1; ring
    have hp : 0 < θ ^ ((n : ℝ) - r * Nc) := Real.rpow_pos_of_pos hθ _
    calc _ ≤ C₂ * F * θ ^ ((n : ℝ) - r * Nc) * 3 :=
          mul_le_mul_of_nonneg_left hkc (by positivity)
      _ = _ := by rw [hθn, hD]; ring
  · calc _ ≤ G * ((D * F + 2 * F) * (θ ^ (α / 2)) ^ n) := mul_le_mul_of_nonneg_left hlb hG.le
      _ = _ := by ring

/-- Paper `thm:decay` from the conclusions of Paper `prop:two-families` and `lem:sources`: the billiard
map is exponentially mixing. -/
theorem decay (hT : T.Adm P) (h2 : T.TwoFamilies P w B Nc) (hS : T.Sources P w B Nc) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) : ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (f g : E3 × E3 → ℝ) (F G : ℝ), HolderOn T.M α F f → HolderOn T.M α G g → ∀ n : ℕ,
        |∫ x, f (T.F^[n] x) * g x ∂T.mu - (∫ x, f x ∂T.mu) * ∫ x, g x ∂T.mu| ≤
          C * F * G * θ ^ n := by
  have hg := hT.const.sep
  have hs := P.sf_lt_τmin
  have hs0 := P.sf_pos
  obtain ⟨C, hC, θ, hθ, hθ1, h⟩ := decay_flat hT h2 hS hα hα1
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + P.sf := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by linarith
  refine ⟨C * K * K, by positivity, θ, hθ, hθ1, fun f g F G hf hg' n => ?_⟩
  -- the functions on `Σ_♭`
  have key : ∀ (f : E3 × E3 → ℝ) (F : ℝ), HolderOn T.M α F f →
      HolderOn (T.Sigma P.sf) α (F * K) fun x => f (flow0 (-P.sf) x) := fun f F hf => by
    have hm : ∀ x ∈ T.Sigma P.sf, flow0 (-P.sf) x ∈ T.M := fun x hx =>
      (hg.mem_sigma_iff hs).1 hx
    refine ⟨fun v x => by rw [flow0_tshift, hf.periodic], fun x hx => ?_, fun x hx y hy => ?_⟩
    · have h1 := hf.bound _ (hm x hx)
      exact h1.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h1) hK1)
    · have hF0 : 0 ≤ F := (abs_nonneg _).trans (hf.bound _ (hm x hx))
      have h1 : ‖flow0 (-P.sf) x - flow0 (-P.sf) y‖ ≤ K * ‖x - y‖ := by
        have a1 := norm_fst_le (x - y)
        have a2 := norm_snd_le (x - y)
        have e : (flow0 (-P.sf) x - flow0 (-P.sf) y).1 = (x - y).1 - P.sf • (x - y).2 := by
          simp only [flow0, Prod.fst_sub, Prod.snd_sub]; module
        refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
        · rw [e, hK, add_mul, one_mul]
          refine (norm_sub_le _ _).trans (add_le_add a1 ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
          exact mul_le_mul_of_nonneg_left a2 hs0.le
        · exact a2.trans (le_mul_of_one_le_left (norm_nonneg _) hK1)
      refine (hf.holder _ (hm x hx) _ (hm y hy)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hF0
      refine (Real.rpow_le_rpow (norm_nonneg _) h1 hα.le).trans ?_
      rw [Real.mul_rpow (by linarith) (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      exact (Real.rpow_le_rpow_of_exponent_le hK1 hα1).trans_eq (Real.rpow_one K)
  have hinv : ∀ x, flow0 (-P.sf) (flow0 P.sf x) = x := fun x => by
    rw [flow0_flow0, add_neg_cancel, flow0_zero']
  -- the integrals
  have emb : MeasurableEmbedding (flow0 P.sf) :=
    MeasurableEquiv.measurableEmbedding
      { toFun := flow0 P.sf
        invFun := flow0 (-P.sf)
        left_inv := hinv
        right_inv := fun x => by rw [flow0_flow0, neg_add_cancel, flow0_zero']
        measurable_toFun := (continuous_flow0 _).measurable
        measurable_invFun := (continuous_flow0 _).measurable }
  have e : ∀ u : E3 × E3 → ℝ, ∫ x, u x ∂(T.muFlat P.sf) = ∫ x, u (flow0 P.sf x) ∂T.mu :=
    fun u => by rw [muFlat_eq hg hs, emb.integral_map]
  have := h _ _ _ _ (key f F hf) (key g G hg') n
  rw [e, e, e] at this
  simp only [hinv] at this
  have e' : ∫ x, f (flow0 (-P.sf) ((T.Fb P.sf)^[n] (flow0 P.sf x))) * g x ∂T.mu =
      ∫ x, f (T.F^[n] x) * g x ∂T.mu := by
    refine integral_congr_ae (ae_mu.mono fun x hx => ?_)
    simp only [hT.iterate_Fb hx, hinv]
  rw [e'] at this
  exact this.trans_eq (by ring)

end Table

end Billiard3D
