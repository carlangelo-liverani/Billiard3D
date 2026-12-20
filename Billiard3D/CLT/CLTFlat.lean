module

public import Billiard3D.CLT.Conditioning
public import Billiard3D.CLT.Telescoping
public import Billiard3D.CLT.CLTFlatDensity

/-! # The Central Limit Theorem on `Σ_♭`, for real functions (Paper `thm:CLT`) -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## Real and imaginary part of the exponentials -/

/-- The functions of the real line used for the real and the imaginary part of `exp(i s S_k)`. -/
private structure Lip1 (c : ℝ → ℝ) : Prop where
  cont : Continuous c
  abs_le : ∀ x, |c x| ≤ 1
  lip : ∀ x y, |c x - c y| ≤ |x - y|

private lemma lip1_cos : Lip1 Real.cos :=
  ⟨Real.continuous_cos, Real.abs_cos_le_one, Real.abs_cos_sub_cos_le⟩

private lemma lip1_sin : Lip1 Real.sin :=
  ⟨Real.continuous_sin, Real.abs_sin_le_one, Real.abs_sin_sub_sin_le⟩

section Complex

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma integral_exp_mul {X b : Ω → ℝ} (hX : Measurable X) (hb : Measurable b) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) : ∫ x, Complex.exp (Complex.I * (X x : ℝ)) * (b x : ℝ) ∂μ =
      ((∫ x, Real.cos (X x) * b x ∂μ : ℝ) : ℂ) +
        ((∫ x, Real.sin (X x) * b x ∂μ : ℝ) : ℂ) * Complex.I := by
  have hi : ∀ c, Lip1 c → Integrable (fun x => c (X x) * b x) μ := fun c hc =>
    Integrable.of_bound ((hc.cont.measurable.comp hX).mul hb).aestronglyMeasurable M
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hc.abs_le _)).trans (hM x))
  have e : ∀ x, Complex.exp (Complex.I * (X x : ℝ)) * (b x : ℝ) =
      ((Real.cos (X x) * b x : ℝ) : ℂ) + ((Real.sin (X x) * b x : ℝ) : ℂ) * Complex.I := fun x => by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  have i1 : Integrable (fun x => ((Real.cos (X x) * b x : ℝ) : ℂ)) μ := (hi _ lip1_cos).ofReal
  have i2 : Integrable (fun x => ((Real.sin (X x) * b x : ℝ) : ℂ) * Complex.I) μ :=
    (hi _ lip1_sin).ofReal.mul_const _
  rw [integral_congr_ae (.of_forall e), integral_add i1 i2, integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

private lemma integral_exp_eq {X : Ω → ℝ} (hX : Measurable X) :
    ∫ x, Complex.exp (Complex.I * (X x : ℝ)) ∂μ =
      ((∫ x, Real.cos (X x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (X x) ∂μ : ℝ) : ℂ) * Complex.I := by
  simpa using integral_exp_mul μ hX measurable_const (b := fun _ => 1) (M := 1) (by simp)

private lemma norm_exp_cov_le {X b : Ω → ℝ} (hX : Measurable X) (hb : Measurable b) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) {D e : ℝ}
    (H : ∀ c, Lip1 c → |∫ x, c (X x) * b x ∂μ - (∫ x, c (X x) ∂μ) * e| ≤ D) :
    ‖∫ x, Complex.exp (Complex.I * (X x : ℝ)) * (b x : ℝ) ∂μ -
      (∫ x, Complex.exp (Complex.I * (X x : ℝ)) ∂μ) * e‖ ≤ 2 * D := by
  rw [integral_exp_mul μ hX hb hM, integral_exp_eq μ hX]
  have h1 := H _ lip1_cos
  have h2 := H _ lip1_sin
  generalize ∫ x, Real.cos (X x) * b x ∂μ = a₁ at *
  generalize ∫ x, Real.sin (X x) * b x ∂μ = a₂ at *
  generalize ∫ x, Real.cos (X x) ∂μ = a₃ at *
  generalize ∫ x, Real.sin (X x) ∂μ = a₄ at *
  have e1 : (a₁ : ℂ) + a₂ * Complex.I - (a₃ + a₄ * Complex.I) * e =
      ((a₁ - a₃ * e : ℝ) : ℂ) + ((a₂ - a₄ * e : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

end Complex

private lemma norm_exp_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have e : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * (a - b : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `∑_{i<k} Q^{k-i} ≤ (1-Q)⁻¹`. -/
private lemma sum_pow_sub_le' {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, Q ^ (k - i) ≤ (1 - Q)⁻¹ := by
  calc ∑ i ∈ Finset.range k, Q ^ (k - i) ≤ ∑ i ∈ Finset.range k, Q ^ (k - 1 - i) :=
        Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one h0.le h1.le (by omega)
    _ = ∑ i ∈ Finset.range k, Q ^ i := Finset.sum_range_reflect (fun j => Q ^ j) k
    _ ≤ ∑' i : ℕ, Q ^ i := (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _
        fun i _ => pow_nonneg h0.le i
    _ = _ := tsum_geometric_of_lt_one h0.le h1

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-! ## The functions `g_j = g∘𝓕_♭^j`, as Borel functions on `E3 × E3` -/

/-- `g_j`, with the measurable version of `𝓕_♭`. -/
private def us (T : Table) (s : ℝ) (g : E3 × E3 → ℝ) (j : ℕ) (x : E3 × E3) : ℝ :=
  g ((T.Fbs s)^[j] x)

/-- `S_k = ∑_{j<k} g_j`. -/
private def Su (T : Table) (s : ℝ) (g : E3 × E3 → ℝ) (k : ℕ) (x : E3 × E3) : ℝ :=
  ∑ j ∈ Finset.range k, us T s g j x

section us

variable {g : E3 × E3 → ℝ} {s G : ℝ}

private lemma measurable_us (hg : Measurable g) (j : ℕ) : Measurable (us T s g j) :=
  hg.comp (measurable_Fbs.iterate j)

private lemma us_tshift (hg : ∀ v x, g (tshift v x) = g x) (j : ℕ) (v : Fin 3 → ℤ) (x : E3 × E3) :
    us T s g j (tshift v x) = us T s g j x := by
  rw [us, us, iterate_Fbs_tshift, hg]

private lemma us_add (i j : ℕ) (x : E3 × E3) :
    us T s g j ((T.Fbs s)^[i] x) = us T s g (j + i) x := by
  rw [us, us, Function.iterate_add_apply]

private lemma measurable_Su (hg : Measurable g) (k : ℕ) : Measurable (Su T s g k) :=
  Finset.measurable_fun_sum _ fun j _ => measurable_us hg j

private lemma Su_tshift (hg : ∀ v x, g (tshift v x) = g x) (k : ℕ) (v : Fin 3 → ℤ)
    (x : E3 × E3) : Su T s g k (tshift v x) = Su T s g k x :=
  Finset.sum_congr rfl fun j _ => us_tshift hg j v x

private lemma Fbs_eq (hT : T.Adm P) {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) (j : ℕ) :
    (T.Fbs P.sf)^[j] x = (T.Fb P.sf)^[j] x :=
  iterate_Fbs_eq hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx j

private lemma Fb_mem (hT : T.Adm P) {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) (j : ℕ) :
    (T.Fb P.sf)^[j] x ∈ T.Sigma P.sf :=
  Fb_iterate_mem hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hx j

private lemma us_eq (hT : T.Adm P) {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) (j : ℕ) :
    us T P.sf g j x = g ((T.Fb P.sf)^[j] x) := by rw [us, Fbs_eq hT hx]

end us

/-- `μ^♭_𝒢` is a probability measure. -/
private lemma prob_coll (hT : T.Adm P) {𝒢 : Coll} (h𝒢 : P.IsStdFamily w B 𝒢)
    (hp : ∀ i, T.IsPair P (𝒢.pair i)) : IsProbabilityMeasure (T.flatMeasColl P.sf 𝒢) := by
  refine ⟨?_⟩
  rw [← wMeas_one hT hp, wMeas_const_univ hT h𝒢.toIsGenFamily hp fun _ => 1, ENNReal.ofReal_one]
  simp_rw [mul_one]
  exact Coll.sum_p_eq h𝒢.toIsGenFamily

private lemma prob_muFlat (hT : T.Adm P) : IsProbabilityMeasure (T.muFlat P.sf) :=
  isProbabilityMeasure_muFlat hT.const.sep P.sf_lt_τmin hT.const.finiteHorizon

private lemma ae_muF (hT : T.Adm P) : ∀ᵐ x ∂(T.muFlat P.sf), x ∈ T.Sigma P.sf :=
  ae_muFlat_sigma hT.const.sep P.sf_lt_τmin

private lemma sigma_nonempty (hT : T.Adm P) : (T.Sigma P.sf).Nonempty :=
  have := prob_muFlat hT
  (ae_muF hT).exists

private lemma sigPos_subset (hT : T.Adm P) : T.SigPos P.sf ⊆ T.Sigma P.sf := by
  rintro _ ⟨x, hx, rfl⟩
  exact hT.const.sep.flow0_mem_sigma P.sf_lt_τmin (MPos_subset_M hx)

private lemma DynHolder.nonneg (hT : T.Adm P) {α G : ℝ} {g : E3 × E3 → ℝ}
    (hg : T.DynHolder P.sf α G g) : 0 ≤ G :=
  let ⟨x, hx⟩ := sigma_nonempty hT
  (abs_nonneg _).trans (hg.bdd x hx)

/-- An adapted Hölder function has a version that is bounded everywhere, not only on `Σ_♭`. -/
private lemma DynHolder.trunc (hT : T.Adm P) {α G : ℝ} {g : E3 × E3 → ℝ}
    (hg : T.DynHolder P.sf α G g) : ∃ g' : E3 × E3 → ℝ, T.DynHolder P.sf α G g' ∧
      (∀ x, |g' x| ≤ G) ∧ ∀ x ∈ T.Sigma P.sf, g' x = g x := by
  have hG0 := DynHolder.nonneg hT hg
  have e0 : ∀ x ∈ T.Sigma P.sf, max (-G) (min G (g x)) = g x := fun x hx => by
    have := abs_le.1 (hg.bdd x hx)
    rw [min_eq_right this.2, max_eq_right this.1]
  have hb : ∀ x, |max (-G) (min G (g x))| ≤ G := fun x => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨fun x => max (-G) (min G (g x)), ⟨measurable_const.max (measurable_const.min hg.meas),
    fun v x => by simp only [hg.periodic], fun x _ => hb x, fun x hx y hy hxy => ?_⟩, hb, e0⟩
  simp only [e0 x (sigPos_subset hT hx), e0 y (sigPos_subset hT hy)]
  exact hg.holder x hx y hy hxy

/-! ## The invariant measure and the standard families -/

/-- `μ^♭` is an average of measures `(𝓕_♭^{r N_c})_* ν`, `ν ∈ 𝒰_r`, that is, of standard
families. -/
private lemma Setup.le_of_std (h : T.Setup P w k₀ C₀ B Nc) {φ : E3 × E3 → ℝ}
    (hφ : Measurable φ) (hper : ∀ v x, φ (tshift v x) = φ x) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) {D : ℝ}
    (H : ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
      |∫ x, φ x ∂(T.flatMeasColl P.sf 𝒢)| ≤ D) : |∫ x, φ x ∂(T.muFlat P.sf)| ≤ D := by
  have hT := h.adm
  have := prob_muFlat hT
  obtain ⟨r, hr⟩ := h.sources 1 le_rfl
  obtain ⟨𝒵, _, lam, m, ν, m1, m2, -, m3⟩ := hr (fun _ => 1) (fun _ _ => rfl)
    (fun _ _ => by norm_num) fun x _ y _ => by
      rw [sub_self, abs_zero]; positivity
  obtain ⟨a1, a2⟩ := m3 (fun x => φ ((T.Fbs P.sf)^[r * Nc] x)) M
    (hφ.comp (measurable_Fbs.iterate _)) (fun v x => by rw [iterate_Fbs_tshift, hper])
    fun x => hM _
  obtain ⟨a3, a4⟩ := m3 (fun _ => 1) 1 measurable_const (fun _ _ => rfl) fun _ => by simp
  have p1 : ∀ z, ∫ _, (1 : ℝ) ∂(ν z) = 1 := fun z => by
    have := (m2 z).1; simp
  simp only [p1, mul_one, integral_const, probReal_univ, smul_eq_mul] at a3 a4
  simp only [mul_one] at a2
  have e1 : ∫ x, φ ((T.Fbs P.sf)^[r * Nc] x) ∂(T.muFlat P.sf) = ∫ x, φ x ∂(T.muFlat P.sf) := by
    rw [← integral_iterate_Fb hT hφ hper (r * Nc)]
    exact integral_congr_ae ((ae_muF hT).mono fun x hx => by simp only [Fbs_eq hT hx])
  have e2 : ∀ z, |∫ x, φ ((T.Fbs P.sf)^[r * Nc] x) ∂(ν z)| ≤ D := fun z => by
    obtain ⟨-, hσ, 𝒢, h1, h2, h3⟩ := m2 z
    refine le_trans (le_of_eq ?_) (H 𝒢 h1 h2)
    rw [← h3, integral_map (hT.iterate_Fb_ae hσ _).1 hφ.aestronglyMeasurable]
    exact congrArg abs (integral_congr_ae (hσ.mono fun x hx => by simp only [Fbs_eq hT hx]))
  rw [← e1, a2]
  calc |∫ z, m z * ∫ x, φ ((T.Fbs P.sf)^[r * Nc] x) ∂(ν z) ∂lam|
      ≤ ∫ z, |m z * ∫ x, φ ((T.Fbs P.sf)^[r * Nc] x) ∂(ν z)| ∂lam := abs_integral_le_integral_abs
    _ ≤ ∫ z, m z * D ∂lam := integral_mono a1.abs (a3.mul_const D) fun z => by
        simp only [abs_mul, abs_of_pos (m1 z)]
        exact mul_le_mul_of_nonneg_left (e2 z) (m1 z).le
    _ = D := by rw [integral_mul_const, ← a4, one_mul]

/-- There are standard families. -/
private lemma Setup.exists_std (h : T.Setup P w k₀ C₀ B Nc) :
    ∃ 𝒢 : Coll, P.IsStdFamily w B 𝒢 ∧ ∀ i, T.IsPair P (𝒢.pair i) := by
  by_contra hn
  push Not at hn
  have := prob_muFlat h.adm
  have h1 := h.le_of_std (φ := fun _ => 1) measurable_const (fun _ _ => rfl) (M := 1)
    (fun _ => by simp) (D := 0) fun 𝒢 h1 h2 => by
      obtain ⟨i, hi⟩ := hn 𝒢 h1
      exact absurd (h2 i) hi
  simp at h1
  linarith

/-! ## Decay of correlations -/

/-- The truncated form of `Table.Setup.cov_decay`. -/
private lemma Setup.cov_decay_aux (h : T.Setup P w k₀ C₀ B Nc) {α F β G : ℝ} {f g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) (hfb : ∀ x, |f x| ≤ F)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hg : T.DynHolder P.sf β G g) (hgb : ∀ x, |g x| ≤ G)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) :
    ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n : ℕ,
      |∫ x, f x * us T P.sf g n x ∂(T.muFlat P.sf)| ≤ C * θ ^ n := by
  have hT := h.adm
  have hF0 := DynHolder.nonneg hT hf
  have hG0 := DynHolder.nonneg hT hg
  obtain ⟨C, hC, θ, hθ, hθ1, H⟩ := h.cond_dyn hα hα1 hf hβ hβ1 hg hg0
  refine ⟨(1 + F) * C * θ⁻¹ + F * G, by positivity, θ, hθ, hθ1, fun n => ?_⟩
  have hb : ∀ x, |f x * us T P.sf g n x| ≤ F * G := fun x => by
    rw [abs_mul]; exact mul_le_mul (hfb x) (hgb _) (abs_nonneg _) hF0
  refine h.le_of_std (φ := fun x => f x * us T P.sf g n x)
    (hf.meas.mul (measurable_us hg.meas n))
    (fun v x => by rw [hf.periodic, us_tshift hg.periodic]) hb fun 𝒢 h𝒢 hp => ?_
  have := prob_coll hT h𝒢 hp
  cases n with
  | zero =>
    have k := norm_integral_le_of_norm_le_const (μ := T.flatMeasColl P.sf 𝒢)
      (f := fun x => f x * us T P.sf g 0 x) (.of_forall hb)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at k
    rw [pow_zero, mul_one]
    exact k.trans (le_add_of_nonneg_left (by positivity))
  | succ n =>
    have hF1 : 0 < 1 + F := by linarith
    have ha : T.PastLip P.sf f 1 fun x => (1 + F)⁻¹ * f x := by
      refine ⟨hf.meas.const_mul _, fun x => ?_, fun x _ y _ => ?_⟩
      · rw [abs_mul, abs_of_pos (inv_pos.2 hF1), inv_mul_le_one₀ hF1]
        linarith [hfb x]
      · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hF1), Finset.sum_range_one]
        exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by linarith))
    have k := H 𝒢 h𝒢 hp 1 _ ha n
    have e : ∫ x, f x * us T P.sf g (n + 1) x ∂(T.flatMeasColl P.sf 𝒢) =
        (1 + F) * ∫ x, (1 + F)⁻¹ * f x * g ((T.Fb P.sf)^[1 + n] x) ∂(T.flatMeasColl P.sf 𝒢) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((hT.ae_sigma_coll hp).mono fun x hx => ?_)
      simp only [us_eq hT hx, add_comm 1 n]
      field_simp
    rw [e, abs_mul, abs_of_pos hF1]
    calc (1 + F) * _ ≤ (1 + F) * (C * θ ^ n) := mul_le_mul_of_nonneg_left k hF1.le
      _ = (1 + F) * C * θ⁻¹ * θ ^ (n + 1) := by rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- **Paper `eq:CLT-dec`** Decay of correlations for adapted Hölder functions. -/
theorem Setup.cov_decay (h : T.Setup P w k₀ C₀ B Nc) {α F β G : ℝ} {f g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hg : T.DynHolder P.sf β G g) (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) :
    ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n : ℕ,
      |∫ x, f x * g ((T.Fb P.sf)^[n] x) ∂(T.muFlat P.sf)| ≤ C * θ ^ n := by
  have hT := h.adm
  obtain ⟨f', hf', hfb, hfe⟩ := DynHolder.trunc hT hf
  obtain ⟨g', hg', hgb, hge⟩ := DynHolder.trunc hT hg
  obtain ⟨C, hC, θ, hθ, hθ1, H⟩ := h.cov_decay_aux hα hα1 hf' hfb hβ hβ1 hg' hgb (by
    rw [← hg0]; exact integral_congr_ae ((ae_muF hT).mono hge))
  refine ⟨C, hC, θ, hθ, hθ1, fun n => le_trans (le_of_eq (congrArg abs ?_)) (H n)⟩
  refine integral_congr_ae ((ae_muF hT).mono fun x hx => ?_)
  simp only [us_eq hT hx, hfe x hx, hge _ (Fb_mem hT hx n)]

/-! ## Continuity of `g · g∘𝓕_♭^l` -/

/-- An adapted Hölder function is continuous outside of `𝔖_s`. -/
private lemma DynHolder.contAt (hT : T.Adm P) {α G : ℝ} {g : E3 × E3 → ℝ} (hα : 0 < α)
    (hg : T.DynHolder P.sf α G g) {z : E3 × E3} (hz : z ∈ T.Sigma P.sf)
    (hzS : z ∉ T.SingS P.sf) : ContinuousWithinAt g (T.Sigma P.sf) z := by
  have hF := hT.const.finiteHorizon
  have hsep := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨cr, hcr, -, hR⟩ := reg_balls hF hsep h0 hs
  have hne : (T.SingS P.sf).Nonempty := by
    obtain ⟨y, hy, -⟩ := exists_sing_near hF hsep h0 hs hz
    exact ⟨y, Or.inl hy⟩
  have hd := ((singS_closed hF hsep h0 hs).notMem_iff_infDist_pos hne).1 hzS
  have hpos := mul_pos hcr hd
  have hzz : dist z z < cr * Metric.infDist z (T.SingS P.sf) := by rwa [dist_self]
  have hsp : ∀ y ∈ T.Sigma P.sf, 0 < T.cm P.sf y → y ∈ T.SigPos P.sf := fun y hy hc =>
    ⟨flow0 (-P.sf) y, mem_MPos_iff.2 ⟨(hsep.mem_sigma_iff hs).1 hy, hc⟩, flow0_flow0_neg y⟩
  have h1 : Tendsto (fun y => G * ‖z - y‖ ^ α) (𝓝[T.Sigma P.sf] z) (𝓝 0) := by
    have h2 : Tendsto (fun y : E3 × E3 => y) (𝓝[T.Sigma P.sf] z) (𝓝 z) := nhdsWithin_le_nhds
    have := ((h2.const_sub z).norm.rpow_const (p := α) (Or.inr hα.le)).const_mul G
    simpa [Real.zero_rpow hα.ne'] using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h1)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hpos)]
    with y hy hyz
  obtain ⟨⟨-, a1⟩, a2, -⟩ := hR z hz hd y hy y hy hyz hyz
  obtain ⟨⟨-, a3⟩, -⟩ := hR z hz hd z hz z hz hzz hzz
  rw [dist_comm, Real.dist_eq]
  exact hg.holder z (hsp z hz (hpos.trans_le a3)) y (hsp y hy (hpos.trans_le a1)) a2

/-- The closed null set outside of which `g · g∘𝓕_♭^l` is continuous: `𝔖_{-(l+1)} ∪ 𝔖_s`. -/
private lemma contAt_corr (hT : T.Adm P) {α G : ℝ} {g : E3 × E3 → ℝ} (hα : 0 < α)
    (hg : T.DynHolder P.sf α G g) (l : ℕ) : ∃ S : Set (E3 × E3), IsClosed S ∧ IsPeriodic S ∧
      T.muFlat P.sf S = 0 ∧ ∀ x ∈ T.Sigma P.sf \ S,
        ContinuousWithinAt (fun x => g x * us T P.sf g l x) (T.Sigma P.sf) x := by
  have hF := hT.const.finiteHorizon
  have hsep := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hreg : ∀ m : ℕ, T.Reg P.sf (-((m + 1 : ℕ) : ℤ)) = T.RegF P.sf (m + 1) := fun m =>
    reg_neg P.sf (by omega)
  refine ⟨T.Sing P.sf (-((l + 1 : ℕ) : ℤ)) ∪ T.SingS P.sf,
    (sing_closed hF hsep h0 hs _).union (singS_closed hF hsep h0 hs), fun v x => ?_, ?_, ?_⟩
  · have k : ∀ v, ∀ x ∈ T.Sing P.sf (-((l + 1 : ℕ) : ℤ)) ∪ T.SingS P.sf,
        tshift v x ∈ T.Sing P.sf (-((l + 1 : ℕ) : ℤ)) ∪ T.SingS P.sf := fun v x hx =>
      hx.imp (sing_tshift hF hsep h0 hs _ v x) ((singS_compact hF hsep h0 hs).2.1 v x)
    exact ⟨fun hx => by have := k (-v) _ hx; rwa [tshift_neg_self] at this, k v x⟩
  · refine measure_union_null (muFlat_sing hF hsep h0 hs _)
      (measure_union_null (muFlat_sing hF hsep h0 hs _) ?_)
    rw [measure_eq_zero_iff_ae_notMem]
    refine ae_muFlat (P := fun x => x ∉ {x ∈ T.Sigma P.sf | T.cm P.sf x = 0}) hsep hs
      fun x hx h' => ?_
    have h2 := h'.2
    rw [cm, flow0_neg_flow0] at h2
    exact (mem_MPos_iff.1 hx).2.ne' h2
  · rintro z ⟨hz, hzS⟩
    rw [mem_union, not_or] at hzS
    obtain ⟨hz1, hz2⟩ := hzS
    have hz3 : z ∈ T.RegF P.sf (l + 1) := by
      by_contra hn
      exact hz1 ⟨hz, by rwa [hreg]⟩
    have hfw := ((mem_regF_iff hF hsep h0 hs).1 hz3).2
    have hcont := (fwd_continuous hF hsep h0 hs hz hfw).2 l (Nat.le_succ l)
    -- the image of `z` is not singular
    have hz4 : (T.Fb P.sf)^[l] z ∉ T.SingS P.sf := by
      have hx : flow0 (-P.sf) z ∈ T.M := (hsep.mem_sigma_iff hs).1 hz
      have hcm : 0 < T.cm P.sf z := lt_of_le_of_ne (cm_nonneg hsep hs hz) fun h' =>
        hz2 (Or.inr ⟨hz, h'.symm⟩)
      have hxP : flow0 (-P.sf) z ∈ T.MPos := mem_MPos_iff.2 ⟨hx, hcm⟩
      have hez : z = flow0 P.sf (flow0 (-P.sf) z) := (flow0_flow0_neg z).symm
      obtain ⟨x, hxe⟩ : ∃ x, x = flow0 (-P.sf) z := ⟨_, rfl⟩
      rw [← hxe] at hx hxP hez
      have e1 : (T.Fb P.sf)^[l] z = flow0 P.sf (T.F^[l] x) := by
        rw [hez]; exact Fb_iterate hF hsep h0 hs hx l
      have hxl := iterate_mem_MPos hF hxP l
      have hfx : T.Fwd (l + 1) x := by
        rw [hez] at hfw; exact (fwd_flow0 hF hsep h0 hs hx).1 hfw
      have hn : T.NoTang (flow0 P.sf (T.F^[l] x)) :=
        (hsep.noTang_flow0 h0 hs (MPos_subset_M hxl) (hasCol_M hF (MPos_subset_M hxl))).2
          (hfx l (Nat.lt_succ_self l))
      rw [e1]
      rintro (h' | h')
      · refine h'.2 ?_
        have := hreg 0
        simp only [zero_add, Nat.cast_one] at this
        rw [this]
        exact (mem_regF_iff hF hsep h0 hs).2 ⟨h'.1, fwd_succ.2 ⟨hn, fwd_zero _⟩⟩
      · have h2 := h'.2
        rw [cm, flow0_neg_flow0] at h2
        exact (mem_MPos_iff.1 hxl).2.ne' h2
    have k1 := DynHolder.contAt hT hα hg hz hz2
    have k2 := (DynHolder.contAt hT hα hg (Fb_mem hT hz l) hz4).comp hcont
      fun x hx => Fb_mem hT hx l
    exact k1.mul (k2.congr (fun x hx => us_eq hT hx l) (us_eq hT hz l))

/-! ## The correlations with the exponentials: Paper `eq:CLT-corr` -/

section Corr

variable {α G : ℝ} {g : E3 × E3 → ℝ}

/-- The functions `c(t S_k)` are functions of the past. -/
private lemma past_one (hT : T.Adm P) (hg : Measurable g) {c : ℝ → ℝ} (hc : Lip1 c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) : T.PastLip P.sf g k fun x => c (t * Su T P.sf g k x) := by
  refine ⟨hc.cont.measurable.comp ((measurable_Su hg k).const_mul t), fun x => hc.abs_le _,
    fun x hx y hy => (hc.lip _ _).trans ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ?_
  rw [Su, Su, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [us_eq hT hx, us_eq hT hy]

/-- The functions `c(t S_k) g_i / (1 + G)`, `k ≤ i`, are functions of the past. -/
private lemma past_two (hT : T.Adm P) (hg : Measurable g) (hG : ∀ x, |g x| ≤ G) {c : ℝ → ℝ}
    (hc : Lip1 c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k i : ℕ} (hk : k ≤ i) :
    T.PastLip P.sf g (i + 1)
      fun x => (1 + G)⁻¹ * (c (t * Su T P.sf g k x) * us T P.sf g i x) := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hG1 : 0 < 1 + G := by linarith
  have h1 := past_one hT hg hc ht k
  refine ⟨(h1.meas.mul (measurable_us hg i)).const_mul _, fun x => ?_, fun x hx y hy => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 hG1), inv_mul_le_one₀ hG1, abs_mul]
    have := mul_le_mul (hc.abs_le (t * Su T P.sf g k x)) (hG ((T.Fbs P.sf)^[i] x))
      (abs_nonneg _) zero_le_one
    rw [us]; linarith
  · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hG1), inv_mul_le_iff₀ hG1]
    have a1 := h1.lip x hx y hy
    have a2 : ∑ j ∈ Finset.range k, |g ((T.Fb P.sf)^[j] x) - g ((T.Fb P.sf)^[j] y)| ≤
        ∑ j ∈ Finset.range i, |g ((T.Fb P.sf)^[j] x) - g ((T.Fb P.sf)^[j] y)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ => abs_nonneg _
    have a3 : 0 ≤ ∑ j ∈ Finset.range i, |g ((T.Fb P.sf)^[j] x) - g ((T.Fb P.sf)^[j] y)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Finset.sum_range_succ, ← us_eq (g := g) hT hx i,
      ← us_eq (g := g) hT hy i]
    generalize ∑ j ∈ Finset.range i, |g ((T.Fb P.sf)^[j] x) - g ((T.Fb P.sf)^[j] y)| = R at *
    have a4 := hc.abs_le (t * Su T P.sf g k y)
    have a5 : |us T P.sf g i x| ≤ G := hG _
    generalize c (t * Su T P.sf g k x) = c₁ at *
    generalize c (t * Su T P.sf g k y) = c₂ at *
    generalize us T P.sf g i x = u₁ at *
    generalize us T P.sf g i y = u₂ at *
    rw [show c₁ * u₁ - c₂ * u₂ = (c₁ - c₂) * u₁ + c₂ * (u₁ - u₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_mul (a1.trans a2) a5 (abs_nonneg _) a3
    have b2 := mul_le_mul_of_nonneg_right a4 (abs_nonneg (u₁ - u₂))
    have b3 := mul_nonneg hG0 (abs_nonneg (u₁ - u₂))
    linarith

/-- The first two bounds of Paper `eq:CLT-corr`. -/
private lemma Setup.corr_bounds (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hg : T.DynHolder P.sf α G g) (hG : ∀ x, |g x| ≤ G)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) : ∃ D ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) → ∀ c, Lip1 c →
        ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ k j, k ≤ j → |∫ x, c (t * Su T P.sf g k x) * us T P.sf g j x
          ∂(T.flatMeasColl P.sf 𝒢)| ≤ D * θ ^ (j - k)) ∧
        ∀ k i j, k ≤ i → i ≤ j → |∫ x, c (t * Su T P.sf g k x) *
          (us T P.sf g i x * us T P.sf g j x) ∂(T.flatMeasColl P.sf 𝒢)| ≤ D * θ ^ (j - i) := by
  have hT := h.adm
  have hG0 := DynHolder.nonneg hT hg
  have hG1 : 0 < 1 + G := by linarith
  obtain ⟨C, hC, θ, hθ, hθ1, H⟩ := h.cond_dyn hα hα1 hg (P.γ_pos.trans_le hα) hα1 hg hg0
  refine ⟨C + (1 + G) * C * θ⁻¹ + G * G, by positivity, θ, hθ, hθ1, fun 𝒢 h𝒢 hp c hc t ht =>
    ⟨fun k j hkj => ?_, fun k i j hki hij => ?_⟩⟩
  · have k1 := H 𝒢 h𝒢 hp k _ (past_one hT hg.meas hc ht k) (j - k)
    rw [Nat.add_sub_cancel' hkj] at k1
    have e : ∫ x, c (t * Su T P.sf g k x) * us T P.sf g j x ∂(T.flatMeasColl P.sf 𝒢) =
        ∫ x, c (t * Su T P.sf g k x) * g ((T.Fb P.sf)^[j] x) ∂(T.flatMeasColl P.sf 𝒢) :=
      integral_congr_ae ((hT.ae_sigma_coll hp).mono fun x hx => by simp only [us_eq hT hx])
    rw [e]
    refine k1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ (1 + G) * C * θ⁻¹ + G * G := by positivity
    linarith
  · have := prob_coll hT h𝒢 hp
    rcases hij.eq_or_lt with rfl | hlt
    · have hb : ∀ x, ‖c (t * Su T P.sf g k x) * (us T P.sf g i x * us T P.sf g i x)‖ ≤ G * G :=
        fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact (mul_le_of_le_one_left (by positivity) (hc.abs_le _)).trans
            (mul_le_mul (hG _) (hG _) (abs_nonneg _) hG0)
      have k1 := norm_integral_le_of_norm_le_const (μ := T.flatMeasColl P.sf 𝒢) (.of_forall hb)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at k1
      rw [Nat.sub_self, pow_zero, mul_one]
      exact k1.trans (le_add_of_nonneg_left (by positivity))
    · have k1 := H 𝒢 h𝒢 hp (i + 1) _ (past_two hT hg.meas hG hc ht hki) (j - (i + 1))
      rw [Nat.add_sub_cancel' (Nat.succ_le_iff.2 hlt)] at k1
      have e : ∫ x, c (t * Su T P.sf g k x) * (us T P.sf g i x * us T P.sf g j x)
          ∂(T.flatMeasColl P.sf 𝒢) = (1 + G) * ∫ x, (1 + G)⁻¹ * (c (t * Su T P.sf g k x) *
            us T P.sf g i x) * g ((T.Fb P.sf)^[j] x) ∂(T.flatMeasColl P.sf 𝒢) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((hT.ae_sigma_coll hp).mono fun x hx => ?_)
        simp only [us_eq hT hx j]
        field_simp
      rw [e, abs_mul, abs_of_pos hG1]
      have e2 : θ ^ (j - i) = θ ^ (j - (i + 1)) * θ := by
        rw [← pow_succ]; congr 1; omega
      calc (1 + G) * _ ≤ (1 + G) * (C * θ ^ (j - (i + 1))) := mul_le_mul_of_nonneg_left k1 hG1.le
        _ = (1 + G) * C * θ⁻¹ * θ ^ (j - i) := by rw [e2]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have : 0 ≤ G * G := by positivity
          linarith) (by positivity)

/-- The third bound of Paper `eq:CLT-corr`. -/
private lemma Setup.corr_limit (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hg : T.DynHolder P.sf α G g) (hG : ∀ x, |g x| ≤ G) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) → ∀ c, Lip1 c →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ k i, k + N ≤ i →
        |∫ x, c (t * Su T P.sf g k x) * (us T P.sf g i x * us T P.sf g (i + l) x)
            ∂(T.flatMeasColl P.sf 𝒢) -
          (∫ x, c (t * Su T P.sf g k x) ∂(T.flatMeasColl P.sf 𝒢)) * T.corr P.sf g l| ≤ ε := by
  have hT := h.adm
  have hG0 := DynHolder.nonneg hT hg
  obtain ⟨S, hS, hSp, hS0, hSc⟩ := contAt_corr hT (P.γ_pos.trans_le hα) hg l
  obtain ⟨N, hN⟩ := h.cond_cont hα hα1 hg (g := fun x => g x * us T P.sf g l x)
    (hg.meas.mul (measurable_us hg.meas l))
    (fun v x => by rw [hg.periodic, us_tshift hg.periodic]) (G := G * G)
    (fun x _ => by rw [abs_mul]; exact mul_le_mul (hG _) (hG _) (abs_nonneg _) hG0)
    hS hSp hS0 hSc ε hε
  refine ⟨N, fun 𝒢 h𝒢 hp c hc t ht k i hki => ?_⟩
  have k1 := hN 𝒢 h𝒢 hp k _ (past_one hT hg.meas hc ht k) (i - k) (by omega)
  rw [Nat.add_sub_cancel' (by omega : k ≤ i)] at k1
  have e1 : ∫ x, g x * us T P.sf g l x ∂(T.muFlat P.sf) = T.corr P.sf g l :=
    integral_congr_ae ((ae_muF hT).mono fun x hx => by simp only [us_eq hT hx])
  have e2 : ∫ x, c (t * Su T P.sf g k x) * (us T P.sf g i x * us T P.sf g (i + l) x)
      ∂(T.flatMeasColl P.sf 𝒢) = ∫ x, c (t * Su T P.sf g k x) * (g ((T.Fb P.sf)^[i] x) *
        us T P.sf g l ((T.Fb P.sf)^[i] x)) ∂(T.flatMeasColl P.sf 𝒢) :=
    integral_congr_ae ((hT.ae_sigma_coll hp).mono fun x hx => by
      simp only [us_eq hT hx, us_eq hT (Fb_mem hT hx i), ← Function.iterate_add_apply,
        add_comm l i])
  rw [e2, ← e1]
  exact k1

/-- The characteristic functions converge for the standard families. -/
private lemma Setup.charFun_std (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hg : T.DynHolder P.sf α G g) (hG : ∀ x, |g x| ≤ G)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) {𝒢 : Coll} (h𝒢 : P.IsStdFamily w B 𝒢)
    (hp : ∀ i, T.IsPair P (𝒢.pair i)) : 0 ≤ T.sigma2 P.sf g ∧
      Tendsto (fun n : ℕ => ∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂(T.flatMeasColl P.sf 𝒢)) atTop
        (𝓝 (Complex.exp (-(T.sigma2 P.sf g : ℝ) / 2))) := by
  have hT := h.adm
  have hG0 := DynHolder.nonneg hT hg
  have := prob_coll hT h𝒢 hp
  obtain ⟨D, hD, θ, hθ, hθ1, H⟩ := h.corr_bounds hα hα1 hg hG hg0
  have hX : ∀ (t : ℝ) k, Measurable fun x => t * Su T P.sf g k x := fun t k =>
    (measurable_Su hg.meas k).const_mul t
  have hm := fun j => measurable_us (T := T) (s := P.sf) hg.meas j
  have hb2 : ∀ i j x, |us T P.sf g i x * us T P.sf g j x| ≤ G * G := fun i j x => by
    rw [abs_mul]; exact mul_le_mul (hG _) (hG _) (abs_nonneg _) hG0
  refine (tendsto_expSum (T.flatMeasColl P.sf 𝒢) (g := us T P.sf g) (G := G)
    (c := T.corr P.sf g) (C := 2 * D) (θ := θ) (fun j => (hm j).aemeasurable)
    (fun j => .of_forall fun x => hG _) hθ hθ1 (fun t ht k j hkj => ?_)
    (fun t ht k i j hki hij => ?_) fun l ε hε => ?_).2
  · have k1 := norm_exp_cov_le (T.flatMeasColl P.sf 𝒢) (hX t k) (hm j) (fun x => hG _)
      (D := D * θ ^ (j - k)) (e := 0) fun c hc => by
        rw [mul_zero, sub_zero]; exact (H 𝒢 h𝒢 hp c hc t ht).1 k j hkj
    rw [Complex.ofReal_zero, mul_zero, sub_zero, ← mul_assoc] at k1
    exact k1
  · have k1 := norm_exp_cov_le (T.flatMeasColl P.sf 𝒢) (hX t k) ((hm i).mul (hm j)) (hb2 i j)
      (D := D * θ ^ (j - i)) (e := 0) fun c hc => by
        rw [mul_zero, sub_zero]; exact (H 𝒢 h𝒢 hp c hc t ht).2 k i j hki hij
    rw [Complex.ofReal_zero, mul_zero, sub_zero, ← mul_assoc] at k1
    exact k1
  · obtain ⟨N, hN⟩ := h.corr_limit hα hα1 hg hG l (half_pos hε)
    refine ⟨N, fun t ht k i hki => ?_⟩
    have k1 := norm_exp_cov_le (T.flatMeasColl P.sf 𝒢) (hX t k) ((hm i).mul (hm (i + l)))
      (hb2 i (i + l)) (D := ε / 2) (e := T.corr P.sf g l) fun c hc =>
        hN 𝒢 h𝒢 hp c hc t ht k i hki
    rw [mul_div_cancel₀ ε two_ne_zero] at k1
    exact k1

/-- The sums along the orbit of `𝓕_♭^N x` and of `x` differ by a bounded quantity. -/
private lemma abs_Su_sub_le (hG : ∀ x, |g x| ≤ G) {s : ℝ} (N n : ℕ) (x : E3 × E3) :
    |Su T s g n ((T.Fbs s)^[N] x) - Su T s g n x| ≤ 2 * (N * G) := by
  have e1 : Su T s g n ((T.Fbs s)^[N] x) = ∑ j ∈ Finset.range n, us T s g (N + j) x :=
    Finset.sum_congr rfl fun j _ => by rw [us_add, add_comm]
  have e2 := Finset.sum_range_add (fun j => us T s g j x) N n
  have e3 := Finset.sum_range_add (fun j => us T s g j x) n N
  have hb : ∀ f : ℕ → ℕ, |∑ j ∈ Finset.range N, us T s g (f j) x| ≤ N * G := fun f => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hG _).trans ?_)
    simp
  have b1 := abs_le.1 (hb fun j => j)
  have b2 := abs_le.1 (hb fun j => n + j)
  rw [add_comm n N] at e3
  rw [e1, Su, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

private lemma measurable_expSum (hg : Measurable g) {s : ℝ} (t : ℝ) (n : ℕ) :
    Measurable (expSum (us T s g) t n) := by
  have := (measurable_Su (T := T) (s := s) hg n).const_mul t
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp this).const_mul _)

/-- The truncated form of `Table.Setup.charFun_cls`. -/
private lemma Setup.charFun_cls_aux (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hg : T.DynHolder P.sf α G g) (hG : ∀ x, |g x| ≤ G)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) {r : ℕ} {ν : Measure (E3 × E3)}
    (hν : ν ∈ T.cls P w B Nc r) :
    Tendsto (fun n : ℕ => ∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂ν) atTop
      (𝓝 (Complex.exp (-(T.sigma2 P.sf g : ℝ) / 2))) := by
  have hT := h.adm
  obtain ⟨hprob, hσ, 𝒢, h𝒢, hp, hmap⟩ := hν
  have h1 := (h.charFun_std hα hα1 hg hG hg0 h𝒢 hp).2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * ((r * Nc : ℕ) * G) := ⟨_, rfl⟩
  have hi : ∀ t n, ∀ F : E3 × E3 → E3 × E3, Measurable F →
      Integrable (fun x => expSum (us T P.sf g) t n (F x)) ν := fun t n F hF =>
    Integrable.of_bound ((measurable_expSum hg.meas t n).comp hF).aestronglyMeasurable 1
      (.of_forall fun x => (Complex.norm_exp_I_mul_ofReal _).le)
  have h2 : ∀ n : ℕ, ‖∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂ν -
      ∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂(T.flatMeasColl P.sf 𝒢)‖ ≤ (√n)⁻¹ * K := fun n => by
    have e : ∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂(T.flatMeasColl P.sf 𝒢) =
        ∫ x, expSum (us T P.sf g) (√n)⁻¹ n ((T.Fbs P.sf)^[r * Nc] x) ∂ν := by
      rw [← hmap, integral_map (hT.iterate_Fb_ae hσ _).1
        (measurable_expSum hg.meas _ _).aestronglyMeasurable]
      exact integral_congr_ae (hσ.mono fun x hx => by simp only [Fbs_eq hT hx])
    rw [e, ← integral_sub (hi _ _ (fun x => x) measurable_id) (hi _ _ _ (measurable_Fbs.iterate _))]
    have k := norm_integral_le_of_norm_le_const (μ := ν) (C := (√n)⁻¹ * K)
      (f := fun x => expSum (us T P.sf g) (√n)⁻¹ n x -
        expSum (us T P.sf g) (√n)⁻¹ n ((T.Fbs P.sf)^[r * Nc] x)) (.of_forall fun x => ?_)
    · rwa [probReal_univ, mul_one] at k
    · refine (norm_exp_sub_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), abs_sub_comm, hK]
      exact mul_le_mul_of_nonneg_left (abs_Su_sub_le hG _ _ _) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have h3 : Tendsto (fun n : ℕ => (√n)⁻¹ * K) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const K
    rwa [zero_mul] at this
  have h4 := (squeeze_zero_norm h2 h3).add h1
  rw [zero_add] at h4
  exact h4.congr fun n => sub_add_cancel _ _

/-- The truncated form of `Table.Setup.charFun_ac`. -/
private lemma Setup.charFun_ac_aux (h : T.Setup P w k₀ C₀ B Nc) (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hg : T.DynHolder P.sf α G g) (hG : ∀ x, |g x| ≤ G)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν]
    (hν : ν ≪ T.muFlat P.sf) :
    Tendsto (fun n : ℕ => ∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂ν) atTop
      (𝓝 (Complex.exp (-(T.sigma2 P.sf g : ℝ) / 2))) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(T.sigma2 P.sf g) / 2) := ⟨_, rfl⟩
  have eq : Complex.exp (-(T.sigma2 P.sf g : ℝ) / 2) = (q : ℂ) := by
    rw [hq]; push_cast; rfl
  have hX : ∀ n : ℕ, Measurable fun x => (√n)⁻¹ * Su T P.sf g n x := fun n =>
    (measurable_Su hg.meas n).const_mul _
  have hint : ∀ (σ : Measure (E3 × E3)) [IsProbabilityMeasure σ] (n : ℕ),
      ∫ x, expSum (us T P.sf g) (√n)⁻¹ n x ∂σ =
        ((∫ x, Real.cos ((√n)⁻¹ * Su T P.sf g n x) ∂σ : ℝ) : ℂ) +
          ((∫ x, Real.sin ((√n)⁻¹ * Su T P.sf g n x) ∂σ : ℝ) : ℂ) * Complex.I := fun σ _ n =>
    integral_exp_eq σ (hX n)
  -- a real version, for the cosine and the sine
  have key : ∀ (c : ℝ → ℝ) (e : ℝ), Lip1 c → (∀ r, ∀ σ ∈ T.cls P w B Nc r,
      Tendsto (fun n : ℕ => ∫ x, c ((√n)⁻¹ * Su T P.sf g n x) ∂σ) atTop (𝓝 e)) →
      Tendsto (fun n : ℕ => ∫ x, c ((√n)⁻¹ * Su T P.sf g n x) ∂ν) atTop (𝓝 e) :=
    fun c e hc H => by
    have hi : ∀ (σ : Measure (E3 × E3)) [IsProbabilityMeasure σ] (n : ℕ),
        ∫ x, (c ((√n)⁻¹ * Su T P.sf g n x) - e) ∂σ =
          ∫ x, c ((√n)⁻¹ * Su T P.sf g n x) ∂σ - e := fun σ _ n => by
      have i1 : Integrable (fun x => c ((√n)⁻¹ * Su T P.sf g n x)) σ := Integrable.of_bound
        (hc.cont.measurable.comp (hX n)).aestronglyMeasurable 1 (.of_forall fun x => hc.abs_le _)
      rw [integral_sub i1 (integrable_const _)]
      simp
    have k := h.tendsto_ac (ψ := fun n x => c ((√n)⁻¹ * Su T P.sf g n x) - e) (M := 1 + |e|)
      (fun n => (hc.cont.measurable.comp (hX n)).sub_const _)
      (fun n v x => by simp only [Su_tshift hg.periodic])
      (fun n x => (abs_sub _ _).trans (add_le_add (hc.abs_le _) le_rfl))
      (fun r σ hσ => by
        have := hσ.1
        simp only [hi σ]
        simpa using (H r σ hσ).sub_const e) ν hν
    simp only [hi ν] at k
    simpa using k.add_const e
  have hcls : ∀ r, ∀ σ ∈ T.cls P w B Nc r,
      Tendsto (fun n : ℕ => ∫ x, Real.cos ((√n)⁻¹ * Su T P.sf g n x) ∂σ) atTop (𝓝 q) ∧
      Tendsto (fun n : ℕ => ∫ x, Real.sin ((√n)⁻¹ * Su T P.sf g n x) ∂σ) atTop (𝓝 0) :=
    fun r σ hσ => by
    have := hσ.1
    have k := h.charFun_cls_aux hα hα1 hg hG hg0 hσ
    rw [eq] at k
    simp only [hint σ] at k
    have k1 := (Complex.continuous_re.tendsto _).comp k
    have k2 := (Complex.continuous_im.tendsto _).comp k
    constructor
    · simpa [Function.comp_def] using k1
    · simpa [Function.comp_def] using k2
  have k1 := key _ _ lip1_cos fun r σ hσ => (hcls r σ hσ).1
  have k2 := key _ _ lip1_sin fun r σ hσ => (hcls r σ hσ).2
  have k3 := ((Complex.continuous_ofReal.tendsto _).comp k1).add
    (((Complex.continuous_ofReal.tendsto _).comp k2).mul_const Complex.I)
  rw [eq]
  simp only [hint ν]
  simpa [Function.comp_def] using k3

end Corr

/-- `σ²` depends only on the values on `Σ_♭`. -/
private lemma sigma2_congr (hT : T.Adm P) {g g' : E3 × E3 → ℝ}
    (he : ∀ x ∈ T.Sigma P.sf, g' x = g x) : T.sigma2 P.sf g' = T.sigma2 P.sf g := by
  have : ∀ l, T.corr P.sf g' l = T.corr P.sf g l := fun l =>
    integral_congr_ae ((ae_muF hT).mono fun x hx => by
      simp only [he x hx, he _ (Fb_mem hT hx l)])
  simp only [sigma2, this]

private lemma expSum_congr (hT : T.Adm P) {g g' : E3 × E3 → ℝ}
    (he : ∀ x ∈ T.Sigma P.sf, g' x = g x) (t : ℝ) (n : ℕ) {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) :
    expSum (us T P.sf g') t n x = expSum (fun j x => g ((T.Fb P.sf)^[j] x)) t n x := by
  simp only [expSum, us_eq hT hx, he _ (Fb_mem hT hx _)]

/-- The characteristic functions converge, for the measures of the classes `𝒰_r`. -/
theorem Setup.charFun_cls (h : T.Setup P w k₀ C₀ B Nc) {α G : ℝ} {g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hg : T.DynHolder P.sf α G g)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) (r : ℕ) :
    0 ≤ T.sigma2 P.sf g ∧ ∀ ν ∈ T.cls P w B Nc r,
      Tendsto (fun n : ℕ => ∫ x, expSum (fun j x => g ((T.Fb P.sf)^[j] x)) (√n)⁻¹ n x ∂ν) atTop
        (𝓝 (Complex.exp (-(T.sigma2 P.sf g : ℝ) / 2))) := by
  have hT := h.adm
  obtain ⟨g', hg', hgb, hge⟩ := DynHolder.trunc hT hg
  have hg0' : ∫ x, g' x ∂(T.muFlat P.sf) = 0 := by
    rw [← hg0]; exact integral_congr_ae ((ae_muF hT).mono hge)
  rw [← sigma2_congr hT hge]
  obtain ⟨𝒢, h𝒢, hp⟩ := h.exists_std
  refine ⟨(h.charFun_std hα hα1 hg' hgb hg0' h𝒢 hp).1, fun ν hν => ?_⟩
  exact (h.charFun_cls_aux hα hα1 hg' hgb hg0' hν).congr fun n =>
    integral_congr_ae (hν.2.1.mono fun x hx => expSum_congr hT hge _ _ hx)

/-- The same for the measures `h μ^♭`, `h ∈ L¹(μ^♭)`; `h` does not have to be periodic. -/
theorem Setup.charFun_ac (h : T.Setup P w k₀ C₀ B Nc) {α G : ℝ} {g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hg : T.DynHolder P.sf α G g)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) (ν : Measure (E3 × E3)) [IsProbabilityMeasure ν]
    (hν : ν ≪ T.muFlat P.sf) :
    Tendsto (fun n : ℕ => ∫ x, expSum (fun j x => g ((T.Fb P.sf)^[j] x)) (√n)⁻¹ n x ∂ν) atTop
      (𝓝 (Complex.exp (-(T.sigma2 P.sf g : ℝ) / 2))) := by
  have hT := h.adm
  obtain ⟨g', hg', hgb, hge⟩ := DynHolder.trunc hT hg
  have hg0' : ∫ x, g' x ∂(T.muFlat P.sf) = 0 := by
    rw [← hg0]; exact integral_congr_ae ((ae_muF hT).mono hge)
  rw [← sigma2_congr hT hge]
  exact (h.charFun_ac_aux hα hα1 hg' hgb hg0' ν hν).congr fun n =>
    integral_congr_ae (Eventually.mono (hν.ae_le (ae_muF hT)) fun x hx =>
      expSum_congr hT hge _ _ hx)

/-- **Paper `eq:CLT-var`**, for real functions: the bound of the variance. -/
theorem Setup.var_le (h : T.Setup P w k₀ C₀ B Nc) {α G : ℝ} {g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hg : T.DynHolder P.sf α G g)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) : ∃ C ≥ 0, ∀ n : ℕ,
      ∫ x, (∑ j ∈ Finset.range n, g ((T.Fb P.sf)^[j] x)) ^ 2 ∂(T.muFlat P.sf) ≤ C * n := by
  have hT := h.adm
  have := prob_muFlat hT
  obtain ⟨g', hg', hgb, hge⟩ := DynHolder.trunc hT hg
  have hg0' : ∫ x, g' x ∂(T.muFlat P.sf) = 0 := by
    rw [← hg0]; exact integral_congr_ae ((ae_muF hT).mono hge)
  have hG0 := DynHolder.nonneg hT hg
  obtain ⟨C, hC, θ, hθ, hθ1, H⟩ :=
    h.cov_decay_aux hα hα1 hg' hgb (P.γ_pos.trans_le hα) hα1 hg' hgb hg0'
  have hm := fun j => measurable_us (T := T) (s := P.sf) hg'.meas j
  -- the correlations of two times
  have hij : ∀ i j, i ≤ j →
      |∫ x, us T P.sf g' i x * us T P.sf g' j x ∂(T.muFlat P.sf)| ≤ C * θ ^ (j - i) :=
    fun i j hij => by
    refine le_trans (le_of_eq (congrArg abs ?_)) (H (j - i))
    rw [← integral_iterate_Fb hT (f := fun x => g' x * us T P.sf g' (j - i) x)
      (hg'.meas.mul (hm (j - i)))
      (fun v x => by rw [hg'.periodic, us_tshift hg'.periodic]) i]
    refine integral_congr_ae ((ae_muF hT).mono fun x hx => ?_)
    simp only [← Fbs_eq hT hx i, us_add, Nat.sub_add_cancel hij]
    rfl
  have hii : ∀ i j, Integrable (fun x => us T P.sf g' i x * us T P.sf g' j x) (T.muFlat P.sf) :=
    fun i j => Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable (G * G)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hgb _) (hgb _) (abs_nonneg _) hG0)
  have hSi : ∀ n, Integrable (fun x => Su T P.sf g' n x ^ 2) (T.muFlat P.sf) := fun n => by
    simp only [Su, sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hii i j
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨2 * (C * (1 - θ)⁻¹) + C, by positivity, fun n => ?_⟩
  have e : ∫ x, (∑ j ∈ Finset.range n, g ((T.Fb P.sf)^[j] x)) ^ 2 ∂(T.muFlat P.sf) =
      ∫ x, Su T P.sf g' n x ^ 2 ∂(T.muFlat P.sf) :=
    integral_congr_ae ((ae_muF hT).mono fun x hx => by
      simp only [Su, us_eq hT hx, hge _ (Fb_mem hT hx _)])
  rw [e]
  clear e
  induction n with
  | zero => simp [Su]
  | succ n ih =>
    have hsi : Integrable (fun x => ∑ i ∈ Finset.range n, us T P.sf g' i x * us T P.sf g' n x)
        (T.muFlat P.sf) := integrable_finsetSum _ fun i _ => hii i n
    have e1 : ∀ x, Su T P.sf g' (n + 1) x ^ 2 = Su T P.sf g' n x ^ 2 +
        2 * (∑ i ∈ Finset.range n, us T P.sf g' i x * us T P.sf g' n x) +
          us T P.sf g' n x * us T P.sf g' n x := fun x => by
      rw [← Finset.sum_mul, Su, Finset.sum_range_succ, Su]; ring
    simp only [e1]
    have h2 : Integrable (fun x => Su T P.sf g' n x ^ 2 +
        2 * ∑ i ∈ Finset.range n, us T P.sf g' i x * us T P.sf g' n x) (T.muFlat P.sf) :=
      (hSi n).add (hsi.const_mul 2)
    rw [integral_add h2 (hii n n),
      integral_add (hSi n) (hsi.const_mul 2), integral_const_mul,
      integral_finsetSum _ fun i _ => hii i n]
    have b1 : ∑ i ∈ Finset.range n, ∫ x, us T P.sf g' i x * us T P.sf g' n x ∂(T.muFlat P.sf) ≤
        C * (1 - θ)⁻¹ := by
      refine (Finset.sum_le_sum fun i hi => (le_abs_self _).trans
        (hij i n (Finset.mem_range.1 hi).le)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pow_sub_le' hθ hθ1 n) hC
    have b2 := (le_abs_self _).trans (hij n n le_rfl)
    rw [Nat.sub_self, pow_zero, mul_one] at b2
    push_cast
    linarith

end Table

end Billiard3D
