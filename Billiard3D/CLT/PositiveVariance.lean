module

public import Billiard3D.CLT.Lorentz
public import Billiard3D.CLT.ThinTube
public import Billiard3D.CLT.DiscChain
public import Billiard3D.CLT.PositiveVarianceTest

/-!
# Positive variance (Paper `thm:CLT-var`, `cor:lorentz-D`)

* `Table.Setup.two_sided_zero`: if the variance vanishes, the two-sided sums of correlations vanish;
* `Table.Setup.per_sum_nonpos`: the conclusion of Paper `thm:CLT-var`, for real functions on `Σ_♭`;
* `Table.variance_periodic`, `Table.diffusion_posDef`: the statements on `𝓜`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-! ## Dynamically Hölder functions and their correlations -/

section Basic

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- Linear combinations of adapted Hölder functions. -/
private lemma dyn_add_mul {S S₀ : Set (E3 × E3)} {α F G : ℝ} {f g : E3 × E3 → ℝ}
    (hf : T.DynHolderOn S S₀ α F f) (hg : T.DynHolderOn S S₀ α G g) (t : ℝ) :
    T.DynHolderOn S S₀ α (F + |t| * G) fun x => f x + t * g x := by
  refine ⟨hf.meas.add (hg.meas.const_mul t), fun v x => by simp only [hf.periodic, hg.periodic],
    fun x hx => ?_, fun x hx y hy h => ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add (hf.bdd x hx) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.bdd x hx) (abs_nonneg t)
  · have e : f x + t * g x - (f y + t * g y) = (f x - f y) + t * (g x - g y) := by ring
    rw [e, add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (hf.holder x hx y hy h) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.holder x hx y hy h) (abs_nonneg t)

/-- An adapted Hölder function minus a constant. -/
private lemma dyn_sub_const {S S₀ : Set (E3 × E3)} {α G : ℝ} {g : E3 × E3 → ℝ}
    (hg : T.DynHolderOn S S₀ α G g) (m : ℝ) :
    T.DynHolderOn S S₀ α (G + |m|) fun x => g x - m := by
  refine ⟨hg.meas.sub_const m, fun v x => by simp only [hg.periodic], fun x hx =>
    (abs_sub _ _).trans (by linarith [hg.bdd x hx]), fun x hx y hy h => ?_⟩
  rw [sub_sub_sub_cancel_right]
  refine (hg.holder x hx y hy h).trans ?_
  have : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  nlinarith [abs_nonneg m]

/-- The zero function and finite sums. -/
private lemma dyn_sum {S S₀ : Set (E3 × E3)} {α F : ℝ} {ι : Type*} (I : Finset ι)
    {f : ι → E3 × E3 → ℝ} (hf : ∀ i, T.DynHolderOn S S₀ α F (f i)) (ξ : ι → ℝ) :
    T.DynHolderOn S S₀ α (∑ i ∈ I, |ξ i| * F) fun x => ∑ i ∈ I, ξ i * f i x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨measurable_const, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ _ => by simp⟩
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    have := dyn_add_mul ih (hf i) (ξ i)
    simpa only [add_comm] using this

/-- The products of bounded functions along the orbits are integrable. -/
private lemma Setup.int_corr (h : T.Setup P w k₀ C₀ B Nc) {u v : E3 × E3 → ℝ} {U V : ℝ}
    (hu : Measurable u) (hub : ∀ x ∈ T.Sigma P.sf, |u x| ≤ U) (hv : Measurable v)
    (hvb : ∀ x ∈ T.Sigma P.sf, |v x| ≤ V) (i j : ℕ) :
    Integrable (fun x => u ((T.Fb P.sf)^[i] x) * v ((T.Fb P.sf)^[j] x)) (T.muFlat P.sf) := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  refine Integrable.of_bound (C := U * V) ((hu.comp_aemeasurable
    (h.adm.iterate_Fb_ae hae i).1).mul (hv.comp_aemeasurable
      (h.adm.iterate_Fb_ae hae j).1)).aestronglyMeasurable (hae.mono fun x hx => ?_)
  have h1 := hub _ (Fb_iterate_mem hT hsep P.sf_pos hs hx i)
  have h2 := hvb _ (Fb_iterate_mem hT hsep P.sf_pos hs hx j)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The correlations are summable. -/
private lemma Setup.summable_corr (h : T.Setup P w k₀ C₀ B Nc) {α F G : ℝ} {f g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) (hg : T.DynHolder P.sf α G g)
    (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) :
    Summable fun n : ℕ => ∫ x, f x * g ((T.Fb P.sf)^[n] x) ∂(T.muFlat P.sf) := by
  obtain ⟨C, -, θ, h1, h2, hb⟩ := h.cov_decay hα hα1 hf (P.γ_pos.trans_le hα) hα1 hg hg0
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one h1.le h2).mul_left C) hb

/-- A polynomial `b t + c t²` that is never negative has `b = 0`. -/
private lemma linear_zero {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * c) : b = 0 := by
  have hk : 0 < |c| + 1 := by positivity
  have h1 := h (-b / (|c| + 1))
  have e : -b / (|c| + 1) * b + (-b / (|c| + 1)) ^ 2 * c =
      b ^ 2 * (c - (|c| + 1)) / (|c| + 1) ^ 2 := by field_simp; ring
  rw [e, div_nonneg_iff] at h1
  have h2 : 0 < (|c| + 1) ^ 2 := by positivity
  have h3 := le_abs_self c
  rcases h1 with ⟨h1, -⟩ | ⟨-, h1⟩
  · have : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg b))
  · linarith

end Basic

/-- **Paper `eq:CLT-zero`** If the variance of `f` vanishes, the two-sided sum of the correlations of `f`
with every adapted Hölder `g` vanishes. The second sum contains the negative times, by the
invariance of `μ^♭`. -/
theorem Setup.two_sided_zero {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}
    (h : T.Setup P w k₀ C₀ B Nc) {α F G : ℝ} {f g : E3 × E3 → ℝ} (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hf : T.DynHolder P.sf α F f) (hf0 : ∫ x, f x ∂(T.muFlat P.sf) = 0)
    (hg : T.DynHolder P.sf α G g) (hσ : T.sigma2 P.sf f = 0) :
    Summable (fun j : ℕ => ∫ x, g x * f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf)) ∧
    Summable (fun j : ℕ => ∫ x, g ((T.Fb P.sf)^[j + 1] x) * f x ∂(T.muFlat P.sf)) ∧
    ∑' j : ℕ, ∫ x, g x * f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf) +
      ∑' j : ℕ, ∫ x, g ((T.Fb P.sf)^[j + 1] x) * f x ∂(T.muFlat P.sf) = 0 := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have hs := P.sf_lt_τmin
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, g x ∂(T.muFlat P.sf) := ⟨_, rfl⟩
  have hk := dyn_sub_const hg m
  have hint : ∀ {u v : E3 × E3 → ℝ} {U V : ℝ}, T.DynHolder P.sf α U u → T.DynHolder P.sf α V v →
      ∀ j, Integrable (fun x => u x * v ((T.Fb P.sf)^[j] x)) (T.muFlat P.sf) :=
    fun hu hv j => h.int_corr hu.meas hu.bdd hv.meas hv.bdd 0 j
  have hint1 : ∀ {u : E3 × E3 → ℝ} {U : ℝ}, T.DynHolder P.sf α U u → ∀ j,
      Integrable (fun x => u ((T.Fb P.sf)^[j] x)) (T.muFlat P.sf) := fun hu j => by
    have := h.int_corr (v := fun _ => 1) (V := 1) hu.meas hu.bdd measurable_const (by simp) j 0
    simpa using this
  have hint0 : ∀ {u : E3 × E3 → ℝ} {U : ℝ}, T.DynHolder P.sf α U u →
      Integrable u (T.muFlat P.sf) := fun hu => hint1 hu 0
  have hk0 : ∫ x, (g x - m) ∂(T.muFlat P.sf) = 0 := by
    rw [integral_sub (hint0 hg) (integrable_const m)]
    simp [← hm]
  -- the correlations do not see the constant `m`
  have e1 : ∀ j, ∫ x, f x * (g ((T.Fb P.sf)^[j] x) - m) ∂(T.muFlat P.sf) =
      ∫ x, f x * g ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf) := fun j => by
    simp only [mul_sub]
    rw [integral_sub (hint hf hg j) ((hint0 hf).mul_const m), integral_mul_const,
      hf0, zero_mul, sub_zero]
  have e2 : ∀ j, ∫ x, (g x - m) * f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf) =
      ∫ x, g x * f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf) := fun j => by
    simp only [sub_mul]
    rw [integral_sub (hint hg hf j) ((hint1 hf j).const_mul m), integral_const_mul,
      integral_iterate_Fb h.adm hf.meas hf.periodic, hf0, mul_zero, sub_zero]
  have s1 := h.summable_corr hα hα1 hg hf hf0
  have s2 := h.summable_corr hα hα1 hf hk hk0
  have s3 := h.summable_corr hα hα1 hf hf hf0
  have s4 := h.summable_corr hα hα1 hk hk hk0
  simp only [e1] at s2
  have s2' : Summable fun j : ℕ =>
      ∫ x, g ((T.Fb P.sf)^[j + 1] x) * f x ∂(T.muFlat P.sf) := by
    simpa only [mul_comm] using (summable_nat_add_iff 1).2 s2
  refine ⟨s1, s2', ?_⟩
  -- the variance of `f + t (g - m)`
  have hcorr : ∀ t : ℝ, ∀ j, T.corr P.sf (fun x => f x + t * (g x - m)) j =
      T.corr P.sf f j + t * ((∫ x, f x * g ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf)) +
        ∫ x, g x * f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf)) +
        t ^ 2 * T.corr P.sf (fun x => g x - m) j := by
    intro t j
    have e : ∀ x, (f x + t * (g x - m)) *
        (f ((T.Fb P.sf)^[j] x) + t * (g ((T.Fb P.sf)^[j] x) - m)) =
        f x * f ((T.Fb P.sf)^[j] x) + t * (f x * (g ((T.Fb P.sf)^[j] x) - m)) +
          t * ((g x - m) * f ((T.Fb P.sf)^[j] x)) +
          t ^ 2 * ((g x - m) * (g ((T.Fb P.sf)^[j] x) - m)) := fun x => by ring
    have i1 := hint hf hf j
    have i2 := (hint hf hk j).const_mul t
    have i3 := (hint hk hf j).const_mul t
    have i4 := (hint hk hk j).const_mul (t ^ 2)
    simp only [corr, e]
    have i12 : Integrable (fun x => f x * f ((T.Fb P.sf)^[j] x) +
        t * (f x * (g ((T.Fb P.sf)^[j] x) - m))) (T.muFlat P.sf) := i1.add i2
    have i123 : Integrable (fun x => f x * f ((T.Fb P.sf)^[j] x) +
        t * (f x * (g ((T.Fb P.sf)^[j] x) - m)) + t * ((g x - m) * f ((T.Fb P.sf)^[j] x)))
        (T.muFlat P.sf) := i12.add i3
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, e1, e2]
    ring
  have t1 := (summable_nat_add_iff 1).2 s1
  have t2 := (summable_nat_add_iff 1).2 s2
  have t3 : Summable fun j => T.corr P.sf f (j + 1) := (summable_nat_add_iff 1).2 s3
  have t4 : Summable fun j => T.corr P.sf (fun x => g x - m) (j + 1) :=
    (summable_nat_add_iff 1).2 s4
  have key : ∀ t : ℝ, T.sigma2 P.sf (fun x => f x + t * (g x - m)) =
      T.sigma2 P.sf f + t * ((∫ x, f x * g x ∂(T.muFlat P.sf)) + (∫ x, g x * f x ∂(T.muFlat P.sf)) +
        2 * ((∑' j : ℕ, ∫ x, f x * g ((T.Fb P.sf)^[j + 1] x) ∂(T.muFlat P.sf)) +
          ∑' j : ℕ, ∫ x, g x * f ((T.Fb P.sf)^[j + 1] x) ∂(T.muFlat P.sf))) +
        t ^ 2 * T.sigma2 P.sf (fun x => g x - m) := by
    intro t
    simp only [sigma2, hcorr t]
    rw [(t3.add ((t2.add t1).mul_left t)).tsum_add (t4.mul_left (t ^ 2)),
      t3.tsum_add ((t2.add t1).mul_left t), tsum_mul_left, tsum_mul_left, t2.tsum_add t1]
    simp only [Function.iterate_zero, id_eq]
    ring
  have hpos : ∀ t : ℝ, 0 ≤ T.sigma2 P.sf (fun x => f x + t * (g x - m)) := fun t => by
    refine (h.charFun_cls hα hα1 (dyn_add_mul hf hk t) ?_ 0).1
    rw [integral_add (hint0 hf) ((hint0 hk).const_mul t), integral_const_mul, hf0, hk0, mul_zero,
      add_zero]
  have hb := linear_zero fun t => by
    have := hpos t
    rwa [key t, hσ, zero_add] at this
  have e3 : ∫ x, f x * g x ∂(T.muFlat P.sf) = ∫ x, g x * f x ∂(T.muFlat P.sf) := by
    simp only [mul_comm]
  have e4 : ∑' j : ℕ, ∫ x, g ((T.Fb P.sf)^[j + 1] x) * f x ∂(T.muFlat P.sf) =
      ∑' j : ℕ, ∫ x, f x * g ((T.Fb P.sf)^[j + 1] x) ∂(T.muFlat P.sf) := by
    simp only [mul_comm]
  rw [s1.tsum_eq_zero_add, e4]
  simp only [Function.iterate_zero, id_eq]
  linarith

/-! ## The core of the proof, on `Σ_♭` -/

section Core

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- The sum of a periodic function along `K` periods. -/
private lemma sum_periods {s : ℝ} {z : E3 × E3} {q : ℕ} (hz : T.IsPer s q z) {f : E3 × E3 → ℝ}
    (hf : ∀ v x, f (tshift v x) = f x) (K : ℕ) :
    ∑ j ∈ Finset.range (K * q), f ((T.Fb s)^[j] z) =
      K * ∑ j ∈ Finset.range q, f ((T.Fb s)^[j] z) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    obtain ⟨u, hu⟩ := PosVar.isPer_mul hz K
    have : ∀ i, f ((T.Fb s)^[K * q + i] z) = f ((T.Fb s)^[i] z) := fun i => by
      rw [add_comm, Function.iterate_add_apply, mul_comm K q, hu, iterate_Fb_tshift, hf]
    simp only [this]
    push_cast; ring

/-- A bound of the partial sums is a bound of the sum. -/
private lemma abs_tsum_le {a : ℕ → ℝ} (ha : Summable a) {M : ℝ}
    (h : ∀ K, |∑ k ∈ Finset.range K, a k| ≤ M) : |∑' k, a k| ≤ M :=
  le_of_tendsto ha.hasSum.tendsto_sum_nat.abs (Eventually.of_forall h)

/-- The cut-offs around the orbit of `z` satisfy the hypotheses of Paper `lem:CLT-tube`. -/
private lemma isCut_tent {s : ℝ} (z : E3 × E3) {ε : ℝ} (hε : 0 < ε) :
    IsCut T s z 2 ε fun i => PosVar.tent ((T.Fb s)^[i] z) ε :=
  ⟨fun _ => PosVar.measurable_tent _ _, fun _ => PosVar.tent_tshift _ _,
    fun _ _ => ⟨PosVar.tent_nonneg _ _ _, PosVar.tent_le_one _ _ _⟩,
    fun _ _ _ _ _ => PosVar.tent_lip _ hε _ _, fun _ _ _ h => PosVar.tent_supp hε h⟩

/-- The reversed cut-offs satisfy the hypotheses of Paper `lem:CLT-tube`, for `z^*`. -/
private lemma isCut_star (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) {C : ℝ} (hC : 1 ≤ C) (hlip : ∀ x ∈ T.Sigma s, ∀ y ∈ T.Sigma s,
      ‖T.starb s x - T.starb s y‖ ≤ C * ‖x - y‖) {z : E3 × E3} (hz : z ∈ T.Sigma s) {ε : ℝ}
    (hε : 0 < ε) : IsCut T s z (2 * C ^ 2) (C * ε) fun i x =>
      PosVar.tent (T.starb s ((T.Fb s)^[i] z)) ε (T.starb s x) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨fun _ => (PosVar.measurable_tent _ _).comp (measurable_starb s), fun _ v x => by
    rw [starb_tshift, PosVar.tent_tshift],
    fun _ _ => ⟨PosVar.tent_nonneg _ _ _, PosVar.tent_le_one _ _ _⟩,
    fun _ x hx y hy => ?_, fun i x hx h => ?_⟩
  · refine (PosVar.tent_lip _ hε _ _).trans ?_
    calc 2 / ε * ‖T.starb s x - T.starb s y‖ ≤ 2 / ε * (C * ‖x - y‖) := by
          gcongr; exact hlip x hx y hy
      _ = _ := by field_simp
  · obtain ⟨v, hv⟩ := PosVar.tent_supp hε h
    refine ⟨v, ?_⟩
    have hp := Fb_iterate_mem hT hg h0 hs hz i
    rw [← starb_tshift] at hv
    have h1 := hlip _ (starb_mem hg hs hx) _ (starb_mem hg hs (hg.sigma_tshift hs (v := v) hp))
    rw [starb_starb hg hs hx, starb_starb hg hs (hg.sigma_tshift hs hp)] at h1
    exact h1.trans_lt (mul_lt_mul_of_pos_left hv hC0)

/-- The lower bound of the sum over the times `0 ≤ j < Kq`. -/
private lemma Setup.sum_ge (h : T.Setup P w k₀ C₀ B Nc) {α F b : ℝ} {f : E3 × E3 → ℝ}
    (hf : T.DynHolder P.sf α F f) {z : E3 × E3} {q : ℕ} (hz : T.IsPer P.sf q z)
    (hb : b = ∑ j ∈ Finset.range q, f ((T.Fb P.sf)^[j] z)) (hb0 : 0 ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hclose : ∀ i v, ∀ y ∈ T.Sigma P.sf, ‖y - tshift v ((T.Fb P.sf)^[i] z)‖ < ε →
      |f y - f ((T.Fb P.sf)^[i] z)| ≤ b / (2 * q)) (K : ℕ) :
    K * b / 2 * (T.muFlat P.sf (T.tubeF P.sf z (K * q) (ε / 2))).toReal ≤
      ∑ j ∈ Finset.range (K * q), ∫ x, PosVar.testFn T P.sf z ε (K * q) x *
        f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf) := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  have hq : (0 : ℝ) < q := by exact_mod_cast hz.one_le
  obtain ⟨k, hk⟩ : ∃ k, k = PosVar.testFn T P.sf z ε (K * q) := ⟨_, rfl⟩
  have hkm : Measurable k := hk ▸ PosVar.measurable_testFn z ε _
  have hk0 : ∀ x, 0 ≤ k x := fun x => hk ▸ PosVar.testFn_nonneg z ε _ x
  have hk1 : ∀ x, k x ≤ 1 := fun x => hk ▸ PosVar.testFn_le_one z ε _ x
  have hkb : ∀ x ∈ T.Sigma P.sf, |k x| ≤ 1 := fun x _ => by
    rw [abs_of_nonneg (hk0 x)]; exact hk1 x
  have hki : Integrable k (T.muFlat P.sf) :=
    Integrable.of_bound hkm.aestronglyMeasurable 1 (hae.mono hkb)
  have hint : ∀ j, Integrable (fun x => k x * f ((T.Fb P.sf)^[j] x)) (T.muFlat P.sf) := fun j =>
    h.int_corr hkm hkb hf.meas hf.bdd 0 j
  rw [← hk, ← integral_finsetSum _ fun j _ => hint j]
  have hc0 : 0 ≤ K * b / 2 := by positivity
  -- the measure of the tube
  have h1 : (T.muFlat P.sf (T.tubeF P.sf z (K * q) (ε / 2))).toReal ≤
      ∫ x, k x ∂(T.muFlat P.sf) := by
    have hm := PosVar.measurableSet_tubeF hT hsep h0 hs z (K * q) (ε / 2)
    have e : (T.muFlat P.sf (T.tubeF P.sf z (K * q) (ε / 2))).toReal =
        ∫ x, (T.tubeF P.sf z (K * q) (ε / 2)).indicator 1 x ∂(T.muFlat P.sf) :=
      (integral_indicator_one hm).symm
    rw [e]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) hki fun x => ?_
    by_cases hx : x ∈ T.tubeF P.sf z (K * q) (ε / 2)
    · rw [indicator_of_mem hx, hk, PosVar.testFn_tube hT hsep h0 hs hε hx]; rfl
    · rw [indicator_of_notMem hx]; exact hk0 x
  refine (mul_le_mul_of_nonneg_left h1 hc0).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hki.const_mul _) (integrable_finsetSum _ fun j _ => hint j)
    (hae.mono fun x hx => ?_)
  show K * b / 2 * k x ≤ ∑ j ∈ Finset.range (K * q), k x * f ((T.Fb P.sf)^[j] x)
  rw [← Finset.mul_sum, mul_comm]
  by_cases hkx : k x = 0
  · rw [hkx, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hk0 x)
  -- the orbit of `x` follows that of `z`
  have h2 : ∑ j ∈ Finset.range (K * q), (f ((T.Fb P.sf)^[j] z) - b / (2 * q)) ≤
      ∑ j ∈ Finset.range (K * q), f ((T.Fb P.sf)^[j] x) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨v, hv⟩ := PosVar.testFn_supp hT hsep h0 hs hx hε (hk ▸ hkx)
      (Finset.mem_range.1 hj).le
    have := (abs_le.1 (hclose j v _ (Fb_iterate_mem hT hsep h0 hs hx j) hv)).1
    linarith
  refine le_trans (le_of_eq ?_) h2
  rw [Finset.sum_sub_distrib, sum_periods hz hf.periodic K, ← hb, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The sum over the times `j ≥ L`. -/
private lemma Setup.pos_tail (h : T.Setup P w k₀ C₀ B Nc) {f : E3 × E3 → ℝ} {z : E3 × E3}
    {ε C ρ : ℝ} (hε : 0 < ε) (L : ℕ)
    (hpos : ∀ χ, IsCut T P.sf z 2 ε χ → ∀ L K : ℕ,
      |∑ k ∈ Finset.range K, ∫ x, (∏ i ∈ Finset.range (L + 1), χ i ((T.Fb P.sf)^[i] x)) *
          f ((T.Fb P.sf)^[L + k] x) ∂(T.muFlat P.sf)| ≤
        C * (T.muFlat P.sf (T.tubeF P.sf z L ρ)).toReal)
    (hs1 : Summable fun j : ℕ => ∫ x, PosVar.testFn T P.sf z ε L x *
      f ((T.Fb P.sf)^[j] x) ∂(T.muFlat P.sf)) :
    |∑' j : ℕ, ∫ x, PosVar.testFn T P.sf z ε L x *
        f ((T.Fb P.sf)^[j + L] x) ∂(T.muFlat P.sf)| ≤
      C * (T.muFlat P.sf (T.tubeF P.sf z L ρ)).toReal := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have hae := ae_muFlat_sigma (T := T) hsep P.sf_lt_τmin
  refine abs_tsum_le ((summable_nat_add_iff L).2 hs1) fun N => ?_
  refine le_of_eq_of_le (congrArg _ ?_) (hpos _ (isCut_tent z hε) L N)
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (hae.mono fun x hx => ?_)
  simp only [PosVar.testFn_eq hT hsep P.sf_pos P.sf_lt_τmin hx, add_comm j]

/-- The sum over the negative times, as a sum over positive times for `z^*`. -/
private lemma Setup.neg_tail (h : T.Setup P w k₀ C₀ B Nc) {f : E3 × E3 → ℝ} {z : E3 × E3}
    (hfm : Measurable f) (hfp : ∀ v x, f (tshift v x) = f x) {q : ℕ} (hz : T.IsPer P.sf q z)
    {ε C Cs ρ : ℝ} (hε : 0 < ε) (hCs : 1 ≤ Cs) (hlip : ∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf,
      ‖T.starb P.sf x - T.starb P.sf y‖ ≤ Cs * ‖x - y‖) (K : ℕ)
    (hneg : ∀ χ, IsCut T P.sf (T.starb P.sf z) (2 * Cs ^ 2) (Cs * ε) χ → ∀ L K : ℕ,
      |∑ k ∈ Finset.range K, ∫ x, (∏ i ∈ Finset.range (L + 1), χ i ((T.Fb P.sf)^[i] x)) *
          f (T.starb P.sf (T.Fbs P.sf ((T.Fb P.sf)^[L + k] x))) ∂(T.muFlat P.sf)| ≤
        C * (T.muFlat P.sf (T.tubeF P.sf (T.starb P.sf z) L ρ)).toReal)
    (hs2 : Summable fun j : ℕ => ∫ x, PosVar.testFn T P.sf z ε (K * q) ((T.Fb P.sf)^[j + 1] x) *
      f x ∂(T.muFlat P.sf)) :
    |∑' j : ℕ, ∫ x, PosVar.testFn T P.sf z ε (K * q) ((T.Fb P.sf)^[j + 1] x) * f x
        ∂(T.muFlat P.sf)| ≤
      C * (T.muFlat P.sf (T.tubeF P.sf (T.starb P.sf z) (K * q) ρ)).toReal := by
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hzS' := starb_mem hsep hs ((mem_regF_iff hT hsep h0 hs).1 hz.mem).1
  refine abs_tsum_le hs2 fun N => ?_
  refine le_of_eq_of_le (congrArg _ ?_)
    (hneg _ (isCut_star hT hsep h0 hs hCs hlip hzS' hε) (K * q) N)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PosVar.neg_corr hT hsep h0 hs (PosVar.measurable_testFn z ε (K * q))
    (PosVar.testFn_tshift z ε (K * q)) hfm hfp (K * q) j]
  refine integral_congr_ae ((PosVar.ae_rev hT hsep h0 hs).mono fun y hy => ?_)
  obtain ⟨hyS, hy⟩ := hy
  obtain ⟨u, hu⟩ := PosVar.star_orbit hT hsep h0 hs hz K
  refine congrArg (· * _) ?_
  rw [PosVar.testFn_eq hT hsep h0 hs
    (starb_mem hsep hs (Fb_iterate_mem hT hsep h0 hs hyS _)), ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have e7 : K * q + 1 - 1 - i = K * q - i := by omega
  have e8 := hu i (by omega)
  rw [e7, e8, PosVar.tent_tshift_center, hy _ _ (Nat.sub_le _ _),
    show K * q - (K * q - i) = i by omega]

/-- Paper `thm:CLT-var` for real functions on `Σ_♭`: if the variance vanishes, the sum along a
nonsingular periodic orbit is not positive. The flight time is assumed adapted Hölder. -/
theorem Setup.per_sum_nonpos (h : T.Setup P w k₀ C₀ B Nc) {Fτ : ℝ}
    (hτ : T.DynHolderM (1 / 2) Fτ T.tau1) {α F : ℝ} {f : E3 × E3 → ℝ} (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hf : T.DynHolder P.sf α F f) (hf0 : ∫ x, f x ∂(T.muFlat P.sf) = 0)
    (hσ : T.sigma2 P.sf f = 0) {z : E3 × E3} {q : ℕ} (hz : T.IsPer P.sf q z) :
    ∑ j ∈ Finset.range q, f ((T.Fb P.sf)^[j] z) ≤ 0 := by
  by_contra hb0
  push Not at hb0
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ j ∈ Finset.range q, f ((T.Fb P.sf)^[j] z) := ⟨_, rfl⟩
  rw [← hb] at hb0
  have hT := h.adm.const.finiteHorizon
  have hsep := h.adm.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hae := ae_muFlat_sigma (T := T) hsep hs
  have hprob := isProbabilityMeasure_muFlat (T := T) hsep hs hT
  have hα0 : 0 < α := P.γ_pos.trans_le hα
  have hq : (0 : ℝ) < q := by exact_mod_cast hz.one_le
  have hzS := ((mem_regF_iff hT hsep h0 hs).1 hz.mem).1
  have hzS' := starb_mem hsep hs hzS
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hf.bdd z hzS)
  have hz' := PosVar.isPer_star hT hsep h0 hs hz
  -- the function `f^* ∘ 𝓕_♭`
  obtain ⟨G, hG⟩ := PosVar.tilde_dyn hT hsep h0 hs hτ hα0 hα1 hf
  have hG0 : ∫ x, f (T.starb P.sf (T.Fbs P.sf x)) ∂(T.muFlat P.sf) = 0 := by
    rw [← hf0]
    exact PosVar.integral_comp_periodic ((measurable_starb _).comp measurable_Fbs)
      (fun A hA hAp => PosVar.muFlat_preimage_rev hT hsep h0 hs 1 hA hAp) hf.meas hf.periodic
  -- the constants
  obtain ⟨Cs, hCs, hlip⟩ := PosVar.starb_lip hsep h0 hs
  have hCs0 : 0 < Cs := one_pos.trans_le hCs
  obtain ⟨c₁, hc₁, Λ, -, horb⟩ := PosVar.orbit_lip hT hsep h0 hs hz
  obtain ⟨c₂, hc₂, htest⟩ := PosVar.testFn_dyn hT hsep h0 hs hz
  obtain ⟨ε₁, hε₁, C₃, hC₃, htube⟩ := h.disc_tube hz
  obtain ⟨ε₂, hε₂, C₄, hC₄, htube'⟩ := h.disc_tube hz'
  obtain ⟨εa, hεa, hthin⟩ := thin_tube hT hsep h0 hs hz
  obtain ⟨R, hR⟩ : ∃ R, R = C₃ + Cs * (C₄ * Cs) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : 0 ≤ Cs * (C₄ * Cs) := by positivity
    linarith
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨t₀, ht₀, hFt⟩ : ∃ t₀ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → F * t ^ α ≤ b / (2 * q) := by
    have hp : 0 < b / (2 * q * (F + 1)) := by positivity
    refine ⟨(b / (2 * q * (F + 1))) ^ α⁻¹, Real.rpow_pos_of_pos hp _, fun t h1 h2 => ?_⟩
    have h3 : t ^ α ≤ b / (2 * q * (F + 1)) := by
      refine (Real.rpow_le_rpow h1 h2 hα0.le).trans_eq ?_
      rw [← Real.rpow_mul hp.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    calc F * t ^ α ≤ (F + 1) * (b / (2 * q * (F + 1))) :=
          mul_le_mul (by linarith) h3 (Real.rpow_nonneg h1 _) (by positivity)
      _ = b / (2 * q) := by field_simp
  obtain ⟨ε, hε, e1, e2, e3, e4, e5, e6⟩ : ∃ ε > 0, ε ≤ c₁ ∧ ε ≤ c₂ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ / Cs ∧
      ε ≤ t₀ ∧ ε ≤ εa / R := by
    refine ⟨min c₁ (min c₂ (min ε₁ (min (ε₂ / Cs) (min t₀ (εa / R))))), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  rw [le_div_iff₀ hCs0] at e4
  rw [le_div_iff₀ hR0] at e6
  have hclose : ∀ i v, ∀ y ∈ T.Sigma P.sf, ‖y - tshift v ((T.Fb P.sf)^[i] z)‖ < ε →
      |f y - f ((T.Fb P.sf)^[i] z)| ≤ b / (2 * q) := fun i v y hy hyi => by
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := horb i v y hy (hyi.trans_le e1)
    have := hf.holder _ a1 _ a2 a3
    rw [hf.periodic] at this
    exact this.trans (hFt _ (norm_nonneg _) (hyi.le.trans e5))
  obtain ⟨C₅, hC₅, hpos⟩ := htube 2 α F f (by norm_num) hα0 hα1 hf hf0 ε hε e3
  obtain ⟨C₆, hC₆, hneg⟩ := htube' (2 * Cs ^ 2) (α / 2) G _ (by nlinarith) (by linarith)
    (by linarith) hG hG0 (Cs * ε) (by positivity) (by linarith)
  obtain ⟨C₇, hC₇, hfreq⟩ := hthin (2 * R) (by linarith) (ε / 2) (by positivity) (by linarith)
  have hmono : ∀ {L ρ ρ'}, ρ ≤ ρ' → (T.muFlat P.sf (T.tubeF P.sf z L ρ)).toReal ≤
      (T.muFlat P.sf (T.tubeF P.sf z L ρ')).toReal := fun hρ =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun y hy =>
      ⟨hy.1, hy.2.imp fun v hv i hi => (hv i hi).trans_le hρ⟩)
  -- the two-sided sum for the test function
  have claim : ∀ K : ℕ, K * b / 2 * (T.muFlat P.sf (T.tubeF P.sf z (K * q) (ε / 2))).toReal ≤
      (C₅ + C₆) * (T.muFlat P.sf (T.tubeF P.sf z (K * q) (2 * R * (ε / 2)))).toReal := by
    intro K
    obtain ⟨H, hH⟩ := htest ε hε e2 (K * q) α hα0 hα1
    obtain ⟨s1, s2, hsum⟩ := h.two_sided_zero hα hα1 hf hf0 hH hσ
    have k1 := h.sum_ge hf hz hb hb0.le hε hclose K
    rw [← s1.sum_add_tsum_nat_add (K * q)] at hsum
    have k2 := h.pos_tail hε (K * q) hpos s1
    have k3 := h.neg_tail hf.meas hf.periodic hz hε hCs hlip K hneg s2
    have k4 : (T.muFlat P.sf (T.tubeF P.sf (T.starb P.sf z) (K * q) (C₄ * (Cs * ε)))).toReal ≤
        (T.muFlat P.sf (T.tubeF P.sf z (K * q) (2 * R * (ε / 2)))).toReal := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _)
        (PosVar.muFlat_tube_star hT hsep h0 hs hCs hlip hz K _)).trans (hmono ?_)
      have : 0 ≤ C₃ * ε := by positivity
      rw [hR]; linarith
    have k5 : (T.muFlat P.sf (T.tubeF P.sf z (K * q) (C₃ * ε))).toReal ≤
        (T.muFlat P.sf (T.tubeF P.sf z (K * q) (2 * R * (ε / 2)))).toReal := by
      refine hmono ?_
      have : 0 ≤ Cs * (C₄ * Cs) * ε := by positivity
      rw [hR]; linarith
    have k6 := mul_le_mul_of_nonneg_left k4 hC₆.le
    have k7 := mul_le_mul_of_nonneg_left k5 hC₅.le
    have k8 := (abs_le.1 k2).1
    have k9 := (abs_le.1 k3).1
    linarith
  -- the contradiction
  obtain ⟨N, hN⟩ := exists_nat_gt ((C₅ + C₆) * C₇ * 2 / b)
  obtain ⟨K, hK, hKN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
  have m0 : 0 < (T.muFlat P.sf (T.tubeF P.sf z (K * q) (ε / 2))).toReal :=
    ENNReal.toReal_pos (muFlat_tubeF_pos hT hsep h0 hs hz _ (by positivity)).ne'
      (measure_ne_top _ _)
  have m1 : (T.muFlat P.sf (T.tubeF P.sf z (K * q) (2 * R * (ε / 2)))).toReal ≤
      C₇ * (T.muFlat P.sf (T.tubeF P.sf z (K * q) (ε / 2))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hK
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₇.le] at this
  have m2 := (claim K).trans (mul_le_mul_of_nonneg_left m1 (by positivity))
  rw [← mul_assoc] at m2
  have m3 := le_of_mul_le_mul_right m2 m0
  rw [div_lt_iff₀ hb0] at hN
  have m4 : (N : ℝ) * b ≤ K * b := by
    have : (N : ℝ) ≤ K := by exact_mod_cast hKN
    gcongr
  linarith

end Core

/-! ## The statements on `𝓜` -/

section Transfer

variable {T : Table} {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hg hs

/-- The integrals on `Σ_♭` and on `𝓜`. -/
private lemma integral_sigma (φ : E3 × E3 → ℝ) :
    ∫ x, φ x ∂(T.muFlat s) = ∫ x, φ (flow0 s x) ∂T.mu := by
  let e : (E3 × E3) ≃ᵐ (E3 × E3) :=
    { toFun := flow0 s
      invFun := flow0 (-s)
      left_inv := fun x => by rw [flow0_flow0, add_neg_cancel, flow0_zero']
      right_inv := fun x => by rw [flow0_flow0, neg_add_cancel, flow0_zero']
      measurable_toFun := (continuous_flow0 s).measurable
      measurable_invFun := (continuous_flow0 (-s)).measurable }
  rw [muFlat_eq hg hs]
  exact e.measurableEmbedding.integral_map φ

include h0

/-- The correlations on `Σ_♭` and on `𝓜`. -/
private lemma corr_flat (hT : T.FiniteHorizon) (u v : E3 × E3 → ℝ) (l : ℕ) :
    ∫ x, u (flow0 (-s) x) * v (flow0 (-s) ((T.Fb s)^[l] x)) ∂(T.muFlat s) =
      ∫ x, u x * v (T.F^[l] x) ∂T.mu := by
  rw [integral_sigma hg hs]
  refine integral_congr_ae (ae_mu.mono fun x hx => ?_)
  simp only [Fb_iterate hT hg h0 hs (MPos_subset_M hx), flow0_neg_flow0]

/-- An adapted Hölder function on `𝓜`, as a function on `Σ_♭`. -/
private lemma dyn_flat (hT : T.FiniteHorizon) {α F : ℝ} (hα : 0 < α) {u : E3 × E3 → ℝ}
    (hF : 0 ≤ F) (hu : T.DynHolderM α F u) :
    T.DynHolder s α (F * (1 + s) ^ α) fun x => u (flow0 (-s) x) := by
  have h1 : 1 ≤ (1 + s) ^ α := Real.one_le_rpow (by linarith) hα.le
  refine ⟨hu.meas.comp (continuous_flow0 (-s)).measurable, fun v x => by
    simp only [flow0_tshift, hu.periodic], fun x hx =>
      (hu.bdd _ ((hg.mem_sigma_iff hs).1 hx)).trans (le_mul_of_one_le_right hF h1), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨i, v, hcx, hcy⟩
  have hxM := MPos_subset_M hx
  have hyM := MPos_subset_M hy
  simp only [flow0_neg_flow0]
  refine (hu.holder x hx y hy ⟨i, v,
    (isCol_tau1_flow0 h0.le (hg.not_colBy hxM hs) (hasCol_M hT hxM)).1 hcx,
    (isCol_tau1_flow0 h0.le (hg.not_colBy hyM hs) (hasCol_M hT hyM)).1 hcy⟩).trans ?_
  obtain ⟨b1, b2⟩ := PosVar.norm_base_le h0 x y
  have hn := norm_nonneg (flow0 s x - flow0 s y)
  have h2 : ‖x - y‖ ≤ (1 + s) * ‖flow0 s x - flow0 s y‖ :=
    norm_prod_le_iff.2 ⟨b1, b2.trans (by nlinarith)⟩
  rw [mul_assoc, ← Real.mul_rpow (by linarith) hn]
  gcongr

end Transfer

/-- `σ²(⟨ξ,f⟩) = ⟨ξ, Σ_f ξ⟩`, with the correlations `A i j l` of the components. -/
private lemma quad_form {d : ℕ} {A : Fin d → Fin d → ℕ → ℝ} (hA : ∀ i j, Summable (A i j))
    (ξ : Fin d → ℝ) :
    ∑ i, ∑ j, ξ i * ξ j * A i j 0 + 2 * ∑' l : ℕ, ∑ i, ∑ j, ξ i * ξ j * A i j (l + 1) =
      ∑ i, ξ i * ∑ j, (A i j 0 + ∑' l : ℕ, (A i j (l + 1) + A j i (l + 1))) * ξ j := by
  have h1 : ∀ i j, Summable fun l => A i j (l + 1) := fun i j => (summable_nat_add_iff 1).2 (hA i j)
  have e1 : ∑' l : ℕ, ∑ i, ∑ j, ξ i * ξ j * A i j (l + 1) =
      ∑ i, ∑ j, ξ i * ξ j * ∑' l : ℕ, A i j (l + 1) := by
    rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (h1 i j).mul_left _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => (h1 i j).mul_left _]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have e2 : ∑ i, ∑ j, ξ i * ξ j * ∑' l : ℕ, A j i (l + 1) =
      ∑ i, ∑ j, ξ i * ξ j * ∑' l : ℕ, A i j (l + 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ξ i * ∑ j, (A i j 0 + ∑' l : ℕ, (A i j (l + 1) + A j i (l + 1))) * ξ j =
      ∑ i, ∑ j, ξ i * ξ j * A i j 0 + (∑ i, ∑ j, ξ i * ξ j * ∑' l : ℕ, A i j (l + 1) +
        ∑ i, ∑ j, ξ i * ξ j * ∑' l : ℕ, A j i (l + 1)) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(h1 i j).tsum_add (h1 j i)]
    ring
  rw [e3, e2, e1]
  ring

/-- One inequality of Paper `thm:CLT-var`. -/
private lemma variance_periodic_le (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {d : ℕ}
    {α F : ℝ} {f : E3 × E3 → EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolderM α F fun x => f x i) (hf0 : ∀ i, ∫ x, f x i ∂T.mu = 0)
    {a : E3 × E3} (ha : a ∈ T.M) {q : ℕ} (hq : 1 ≤ q) {w : Fin 3 → ℤ}
    (hper : T.F^[q] a = tshift w a) (hns : T.Fwd q a) {ξ : Fin d → ℝ} (hξ : T.covM f *ᵥ ξ = 0) :
    ∑ i, ξ i * ∑ k ∈ Finset.range q, f (T.F^[k] a) i ≤ 0 := by
  obtain ⟨P, w', k₀, C₀, B, Nc, hγ, h⟩ := exists_setup T hT hmix (γ := α / 3) (by linarith)
    (by linarith)
  have hPα : P.γ ≤ α := by rw [hγ]; linarith
  obtain ⟨Fτ, hτ, -⟩ := disp_dyn T hT
  have hsep := h.adm.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  -- the components on `Σ_♭`
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin d → E3 × E3 → ℝ, φ = fun i x => f (flow0 (-P.sf) x) i := ⟨_, rfl⟩
  have hφd : ∀ i, T.DynHolder P.sf α (F * (1 + P.sf) ^ α) (φ i) := fun i => by
    rw [hφ]
    exact dyn_flat hsep h0 hs hT hα ((abs_nonneg _).trans ((hf i).bdd a ha)) (hf i)
  have hφ0 : ∀ i, ∫ x, φ i x ∂(T.muFlat P.sf) = 0 := fun i => by
    rw [integral_sigma hsep hs, hφ, ← hf0 i]
    simp only [flow0_neg_flow0]
  obtain ⟨A, hA⟩ : ∃ A : Fin d → Fin d → ℕ → ℝ, A = fun i j l =>
      ∫ x, φ i x * φ j ((T.Fb P.sf)^[l] x) ∂(T.muFlat P.sf) := ⟨_, rfl⟩
  have hAs : ∀ i j, Summable (A i j) := fun i j => by
    rw [hA]; exact h.summable_corr hPα hα1 (hφd i) (hφd j) (hφ0 j)
  have hAe : ∀ i j l, ∫ x, f x i * f (T.F^[l] x) j ∂T.mu = A i j l := fun i j l => by
    rw [hA, hφ]
    exact (corr_flat hsep h0 hs hT (fun x => f x i) (fun x => f x j) l).symm
  -- the function `⟨ξ,f⟩`
  have hgd := dyn_sum Finset.univ hφd ξ
  have hint : ∀ i j l, Integrable (fun x => φ i x * φ j ((T.Fb P.sf)^[l] x)) (T.muFlat P.sf) :=
    fun i j l => h.int_corr (hφd i).meas (hφd i).bdd (hφd j).meas (hφd j).bdd 0 l
  have hint0 : ∀ i, Integrable (φ i) (T.muFlat P.sf) := fun i => by
    have := h.int_corr (v := fun _ => 1) (V := 1) (hφd i).meas (hφd i).bdd measurable_const
      (by simp) 0 0
    simpa using this
  have hg0 : ∫ x, ∑ i, ξ i * φ i x ∂(T.muFlat P.sf) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hint0 i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hφ0 i, mul_zero]
  have hcorr : ∀ l, T.corr P.sf (fun x => ∑ i, ξ i * φ i x) l =
      ∑ i, ∑ j, ξ i * ξ j * A i j l := fun l => by
    have e : ∀ x, (∑ i, ξ i * φ i x) * ∑ j, ξ j * φ j ((T.Fb P.sf)^[l] x) =
        ∑ i, ∑ j, ξ i * ξ j * (φ i x * φ j ((T.Fb P.sf)^[l] x)) := fun x => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [corr, e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j l).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint i j l).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hA]
  have hσ : T.sigma2 P.sf (fun x => ∑ i, ξ i * φ i x) = 0 := by
    simp only [sigma2, hcorr]
    rw [quad_form hAs ξ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e := congrFun hξ i
    have e' : ∑ j, (A i j 0 + ∑' l : ℕ, (A i j (l + 1) + A j i (l + 1))) * ξ j =
        (T.covM f *ᵥ ξ) i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have c1 : ∫ x, f x i * f x j ∂T.mu = A i j 0 := hAe i j 0
      have c2 : ∀ l, ∫ x, f (T.F^[l + 1] x) i * f x j ∂T.mu = A j i (l + 1) := fun l => by
        rw [← hAe j i (l + 1)]; simp only [mul_comm]
      simp only [covM, of_apply, hAe, c1, c2]
    rw [e', e, Pi.zero_apply, mul_zero]
  -- the periodic point
  have hz : T.IsPer P.sf q (flow0 P.sf a) := by
    refine ⟨hq, (mem_regF_iff hT hsep h0 hs).2 ⟨hsep.flow0_mem_sigma hs ha,
      (fwd_flow0 hT hsep h0 hs ha).2 hns⟩, w, ?_⟩
    rw [Fb_iterate hT hsep h0 hs ha, hper, flow0_tshift]
  have key := h.per_sum_nonpos hτ hPα hα1 hgd hg0 hσ hz
  refine le_trans (le_of_eq ?_) key
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fb_iterate hT hsep h0 hs ha, hφ]
  simp only [flow0_neg_flow0]

/-- **Paper `thm:CLT-var`** If `Σ_f ξ = 0`, then `⟨ξ, S_q f(a)⟩ = 0` for every nonsingular periodic point
`a`, of period `q`. Here `𝓕^q a = a + w`, `w ∈ ℤ³`, in the lift. -/
theorem variance_periodic (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {d : ℕ} {α F : ℝ}
    {f : E3 × E3 → EuclideanSpace ℝ (Fin d)} (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : ∀ i, T.DynHolderM α F fun x => f x i) (hf0 : ∀ i, ∫ x, f x i ∂T.mu = 0)
    {a : E3 × E3} (ha : a ∈ T.M) {q : ℕ} (hq : 1 ≤ q) {w : Fin 3 → ℤ} (hper : T.F^[q] a = tshift w a)
    (hns : T.Fwd q a) {ξ : Fin d → ℝ} (hξ : T.covM f *ᵥ ξ = 0) :
    ∑ i, ξ i * ∑ k ∈ Finset.range q, f (T.F^[k] a) i = 0 := by
  refine le_antisymm (variance_periodic_le T hT hmix hα hα1 hf hf0 ha hq hper hns hξ) ?_
  have := variance_periodic_le T hT hmix hα hα1 hf hf0 ha hq hper hns (ξ := -ξ)
    (by rw [mulVec_neg, hξ, neg_zero])
  simpa using this

/-- **Paper `cor:lorentz-D` (part 1 of 2)** The kernel of the diffusion matrix is orthogonal to the displacement `w` of
every nonsingular periodic orbit; if there are three with linearly independent displacements, the
diffusion matrix is positive definite. Such orbits exist (Paper, Lemma `lem:periodic`): see
`Table.diffusion_posDef_of_double`. -/
theorem diffusion_posDef (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) :
    (∀ (a : E3 × E3) (q : ℕ) (w : Fin 3 → ℤ), a ∈ T.M → 1 ≤ q → T.F^[q] a = tshift w a →
      T.Fwd q a → ∀ ξ : Fin 3 → ℝ, T.diffusion *ᵥ ξ = 0 → ∑ i, ξ i * w i = 0) ∧
    ∀ (a : Fin 3 → E3 × E3) (q : Fin 3 → ℕ) (w : Fin 3 → Fin 3 → ℤ),
      (∀ j, a j ∈ T.M ∧ 1 ≤ q j ∧ T.F^[q j] (a j) = tshift (w j) (a j) ∧ T.Fwd (q j) (a j)) →
      LinearIndependent ℝ (fun j i => (w j i : ℝ)) → T.diffusion.PosDef := by
  obtain ⟨F, -, hd, hd0, hτ⟩ := disp_dyn T hT
  have hfirst : ∀ (a : E3 × E3) (q : ℕ) (w : Fin 3 → ℤ), a ∈ T.M → 1 ≤ q →
      T.F^[q] a = tshift w a → T.Fwd q a → ∀ ξ : Fin 3 → ℝ, T.diffusion *ᵥ ξ = 0 →
        ∑ i, ξ i * w i = 0 := by
    intro a q w ha hq hper hns ξ hξ
    have hcov : T.covM T.disp *ᵥ ξ = 0 := by
      rw [diffusion, smul_mulVec] at hξ
      exact (smul_eq_zero.1 hξ).resolve_left (inv_ne_zero hτ.ne')
    have key := T.variance_periodic hT hmix (by norm_num) (by norm_num) hd hd0 ha hq hper hns hcov
    -- the sum of the displacements
    have hsum : ∀ n, ∑ k ∈ Finset.range n, T.disp (T.F^[k] a) = (T.F^[n] a).1 - a.1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply',
          show (T.F (T.F^[n] a)).1 = _ from post_fst (hasCol_M hT (iterate_mem_M ha n)), disp]
        abel
    have e : ∀ i, ∑ k ∈ Finset.range q, T.disp (T.F^[k] a) i = w i := fun i => by
      have h1 := congrArg (fun x : E3 => x i) (hsum q)
      rw [hper] at h1
      simpa [tshift, lattice_apply] using h1
    simpa only [e] using key
  refine ⟨hfirst, fun a q w h hw => ?_⟩
  refine (T.lorentz_clt hT hmix).1.posDef_iff_mulVec_injective.2 ?_
  refine (injective_iff_map_eq_zero (mulVecLin T.diffusion)).2 fun ξ hξ => ?_
  -- `ξ` is orthogonal to three linearly independent vectors
  have horth : ∀ j, ∑ i, ξ i * (w j i : ℝ) = 0 := fun j =>
    hfirst (a j) (q j) (w j) (h j).1 (h j).2.1 (h j).2.2.1 (h j).2.2.2 ξ hξ
  have hinj : Function.Injective (Matrix.of fun j i => (w j i : ℝ)).mulVec := by
    rw [mulVec_injective_iff_isUnit]
    exact (linearIndependent_row_iff_isUnit (A := Matrix.of fun j i => (w j i : ℝ))).1 hw
  refine hinj ?_
  rw [mulVec_zero]
  funext j
  rw [Pi.zero_apply, ← horth j]
  show ∑ i, (w j i : ℝ) * ξ i = ∑ i, ξ i * (w j i : ℝ)
  exact Finset.sum_congr rfl fun i _ => mul_comm (w j i : ℝ) (ξ i)

end Table

end Billiard3D
