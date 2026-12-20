module

public import Billiard3D.Equidistribution.Motion
public import Billiard3D.Setting.BilliardMeasure
public import Aesop

/-!
# The average over the small motions (Paper `lem:average`)

* `smLaw W c x S`: the probability that a random motion, with density `W`, carries the state `x`
  to `S`.
* `smLaw_null`: it is absolutely continuous with respect to `dq dω(p)`.
* `smLaw_near`: it depends continuously on `c` and `x`, uniformly in `S`.
* `Table.null_bounce`: the map from the states before a collision to `Σ_♭` carries the null sets of
  `dq dω(p)` to null sets of `μ^♭`: the paper has the exact formula, in the coordinates of the lines.
-/

@[expose] public section

open Set Filter Topology MeasureTheory RealInnerProductSpace
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

/-- Right multiplication by a unit quaternion preserves the Lebesgue measure. -/
lemma measurePreserving_mul_unit {s : ℍ} (hs : ‖s‖ = 1) :
    MeasurePreserving (fun a : ℍ => a * s) (volume : Measure ℍ) volume := by
  have hs0 : s ≠ 0 := norm_pos_iff.1 (by rw [hs]; exact one_pos)
  let L : ℍ →ₗᵢ[ℝ] ℍ :=
    { toFun := fun a => a * s
      map_add' := fun a b => add_mul a b s
      map_smul' := fun c a => smul_mul_assoc c a s
      norm_map' := fun a => by
        show ‖a * s‖ = ‖a‖
        rw [norm_mul, hs, mul_one] }
  let E : ℍ ≃ₗᵢ[ℝ] ℍ := LinearIsometryEquiv.ofSurjective L fun b =>
    ⟨b * s⁻¹, by show b * s⁻¹ * s = b; rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one]⟩
  exact E.measurePreserving

/-- The measure `dq dω(p)` on the states of `ℝ³`. -/
def stMeas : Measure (E3 × E3) := (volume : Measure E3).prod area

lemma volume_rotq_null {N : Set E3} (hN : MeasurableSet N) (h : area N = 0) {p : E3}
    (hp : ‖p‖ = 1) : (volume : Measure ℍ) {a | rotq a p ∈ N} = 0 := by
  have hS : MeasurableSet {z : ℍ × E3 | rotq z.1 z.2 ∈ N} := measurable_rotq hN
  -- for almost every `p'`
  have h1 : ((volume : Measure ℍ).prod area) {z : ℍ × E3 | rotq z.1 z.2 ∈ N} = 0 := by
    rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)]
    refine Eventually.of_forall fun a => ?_
    have e := lintegral_area_isometry (rotL a) (F := N.indicator 1) (measurable_one.indicator hN)
    have hR : Measurable (rotL a) := (rotL a).continuous.measurable
    rw [lintegral_indicator_one hN, h] at e
    have e2 : (fun n => N.indicator (1 : E3 → ℝ≥0∞) (rotL a n)) = (rotL a ⁻¹' N).indicator 1 := rfl
    rw [e2, lintegral_indicator_one (hR hN)] at e
    exact e
  have h2 : ∀ᵐ p' ∂area, (volume : Measure ℍ) {a | rotq a p' ∈ N} = 0 := by
    rw [Measure.prod_apply_symm hS,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)] at h1
    exact h1
  -- a good `p' ≠ -p`
  obtain ⟨p', hp', hpp, hgood⟩ : ∃ p', ‖p'‖ = 1 ∧ p' ≠ -p ∧
      (volume : Measure ℍ) {a | rotq a p' ∈ N} = 0 := by
    by_contra hno
    push Not at hno
    have h3 : ∀ᵐ p' ∂area, p' = -p := by
      filter_upwards [h2, ae_area] with p' k1 k2
      by_contra k3
      exact hno p' k2 k3 k1
    have h4 : ∀ᵐ p' ∂area, -p' = -p := by
      have hm : MeasurableSet {x : E3 | x ≠ -p} := (measurableSet_singleton _).compl
      have e := lintegral_area_isometry (LinearIsometryEquiv.neg ℝ (E := E3))
        (F := {x : E3 | x ≠ -p}.indicator 1) (measurable_one.indicator hm)
      rw [lintegral_indicator_one hm, show area {x : E3 | x ≠ -p} = 0 from h3] at e
      have e' := (lintegral_eq_zero_iff ((measurable_one.indicator hm).comp
          (LinearIsometryEquiv.neg ℝ (E := E3)).continuous.measurable)).1 e
      filter_upwards [e'] with x hx
      by_contra hne
      have : x ∈ (fun x : E3 => -x) ⁻¹' {x : E3 | x ≠ -p} := hne
      simp only [Pi.zero_apply, Function.comp_apply] at hx
      rw [show (LinearIsometryEquiv.neg ℝ (E := E3)) x = -x from rfl,
        indicator_of_mem (show -x ∈ {x : E3 | x ≠ -p} from hne)] at hx
      exact one_ne_zero hx
    have h5 : ∀ᵐ p' ∂area, False := by
      filter_upwards [h3, h4] with x k1 k2
      rw [k1] at k2
      have : p = 0 := by
        have k3 : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rewrite 1 [← neg_neg p]; rw [k2]; simp
        simpa using k3
      rw [this, norm_zero] at hp
      exact zero_ne_one hp
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at h5
    exact Table.area_ne_zero h5
  -- right multiplication
  obtain ⟨s, hs⟩ : ∃ s, s = qTo p p' := ⟨_, rfl⟩
  have hs1 : ‖s‖ = 1 := hs ▸ norm_qTo hp hp' hpp
  have hs0 : s ≠ 0 := norm_pos_iff.1 (by rw [hs1]; exact one_pos)
  have hsp : rotq s p = p' := hs ▸ rotq_qTo hp hp' hpp
  have hmp := measurePreserving_mul_unit hs1
  have hm' : MeasurableSet {a : ℍ | rotq a p' ∈ N} :=
    measurable_rotq_left p' hN
  have hz : (volume : Measure ℍ) {(0 : ℍ)} = 0 := measure_singleton _
  have hsub : {a : ℍ | rotq a p ∈ N} ⊆ (fun a => a * s⁻¹) ⁻¹' {a | rotq a p' ∈ N} ∪ {0} := by
    intro a ha
    by_cases h0 : a = 0
    · exact .inr h0
    · refine .inl ?_
      show rotq (a * s⁻¹) p' ∈ N
      rw [← hsp, ← rotq_mul (mul_ne_zero h0 (inv_ne_zero hs0)) hs0, mul_assoc,
        inv_mul_cancel₀ hs0, mul_one]
      exact ha
  refine measure_mono_null hsub (measure_union_null ?_ hz)
  rw [(measurePreserving_mul_unit (s := s⁻¹) (by rw [norm_inv, hs1, inv_one])).measure_preimage
    hm'.nullMeasurableSet]
  exact hgood

/-- The null sets of `dq dω(p)` are avoided by almost all the motions of a given state. -/
lemma move_null {S : Set (E3 × E3)} (hS : MeasurableSet S) (h : stMeas S = 0) (c : E3)
    {x : E3 × E3} (hx : ‖x.2‖ = 1) :
    (volume : Measure (E3 × ℍ)) {t | move c t x ∈ S} = 0 := by
  have hSp : Measurable fun p : E3 => (volume : Measure E3) {q | (q, p) ∈ S} :=
    measurable_measure_prodMk_right hS
  obtain ⟨N, hN⟩ : ∃ N, N = {p : E3 | (volume : Measure E3) {q | (q, p) ∈ S} ≠ 0} := ⟨_, rfl⟩
  have hNm : MeasurableSet N := by rw [hN]; exact (hSp (measurableSet_singleton 0)).compl
  have hN0 : area N = 0 := by
    rw [stMeas, Measure.prod_apply_symm hS] at h
    rw [hN]; exact (lintegral_eq_zero_iff hSp).1 h
  have hm : MeasurableSet {t : E3 × ℍ | move c t x ∈ S} :=
    measurable_move_left c x hS
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
  have h1 := volume_rotq_null hNm hN0 hx
  filter_upwards [show ∀ᵐ a : ℍ, rotq a x.2 ∉ N by
    rw [ae_iff]; simpa only [not_not] using h1] with a ha
  have ha' : (volume : Measure E3) {q | (q, rotq a x.2) ∈ S} = 0 := by
    by_contra hne; exact ha (by rw [hN]; exact hne)
  show (volume : Measure E3) ((fun v => (v, a)) ⁻¹' {t | move c t x ∈ S}) = 0
  have e : (fun v : E3 => (v, a)) ⁻¹' {t | move c t x ∈ S} =
      (fun v => v + (c + rotq a (x.1 - c))) ⁻¹' {q | (q, rotq a x.2) ∈ S} := by
    ext v
    simp only [mem_preimage, mem_ofPred_eq, move]
    rw [show c + v + rotq a (x.1 - c) = v + (c + rotq a (x.1 - c)) by abel]
  rw [e, measure_preimage_add_right]
  exact ha'

/-- The law of the image of `x` under a random motion with density `W`. -/
def smLaw (W : E3 × ℍ → ℝ) (c : E3) (x : E3 × E3) (S : Set (E3 × E3)) : ℝ≥0∞ :=
  ∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal (W t)

lemma measurableSet_move (c : E3) (x : E3 × E3) {S : Set (E3 × E3)} (hS : MeasurableSet S) :
    MeasurableSet {t : E3 × ℍ | move c t x ∈ S} :=
  measurable_move_left c x hS

lemma smLaw_null {W : E3 × ℍ → ℝ} {S : Set (E3 × E3)} (hS : MeasurableSet S) (h : stMeas S = 0)
    (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) : smLaw W c x S = 0 :=
  setLIntegral_measure_zero _ _ (move_null hS h c hx)

/-- The substitution that carries the motions of `x` to those of `y`. -/
def subst (c : E3) (x : E3 × E3) (y : E3 × (E3 × E3)) (t : E3 × ℍ) : E3 × ℍ :=
  (t.1 + (c - y.1 + rotq t.2 (x.1 - c) - rotq (t.2 * (qTo x.2 y.2.2)⁻¹) (y.2.1 - y.1)),
    t.2 * (qTo x.2 y.2.2)⁻¹)

lemma move_subst {c : E3} {x : E3 × E3} {y : E3 × (E3 × E3)} (hx : ‖x.2‖ = 1)
    (hy : ‖y.2.2‖ = 1) (hxy : y.2.2 ≠ -x.2) {t : E3 × ℍ} (ht : t.2 ≠ 0) :
    move y.1 (subst c x y t) y.2 = move c t x := by
  have hs0 : qTo x.2 y.2.2 ≠ 0 := norm_pos_iff.1 (by rw [norm_qTo hx hy hxy]; exact one_pos)
  refine Prod.ext ?_ ?_
  · simp only [move, subst]; abel
  · simp only [move, subst]
    nth_rewrite 2 [← rotq_qTo hx hy hxy]
    rw [← rotq_mul (mul_ne_zero ht (inv_ne_zero hs0)) hs0, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

lemma measurePreserving_subst {c : E3} {x : E3 × E3} {y : E3 × (E3 × E3)} (hx : ‖x.2‖ = 1)
    (hy : ‖y.2.2‖ = 1) (hxy : y.2.2 ≠ -x.2) :
    MeasurePreserving (subst c x y) (volume : Measure (E3 × ℍ)) volume := by
  obtain ⟨s, hs⟩ : ∃ s, s = (qTo x.2 y.2.2)⁻¹ := ⟨_, rfl⟩
  have hs1 : ‖s‖ = 1 := by rw [hs, norm_inv, norm_qTo hx hy hxy, inv_one]
  have hm1 := measurePreserving_mul_unit hs1
  have hf : Measurable fun a : ℍ => c - y.1 + rotq a (x.1 - c) - rotq (a * s) (y.2.1 - y.1) :=
    (measurable_const.add (measurable_rotq_left _)).sub
      (by have := (measurable_rotq_left (y.2.1 - y.1)).comp hm1.measurable
          rw [Function.comp_def] at this; exact this)
  have h := MeasurePreserving.skew_product (μa := (volume : Measure ℍ)) (μb := volume)
    (μc := (volume : Measure E3)) (μd := volume) hm1
    (g := fun a v => v + (c - y.1 + rotq a (x.1 - c) - rotq (a * s) (y.2.1 - y.1)))
    (measurable_snd.add (hf.comp measurable_fst))
    (Eventually.of_forall fun a => map_add_right_eq_self _ _)
  have hsw := Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure ℍ))
  have hsw' := Measure.measurePreserving_swap (μ := (volume : Measure ℍ)) (ν := (volume : Measure E3))
  have := hsw'.comp (h.comp hsw)
  rw [Measure.volume_eq_prod]
  convert this using 1
  ext t <;> simp [subst, hs]

lemma ne_neg_of_norm_one {p : E3} (hp : ‖p‖ = 1) : p ≠ -p := by
  intro h
  have : p = 0 := by
    have : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    simpa using this
  rw [this, norm_zero] at hp
  exact zero_ne_one hp

/-- The functions `W ∘ τ` have a common bound, with compact support. -/
lemma subst_bound {W : E3 × ℍ → ℝ} (hW : Continuous W) (hWc : HasCompactSupport W)
    (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) : ∃ R C : ℝ,
    ∀ᶠ y : E3 × (E3 × E3) in 𝓝 (c, x), ‖y.2.2‖ = 1 → y.2.2 ≠ -x.2 ∧ ∀ t,
      ‖W (subst c x y t) - W t‖ ≤ (Metric.closedBall (0 : E3 × ℍ) R).indicator (fun _ => C) t := by
  -- the `L¹` distance of `W` and `W ∘ τ`
  obtain ⟨K, hK⟩ := hWc.isCompact.isBounded.exists_norm_le
  obtain ⟨Cw, hCw⟩ := hWc.exists_bound_of_continuous hW
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0)
  have hne := ne_neg_of_norm_one hx
  have hev : ∀ᶠ y : E3 × (E3 × E3) in 𝓝 (c, x), y.2.2 ≠ -x.2 ∧ ‖y.1 - c‖ ≤ 1 ∧
      ‖y.2.1 - x.1‖ ≤ 1 := by
    refine (((continuous_snd.comp continuous_snd).tendsto (c, x)).eventually
      (isOpen_ne.mem_nhds hne)).and (((?_ : Continuous fun y : E3 × (E3 × E3) => ‖y.1 - c‖).tendsto
      (c, x)).eventually (ge_mem_nhds ?_) |>.and ?_)
    · fun_prop
    · simp
    · have : Continuous fun y : E3 × (E3 × E3) => ‖y.2.1 - x.1‖ := by fun_prop
      exact (this.tendsto (c, x)).eventually (ge_mem_nhds (by simp))
  -- a bound of the points where `W ∘ τ ≠ 0`
  obtain ⟨R, hR⟩ : ∃ R, R = K + (1 + ‖x.1 - c‖ + (2 + ‖x.1 - c‖)) := ⟨_, rfl⟩
  refine ⟨R, 2 * Cw, ?_⟩
  · filter_upwards [hev] with y hh h4
    obtain ⟨h1, h2, h3⟩ := hh
    refine ⟨h1, fun t => ?_⟩
    by_cases ht : t ∈ Metric.closedBall (0 : E3 × ℍ) R
    · rw [indicator_of_mem ht]
      refine (norm_sub_le _ _).trans ?_
      linarith [hCw t, hCw (subst c x y t)]
    · rw [indicator_of_notMem ht]
      have hz : ∀ t, K < ‖t‖ → W t = 0 := fun t ht => by
        by_contra hne
        exact absurd (hK t (subset_tsupport _ hne)) (not_le.2 ht)
      have htR : R < ‖t‖ := by simpa using ht
      have e1 : W t = 0 := hz t (by
        refine lt_of_le_of_lt ?_ htR
        rw [hR]; linarith [norm_nonneg (x.1 - c)])
      have hs1 : ‖(qTo x.2 y.2.2)⁻¹‖ = 1 := by rw [norm_inv, norm_qTo hx h4 h1, inv_one]
      have e2 : W (subst c x y t) = 0 := by
        refine hz _ ?_
        by_contra hle
        push Not at hle
        have b1 : ‖t.2‖ ≤ K := by
          have := (norm_snd_le (subst c x y t)).trans hle
          simpa [subst, norm_mul, hs1] using this
        have b2 := (norm_fst_le (subst c x y t)).trans hle
        have b3 : ‖t.1‖ ≤ R := by
          obtain ⟨f, hf⟩ : ∃ f, f = c - y.1 + rotq t.2 (x.1 - c) -
            rotq (t.2 * (qTo x.2 y.2.2)⁻¹) (y.2.1 - y.1) := ⟨_, rfl⟩
          have b4 : ‖f‖ ≤ 1 + ‖x.1 - c‖ + (2 + ‖x.1 - c‖) := by
            rw [hf]
            refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
              ?_)
            · rw [norm_sub_rev]; exact h2
            · rw [norm_rotq]
            · rw [norm_rotq]
              have : y.2.1 - y.1 = (y.2.1 - x.1) + (x.1 - c) - (y.1 - c) := by abel
              rw [this]
              refine (norm_sub_le _ _).trans ?_
              linarith [norm_add_le (y.2.1 - x.1) (x.1 - c)]
          have b5 : t.1 = (subst c x y t).1 - f := by simp [subst, hf]
          rw [b5, hR]
          exact (norm_sub_le _ _).trans (add_le_add b2 b4)
        have b6 : ‖t‖ ≤ R := by
          rw [Prod.norm_def]
          refine max_le b3 (b1.trans ?_)
          rw [hR]; linarith [norm_nonneg (x.1 - c)]
        linarith
      rw [e1, e2, sub_zero, norm_zero]

lemma volume_snd_zero : (volume : Measure (E3 × ℍ)) {t | t.2 = 0} = 0 := by
  have : {t : E3 × ℍ | t.2 = 0} = univ ×ˢ {0} := by ext; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

lemma continuousAt_rotq_comp {X : Type*} [TopologicalSpace X] {f : X → ℍ} {g : X → E3} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x ≠ 0) :
    ContinuousAt (fun y => rotq (f y) (g y)) x :=
  ContinuousAt.comp (f := fun y => (f y, g y)) (g := fun z : ℍ × E3 => rotq z.1 z.2)
    (continuousAt_rotq h _) (hf.prodMk hg)

lemma continuousAt_qTo_inv {X : Type*} [TopologicalSpace X] {p : E3} (hp : ‖p‖ = 1) {g : X → E3}
    {x : X} (hg : ContinuousAt g x) (h : g x = p) :
    ContinuousAt (fun y => (qTo p (g y))⁻¹) x := by
  have h1 : ContinuousAt (fun p' => qTo p p') (g x) := by rw [h]; exact continuousAt_qTo hp
  have h2 : ContinuousAt (fun y => qTo p (g y)) x := ContinuousAt.comp (f := g) h1 hg
  refine h2.inv₀ ?_
  rw [h, qTo_self hp]; exact one_ne_zero

lemma continuousAt_subst (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) {t : E3 × ℍ} (ht : t.2 ≠ 0) :
    ContinuousAt (fun y : E3 × (E3 × E3) => subst c x y t) (c, x) := by
  obtain ⟨k, hk⟩ : ∃ k : E3 × (E3 × E3) → ℍ, k = fun y => (qTo x.2 y.2.2)⁻¹ := ⟨_, rfl⟩
  have hq : ContinuousAt k (c, x) := by
    rw [hk]
    exact continuousAt_qTo_inv hx (g := fun y : E3 × (E3 × E3) => y.2.2) (by fun_prop) rfl
  have hk1 : k (c, x) = 1 := by rw [hk]; simp only [qTo_self hx, inv_one]
  have g1 : ContinuousAt (fun y => t.2 * k y) (c, x) := continuousAt_const.mul hq
  have g2 := continuousAt_rotq_comp (g := fun y : E3 × (E3 × E3) => y.2.1 - y.1) g1
    (by fun_prop) (by rw [hk1, mul_one]; exact ht)
  have g3 : ContinuousAt (fun y : E3 × (E3 × E3) => c - y.1 + rotq t.2 (x.1 - c)) (c, x) := by
    fun_prop
  have g4 := ContinuousAt.prodMk ((continuousAt_const (y := t.1)).add (g3.sub g2)) g1
  have e : (fun y : E3 × (E3 × E3) => subst c x y t) = fun y =>
      (t.1 + (c - y.1 + rotq t.2 (x.1 - c) - rotq (t.2 * k y) (y.2.1 - y.1)), t.2 * k y) := by
    rw [hk]; rfl
  rw [e]
  exact g4

lemma subst_lim {W : E3 × ℍ → ℝ} (hW : Continuous W) (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) :
    ∀ᵐ t : E3 × ℍ, Tendsto (fun y => ‖W (subst c x y t) - W t‖) (𝓝 (c, x)) (𝓝 0) := by
  filter_upwards [show ∀ᵐ t : E3 × ℍ, t.2 ≠ 0 by
    rw [ae_iff]; simpa using volume_snd_zero] with t ht
  have e : subst c x (c, x) t = t := by simp [subst, qTo_self hx]
  have := ((hW.tendsto (subst c x (c, x) t)).comp (continuousAt_subst c hx ht).tendsto).sub_const
    (W t)
  rw [e, sub_self] at this
  simpa using this.norm

lemma measurable_comp_subst {W : E3 × ℍ → ℝ} (hW : Continuous W) {c : E3} {x : E3 × E3}
    {y : E3 × (E3 × E3)} (hx : ‖x.2‖ = 1) (hy : ‖y.2.2‖ = 1) (hxy : y.2.2 ≠ -x.2) :
    Measurable fun t => W (subst c x y t) := by
  have := hW.measurable.comp (measurePreserving_subst (c := c) hx hy hxy).measurable
  rw [Function.comp_def] at this
  exact this

lemma integrable_ballConst (R C : ℝ) : Integrable
    ((Metric.closedBall (0 : E3 × ℍ) R).indicator fun _ => C) (volume : Measure (E3 × ℍ)) := by
  refine IntegrableOn.integrable_indicator ?_ Metric.isClosed_closedBall.measurableSet
  exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne

lemma subst_L1 {W : E3 × ℍ → ℝ} (hW : Continuous W) (hWc : HasCompactSupport W)
    (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y : E3 × (E3 × E3) in 𝓝 (c, x), ‖y.2.2‖ = 1 → y.2.2 ≠ -x.2 ∧
      ∫⁻ t, ENNReal.ofReal ‖W (subst c x y t) - W t‖ ≤ ε := by
  obtain ⟨R, C, hb⟩ := subst_bound hW hWc c hx
  have h1 := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure (E3 × ℍ)))
    (l := 𝓝[{y : E3 × (E3 × E3) | ‖y.2.2‖ = 1}] (c, x))
    (F := fun y t => ENNReal.ofReal ‖W (subst c x y t) - W t‖) (f := fun _ => 0)
    (fun t => ENNReal.ofReal ((Metric.closedBall (0 : E3 × ℍ) R).indicator (fun _ => C) t))
    (by
      filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with y k1 k2
      exact ((measurable_comp_subst hW hx k2 (k1 k2).1).sub hW.measurable).norm.ennreal_ofReal)
    (by
      filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with y k1 k2
      exact Eventually.of_forall fun t => ENNReal.ofReal_le_ofReal ((k1 k2).2 t))
    ((integrable_ballConst R C).lintegral_lt_top.ne)
    (by
      filter_upwards [subst_lim hW c hx] with t ht
      have := ENNReal.tendsto_ofReal ht
      rw [ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds)
  rw [lintegral_zero] at h1
  have h2 := eventually_nhdsWithin_iff.1 (h1.eventually (ge_mem_nhds hε))
  filter_upwards [h2, hb] with y k1 k2 k3
  exact ⟨(k2 k3).1, k1 k3⟩

/-- (In the proof of Paper `lem:average`.) The law of a random motion
of `x` depends continuously on the centre and on `x`, in total variation. -/
lemma smLaw_near {W : E3 × ℍ → ℝ} (hW : Continuous W) (hWc : HasCompactSupport W)
    (c : E3) {x : E3 × E3} (hx : ‖x.2‖ = 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (c, x), ‖y.2.2‖ = 1 → ∀ S, MeasurableSet S →
      smLaw W c x S ≤ smLaw W y.1 y.2 S + ε ∧ smLaw W y.1 y.2 S ≤ smLaw W c x S + ε := by
  filter_upwards [subst_L1 hW hWc c hx hε] with y hy' hy S hS
  obtain ⟨k2, hd⟩ := hy' hy
  have hmp := measurePreserving_subst (c := c) hx hy k2
  have hA := measurableSet_move c x hS
  have hA' := measurableSet_move y.1 y.2 hS
  have hWm : Measurable fun t => ENNReal.ofReal (W t) := hW.measurable.ennreal_ofReal
  have h0 := volume_snd_zero
  have e1 : smLaw W y.1 y.2 S = ∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal (W (subst c x y t)) := by
    rw [smLaw, ← hmp.setLIntegral_comp_preimage hA' hWm]
    refine setLIntegral_congr (ae_eq_set.2 ⟨measure_mono_null (fun t ht => ?_) h0,
      measure_mono_null (fun t ht => ?_) h0⟩)
    · by_contra hne
      refine ht.2 ?_
      have := ht.1
      simp only [mem_preimage, mem_ofPred_eq, move_subst hx hy k2 hne] at this
      exact this
    · by_contra hne
      refine ht.2 ?_
      simp only [mem_preimage, mem_ofPred_eq, move_subst hx hy k2 hne]
      exact ht.1
  have gen : ∀ f g : E3 × ℍ → ℝ, Measurable f → Measurable g →
      (∀ t, f t ≤ g t + ‖W (subst c x y t) - W t‖) →
      ∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal (f t) ≤
        (∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal (g t)) + ε := by
    intro f g hf hg hfg
    calc ∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal (f t)
        ≤ ∫⁻ t in {t | move c t x ∈ S}, (ENNReal.ofReal (g t) +
          ENNReal.ofReal ‖W (subst c x y t) - W t‖) :=
          lintegral_mono fun t => (ENNReal.ofReal_le_ofReal (hfg t)).trans ENNReal.ofReal_add_le
      _ = (∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal (g t)) +
          ∫⁻ t in {t | move c t x ∈ S}, ENNReal.ofReal ‖W (subst c x y t) - W t‖ :=
          lintegral_add_left hg.ennreal_ofReal _
      _ ≤ _ := by gcongr; exact (setLIntegral_le_lintegral _ _).trans hd
  have a1 := hW.measurable
  have a2 := measurable_comp_subst (c := c) hW hx hy k2
  rw [e1, smLaw]
  refine ⟨gen _ _ a1 a2 fun t => ?_, gen _ _ a2 a1 fun t => ?_⟩
  · have := neg_abs_le (W (subst c x y t) - W t)
    rw [Real.norm_eq_abs]; linarith
  · have := le_abs_self (W (subst c x y t) - W t)
    rw [Real.norm_eq_abs]; linarith

end Billiard3D
