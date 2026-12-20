module

public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Billiard3D.Setting.Setting
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity

/-!
# Small rigid motions (Paper `app:E`, "Moved pieces" and "The average over the motions")

The pieces are moved by all the small rigid motions `x ↦ (q₀ + v + R_a(q - q₀), R_a p)`, where `v ∈ ℝ³` and
`R_a` is the rotation of the quaternion `a` near `1`. The paper uses `R ∈ SO(3)`, with the Haar measure; here
the rotations are parametrised by the quaternions, with the Lebesgue measure. The average over `(v,a)` of the
Dirac masses at the images of one single state is already absolutely continuous, and it depends
continuously on the state, in total variation, because the Lebesgue measure of `ℝ³ × ℍ` is invariant
under the substitutions `(v,a) ↦ (v + f(a), a s)`, `|s| = 1`.

* `rotq a`: the rotation of the quaternion `a`; `rotq_mul`, `exists_rotq_eq`.
* `move c t`: the motion of the states.
-/

@[expose] public section

open Set Filter Topology MeasureTheory RealInnerProductSpace
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

instance : MeasurableSpace ℍ := borel ℍ
instance : BorelSpace ℍ := ⟨rfl⟩

/-- The pure quaternion of a vector. -/
def qOf (x : E3) : ℍ := ⟨0, x 0, x 1, x 2⟩

/-- The vector part of a quaternion. -/
def qIm (a : ℍ) : E3 := !₂[a.imI, a.imJ, a.imK]

@[simp] lemma qIm_qOf (x : E3) : qIm (qOf x) = x := by
  ext i; fin_cases i <;> simp [qIm, qOf]

lemma qOf_qIm {a : ℍ} (h : a.re = 0) : qOf (qIm a) = a := by
  ext <;> simp [qIm, qOf, h]

lemma qOf_add (x y : E3) : qOf (x + y) = qOf x + qOf y := by ext <;> simp [qOf]
lemma qOf_smul (c : ℝ) (x : E3) : qOf (c • x) = c • qOf x := by ext <;> simp [qOf]
lemma qIm_add (x y : ℍ) : qIm (x + y) = qIm x + qIm y := by
  ext i; fin_cases i <;> simp [qIm]
lemma qIm_smul (c : ℝ) (x : ℍ) : qIm (c • x) = c • qIm x := by
  ext i; fin_cases i <;> simp [qIm]

lemma norm_qOf (x : E3) : ‖qOf x‖ = ‖x‖ := by
  have h : ‖qOf x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp [qOf]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma continuous_qOf : Continuous qOf := by
  have : Isometry qOf := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← norm_qOf (x - y), sub_eq_add_neg, sub_eq_add_neg, qOf_add,
      ← neg_one_smul ℝ y, qOf_smul, neg_one_smul]
  exact this.continuous

lemma continuous_qIm : Continuous qIm := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

lemma re_conj {a : ℍ} (ha : a ≠ 0) (b : ℍ) : (a * b * a⁻¹).re = b.re := by
  have h : ∀ x y : ℍ, (x * y).re = (y * x).re := fun x y => by
    simp only [Quaternion.re_mul]; ring
  rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

open scoped Classical in
/-- The rotation `x ↦ a x a⁻¹` of `ℝ³` (the identity for `a = 0`). -/
def rotq (a : ℍ) (x : E3) : E3 := if a = 0 then x else qIm (a * qOf x * a⁻¹)

lemma rotq_of_ne {a : ℍ} (ha : a ≠ 0) (x : E3) : qOf (rotq a x) = a * qOf x * a⁻¹ := by
  rw [rotq, ite_eq_right ha, qOf_qIm (by rw [re_conj ha]; rfl)]

lemma norm_rotq (a : ℍ) (x : E3) : ‖rotq a x‖ = ‖x‖ := by
  by_cases ha : a = 0
  · rw [rotq, ite_eq_left ha]
  · rw [← norm_qOf, rotq_of_ne ha, norm_mul, norm_mul, norm_inv, norm_qOf]
    have := norm_pos_iff.2 ha
    field_simp

lemma rotq_add (a : ℍ) (x y : E3) : rotq a (x + y) = rotq a x + rotq a y := by
  by_cases ha : a = 0
  · simp only [rotq, ite_eq_left ha]
  · simp only [rotq, ite_eq_right ha, qOf_add, mul_add, add_mul, qIm_add]

lemma rotq_smul (a : ℍ) (c : ℝ) (x : E3) : rotq a (c • x) = c • rotq a x := by
  by_cases ha : a = 0
  · simp only [rotq, ite_eq_left ha]
  · simp only [rotq, ite_eq_right ha, qOf_smul, mul_smul_comm, smul_mul_assoc, qIm_smul]

/-- `rotq a` as a linear isometry. -/
def rotL (a : ℍ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := rotq a, map_add' := rotq_add a, map_smul' := fun c x => rotq_smul a c x,
      norm_map' := norm_rotq a } rfl

@[simp] lemma rotL_apply (a : ℍ) (x : E3) : rotL a x = rotq a x := rfl

lemma rotq_mul {a s : ℍ} (ha : a ≠ 0) (hs : s ≠ 0) (x : E3) :
    rotq (a * s) x = rotq a (rotq s x) := by
  have h : qOf (rotq (a * s) x) = qOf (rotq a (rotq s x)) := by
    rw [rotq_of_ne (mul_ne_zero ha hs), rotq_of_ne ha, rotq_of_ne hs, mul_inv_rev]
    simp only [mul_assoc]
  rw [← qIm_qOf (rotq (a * s) x), h, qIm_qOf]

lemma rotq_one (x : E3) : rotq 1 x = x := by
  rw [rotq, ite_eq_right one_ne_zero, inv_one, mul_one, one_mul, qIm_qOf]

lemma continuousAt_rotq {a : ℍ} (ha : a ≠ 0) (x : E3) :
    ContinuousAt (fun z : ℍ × E3 => rotq z.1 z.2) (a, x) := by
  have h : (fun z : ℍ × E3 => rotq z.1 z.2) =ᶠ[𝓝 (a, x)]
      fun z => qIm (z.1 * qOf z.2 * z.1⁻¹) := by
    filter_upwards [(continuous_fst.tendsto (a, x)).eventually (isOpen_ne.mem_nhds ha)] with z hz
    rw [rotq, ite_eq_right hz]
  refine ContinuousAt.congr ?_ h.symm
  refine continuous_qIm.continuousAt.comp ((continuousAt_fst.mul
    (continuous_qOf.continuousAt.comp continuousAt_snd)).mul ?_)
  exact ContinuousAt.inv₀ continuousAt_fst ha

lemma measurable_qinv : Measurable fun a : ℍ => a⁻¹ := by
  have e : (fun a : ℍ => a⁻¹) = fun a => (Quaternion.normSq a)⁻¹ • star a := rfl
  rw [e]
  have h1 : Measurable fun a : ℍ => (Quaternion.normSq a)⁻¹ :=
    Quaternion.continuous_normSq.measurable.inv
  have h2 : Continuous fun z : ℝ × ℍ => z.1 • star z.2 :=
    continuous_fst.smul (continuous_star.comp continuous_snd)
  exact h2.measurable.comp (h1.prodMk measurable_id)

lemma measurable_rotq : Measurable fun z : ℍ × E3 => rotq z.1 z.2 := by
  have hS : MeasurableSet {z : ℍ × E3 | z.1 = 0} :=
    (isClosed_singleton (x := (0 : ℍ))).measurableSet.preimage measurable_fst
  have hm : Continuous fun z : ℍ × E3 × ℍ => qIm (z.1 * qOf z.2.1 * z.2.2) :=
    continuous_qIm.comp ((continuous_fst.mul (continuous_qOf.comp
      (continuous_fst.comp continuous_snd))).mul (continuous_snd.comp continuous_snd))
  have h1 : Measurable fun z : ℍ × E3 => (z.1, z.2, z.1⁻¹) :=
    measurable_fst.prodMk (measurable_snd.prodMk (measurable_qinv.comp measurable_fst))
  have h2 := hm.measurable.comp h1
  rw [Function.comp_def] at h2
  exact Measurable.ite hS measurable_snd h2

lemma measurable_rotq_left (x : E3) : Measurable fun a : ℍ => rotq a x := by
  have h : Measurable fun a : ℍ => ((a, x) : ℍ × E3) := measurable_id.prodMk measurable_const
  have := measurable_rotq.comp h
  rw [Function.comp_def] at this
  exact this

/-- The quaternion that carries the unit vector `p` to the unit vector `p'`, if `p' ≠ - p`. -/
def qTo (p p' : E3) : ℍ := (‖1 - qOf p' * qOf p‖⁻¹ : ℝ) • (1 - qOf p' * qOf p)

lemma qOf_sq {p : E3} (hp : ‖p‖ = 1) : qOf p * qOf p = -1 := by
  have h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq p
    rw [hp, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  ext <;> simp [qOf] <;> linarith

lemma qTo_aux {p p' : E3} (hp : ‖p‖ = 1) (_hp' : ‖p'‖ = 1) (h : p' ≠ -p) :
    1 - qOf p' * qOf p ≠ 0 := by
  intro h0
  have h1 : qOf p' * qOf p = 1 := (sub_eq_zero.1 h0).symm
  have h2 : qOf p' * (qOf p * qOf p) = qOf p := by rw [← mul_assoc, h1, one_mul]
  rw [qOf_sq hp, mul_neg, mul_one] at h2
  refine h ?_
  rw [← qIm_qOf p', ← qIm_qOf (-p), ← neg_one_smul ℝ p, qOf_smul, neg_one_smul, ← h2, neg_neg]

lemma norm_qTo {p p' : E3} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (h : p' ≠ -p) : ‖qTo p p'‖ = 1 := by
  have := norm_pos_iff.2 (qTo_aux hp hp' h)
  rw [qTo, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

lemma rotq_qTo {p p' : E3} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (h : p' ≠ -p) :
    rotq (qTo p p') p = p' := by
  have h0 := qTo_aux hp hp' h
  have hn : qTo p p' ≠ 0 := norm_pos_iff.1 (by rw [norm_qTo hp hp' h]; exact one_pos)
  have key : (1 - qOf p' * qOf p) * qOf p = qOf p' * (1 - qOf p' * qOf p) := by
    rw [sub_mul, one_mul, mul_assoc, qOf_sq hp, mul_sub, mul_one, ← mul_assoc, qOf_sq hp']
    simp only [mul_neg, mul_one, neg_mul, one_mul, sub_neg_eq_add]
    rw [add_comm]
  have k2 : qTo p p' * qOf p = qOf p' * qTo p p' := by
    rw [qTo, smul_mul_assoc, key, mul_smul_comm]
  rw [← qIm_qOf (rotq _ _), rotq_of_ne hn, k2, mul_assoc, mul_inv_cancel₀ hn, mul_one, qIm_qOf]

lemma qTo_self {p : E3} (hp : ‖p‖ = 1) : qTo p p = 1 := by
  have e : (1 : ℍ) - qOf p * qOf p = (2 : ℝ) • (1 : ℍ) := by
    rw [qOf_sq hp, sub_neg_eq_add, two_smul]
  rw [qTo, e, norm_smul, norm_one, smul_smul]
  norm_num

lemma continuousAt_qTo {p : E3} (hp : ‖p‖ = 1) :
    ContinuousAt (fun p' : E3 => qTo p p') p := by
  have h1 : Continuous fun p' : E3 => (1 : ℍ) - qOf p' * qOf p :=
    continuous_const.sub (continuous_qOf.mul continuous_const)
  refine ContinuousAt.smul (ContinuousAt.inv₀ h1.norm.continuousAt ?_) h1.continuousAt
  refine (norm_pos_iff.2 (qTo_aux hp hp ?_)).ne'
  intro h
  have : p = 0 := by
    have : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    simpa using this
  rw [this, norm_zero] at hp
  exact zero_ne_one hp

/-! ## The motions of the states -/

/-- The motion `(q,p) ↦ (c + v + R_a(q-c), R_a p)`, `t = (v,a)`. -/
def move (c : E3) (t : E3 × ℍ) (x : E3 × E3) : E3 × E3 :=
  (c + t.1 + rotq t.2 (x.1 - c), rotq t.2 x.2)

lemma measurable_move : Measurable fun z : (E3 × ℍ) × (E3 × (E3 × E3)) =>
    move z.2.1 z.1 z.2.2 := by
  have h1 : Measurable fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => rotq z.1.2 (z.2.2.1 - z.2.1) :=
    measurable_rotq.comp (f := fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => (z.1.2, z.2.2.1 - z.2.1))
      (by fun_prop)
  have h2 : Measurable fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => rotq z.1.2 z.2.2.2 :=
    measurable_rotq.comp (f := fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => (z.1.2, z.2.2.2))
      (by fun_prop)
  exact Measurable.prodMk (by fun_prop) h2

lemma measurable_move_left (c : E3) (x : E3 × E3) : Measurable fun t : E3 × ℍ => move c t x := by
  have h : Measurable fun t : E3 × ℍ => ((t, c, x) : (E3 × ℍ) × (E3 × (E3 × E3))) :=
    measurable_id.prodMk measurable_const
  have := measurable_move.comp h
  rw [Function.comp_def] at this
  exact this

lemma move_zero_one (c : E3) (x : E3 × E3) : move c (0, 1) x = x := by
  simp [move, rotq_one]

lemma continuousAt_move {t : E3 × ℍ} (ht : t.2 ≠ 0) (c : E3) (x : E3 × E3) :
    ContinuousAt (fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => move z.2.1 z.1 z.2.2) (t, c, x) := by
  have h1 : ContinuousAt (fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => rotq z.1.2 (z.2.2.1 - z.2.1))
      (t, c, x) :=
    ContinuousAt.comp (f := fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => (z.1.2, z.2.2.1 - z.2.1))
      (g := fun z : ℍ × E3 => rotq z.1 z.2) (continuousAt_rotq ht _) (by fun_prop)
  have h2 : ContinuousAt (fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => rotq z.1.2 z.2.2.2) (t, c, x) :=
    ContinuousAt.comp (f := fun z : (E3 × ℍ) × (E3 × (E3 × E3)) => (z.1.2, z.2.2.2))
      (g := fun z : ℍ × E3 => rotq z.1 z.2) (continuousAt_rotq ht _) (by fun_prop)
  exact ContinuousAt.prodMk (ContinuousAt.add (by fun_prop) h1) h2

end Billiard3D
