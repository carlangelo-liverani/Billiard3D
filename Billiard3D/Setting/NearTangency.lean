module

public import Billiard3D.Setting.SingularSets

/-!
# Near tangencies (Paper `lem:near-tangency`)

The proof moves the point inside `Σ_♭` along a path, and uses that the obstacle of the next
collision is constant along a path that does not meet `𝔖_{-1}` (`Table.obstacle_const_path`, from
Paper `lem:sing` (first statement)). Two paths are needed.

* `cap_path`: two points of `Σ_♭` at distance `a` (small) are joined in `Σ_♭` by a path of points at
  distance at most `C a` from them.
* `turn_path`: let the next collision be with the obstacle `O`, with `cos φ < c`. Rotate rigidly the
  state about the centre of the obstacle of the *last* contact, in the plane of `p` and
  `e = q_⊥/‖q_⊥‖` (`q_⊥` as in Paper `eq:hdef`, with the origin at the centre of `O`), from `p` towards
  `e`. This keeps the state in `Σ_♭` (the angle between the velocity and the normal at the last
  contact does not change), and after an angle `≤ C c²` the line does not enter `O`. If one only
  turned `p`, with the point of the last contact fixed, the velocity could enter the obstacle of the
  last contact.

Moreover `𝔖_{-1}` is not empty (`Table.sing_neg_one_nonempty`), so, modulo `ℤ³`, all the points of
`Σ_♭` are at a bounded distance from it, and the statement is empty if `a + c²` is not small.
-/

@[expose] public section

open Metric RealInnerProductSpace Filter Topology
open scoped Classical

noncomputable section

namespace Billiard3D

/-! ## Two paths, in a Euclidean space -/

section Paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalising a vector close to a vector of norm `ρ`. -/
lemma norm_normalize_sub_le {v w : E} {ρ : ℝ} (hv : ‖v‖ = ρ) (hw : 0 < ‖w‖) :
    ‖(ρ / ‖w‖) • w - v‖ ≤ 2 * ‖w - v‖ := by
  have e : (ρ / ‖w‖) • w - v = ((ρ - ‖w‖) / ‖w‖) • w + (w - v) := by
    rw [sub_div, div_self hw.ne']; module
  have h1 : ‖((ρ - ‖w‖) / ‖w‖) • w‖ = |ρ - ‖w‖| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_mul_cancel₀ _ hw.ne']
  have h2 : |ρ - ‖w‖| ≤ ‖w - v‖ := by
    rw [← hv, abs_sub_comm]; exact abs_norm_sub_norm_le w v
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h1]; linarith

lemma norm_normalize {w : E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : 0 < ‖w‖) : ‖(ρ / ‖w‖) • w‖ = ρ := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hw, abs_of_nonneg hρ,
    div_mul_cancel₀ _ hw.ne']

/-- Two nearby pairs `(u,p)`, `(u',p')` with `‖u‖ = r`, `‖p‖ = 1`, `⟪p,u⟫ ≥ 0` are joined by a path of
such pairs that stays close to `(u,p)`. -/
lemma cap_path {r a : ℝ} {u u' p p' : E} (hr : 0 < r) (hu : ‖u‖ = r) (hu' : ‖u'‖ = r)
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (h : 0 ≤ ⟪p, u⟫) (h' : 0 ≤ ⟪p', u'⟫)
    (huu : ‖u' - u‖ ≤ r / 2) (hpp : ‖p' - p‖ ≤ a) (ha : a ≤ 1 / 2) :
    ∃ U P : ℝ → E, ContinuousOn U (Set.Icc 0 1) ∧ ContinuousOn P (Set.Icc 0 1) ∧
      U 0 = u ∧ P 0 = p ∧ U 1 = u' ∧ P 1 = p' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖U t‖ = r ∧ ‖P t‖ = 1 ∧ 0 ≤ ⟪P t, U t⟫ ∧
        ‖U t - u‖ ≤ 2 * ‖u' - u‖ ∧ ‖P t - p‖ ≤ 3 * a := by
  obtain ⟨K, hK⟩ : ∃ K, K = ‖p' - p‖ * ‖u' - u‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hpp
  obtain ⟨V, hV⟩ : ∃ V : ℝ → E, V = fun t => u + t • (u' - u) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t => 4 * (t * (1 - t)) * (K / r ^ 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → E, W = fun t => p + t • (p' - p) + m t • V t := ⟨_, rfl⟩
  have cV : Continuous V := by rw [hV]; fun_prop
  have cm : Continuous m := by rw [hm]; fun_prop
  have cW : Continuous W := by rw [hW]; fun_prop
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, r / 2 ≤ ‖V t‖ ∧ ‖V t - u‖ ≤ ‖u' - u‖ ∧
      1 / 4 ≤ ‖W t‖ ∧ ‖W t - p‖ ≤ 3 / 2 * a ∧ 0 ≤ ⟪W t, V t⟫ := by
    rintro t ⟨t0, t1⟩
    have k1 : ‖V t - u‖ ≤ ‖u' - u‖ := by
      rw [hV]; simp only [add_sub_cancel_left]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t0]
      exact mul_le_of_le_one_left (norm_nonneg _) t1
    have k2 : r / 2 ≤ ‖V t‖ := by
      have := norm_sub_norm_le u (V t)
      rw [norm_sub_rev, hu] at this
      linarith
    have k3 : ‖V t‖ ≤ r := by
      have e : V t = (1 - t) • u + t • u' := by rw [hV]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hu, hu', Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg t0,
        abs_of_nonneg (by linarith)]
      linarith
    have hKr : 0 ≤ K / r ^ 2 := by positivity
    have k4 : 0 ≤ m t := by
      rw [hm]
      have : 0 ≤ t * (1 - t) := mul_nonneg t0 (by linarith)
      positivity
    have k5 : m t ≤ K / r ^ 2 := by
      rw [hm]
      refine mul_le_of_le_one_left hKr ?_
      nlinarith [sq_nonneg (2 * t - 1)]
    have k6 : K / r ^ 2 * r ≤ a / 2 := by
      have e : K / r ^ 2 * r = K / r := by field_simp
      rw [e, div_le_iff₀ hr, hK]
      calc ‖p' - p‖ * ‖u' - u‖ ≤ a * (r / 2) :=
            mul_le_mul hpp huu (norm_nonneg _) ha0
        _ = a / 2 * r := by ring
    have k7 : ‖W t - p‖ ≤ 3 / 2 * a := by
      have e : W t - p = t • (p' - p) + m t • V t := by rw [hW]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg t0,
        abs_of_nonneg k4]
      have h1 : t * ‖p' - p‖ ≤ a := (mul_le_of_le_one_left (norm_nonneg _) t1).trans hpp
      have h2 : m t * ‖V t‖ ≤ K / r ^ 2 * r := mul_le_mul k5 k3 (norm_nonneg _) hKr
      linarith
    refine ⟨k2, k1, ?_, k7, ?_⟩
    · have := norm_sub_norm_le p (W t)
      rw [norm_sub_rev, hp] at this
      linarith
    · have e1 : ⟪p + t • (p' - p), V t⟫ =
          (1 - t) * ⟪p, u⟫ + t * ⟪p', u'⟫ - t * (1 - t) * ⟪p' - p, u' - u⟫ := by
        rw [hV]
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have e2 : ⟪W t, V t⟫ = ⟪p + t • (p' - p), V t⟫ + m t * ‖V t‖ ^ 2 := by
        rw [hW]
        simp only [inner_add_left _ (m t • V t), real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h1 := real_inner_le_norm (p' - p) (u' - u)
      rw [← hK] at h1
      have h2 : t * (1 - t) * K ≤ m t * ‖V t‖ ^ 2 := by
        have h3 : (r / 2) ^ 2 ≤ ‖V t‖ ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
        have h4 : m t * (r / 2) ^ 2 = t * (1 - t) * K := by rw [hm]; field_simp; ring
        rw [← h4]
        exact mul_le_mul_of_nonneg_left h3 k4
      have h5 : 0 ≤ t * (1 - t) := mul_nonneg t0 (by linarith)
      rw [e2, e1]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) h, mul_nonneg t0 h',
        mul_le_mul_of_nonneg_left h1 h5]
  refine ⟨fun t => (r / ‖V t‖) • V t, fun t => (1 / ‖W t‖) • W t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_const.div cV.norm.continuousOn fun t ht =>
      (by linarith [(key t ht).1] : (0 : ℝ) < ‖V t‖).ne').smul cV.continuousOn
  · exact (continuousOn_const.div cW.norm.continuousOn fun t ht =>
      (by linarith [(key t ht).2.2.1] : (0 : ℝ) < ‖W t‖).ne').smul cW.continuousOn
  · have e : V 0 = u := by rw [hV]; simp
    simp only [e, hu, div_self hr.ne', one_smul]
  · have e : W 0 = p := by rw [hW, hm]; simp
    simp only [e, hp, div_one, one_smul]
  · have e : V 1 = u' := by rw [hV]; simp
    simp only [e, hu', div_self hr.ne', one_smul]
  · have e : W 1 = p' := by rw [hW, hm]; simp
    simp only [e, hp', div_one, one_smul]
  · intro t ht
    obtain ⟨k1, k2, k3, k4, k5⟩ := key t ht
    have hV0 : 0 < ‖V t‖ := by linarith
    have hW0 : 0 < ‖W t‖ := by linarith
    refine ⟨norm_normalize hr.le hV0, norm_normalize zero_le_one hW0, ?_, ?_, ?_⟩
    · rw [real_inner_smul_left, real_inner_smul_right]
      positivity
    · exact (norm_normalize_sub_le hu hV0).trans (by linarith)
    · exact (norm_normalize_sub_le hp hW0).trans (by linarith)

/-- The rotation in the plane of the orthonormal vectors `p`, `e`, from `p` towards `e`, by the angle
of cosine `C` and sine `S`. -/
def rotPE (p e : E) (C S : ℝ) (v : E) : E :=
  v + ((C - 1) * ⟪v, p⟫ - S * ⟪v, e⟫) • p + ((C - 1) * ⟪v, e⟫ + S * ⟪v, p⟫) • e

section Rot

variable {p e : E} (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hep : ⟪e, p⟫ = 0)
include hp he hep

lemma inner_rotPE {C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1) (v w : E) :
    ⟪rotPE p e C S v, rotPE p e C S w⟫ = ⟪v, w⟫ := by
  have h1 : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have h2 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h3 : ⟪p, e⟫ = 0 := by rw [real_inner_comm]; exact hep
  simp only [rotPE, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, h3, hep, real_inner_comm w p, real_inner_comm w e]
  linear_combination (⟪v, p⟫ * ⟪w, p⟫ + ⟪v, e⟫ * ⟪w, e⟫) * hCS

lemma norm_rotPE {C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1) (v : E) : ‖rotPE p e C S v‖ = ‖v‖ := by
  have h := inner_rotPE hp he hep hCS v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

omit hep in
lemma norm_rotPE_sub_le {C S : ℝ} (hS : 0 ≤ S) (hC1 : C ≤ 1) (hC : 1 - C ≤ S) (v : E) :
    ‖rotPE p e C S v - v‖ ≤ 4 * S * ‖v‖ := by
  have ha : |⟪v, p⟫| ≤ ‖v‖ := by simpa [hp] using abs_real_inner_le_norm v p
  have hb : |⟪v, e⟫| ≤ ‖v‖ := by simpa [he] using abs_real_inner_le_norm v e
  have hC' : |C - 1| ≤ S := by rw [abs_le]; constructor <;> linarith
  have k : ∀ x y : ℝ, |x| ≤ ‖v‖ → |y| ≤ ‖v‖ → |(C - 1) * x| + |S * y| ≤ 2 * S * ‖v‖ := by
    intro x y hx hy
    rw [abs_mul, abs_mul, abs_of_nonneg hS]
    have h1 := mul_le_mul hC' hx (abs_nonneg _) hS
    have h2 := mul_le_mul_of_nonneg_left hy hS
    linarith
  have e1 : rotPE p e C S v - v =
      ((C - 1) * ⟪v, p⟫ - S * ⟪v, e⟫) • p + ((C - 1) * ⟪v, e⟫ + S * ⟪v, p⟫) • e := by
    rw [rotPE]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hp, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [(abs_sub ((C - 1) * ⟪v, p⟫) (S * ⟪v, e⟫)).trans (k _ _ ha hb),
    (abs_add_le ((C - 1) * ⟪v, e⟫) (S * ⟪v, p⟫)).trans (k _ _ hb ha)]

end Rot

/-- The impact parameter after the rotation. The state is `(b + u, p)`, `b` is the centre of the
rotation, `o` the centre of the sphere of radius `R`; `S` is the sine of the angle. -/
lemma turn_tanH {b o u p e : E} {R C S s r : ℝ} (hR : 0 < R) (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hep : ⟪e, p⟫ = 0) (hCS : C ^ 2 + S ^ 2 = 1) (hS : 0 ≤ S) (hC0 : 0 ≤ C) (hu : ‖u‖ = r)
    (hd : ⟪b + u - o, e⟫ = ‖tanPerp o (b + u, p)‖) (hdR : ‖tanPerp o (b + u, p)‖ ≤ R)
    (hout : 0 ≤ ⟪p, u⟫) (hs : s ≤ -tanS o (b + u, p))
    (hmain : R - ‖tanPerp o (b + u, p)‖ + (r + R) * S ^ 2 ≤ s * S) :
    0 ≤ tanH o R (b + rotPE p e C S u, rotPE p e C S p) := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hpe : ⟪p, e⟫ = 0 := by rw [real_inner_comm]; exact hep
  obtain ⟨d, hdd⟩ : ∃ d, d = ‖tanPerp o (b + u, p)‖ := ⟨_, rfl⟩
  rw [← hdd] at hd hdR hmain
  have hd0 : 0 ≤ d := hdd ▸ norm_nonneg _
  -- `α = ⟪o - b, p⟫`, `β = ⟪o - b, e⟫`
  have hα : s ≤ ⟪o - b, p⟫ := by
    have e1 : tanS o (b + u, p) = ⟪p, u⟫ - ⟪o - b, p⟫ := by
      have : b + u - o = u - (o - b) := by abel
      rw [tanS, this, inner_sub_left, real_inner_comm]
    linarith
  have hβ : ⟪o - b, e⟫ = ⟪u, e⟫ - d := by
    have : b + u - o = u - (o - b) := by abel
    rw [this, inner_sub_left] at hd
    linarith
  have hβ' : -(r + R) ≤ ⟪o - b, e⟫ := by
    have h1 : |⟪u, e⟫| ≤ r := by simpa [he, hu] using abs_real_inner_le_norm u e
    rw [hβ]; linarith [(abs_le.1 h1).1]
  have hre : rotPE p e C S e = C • e - S • p := by
    rw [rotPE, hep, hee]; module
  have h1 : ⟪tanPerp o (b + rotPE p e C S u, rotPE p e C S p), rotPE p e C S e⟫ =
      d + (1 - C) * ⟪o - b, e⟫ + S * ⟪o - b, p⟫ := by
    rw [inner_tanPerp (by rw [inner_rotPE hp he hep hCS]; exact hep)]
    have e1 : b + rotPE p e C S u - o = rotPE p e C S u - (o - b) := by abel
    simp only [e1]
    rw [inner_sub_left, inner_rotPE hp he hep hCS, hre, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right]
    linarith
  have h2 := real_inner_le_norm (tanPerp o (b + rotPE p e C S u, rotPE p e C S p))
    (rotPE p e C S e)
  rw [h1, norm_rotPE hp he hep hCS, he, mul_one] at h2
  have hC1 : C ≤ 1 := by nlinarith
  have hCS' : 1 - C ≤ S ^ 2 := by nlinarith
  have hr : 0 ≤ r := hu ▸ norm_nonneg _
  have h3 : -((r + R) * S ^ 2) ≤ (1 - C) * ⟪o - b, e⟫ := by
    have k1 := mul_le_mul_of_nonneg_left hβ' (by linarith : 0 ≤ 1 - C)
    have k2 := mul_le_mul_of_nonneg_left hCS' (by linarith : 0 ≤ r + R)
    linarith
  have h4 := mul_le_mul_of_nonneg_left hα hS
  have h5 : R ≤ ‖tanPerp o (b + rotPE p e C S u, rotPE p e C S p)‖ := by linarith
  rw [tanH]
  nlinarith

/-- Let the line of the state `(b + u, p)` be almost tangent to the sphere `S(o,R)`, which lies ahead.
The state can be moved by `O(c²)`, with `‖u‖` and `⟪p,u⟫` constant, until the line does not enter
the sphere. -/
lemma turn_path {b o u p : E} {R s r c σ : ℝ} (hR : 0 < R) (hp : ‖p‖ = 1) (hu : ‖u‖ = r)
    (hs0 : 0 < s) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h1 : -(R * c) ^ 2 ≤ tanH o R (b + u, p)) (h2 : tanH o R (b + u, p) ≤ 0)
    (hout : 0 ≤ ⟪p, u⟫) (hs : s ≤ -tanS o (b + u, p)) (hσ : σ = 2 * R * c ^ 2 / s)
    (hσ1 : σ ≤ 1) (hσ2 : (r + R) * σ ≤ s / 2) :
    ∃ U P : ℝ → E, Continuous U ∧ Continuous P ∧ U 0 = u ∧ P 0 = p ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖U t‖ = r ∧ ‖P t‖ = 1 ∧ 0 ≤ ⟪P t, U t⟫ ∧
        ‖U t - u‖ ≤ 4 * σ * r ∧ ‖P t - p‖ ≤ 4 * σ) ∧
      0 ≤ tanH o R (b + U 1, P 1) := by
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hr : 0 ≤ r := hu ▸ norm_nonneg _
  obtain ⟨d, hdd⟩ : ∃ d, d = ‖tanPerp o (b + u, p)‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hdd ▸ norm_nonneg _
  rw [tanH, ← hdd] at h1 h2
  have hdR : d ≤ R := by nlinarith
  have hdc : R - R * c ^ 2 ≤ d := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have h3 : R ^ 2 * (1 - c ^ 2) ^ 2 ≤ R ^ 2 * (1 - c ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [sq_nonneg c]
    refine le_of_sq_le_sq ?_ hd0
    have e1 : (R - R * c ^ 2) ^ 2 = R ^ 2 * (1 - c ^ 2) ^ 2 := by ring
    rw [e1]
    nlinarith
  have hdpos : 0 < d := by
    have : 0 < R * (1 - c ^ 2) := mul_pos hR (by nlinarith)
    linarith
  obtain ⟨e, hedef⟩ : ∃ e, e = d⁻¹ • tanPerp o (b + u, p) := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, ← hdd, Real.norm_eq_abs, abs_inv, abs_of_pos hdpos,
      inv_mul_cancel₀ hdpos.ne']
  have hep : ⟪e, p⟫ = 0 := by
    rw [hedef, real_inner_smul_left, tanPerp, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hp, tanS]
    ring
  have hd' : ⟪b + u - o, e⟫ = ‖tanPerp o (b + u, p)‖ := by
    have := inner_tanPerp (c := o) (y := (b + u, p)) (v := e) hep
    rw [← this, hedef, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hdd]
    field_simp
  have hCS : ∀ t ∈ Set.Icc (0 : ℝ) 1, √(1 - (t * σ) ^ 2) ^ 2 + (t * σ) ^ 2 = 1 := by
    rintro t ⟨t0, t1⟩
    have h3 : t * σ ≤ 1 := by nlinarith
    have h4 : 0 ≤ t * σ := by positivity
    rw [Real.sq_sqrt (by nlinarith)]; ring
  refine ⟨fun t => rotPE p e √(1 - (t * σ) ^ 2) (t * σ) u,
    fun t => rotPE p e √(1 - (t * σ) ^ 2) (t * σ) p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rotPE; fun_prop
  · unfold rotPE; fun_prop
  · simp [rotPE]
  · simp [rotPE]
  · intro t ht
    have h3 := hCS t ht
    obtain ⟨t0, t1⟩ := ht
    have hS0 : 0 ≤ t * σ := by positivity
    have hSσ : t * σ ≤ σ := mul_le_of_le_one_left hσ0 t1
    have hC0 := Real.sqrt_nonneg (1 - (t * σ) ^ 2)
    have hC1 : √(1 - (t * σ) ^ 2) ≤ 1 := by nlinarith
    have hC2 : 1 - √(1 - (t * σ) ^ 2) ≤ t * σ := by nlinarith
    refine ⟨by rw [norm_rotPE hp he hep h3, hu], by rw [norm_rotPE hp he hep h3, hp],
      by rw [inner_rotPE hp he hep h3]; exact hout, ?_, ?_⟩
    · refine (norm_rotPE_sub_le hp he hS0 hC1 hC2 u).trans ?_
      rw [hu]; gcongr
    · refine (norm_rotPE_sub_le hp he hS0 hC1 hC2 p).trans ?_
      rw [hp, mul_one]; gcongr
  · have h3 := hCS 1 ⟨zero_le_one, le_rfl⟩
    refine turn_tanH hR hp he hep h3 (by linarith) (Real.sqrt_nonneg _) hu hd'
      (by rw [← hdd]; exact hdR) hout hs ?_
    rw [← hdd, one_mul]
    have h4 : s * σ = 2 * R * c ^ 2 := by rw [hσ]; field_simp
    have h5 := mul_le_mul_of_nonneg_right hσ2 hσ0
    nlinarith

end Paths

/-! ## The free flight does not change `h` -/

lemma tanS_flow0 {c : E3} {y : E3 × E3} (hp : ‖y.2‖ = 1) (t : ℝ) :
    tanS c (flow0 t y) = tanS c y + t := by
  have e : y.1 + t • y.2 - c = (y.1 - c) + t • y.2 := by abel
  simp only [tanS, flow0]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
  ring

lemma tanH_flow0 {c : E3} {r : ℝ} {y : E3 × E3} (hp : ‖y.2‖ = 1) (t : ℝ) :
    tanH c r (flow0 t y) = tanH c r y := by
  have e : tanPerp c (flow0 t y) = tanPerp c y := by
    rw [tanPerp, tanS_flow0 hp, tanPerp]
    simp only [flow0]
    module
  rw [tanH, e, tanH]

namespace Table

variable {T : Table} (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s)
  (hs : s < τmin)

include hT hg h0 hs

/-- `𝔖_{-1}` is the set of the points of `Σ_♭` with a tangential contact before the next
collision. -/
lemma mem_sing_neg_one {z : E3 × E3} : z ∈ T.Sing s (-1) ↔ z ∈ T.Sigma s ∧ ¬ T.NoTang z := by
  have h1 : z ∈ T.Reg s (-1) ↔ z ∈ T.Sigma s ∧ T.Fwd 1 z := mem_regF_iff hT hg h0 hs
  have h2 : T.Fwd 1 z ↔ T.NoTang z := by rw [fwd_succ]; simp [fwd_zero]
  rw [Sing, Set.mem_sdiff, h1, h2]
  tauto

/-- `𝔖_{-1}` is not empty: take a line tangent to an obstacle and follow it backward from the
tangency up to the first collision. -/
theorem sing_neg_one_nonempty : (T.Sing s (-1)).Nonempty := by
  obtain ⟨t, ht⟩ := hT 0 (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (interior_subset ht)
  have hr := T.radius_pos i
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : E3, e₁ = EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : E3, e₂ = EuclideanSpace.single 1 1 := ⟨_, rfl⟩
  have n1 : ‖e₁‖ = 1 := by rw [he₁]; simp
  have n2 : ‖e₂‖ = 1 := by rw [he₂]; simp
  have n12 : ⟪e₁, e₂⟫ = 0 := by
    rw [he₁, he₂, EuclideanSpace.inner_single_left]; simp
  obtain ⟨q, hq⟩ : ∃ q, q = T.ctr i 0 + T.radius i • e₂ := ⟨_, rfl⟩
  have hqc : q - T.ctr i 0 = T.radius i • e₂ := by rw [hq]; abel
  have hqn : ‖q - T.ctr i 0‖ = T.radius i := by
    rw [hqc, norm_smul, n2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hqt : ⟪e₁, q - T.ctr i 0⟫ = 0 := by rw [hqc, real_inner_smul_right, n12, mul_zero]
  -- the reversed state `x = (q, -e₁)`
  have hxM : (q, -e₁) ∈ T.M := ⟨by simpa using n1, i, 0, hqn, by
    simp only [inner_neg_left, hqt, neg_zero, le_refl]⟩
  have hxc := hasCol_M hT hxM
  have hτ := tau1_pos hxc
  obtain ⟨j, v, hcol⟩ := isCol_tau1 hxc
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = T.tau1 (q, -e₁) := ⟨_, rfl⟩
  rw [← hτd] at hcol hτ
  -- the state `y = (q - τ e₁, e₁)`
  have hyM : (q + τ • (-e₁), e₁) ∈ T.M := by
    refine ⟨n1, j, v, hcol.2.1, ?_⟩
    have := hcol.2.2
    simp only [inner_neg_left] at this
    show 0 ≤ ⟪e₁, q + τ • (-e₁) - T.ctr j v⟫
    linarith
  have hyc := hasCol_M hT hyM
  have hback : ∀ u : ℝ, q + τ • (-e₁) + u • e₁ = q + (τ - u) • (-e₁) := fun u => by module
  have hlt : τ < T.tau1 (q + τ • (-e₁), e₁) := by
    obtain ⟨j', v', hu0, hu1, hu2⟩ := isCol_tau1 hyc
    by_contra hle
    push Not at hle
    obtain ⟨u, hud⟩ : ∃ u, u = T.tau1 (q + τ • (-e₁), e₁) := ⟨_, rfl⟩
    rw [← hud] at hu0 hu1 hu2 hle
    simp only [hback] at hu1 hu2
    rcases hle.eq_or_lt with h | h
    · rw [h, sub_self, zero_smul, add_zero] at hu1 hu2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique hu1 hqn)
      exact hu2.ne hqt
    · have h3 := contact_tangent (x := (q, -e₁)) (u := τ - u) (M_subset_Omega hxM) (by linarith)
        (fun hb => absurd hb.2 (not_le.2 (by rw [← hτd]; linarith))) hu1
      simp only [inner_neg_left] at h3
      linarith
  refine ⟨flow0 s (q + τ • (-e₁), e₁), (mem_sing_neg_one hT hg h0 hs).2
    ⟨hg.flow0_mem_sigma hs hyM, ?_⟩⟩
  rw [hg.noTang_flow0 h0 hs hyM hyc]
  intro hn
  refine hn τ hτ hlt ⟨i, 0, ?_, ?_⟩
  · simp only [flow0, hback, sub_self, zero_smul, add_zero]; exact hqn
  · simp only [flow0, hback, sub_self, zero_smul, add_zero]; exact hqt

/-- Every point of `Σ_♭` is at distance at most `4` from `𝔖_{-1}` (modulo `ℤ³`). -/
lemma exists_sing_near {z : E3 × E3} (hz : z ∈ T.Sigma s) :
    ∃ w ∈ T.Sing s (-1), ‖z.1 - w.1‖ + ‖z.2 - w.2‖ ≤ 4 := by
  obtain ⟨w, hw⟩ := sing_neg_one_nonempty hT hg h0 hs
  obtain ⟨v, hv⟩ := exists_lattice_near (z.1 - w.1)
  refine ⟨tshift v w, sing_tshift hT hg h0 hs _ v w hw, ?_⟩
  have e : z.1 - (tshift v w).1 = z.1 - w.1 - lattice v := by simp only [tshift]; abel
  have h1 := norm_sub_le z.2 (tshift v w).2
  have h2 : ‖z.2‖ = 1 := (sigma_subset_Omega h0.le hz).2.1
  have h3 : ‖(tshift v w).2‖ = 1 := (sigma_subset_Omega h0.le hw.1).2.1
  rw [e]
  linarith

/-- Along a path in `Σ_♭` that does not meet `𝔖_{-1}`, the obstacle of the next collision does not
change. -/
theorem obstacle_const_path {γ : ℝ → E3 × E3} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ T.Sigma s)
    (hN : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ T.Sing s (-1)) (i : Fin T.k) (v : Fin 3 → ℤ) :
    T.IsCol (γ 0) i v (T.tau1 (γ 0)) ↔ T.IsCol (γ 1) i v (T.tau1 (γ 1)) := by
  refine isPreconnected_Icc.induction₂
    (fun a b => T.IsCol (γ a) i v (T.tau1 (γ a)) ↔ T.IsCol (γ b) i v (T.tau1 (γ b)))
    (fun t ht => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hR : γ t ∈ T.Reg s (-((1 : ℕ) : ℤ)) := by
    by_contra h
    exact hN t ht ⟨hS t ht, h⟩
  have h1 := ((singular_sets hT hg h0 hs).2.1 1 le_rfl).2 (γ t) hR
  have h2 : Tendsto γ (𝓝[Set.Icc 0 1] t) (𝓝[T.Sigma s] (γ t)) :=
    (hγ t ht).tendsto_nhdsWithin hS
  exact (h2.eventually h1).mono fun u hu => (hu 0 one_pos i v).symm

omit hT h0 in
/-- Points of `Σ_♭` near the obstacle `(j,w)` with centre `b`. -/
lemma sigma_of_base {j : Fin T.k} {w : Fin 3 → ℤ} {U P : E3} (hU : ‖U‖ = T.radius j)
    (hP : ‖P‖ = 1) (hUP : 0 ≤ ⟪P, U⟫) : flow0 s (T.ctr j w + U, P) ∈ T.Sigma s := by
  refine hg.flow0_mem_sigma hs ⟨hP, j, w, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hU
  · simp only [add_sub_cancel_left]; exact hUP

omit hT hg hs in
lemma dist_flow0_base (b U P V Q : E3) : ‖(flow0 s (b + U, P)).1 - (flow0 s (b + V, Q)).1‖ +
    ‖(flow0 s (b + U, P)).2 - (flow0 s (b + V, Q)).2‖ ≤ ‖U - V‖ + (1 + s) * ‖P - Q‖ := by
  have e : (flow0 s (b + U, P)).1 - (flow0 s (b + V, Q)).1 = (U - V) + s • (P - Q) := by
    simp only [flow0]; module
  have e' : (flow0 s (b + U, P)).2 - (flow0 s (b + V, Q)).2 = P - Q := rfl
  rw [e, e']
  have := norm_add_le (U - V) (s • (P - Q))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at this
  linarith

omit hT hg h0 hs in
lemma continuousOn_flow0_base {b : E3} {U P : ℝ → E3} (hU : ContinuousOn U (Set.Icc 0 1))
    (hP : ContinuousOn P (Set.Icc 0 1)) :
    ContinuousOn (fun t => flow0 s (b + U t, P t)) (Set.Icc 0 1) :=
  (continuous_flow0 s).comp_continuousOn ((continuousOn_const.add hU).prodMk hP)

/-- First path: if `𝔖_{-1}` is at distance more than `(5 + 5 s) a` from `z`, the points of `Σ_♭` within
`a` of `z` have the next collision with the obstacle of `z`. The bounds on `a` depend only on the
table. -/
lemma isCol_of_near {ρ a : ℝ} (hρ : ∀ i, ρ ≤ T.radius i) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (ha2 : (1 + s) * a ≤ τmin / 2) (ha3 : (1 + s) * a ≤ ρ / 2) {z z' : E3 × E3}
    (hz : z ∈ T.Sigma s) (hz' : z' ∈ T.Sigma s) (hq : ‖z'.1 - z.1‖ ≤ a) (hpz : ‖z'.2 - z.2‖ ≤ a)
    (hfar : ∀ w, ‖w.1 - z.1‖ + ‖w.2 - z.2‖ ≤ (5 + 5 * s) * a → w ∉ T.Sing s (-1))
    {i : Fin T.k} {v : Fin 3 → ℤ} (hcol : T.IsCol z i v (T.tau1 z)) :
    T.IsCol z' i v (T.tau1 z') := by
  have hτ0 : 0 < τmin := h0.trans hs
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
  obtain ⟨x', hx', rfl⟩ := hg.exists_base hs hz'
  have hpz' : ‖x'.2 - x.2‖ ≤ a := hpz
  have hxx : ‖x'.1 - x.1‖ ≤ (1 + s) * a := by
    have e : x'.1 - x.1 = ((flow0 s x').1 - (flow0 s x).1) - s • (x'.2 - x.2) := by
      simp only [flow0]; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    nlinarith [mul_le_mul_of_nonneg_left hpz' h0.le]
  obtain ⟨hp, j, w, hj, hjp⟩ := hx
  obtain ⟨hp', j', w', hj', hjp'⟩ := hx'
  -- the same last obstacle
  have hjj : (j, w) = (j', w') := by
    by_contra hne
    have h1 := hg.far hj hne
    have h2 : ‖x.1 - T.ctr j' w'‖ ≤ ‖x'.1 - x.1‖ + ‖x'.1 - T.ctr j' w'‖ := by
      have : x.1 - T.ctr j' w' = (x'.1 - T.ctr j' w') - (x'.1 - x.1) := by abel
      rw [this, add_comm]; exact norm_sub_le _ _
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjj
  have ex : x = (T.ctr j w + (x.1 - T.ctr j w), x.2) := Prod.ext (by simp) rfl
  have ex' : x' = (T.ctr j w + (x'.1 - T.ctr j w), x'.2) := Prod.ext (by simp) rfl
  have e6 : (x'.1 - T.ctr j w) - (x.1 - T.ctr j w) = x'.1 - x.1 := by abel
  obtain ⟨U, P, cU, cP, u0, p0, u1, p1, hUP⟩ := cap_path (T.radius_pos j) hj hj' hp hp' hjp hjp'
    (by rw [e6]; linarith [hρ j]) hpz' ha1
  have h1 := obstacle_const_path hT hg h0 hs (continuousOn_flow0_base (s := s) (b := T.ctr j w) cU cP)
    (fun t ht => sigma_of_base hg hs (hUP t ht).1 (hUP t ht).2.1 (hUP t ht).2.2.1)
    (fun t ht => hfar _ (by
      obtain ⟨-, -, -, k1, k2⟩ := hUP t ht
      have h3 := dist_flow0_base h0 (T.ctr j w) (U t) (P t) (x.1 - T.ctr j w) x.2
      rw [← ex] at h3
      refine h3.trans ?_
      rw [e6] at k1
      have h2 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 1 + s)
      linarith)) i v
  simp only [u0, p0, u1, p1, ← ex, ← ex'] at h1
  exact h1.1 hcol

omit hT hg h0 hs in
/-- The functions `h` and `⟪q,p⟫` at the last contact `x` of `z = Φ_s x`, if the next collision of `z`
has `cos φ < c`. -/
lemma tan_data {c : ℝ} {x : E3 × E3} (hp : ‖x.2‖ = 1) {i : Fin T.k} {v : Fin 3 → ℤ} {τ : ℝ}
    (hcol : T.IsCol (flow0 s x) i v τ)
    (hlt : -⟪(flow0 s x).2, (T.radius i)⁻¹ • ((flow0 s x).1 + τ • (flow0 s x).2 - T.ctr i v)⟫ < c) :
    -(T.radius i * c) ^ 2 ≤ tanH (T.ctr i v) (T.radius i) x ∧
      tanH (T.ctr i v) (T.radius i) x ≤ 0 ∧ s ≤ -tanS (T.ctr i v) x := by
  have hri := T.radius_pos i
  have hp1 : ‖(flow0 s x).2‖ = 1 := hp
  obtain ⟨k, hk⟩ : ∃ k, k = -⟪(flow0 s x).2, (hit hcol).normal⟫ := ⟨_, rfl⟩
  have hh : tanH (T.ctr i v) (T.radius i) x = -(T.radius i * k) ^ 2 := by
    rw [← tanH_flow0 hp s, (hit hcol).tanH_eq hri hp1, hk]; ring
  have hk0 : 0 ≤ k := by linarith [(hit hcol).inner_normal_nonpos]
  have hkc : k < c := by rw [hk]; exact hlt
  have hkc' : (T.radius i * k) ^ 2 ≤ (T.radius i * c) ^ 2 := by gcongr
  refine ⟨by rw [hh]; linarith, by rw [hh]; linarith [sq_nonneg (T.radius i * k)], ?_⟩
  have h1 : 0 < tanTau (T.ctr i v) (T.radius i) (flow0 s x) := by
    rw [← ((hit hcol).tau_explicit hri hp1).2.1]; exact hcol.1
  rw [tanTau, tanS_flow0 hp] at h1
  have := mul_nonneg hri.le (tanCos_nonneg (c := T.ctr i v) (y := flow0 s x) hri)
  linarith

omit hT in
/-- Second path: if the next collision of `z'` has `cos φ < c`, a path in `Σ_♭` of points at distance at
most `C c²` from `z'` leads to a point whose line does not enter the obstacle of this collision. The
bounds on `c` depend only on the table. -/
lemma exists_turn {R c : ℝ} (hR : ∀ i, T.radius i ≤ R) (hR0 : 0 < R) (hc : 0 < c) (hc1 : c < 1)
    (hσ1 : 2 * R * c ^ 2 / s ≤ 1) (hσ2 : 2 * R * (2 * R * c ^ 2 / s) ≤ s / 2) {z' : E3 × E3}
    (hz' : z' ∈ T.Sigma s) {i : Fin T.k} {v : Fin 3 → ℤ} {τ : ℝ} (hcol : T.IsCol z' i v τ)
    (hlt : -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + τ • z'.2 - T.ctr i v)⟫ < c) :
    ∃ γ : ℝ → E3 × E3, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = z' ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ T.Sigma s ∧
        ‖(γ t).1 - z'.1‖ + ‖(γ t).2 - z'.2‖ ≤ 8 * R * (R + s + 1) / s * c ^ 2) ∧
      0 ≤ tanH (T.ctr i v) (T.radius i) (γ 1) := by
  obtain ⟨x', hx', rfl⟩ := hg.exists_base hs hz'
  obtain ⟨hp', j, w, hj', hjp'⟩ := hx'
  have ex' : x' = (T.ctr j w + (x'.1 - T.ctr j w), x'.2) := Prod.ext (by simp) rfl
  have hri := T.radius_pos i
  have hrj := T.radius_pos j
  obtain ⟨hh1, hh2, hτS⟩ := tan_data hp' hcol hlt
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * T.radius i * c ^ 2 / s := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσR : σ ≤ 2 * R * c ^ 2 / s := by rw [hσ]; gcongr; exact hR i
  have hσ3 : (T.radius j + T.radius i) * σ ≤ s / 2 :=
    (mul_le_mul (by linarith [hR i, hR j]) hσR hσ0 (by linarith)).trans hσ2
  rw [ex'] at hh1 hh2 hτS
  obtain ⟨U, P, cU, cP, u0, p0, hUP, hfin⟩ := turn_path hri hp' hj' h0 hc.le hc1 hh1 hh2 hjp' hτS hσ
    (hσR.trans hσ1) hσ3
  refine ⟨fun t => flow0 s (T.ctr j w + U t, P t),
    continuousOn_flow0_base cU.continuousOn cP.continuousOn, ?_, fun t ht => ?_, ?_⟩
  · simp only [u0, p0, ← ex']
  · obtain ⟨k1, k2, k3, k4, k5⟩ := hUP t ht
    refine ⟨sigma_of_base hg hs k1 k2 k3, ?_⟩
    have h2 := dist_flow0_base h0 (T.ctr j w) (U t) (P t) (x'.1 - T.ctr j w) x'.2
    rw [← ex'] at h2
    have h5 := mul_le_mul_of_nonneg_left k5 (by linarith : 0 ≤ 1 + s)
    have h6 : 4 * σ * (T.radius j + s + 1) ≤ 8 * R * (R + s + 1) / s * c ^ 2 := by
      have e : 8 * R * (R + s + 1) / s * c ^ 2 = 4 * (2 * R * c ^ 2 / s) * (R + s + 1) := by
        ring
      rw [e]
      gcongr
      exact hR j
    linarith
  · have hP1 : ‖P 1‖ = 1 := (hUP 1 ⟨zero_le_one, le_rfl⟩).2.1
    exact hfin.trans_eq (tanH_flow0 (y := (T.ctr j w + U 1, P 1)) hP1 s).symm

/-- If `𝔖_{-1}` is at distance more than `C c²` from `z'`, the next collision of `z'` has
`cos φ ≥ c`. -/
lemma cos_ge_of_far {R c : ℝ} (hR : ∀ i, T.radius i ≤ R) (hR0 : 0 < R) (hc : 0 < c) (hc1 : c < 1)
    (hσ1 : 2 * R * c ^ 2 / s ≤ 1) (hσ2 : 2 * R * (2 * R * c ^ 2 / s) ≤ s / 2) {z' : E3 × E3}
    (hz' : z' ∈ T.Sigma s)
    (hfar : ∀ w, ‖w.1 - z'.1‖ + ‖w.2 - z'.2‖ ≤ 8 * R * (R + s + 1) / s * c ^ 2 →
      w ∉ T.Sing s (-1))
    {i : Fin T.k} {v : Fin 3 → ℤ} (hcol' : T.IsCol z' i v (T.tau1 z')) :
    c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫ := by
  by_contra hlt
  obtain ⟨γ, cγ, γ0, hγ, hfin⟩ := exists_turn hg h0 hs hR hR0 hc hc1 hσ1 hσ2 hz' hcol' (not_le.1 hlt)
  have h1 := obstacle_const_path hT hg h0 hs cγ (fun t ht => (hγ t ht).1)
    (fun t ht => hfar _ (hγ t ht).2) i v
  rw [γ0] at h1
  have hcol1 := h1.1 hcol'
  have hri := T.radius_pos i
  have hP1 : ‖(γ 1).2‖ = 1 :=
    (sigma_subset_Omega h0.le (hγ 1 ⟨zero_le_one, le_rfl⟩).1).2.1
  have hneg : tanH (T.ctr i v) (T.radius i) (γ 1) < 0 := by
    refine ((hit hcol1).tangent_iff hri hP1).2.1 ?_
    rw [Hit.normal, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hri) hcol1.2.2
  linarith

/-- **Paper `lem:near-tangency`** For a table with finite horizon whose obstacles are at distance at
least `τmin` from each other, and `0 < s < τmin` (Paper: `s = s_♭ = τmin/4`), there is `C_h`, depending
only on the table (and on `s`), such that, for `a, c > 0`, if `z ∈ Σ_♭` is at distance at least
`C_h (a + c²)` from `𝔖_{-1}`, then the points `z'` of `Σ_♭` within `a` of `z` have their next
collision with the same obstacle as `z` and with `cos φ = -⟪p',n'⟫ ≥ c`.

The distances are taken in the periodic lift `ℝ³ × ℝ³`. The hypothesis is on
`‖q - q_w‖ + ‖p - p_w‖` and the conclusion on the `z'` with `‖q' - q‖ ≤ a`, `‖p' - p‖ ≤ a`: so the
statement holds, with the same `C_h`, for the Euclidean distance of `ℝ⁶`, for the maximum and for the
sum. Since `𝔖_{-1}` is invariant under `ℤ³`, the distance from `𝔖_{-1}` is the one in `𝕋³ × ℝ³`, and
"the same obstacle" is the same ball of the lift, for the representative of `z'` within `a`
of `z`. -/
theorem near_tangency : ∃ Ch > 0, ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma s,
    (∀ w ∈ T.Sing s (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
    ∃ i v, T.IsCol z i v (T.tau1 z) ∧
      ∀ z' ∈ T.Sigma s, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
        T.IsCol z' i v (T.tau1 z') ∧
        c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫ := by
  obtain ⟨R, hR⟩ := Finite.bddAbove_range T.radius
  have hR : ∀ i, T.radius i ≤ R := fun i => hR ⟨i, rfl⟩
  obtain ⟨ρ, hρ, hρi⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hR0 : 0 < R := by
    obtain ⟨_, hz, _⟩ := sing_neg_one_nonempty hT hg h0 hs
    obtain ⟨_, i, _⟩ := (hg.mem_sigma_iff hs).1 hz
    exact (T.radius_pos i).trans_le (hR i)
  have hτ0 : 0 < τmin := h0.trans hs
  -- the threshold
  obtain ⟨ε, hε, e1, e2, e3, e4, e5⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ ε ≤ τmin / (2 * (1 + s)) ∧
      ε ≤ ρ / (2 * (1 + s)) ∧ ε ≤ s / (2 * R) ∧ ε ≤ s ^ 2 / (8 * R ^ 2) := by
    refine ⟨min (1 / 2) (min (τmin / (2 * (1 + s))) (min (ρ / (2 * (1 + s)))
      (min (s / (2 * R)) (s ^ 2 / (8 * R ^ 2))))), by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [min_le_iff, le_refl, true_or, or_true]
  rw [le_div_iff₀ (by positivity)] at e2 e3 e4 e5
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 8 * R * (R + s + 1) / s := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨5 / ε + (5 + 5 * s) + C₂, by positivity, fun a c ha hc z hz hfar => ?_⟩
  -- `a + c²` is small, otherwise the hypothesis is empty
  have hsmall : a + c ^ 2 ≤ ε := by
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw, hwz⟩ := exists_sing_near hT hg h0 hs hz
    have h1 := hfar w hw
    have h2 : 5 ≤ 5 / ε * (a + c ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith
    have h3 : 0 ≤ (5 + 5 * s + C₂) * (a + c ^ 2) := by positivity
    nlinarith
  have hc2 : 0 < c ^ 2 := by positivity
  have haε : a ≤ ε := by linarith
  have hcε : c ^ 2 ≤ ε := by linarith
  have hc1 : c < 1 := by nlinarith
  have hfar' : ∀ w, ‖w.1 - z.1‖ + ‖w.2 - z.2‖ ≤ (5 + 5 * s) * a + C₂ * c ^ 2 →
      w ∉ T.Sing s (-1) := by
    intro w hw hwS
    have h1 := hfar w hwS
    rw [norm_sub_rev z.1, norm_sub_rev z.2] at h1
    have h2 : 0 < 5 / ε * (a + c ^ 2) := by positivity
    have h3 : 0 ≤ (5 + 5 * s) * c ^ 2 := by positivity
    have h4 : 0 ≤ C₂ * a := by positivity
    nlinarith
  obtain ⟨i, v, hcol⟩ := isCol_tau1 (hasCol_of_finiteHorizon hT (sigma_subset_Omega h0.le hz))
  refine ⟨i, v, hcol, fun z' hz' hq hpz => ?_⟩
  have h6 : 0 ≤ C₂ * c ^ 2 := by positivity
  have h7 : 0 ≤ s * a := by positivity
  have hcol' := isCol_of_near hT hg h0 hs (fun i => hρi i (Finset.mem_univ i)) ha (by linarith)
    (by nlinarith) (by nlinarith) hz hz' hq hpz (fun w hw => hfar' w (by linarith)) hcol
  refine ⟨hcol', cos_ge_of_far hT hg h0 hs hR hR0 hc hc1 ?_ ?_ hz' (fun w hw => hfar' w ?_) hcol'⟩
  · rw [div_le_one h0]; nlinarith
  · have e : 2 * R * (2 * R * c ^ 2 / s) = 4 * R ^ 2 * c ^ 2 / s := by ring
    rw [e, div_le_iff₀ h0]
    have : R ^ 2 * c ^ 2 ≤ R ^ 2 * ε := by gcongr
    nlinarith
  · rw [← hC₂] at hw
    have h3 := norm_sub_le_norm_sub_add_norm_sub w.1 z'.1 z.1
    have h4 := norm_sub_le_norm_sub_add_norm_sub w.2 z'.2 z.2
    linarith

end Table

end Billiard3D

end

