module

public import Billiard3D.StandardPairs.Domains
public import Billiard3D.StandardPairs.BoundaryFunctional
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex planar domains (proof of Paper `lem:sources`)

A bounded open convex set of the plane is admissible, simply connected and without slits, and its
boundary has length at most `2πρ` if it is contained in a closed disc of radius `ρ`: the projection
on the closure is a contraction that maps the circle onto the boundary.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

lemma lipschitzWith_dirU : LipschitzWith 1 dirU := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s - t)
  rw [Real.cos_sub] at h1
  have h2 := Real.sin_sq_add_cos_sq s
  have h3 := Real.sin_sq_add_cos_sq t
  rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [dirU, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  nlinarith

/-- The unit vectors are the `dirU θ`, `|θ| ≤ π`. -/
lemma exists_dirU {x : E2} (hx : ‖x‖ = 1) : ∃ θ ∈ Icc (-Real.pi) Real.pi, dirU θ = x := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨x 0, x 1⟩ := ⟨_, rfl⟩
  have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq x
    rw [hx, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    linarith
  have hn : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_mk]; linarith
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  ext i
  fin_cases i
  · change Real.cos z.arg = x 0
    rw [Complex.cos_arg hz0, hn, div_one, hz]
  · change Real.sin z.arg = x 1
    rw [Complex.sin_arg, hn, div_one, hz]

/-- The boundary of a bounded convex open set is a Lipschitz image of an interval. -/
lemma exists_curve_of_convex {D : Set E2} (hc : Convex ℝ D) (ho : IsOpen D) (hne : D.Nonempty)
    {c : E2} {ρ : ℝ} (hρ : 0 ≤ ρ) (hD : D ⊆ closedBall c ρ) :
    ∃ σ : ℝ → E2, LipschitzWith ρ.toNNReal σ ∧
      frontier D ⊆ σ '' Icc (-Real.pi) Real.pi := by
  have hK := hc.closure
  -- the projection
  choose π' hπ hmin using exists_norm_eq_iInf_of_complete_convex hne.closure
    isClosed_closure.isComplete hK
  have hchar : ∀ x, ∀ w ∈ closure D, ⟪x - π' x, w - π' x⟫ ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hK (hπ x)).1 (hmin x)
  have hcon : ∀ x y, ‖π' x - π' y‖ ≤ ‖x - y‖ := fun x y => by
    have h1 := hchar x _ (hπ y)
    have h2 := hchar y _ (hπ x)
    have h3 := real_inner_le_norm (x - y) (π' x - π' y)
    have h4 : ‖π' x - π' y‖ ^ 2 ≤ ⟪x - y, π' x - π' y⟫ := by
      have e : ⟪x - y, π' x - π' y⟫ - ‖π' x - π' y‖ ^ 2 =
          -⟪x - π' x, π' y - π' x⟫ - ⟪y - π' y, π' x - π' y⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    rcases (norm_nonneg (π' x - π' y)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by nlinarith) h
  refine ⟨fun θ => π' (c + ρ • dirU θ), ?_, fun v hv => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ hρ]
    refine (hcon _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
    have := lipschitzWith_dirU.dist_le_mul s t
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at this
    exact mul_le_mul_of_nonneg_left this hρ
  -- the supporting line at `v`
  have hvK : v ∈ closure D := frontier_subset_closure hv
  have hvD : v ∉ D := fun h => by
    rw [ho.frontier_eq] at hv; exact hv.2 h
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc ho hvD
  obtain ⟨u, hu⟩ : ∃ u, u = (InnerProductSpace.toDual ℝ E2).symm f := ⟨_, rfl⟩
  have hfu : ∀ x, f x = ⟪u, x⟫ := fun x => by
    rw [hu, InnerProductSpace.toDual_symm_apply]
  have hu0 : u ≠ 0 := fun h0 => by
    obtain ⟨a, ha⟩ := hne
    have := hf a ha
    rw [hfu, hfu, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hsup : ∀ w ∈ closure D, ⟪u, w - v⟫ ≤ 0 := fun w hw => by
    have : closure D ⊆ {w | ⟪u, w - v⟫ ≤ 0} :=
      closure_minimal (fun a ha => by
        have := hf a ha
        rw [hfu, hfu] at this
        show ⟪u, a - v⟫ ≤ 0
        rw [inner_sub_right]; linarith) (isClosed_le (by fun_prop) continuous_const)
    exact this hw
  have hproj : ∀ t : ℝ, 0 ≤ t → π' (v + t • u) = v := fun t ht => by
    have h1 := hchar (v + t • u) v hvK
    have h2 := hsup _ (hπ (v + t • u))
    have e : v + t • u - π' (v + t • u) = (v - π' (v + t • u)) + t • u := by abel
    rw [e, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      ← neg_sub (π' (v + t • u)) v, inner_neg_right, norm_neg] at h1
    have h3 : ‖π' (v + t • u) - v‖ ^ 2 ≤ 0 := by nlinarith
    have h4 : ‖π' (v + t • u) - v‖ = 0 := by
      nlinarith [norm_nonneg (π' (v + t • u) - v), sq_nonneg ‖π' (v + t • u) - v‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  -- the half line meets the circle
  have hvc : ‖v - c‖ ≤ ρ := by
    have := closure_minimal hD isClosed_closedBall hvK
    rwa [mem_closedBall, dist_eq_norm] at this
  have hun := norm_pos_iff.2 hu0
  obtain ⟨t, ht, hte⟩ : ∃ t ∈ Icc 0 ((2 * ρ) / ‖u‖), ‖v + t • u - c‖ = ρ := by
    have hcont : ContinuousOn (fun t : ℝ => ‖v + t • u - c‖) (Icc 0 ((2 * ρ) / ‖u‖)) := by fun_prop
    have h := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * ρ / ‖u‖) hcont
    have hm : ρ ∈ Icc ‖v + (0 : ℝ) • u - c‖ ‖v + (2 * ρ / ‖u‖) • u - c‖ := by
      refine ⟨by simpa using hvc, ?_⟩
      have e1 : ‖(2 * ρ / ‖u‖) • u‖ = 2 * ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hun.ne']
      have e2 := norm_sub_le (v + (2 * ρ / ‖u‖) • u - c) (v - c)
      rw [show v + (2 * ρ / ‖u‖) • u - c - (v - c) = (2 * ρ / ‖u‖) • u by abel, e1] at e2
      linarith
    obtain ⟨t, h1, h2⟩ := h hm
    exact ⟨t, h1, h2⟩
  have key : ∃ θ ∈ Icc (-Real.pi) Real.pi, c + ρ • dirU θ = v + t • u := by
    rcases hρ.eq_or_lt with h0 | h0
    · refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
      rw [← h0] at hte ⊢
      rw [zero_smul, add_zero]
      exact (sub_eq_zero.1 (norm_eq_zero.1 hte)).symm
    · obtain ⟨θ, h1, h2⟩ := exists_dirU (x := ρ⁻¹ • (v + t • u - c)) (by
        rw [norm_smul, hte, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_cancel₀ h0.ne'])
      refine ⟨θ, h1, ?_⟩
      rw [h2, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]; abel
  obtain ⟨θ, h1, h2⟩ := key
  exact ⟨θ, h1, by simp only [h2]; exact hproj t ht.1⟩

/-- A bounded convex open set is an admissible simply connected domain without slits, and its
boundary has length at most `2πρ` if it is contained in a disc of radius `ρ`. -/
theorem convex_domain {D : Set E2} (hc : Convex ℝ D) (ho : IsOpen D) (hne : D.Nonempty)
    {c : E2} {ρ : ℝ} (hρ : 0 ≤ ρ) (hD : D ⊆ closedBall c ρ) :
    Admissible D ∧ IsSimplyConnected D ∧ NoSlits D ∧
      μH[1] (frontier D) ≤ ENNReal.ofReal (2 * Real.pi * ρ) := by
  obtain ⟨σ, h1, h2⟩ := exists_curve_of_convex hc ho hne hρ hD
  have hlen : μH[1] (frontier D) ≤ ENNReal.ofReal (2 * Real.pi * ρ) := by
    refine (measure_mono h2).trans ((h1.hausdorffMeasure_image_le zero_le_one _).trans ?_)
    rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one]
    change ENNReal.ofReal ρ * _ ≤ _
    rw [← ENNReal.ofReal_mul hρ]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine ⟨⟨isBounded_closedBall.subset hD, ho, hlen.trans_lt ENNReal.ofReal_lt_top,
    fun _ => σ, fun _ => ⟨_, h1⟩, fun x hx => ?_⟩, ?_, ?_, hlen⟩
  · obtain ⟨θ, -, e⟩ := h2 hx
    exact mem_iUnion.2 ⟨0, θ, e⟩
  · have := hc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace D)
  · refine noSlits_of_level (V := univ) ?_ isOpen_univ (subset_univ _) fun x hx => ?_
    · rw [NoSlits, frontier_univ]; simp
    · have hxD : x ∉ D := fun h => by
        have := hx.2
        rw [ho.frontier_eq] at this; exact this.2 h
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc ho hxD
      refine ⟨f, f.differentiableAt, fun h0 => ?_, Eventually.of_forall fun y hy => hf y hy⟩
      have h3 : f = 0 := by
        have := (f.differentiableAt (x := x)).hasGradientAt.hasFDerivAt
        rw [h0, map_zero] at this
        exact f.hasFDerivAt.unique this
      obtain ⟨a, ha⟩ := hne
      have := hf a ha
      rw [h3] at this
      exact lt_irrefl _ this

end Billiard3D
