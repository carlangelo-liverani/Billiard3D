module

public import Billiard3D.Decay.CapGraph

/-!
# Small convex pieces of a sphere (proof of Paper `lem:sources`)

* `lintegral_cap`: in the chart of `capGraph`, `dξ = s² ⟪p, R e₃⟫ dω(p)`;
* `exists_cuts`: finitely many great circles cut the unit sphere in pieces of small diameter;
* `capDom`: the domain of the chart for the directions in a set `Q`; it is open, convex and small if
  `Q` is an intersection of hemispheres `{⟪e,p⟫ > k}`, `k ≥ 0`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

variable {s : ℝ} {z : E3} {R : E3 ≃ₗᵢ[ℝ] E3} {D Q : Set E2} {ξ ξ' : E2}

/-! ## The chart -/

/-- `ℝ³ = ℝ × ℝ²`. -/
lemma measurePreserving_incl :
    MeasurePreserving (fun x : ℝ × E2 => (inclE x.2 + x.1 • e3 : E3)) := by
  have h1 : MeasurePreserving (fun x : ℝ × E2 => (x.1, (WithLp.ofLp x.2 : Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h3 := (PiLp.volume_preserving_toLp (Fin 3)).comp (h2.comp h1)
  have e : (fun x : ℝ × E2 => (inclE x.2 + x.1 • e3 : E3)) = WithLp.toLp 2 ∘
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm ∘
        fun x : ℝ × E2 => (x.1, (WithLp.ofLp x.2 : Fin 2 → ℝ)) := ?_
  · rw [e]; exact h3
  funext x
  ext i
  fin_cases i <;> simp [inclE, e3] <;> rfl

/-- `𝐏(ξ)` in the chart of `capGraph s z R D`. -/
def capVel (s : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (ξ : E2) : E3 := s⁻¹ • R (inclE ξ + Cap.ht s ξ • e3)

/-- The coordinates of the direction `p` in this chart. -/
def capCoord (s : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (p : E3) : E2 := projE (R.symm (s • p))

lemma continuous_ht : Continuous (Cap.ht s) := by unfold Cap.ht; fun_prop

lemma continuous_capVel : Continuous (capVel s R) := by
  have := continuous_ht (s := s)
  unfold capVel; fun_prop

lemma continuous_capCoord : Continuous (capCoord s R) := by unfold capCoord; fun_prop

lemma capVel_eq (h : ‖ξ‖ < s) : capVel s R ξ = (capGraph s z R D).vel ξ := by
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h
  rw [capVel, ← Cap.smul_vel (z := z) (D := D) h, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

lemma norm_capVel (h : ‖ξ‖ < s) : ‖capVel s R ξ‖ = 1 := by
  rw [capVel_eq (z := 0) (D := ∅) h]; exact StdGraph.norm_vel _ _

lemma capVel_zero (hs : 0 < s) : capVel s R 0 = R e3 := by
  rw [capVel, Cap.ht, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hs.le, map_zero,
    zero_add, map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

lemma capCoord_capVel (hs : 0 < s) (ξ : E2) : capCoord s R (capVel s R ξ) = ξ := by
  rw [capCoord, capVel, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    LinearIsometryEquiv.symm_apply_apply, map_add, map_smul, projE_inclE, projE_e3, smul_zero,
    add_zero]

lemma inner_capVel (v : E3) (ξ : E2) : ⟪v, capVel s R ξ⟫ =
    s⁻¹ * (⟪v, R (inclE ξ)⟫ + Cap.ht s ξ * ⟪v, R e3⟫) := by
  rw [capVel, real_inner_smul_right, map_add, map_smul, inner_add_right, real_inner_smul_right]

/-- A unit vector on the side of `R e₃` is a direction of the cap. -/
lemma capVel_capCoord (hs : 0 < s) {p : E3} (hp : ‖p‖ = 1) (h0 : 0 < ⟪R e3, p⟫) :
    ‖capCoord s R p‖ < s ∧ capVel s R (capCoord s R p) = p := by
  obtain ⟨v, hv⟩ : ∃ v, v = R.symm p := ⟨_, rfl⟩
  have hvn : ‖v‖ = 1 := by rw [hv, LinearIsometryEquiv.norm_map, hp]
  have hv2 : v = inclE (projE v) + v 2 • e3 := by
    ext i; fin_cases i <;> simp [e3, inclE, projE]
  have hv3 : 0 < v 2 := by
    have e : ⟪R e3, p⟫ = v 2 := by
      rw [← R.apply_symm_apply p, LinearIsometryEquiv.inner_map_map, ← hv]
      conv_lhs => rw [hv2, inner_add_right, inner_e3_inclE, real_inner_smul_right, inner_e3_self]
      ring
    rwa [e] at h0
  have h1 : ‖projE v‖ ^ 2 + v 2 ^ 2 = 1 := by
    have := norm_sq_inclE_add (projE v) (v 2)
    rw [← hv2, hvn] at this; linarith
  have hc : capCoord s R p = s • projE v := by rw [capCoord, map_smul, map_smul, hv]
  have h2 : ‖capCoord s R p‖ = s * ‖projE v‖ := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h3 : ‖projE v‖ < 1 := by nlinarith [norm_nonneg (projE v), sq_nonneg (v 2)]
  have h4 : Cap.ht s (capCoord s R p) = s * v 2 := by
    rw [Cap.ht, h2, show s ^ 2 - (s * ‖projE v‖) ^ 2 = (s * v 2) ^ 2 by nlinarith]
    exact Real.sqrt_sq (by positivity)
  refine ⟨by rw [h2]; nlinarith, ?_⟩
  rw [capVel, h4, hc, map_smul, mul_smul, ← smul_add, ← hv2, map_smul, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul, hv, LinearIsometryEquiv.apply_symm_apply]

/-- `dξ = s² ⟪p, R e₃⟫ dω(p)`. -/
theorem lintegral_cap (hs : 0 < s) (hD : MeasurableSet D) (hDs : ∀ ξ ∈ D, ‖ξ‖ < s)
    {f : E3 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ξ in D, f (capVel s R ξ) =
      ENNReal.ofReal (s ^ 2) * ∫⁻ p, (capCoord s R ⁻¹' D).indicator f p *
        ENNReal.ofReal ⟪R e3, p⟫ ∂area := by
  have hRe : ‖R e3‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_e3]
  have hcv : Measurable (capVel s R) := continuous_capVel.measurable
  -- the function on `ℝ³`
  obtain ⟨F, hF⟩ : ∃ F : E3 → ℝ≥0∞,
      F = ((fun q => projE (R.symm q)) ⁻¹' D).indicator fun q => f (s⁻¹ • q) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact (hf.comp (by fun_prop)).indicator (hD.preimage (by fun_prop))
  have h1 := lintegral_cyl hs hRe hFm
  have hR : MeasurePreserving (fun x : ℝ × E2 => R (inclE x.2 + x.1 • e3)) :=
    R.measurePreserving.comp measurePreserving_incl
  have h2 : ∫⁻ q in cyl (R e3) s, F (capPt (R e3) s q) = ∫⁻ ξ in D, f (capVel s R ξ) := by
    have hG : Measurable ((cyl (R e3) s).indicator fun q => F (capPt (R e3) s q)) := by
      refine (hFm.comp ?_).indicator measurableSet_cyl
      unfold capPt; fun_prop
    rw [← lintegral_indicator measurableSet_cyl, ← hR.lintegral_comp hG]
    have e : ∀ x : ℝ × E2, (cyl (R e3) s).indicator (fun q => F (capPt (R e3) s q))
        (R (inclE x.2 + x.1 • e3)) = (Ioo (0 : ℝ) 1).indicator (fun _ => 1) x.1 *
          D.indicator (fun ξ => f (capVel s R ξ)) x.2 := by
      rintro ⟨t, ξ⟩
      have i1 : ⟪R e3, R (inclE ξ + t • e3)⟫ = t := by
        rw [LinearIsometryEquiv.inner_map_map, inner_add_right, inner_e3_inclE,
          real_inner_smul_right, inner_e3_self]; ring
      have i2 : ‖R (inclE ξ + t • e3)‖ ^ 2 - t ^ 2 = ‖ξ‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, norm_sq_inclE_add]; ring
      have i3 : capPt (R e3) s (R (inclE ξ + t • e3)) = R (inclE ξ + Cap.ht s ξ • e3) := by
        rw [capPt, i1, i2, Cap.ht]
        simp only [map_add, map_smul]
        module
      have i4 : projE (R.symm (R (inclE ξ + Cap.ht s ξ • e3))) = ξ := by
        rw [LinearIsometryEquiv.symm_apply_apply, map_add, map_smul, projE_inclE, projE_e3,
          smul_zero, add_zero]
      have i5 : F (R (inclE ξ + Cap.ht s ξ • e3)) = D.indicator (fun ξ => f (capVel s R ξ)) ξ := by
        rw [hF]
        by_cases h : ξ ∈ D
        · rw [indicator_of_mem h, indicator_of_mem (by rw [mem_preimage, i4]; exact h)]; rfl
        · rw [indicator_of_notMem h, indicator_of_notMem (by rw [mem_preimage, i4]; exact h)]
      have i6 : R (inclE ξ + t • e3) ∈ cyl (R e3) s ↔ t ∈ Ioo (0 : ℝ) 1 ∧ ‖ξ‖ < s := by
        change 0 < ⟪R e3, R (inclE ξ + t • e3)⟫ ∧ ⟪R e3, R (inclE ξ + t • e3)⟫ < 1 ∧
          ‖R (inclE ξ + t • e3)‖ ^ 2 - ⟪R e3, R (inclE ξ + t • e3)⟫ ^ 2 < s ^ 2 ↔ _
        rw [i1, i2, pow_lt_pow_iff_left₀ (norm_nonneg _) hs.le two_ne_zero, mem_Ioo, and_assoc]
      simp only
      by_cases h : R (inclE ξ + t • e3) ∈ cyl (R e3) s
      · rw [indicator_of_mem h, i3, i5, indicator_of_mem (i6.1 h).1, one_mul]
      · rw [indicator_of_notMem h]
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_notMem fun hξ => h (i6.2 ⟨ht, hDs ξ hξ⟩), mul_zero]
        · rw [indicator_of_notMem ht, zero_mul]
    rw [lintegral_congr e, Measure.volume_eq_prod, lintegral_prod_mul
      (f := (Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℝ≥0∞))
      (g := D.indicator fun ξ => f (capVel s R ξ))
      ((measurable_const.indicator measurableSet_Ioo).aemeasurable)
      (((hf.comp hcv).indicator hD).aemeasurable), lintegral_indicator measurableSet_Ioo,
      lintegral_indicator hD]
    simp
  rw [← h2, h1]
  congr 1
  refine lintegral_congr fun p => ?_
  congr 1
  rw [hF]
  by_cases h : p ∈ capCoord s R ⁻¹' D
  · rw [indicator_of_mem h, indicator_of_mem (by exact h), smul_smul, inv_mul_cancel₀ hs.ne',
      one_smul]
  · rw [indicator_of_notMem h, indicator_of_notMem (by exact h)]

/-! ## Great circles -/

lemma area_great_circle {e : E3} (he : e ≠ 0) : area {p | ⟪e, p⟫ = 0} = 0 := by
  have hm : MeasurableSet {p : E3 | ⟪e, p⟫ = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [area, Measure.map_apply measurable_subtype_coe hm, Measure.toSphere_apply'
    _ (measurable_subtype_coe hm)]
  refine mul_eq_zero.2 (.inr (measure_mono_null (t := ((ℝ ∙ e)ᗮ : Submodule ℝ E3)) ?_
    (Measure.addHaar_submodule _ _ fun h => he ?_)))
  · rintro _ ⟨r, -, _, ⟨p, hp, rfl⟩, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    have : ⟪e, (p : E3)⟫ = 0 := hp
    change ⟪e, r • (p : E3)⟫ = 0
    rw [real_inner_smul_right, this, mul_zero]
  · have h1 : e ∈ ((ℝ ∙ e)ᗮ : Submodule ℝ E3) := by rw [h]; trivial
    exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1)

/-- Finitely many great circles cut the sphere in pieces of small diameter. -/
lemma exists_cuts {η : ℝ} (hη : 0 < η) : ∃ F : Finset E3, (∀ e ∈ F, e ≠ 0) ∧
    ∀ p q : E3, ‖p‖ = 1 → ‖q‖ = 1 → (∀ e ∈ F, 0 < ⟪e, p⟫ → 0 ≤ ⟪e, q⟫) → ‖p - q‖ ≤ η := by
  classical
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : E3) 2).finite_cover_balls
    (show (0 : ℝ) < η ^ 2 / 4 by positivity)
  refine ⟨ht.toFinset.filter (· ≠ 0), fun e he => (Finset.mem_filter.1 he).2,
    fun p q hp hq h => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : ‖p - q‖ ^ 2 = 2 - 2 * ⟪p, q⟫ := by
    rw [@norm_sub_sq_real, hp, hq]; ring
  have h2 : η ^ 2 < ‖p - q‖ ^ 2 := by gcongr
  have h3 : p - q ∈ closedBall (0 : E3) 2 := by
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by rw [hp, hq]; norm_num)
  obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 (hcov h3)
  rw [mem_ball, dist_eq_norm] at hpe
  have hpp : ⟪p - q, p⟫ = 1 - ⟪p, q⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hp, real_inner_comm]; ring
  have hqq : ⟪p - q, q⟫ = -(1 - ⟪p, q⟫) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hq]; ring
  have h4 := (abs_le.1 (abs_real_inner_le_norm (p - q - e) p)).2
  have h5 := (abs_le.1 (abs_real_inner_le_norm (p - q - e) q)).1
  rw [inner_sub_left, hpp, hp, mul_one] at h4
  rw [inner_sub_left, hqq, hq, mul_one] at h5
  have h6 : 0 < ⟪e, p⟫ := by nlinarith
  have h7 : ⟪e, q⟫ < 0 := by nlinarith
  have h8 : e ≠ 0 := by rintro rfl; simp at h6
  exact absurd (h e (Finset.mem_filter.2 ⟨ht.mem_toFinset.2 he, h8⟩) h6) (not_le.2 h7)

/-! ## The domains -/

/-- The set of the directions `p` with `⟪e,p⟫ > k` for `(e,k) ∈ H`. -/
def hemis (H : Set (E3 × ℝ)) : Set E3 := {p | ∀ x ∈ H, x.2 < ⟪x.1, p⟫}

/-- The domain of the chart for the directions in `Q`. -/
def capDom (s : ℝ) (R : E3 ≃ₗᵢ[ℝ] E3) (Q : Set E3) : Set E2 := {ξ | ‖ξ‖ < s ∧ capVel s R ξ ∈ Q}

lemma ht_concave {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : ‖ξ‖ < s)
    (h' : ‖ξ'‖ < s) : a * Cap.ht s ξ + b * Cap.ht s ξ' ≤ Cap.ht s (a • ξ + b • ξ') := by
  have h1 := Cap.ht_sq h
  have h2 := Cap.ht_sq h'
  have h3 := Cap.ht_pos h
  have h4 := Cap.ht_pos h'
  refine Real.le_sqrt_of_sq_le ?_
  have h5 : ‖a • ξ + b • ξ'‖ ^ 2 = a ^ 2 * ‖ξ‖ ^ 2 + 2 * (a * b * ⟪ξ, ξ'⟫) + b ^ 2 * ‖ξ'‖ ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have h6 := real_inner_le_norm ξ ξ'
  have h7 : ⟪ξ, ξ'⟫ + Cap.ht s ξ * Cap.ht s ξ' ≤ s ^ 2 := by
    nlinarith [sq_nonneg (‖ξ‖ - ‖ξ'‖), sq_nonneg (Cap.ht s ξ - Cap.ht s ξ')]
  have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg ha hb)
  have h9 : s ^ 2 = a ^ 2 * s ^ 2 + 2 * (a * b * s ^ 2) + b ^ 2 * s ^ 2 := by
    have : b = 1 - a := by linarith
    rw [this]; ring
  rw [h5]
  nlinarith

lemma capDom_convex {H : Set (E3 × ℝ)} (hk : ∀ x ∈ H, 0 ≤ x.2) (hR : R e3 ∈ hemis H) :
    Convex ℝ (capDom s R (hemis H)) := by
  rintro ξ ⟨h1, h2⟩ ξ' ⟨h3, h4⟩ a b ha hb hab
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h1
  refine ⟨?_, fun x hx => ?_⟩
  · have hc := convex_ball (0 : E2) s
    simpa using hc (by simpa using h1) (by simpa using h3) ha hb hab
  · have k0 := (hk x hx).trans_lt (hR x hx)
    have k1 := h2 x hx
    have k2 := h4 x hx
    rw [inner_capVel, ← div_eq_inv_mul, lt_div_iff₀ hs] at k1 k2 ⊢
    have k3 := mul_le_mul_of_nonneg_right (ht_concave ha hb hab h1 h3) k0.le
    simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
    have k4 : a * (x.2 * s) + b * (x.2 * s) = x.2 * s := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_left k1 ha', mul_le_mul_of_nonneg_left k2.le hb]

lemma isOpen_hemis {H : Set (E3 × ℝ)} (hH : H.Finite) : IsOpen (hemis H) := by
  have : hemis H = ⋂ x ∈ H, {p | x.2 < ⟪x.1, p⟫} := by ext p; simp [hemis]
  rw [this]
  exact hH.isOpen_biInter fun x _ => isOpen_lt continuous_const (by fun_prop)

lemma isOpen_capDom {Q : Set E3} (hQ : IsOpen Q) : IsOpen (capDom s R Q) :=
  (isOpen_lt continuous_norm continuous_const).inter (hQ.preimage continuous_capVel)

lemma zero_mem_capDom {Q : Set E3} (hs : 0 < s) (hQ : R e3 ∈ Q) : 0 ∈ capDom s R Q :=
  ⟨by simpa using hs, by rwa [capVel_zero hs]⟩

/-- If the directions in `Q` are within `η` of `R e₃`, then `D ⊂ B(0, sη)`. -/
lemma norm_le_of_mem_capDom {Q : Set E3} {η : ℝ}
    (hQ : ∀ p ∈ Q, ‖p‖ = 1 → ‖p - R e3‖ ≤ η) (h : ξ ∈ capDom s R Q) : ‖ξ‖ ≤ s * η := by
  have hs : 0 < s := (norm_nonneg ξ).trans_lt h.1
  have h1 := hQ _ h.2 (norm_capVel h.1)
  have h2 : ξ = capCoord s R (capVel s R ξ) - capCoord s R (R e3) := by
    have : capCoord s R (R e3) = 0 := by
      have := capCoord_capVel (R := R) hs 0
      rwa [capVel_zero hs] at this
    rw [this, sub_zero, capCoord_capVel hs]
  have h3 : capCoord s R (capVel s R ξ) - capCoord s R (R e3) =
      projE (R.symm (s • (capVel s R ξ - R e3))) := by
    rw [capCoord, capCoord, ← map_sub, ← map_sub, smul_sub]
  rw [h2, h3]
  refine (norm_projE_le _).trans ?_
  rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left h1 hs.le

/-- The integrals over `Q` in the chart. -/
lemma lintegral_capDom {Q : Set E3} (hs : 0 < s) (hQ : IsOpen Q)
    (hQ1 : ∀ p ∈ Q, ‖p‖ = 1 → 0 < ⟪R e3, p⟫) {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ in capDom s R Q, f (capVel s R ξ) =
      ENNReal.ofReal (s ^ 2) * ∫⁻ p in Q, f p * ENNReal.ofReal ⟪R e3, p⟫ ∂area := by
  rw [lintegral_cap hs (isOpen_capDom hQ).measurableSet (fun ξ h => h.1) hf,
    ← lintegral_indicator hQ.measurableSet]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_area] with p hp
  by_cases h0 : 0 < ⟪R e3, p⟫
  · obtain ⟨h1, h2⟩ := capVel_capCoord hs hp h0
    by_cases h : p ∈ Q
    · rw [indicator_of_mem h, indicator_of_mem]
      exact ⟨h1, by rwa [h2]⟩
    · rw [indicator_of_notMem h, indicator_of_notMem, zero_mul]
      exact fun h3 => h (by have := h3.2; rwa [h2] at this)
  · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0), mul_zero,
      indicator_of_notMem fun h => h0 (hQ1 p h hp)]

end Billiard3D
