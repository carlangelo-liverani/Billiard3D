module

public import Billiard3D.CLT.EquiClass
public import Billiard3D.CLT.ConditioningPush
public import Billiard3D.Decay.PairedTracks

/-! # Conditioning on the past (Paper `lem:CLT-cond`) -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- `μ^♭_𝒢` is a probability measure. -/
private lemma isProbabilityMeasure_coll (hT : T.Adm P) {𝒢 : Coll} (h𝒢 : P.IsGenFamily 𝒢)
    (hp : ∀ i, T.IsPair P (𝒢.pair i)) : IsProbabilityMeasure (T.flatMeasColl P.sf 𝒢) := by
  refine ⟨?_⟩
  rw [← wMeas_one hT hp, wMeas_const_univ hT h𝒢 hp fun _ => 1, ENNReal.ofReal_one]
  simp_rw [mul_one]
  exact Coll.sum_p_eq h𝒢

/-- `∑_{i<k} Q^{k-i} ≤ (1-Q)⁻¹`. -/
private lemma sum_pow_sub_le {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, Q ^ (k - i) ≤ (1 - Q)⁻¹ := by
  calc ∑ i ∈ Finset.range k, Q ^ (k - i) ≤ ∑ i ∈ Finset.range k, Q ^ (k - 1 - i) :=
        Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one h0.le h1.le (by omega)
    _ = ∑ i ∈ Finset.range k, Q ^ i := Finset.sum_range_reflect (fun j => Q ^ j) k
    _ ≤ ∑' i : ℕ, Q ^ i := (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _
        fun i _ => pow_nonneg h0.le i
    _ = _ := tsum_geometric_of_lt_one h0.le h1

/-- A function of the past is Hölder on the pairs, with a constant that does not depend on the
number of collisions. -/
private lemma past_holder (hT : T.Adm P) {α F : ℝ} {f : E3 × E3 → ℝ} (hα : P.γ ≤ α) (hα1 : α ≤ 1)
    (hf : T.DynHolder P.sf α F f) : ∃ H ≥ 1, ∀ (ℓ₀ ℓ : StdPair) (k : ℕ) (Y : E2 → E2)
      (a : E3 × E3 → ℝ), T.IsPair P ℓ₀ → T.IsPair P ℓ → T.BackTo P k Y ℓ₀ ℓ →
      (∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, ∀ i < k, T.SameNext
        ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)))
        ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ')))) → T.PastLip P.sf f k a →
      ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |a (T.xf P.sf ℓ₀.toStdGraph (Y ξ)) -
        a (T.xf P.sf ℓ₀.toStdGraph (Y ζ))| ≤ H * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ := by
  have hK := P.one_le_Kf
  have hK0 : 0 < P.Kf := by linarith
  have hδ := P.δ_pos
  have hγ := P.γ_pos
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.νs P.a ^ P.γ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := hQ ▸ Real.rpow_pos_of_pos hν _
  have hQ1 : Q < 1 := hQ ▸ Real.rpow_lt_one hν.le hν1 hγ
  have hQi : 0 < (1 - Q)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + P.Kf * (2 * P.δ) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; have : 0 < P.Kf * (2 * P.δ) := by positivity
                         linarith
  have hKγ : 0 ≤ P.Kf ^ P.γ := Real.rpow_nonneg hK0.le _
  refine ⟨1 + |F| * R * P.Kf ^ P.γ * (1 - Q)⁻¹, le_add_of_nonneg_right (by positivity),
    fun ℓ₀ ℓ k Y a h₀ hℓ hY hnx ha ξ hξ ζ hζ => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖ℓ.pos ξ - ℓ.pos ζ‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have ht2 : t ≤ 2 * P.δ := by
    have h1 := hℓ.std.isGen.graph.dist_lt hξ
    have h2 := hℓ.std.isGen.graph.dist_lt hζ
    rw [ht]
    linarith [norm_sub_le_norm_sub_add_norm_sub (ℓ.pos ξ) ℓ.center (ℓ.pos ζ),
      norm_sub_rev ℓ.center (ℓ.pos ζ)]
  have htγ : 0 ≤ t ^ P.γ := Real.rpow_nonneg ht0 _
  have hpos : ∀ η ∈ ℓ.D, ∀ i, (T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y η)) ∈ T.SigPos P.sf :=
    fun η hη i => by
      obtain ⟨w, hw, e, -⟩ := (h₀.hasPast hT).base (hY η hη).1
      rw [e, hT.iterate_Fb hw]
      exact ⟨_, hT.iterate_F_mem hw i, rfl⟩
  have hterm : ∀ i ∈ Finset.range k,
      |f ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ξ))) -
        f ((T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)))| ≤
        |F| * R * P.Kf ^ P.γ * t ^ P.γ * Q ^ (k - i) := fun i hi => by
    have hik := Finset.mem_range.1 hi
    have h1 := hf.holder _ (hpos ξ hξ i) _ (hpos ζ hζ i) (hnx ξ hξ ζ hζ i hik)
    have h2 := (hY ξ hξ).2.2.2 ζ hζ i hik.le
    rw [← ht] at h2
    obtain ⟨u, hu⟩ : ∃ u, u = ‖(T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ξ)) -
      (T.Fb P.sf)^[i] (T.xf P.sf ℓ₀.toStdGraph (Y ζ))‖ := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu ▸ norm_nonneg _
    rw [← hu] at h1 h2
    have hp1 : P.νs P.a ^ (k - i) ≤ 1 := pow_le_one₀ hν.le hν1.le
    have hp0 : 0 < P.νs P.a ^ (k - i) := pow_pos hν _
    have huR : u ≤ R := by
      have : P.Kf * P.νs P.a ^ (k - i) * t ≤ P.Kf * 1 * (2 * P.δ) := by gcongr
      rw [hR]; linarith
    have e1 : u ^ α ≤ R * u ^ P.γ := by
      have : u ^ α = u ^ (α - P.γ) * u ^ P.γ := by
        rw [← Real.rpow_add_of_nonneg hu0 (by linarith) hγ.le, sub_add_cancel]
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu0 _)
      calc u ^ (α - P.γ) ≤ R ^ (α - P.γ) := Real.rpow_le_rpow hu0 huR (by linarith)
        _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
        _ = R := Real.rpow_one R
    have e2 : u ^ P.γ ≤ P.Kf ^ P.γ * Q ^ (k - i) * t ^ P.γ := by
      refine (Real.rpow_le_rpow hu0 h2 hγ.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) ht0, Real.mul_rpow hK0.le hp0.le, hQ, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_mul hν.le, mul_comm P.γ]
    have hF := abs_nonneg F
    calc _ ≤ F * u ^ α := h1
      _ ≤ |F| * u ^ α := mul_le_mul_of_nonneg_right (le_abs_self F) (Real.rpow_nonneg hu0 _)
      _ ≤ |F| * (R * (P.Kf ^ P.γ * Q ^ (k - i) * t ^ P.γ)) := by gcongr; exact e1.trans (by gcongr)
      _ = _ := by ring
  have hS : ∀ η ∈ ℓ.D, T.xf P.sf ℓ₀.toStdGraph (Y η) ∈ T.Sigma P.sf := fun η hη =>
    (h₀.flat_point hT (hY η hη).1).2.2.1
  refine ((ha.lip _ (hS ξ hξ) _ (hS ζ hζ)).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [← Finset.mul_sum, ← ht]
  have hc : 0 ≤ |F| * R * P.Kf ^ P.γ := by positivity
  calc _ ≤ |F| * R * P.Kf ^ P.γ * t ^ P.γ * (1 - Q)⁻¹ := by
        gcongr; exact sum_pow_sub_le hQ0 hQ1 k
    _ ≤ _ := by nlinarith

/-- A bounded Borel function is integrable for a probability measure. -/
private lemma PastLip.integrable {s : ℝ} {f a : E3 × E3 → ℝ} {k : ℕ} (ha : T.PastLip s f k a)
    (μ : Measure (E3 × E3)) [IsProbabilityMeasure μ] : Integrable a μ ∧ |∫ x, a x ∂μ| ≤ 1 := by
  refine ⟨Integrable.of_bound ha.meas.aestronglyMeasurable 1 (.of_forall ha.abs_le), ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := a) (C := 1) (.of_forall ha.abs_le)

/-- The image of `(2+a)μ^♭_𝒢`. -/
private lemma Setup.cond_core (h : T.Setup P w k₀ C₀ B Nc) {α F : ℝ} {f : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) : ∃ r : ℕ, ∀ 𝒢 : Coll,
      P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) → ∀ (k : ℕ) (a : E3 × E3 → ℝ),
      T.PastLip P.sf f k a → ∃ ν ∈ T.cls P w B Nc r, Measure.map (T.Fb P.sf)^[k]
          ((T.flatMeasColl P.sf 𝒢).withDensity fun x => ENNReal.ofReal (2 + a x)) =
        ENNReal.ofReal (2 + ∫ x, a x ∂(T.flatMeasColl P.sf 𝒢)) • ν := by
  have hT := h.adm
  obtain ⟨CR, hCR, hreg⟩ := h.regular
  obtain ⟨H, hH, hhol⟩ := past_holder hT hα hα1 hf
  obtain ⟨K, hK, hKp⟩ := T.exists_pos_le_xf P.toTableConst P.a_pos P.b_pos
  have hC₀ := h.C₀_pos
  have hB : 0 < B := by linarith [h.B_ge]
  have hδ := inv_pos.2 P.δ_pos
  have hNc : 1 ≤ Nc := h.one_le_k₀.trans h.Nc_ge
  have hKγ : 0 < K ^ P.γ := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨A, hA⟩ : ∃ A, A = max 1 (B + C₀) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ le_max_left _ _
  obtain ⟨r, hr⟩ := exists_nat_ge
    (CR * (1 + Real.log (A * (H * K ^ P.γ) / ((3 : ℝ)⁻¹ * 1 * ((3 : ℝ)⁻¹ * 1)))))
  refine ⟨r, fun 𝒢 h𝒢 hp k a ha => ?_⟩
  have := isProbabilityMeasure_coll hT h𝒢.toIsGenFamily hp
  obtain ⟨hai, hab⟩ := ha.integrable (T.flatMeasColl P.sf 𝒢)
  obtain ⟨m, hm⟩ : ∃ m, m = 2 + ∫ x, a x ∂(T.flatMeasColl P.sf 𝒢) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; linarith [(abs_le.1 hab).1]
  have hm0 : 0 < m := by linarith
  have ha2 : ∀ x, 1 ≤ 2 + a x ∧ 2 + a x ≤ 3 := fun x => by
    have := abs_le.1 (ha.abs_le x); constructor <;> linarith
  have hi2 : Integrable (fun x => 2 + a x) (T.flatMeasColl P.sf 𝒢) := (integrable_const 2).add hai
  have hmass : ((T.flatMeasColl P.sf 𝒢).withDensity fun x => ENNReal.ofReal (2 + a x)) univ =
      ENNReal.ofReal m := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi2
        (.of_forall fun x => zero_le_one.trans (ha2 x).1),
      integral_add (integrable_const 2) hai, hm]
    simp
  have hae : ∀ᵐ x ∂((T.flatMeasColl P.sf 𝒢).withDensity fun x => ENNReal.ofReal (2 + a x)),
      x ∈ T.Sigma P.sf := (withDensity_absolutelyContinuous _ _).ae_le (hT.ae_sigma_coll hp)
  obtain ⟨𝒜, rfl, hE⟩ := h.evolves 𝒢 h𝒢.toIsGenFamily hp
  obtain ⟨π, Y, hY, hnx, hpush⟩ := hE.push_meas hT k (ha.meas.const_add 2)
  have key := hreg.mem hT (hE.family k) (hE.pairs k) (A := A) (C := 3) (H := H) (K := K) (ε := 1)
    (m := m) (Nc := Nc) (r := r) hA1 (by norm_num) hH hK one_pos le_rfl hm0
    (fun j => hKp P _ rfl rfl rfl hT (hE.pairs k j)) (hE.W_le' (W := A * P.δ⁻¹) (by
      refine (add_le_add h𝒢.W_le le_rfl).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (B + C₀) * P.δ⁻¹ ≤ A * P.δ⁻¹ :=
        mul_le_mul_of_nonneg_right (hA ▸ le_max_right _ _) hδ.le
      linarith) k)
    (fun j ζ _ => ha2 _) (fun j ξ hξ ζ hζ => by
      rw [add_sub_add_left_eq_sub]
      exact hhol _ _ k (Y j) a (hp _) (hE.pairs k j) (hY j) (hnx j) ha ξ hξ ζ hζ)
    (by rw [← hpush, Measure.map_apply_of_aemeasurable (hT.iterate_Fb_ae hae k).1
      MeasurableSet.univ, preimage_univ, hmass]) (by
      have h1 : (r : ℝ) ≤ ((r * Nc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r hNc
      refine le_trans ?_ (hr.trans h1)
      have h2 : 0 < A * (H * K ^ P.γ) / ((3 : ℝ)⁻¹ * 1 * ((3 : ℝ)⁻¹ * m)) := by positivity
      have h3 : A * (H * K ^ P.γ) / ((3 : ℝ)⁻¹ * 1 * ((3 : ℝ)⁻¹ * m)) ≤
        A * (H * K ^ P.γ) / ((3 : ℝ)⁻¹ * 1 * ((3 : ℝ)⁻¹ * 1)) := by gcongr
      have h4 := Real.log_le_log h2 h3
      gcongr)
  refine ⟨_, key, ?_⟩
  rw [← hm, hpush, smul_smul, ← ENNReal.ofReal_mul hm0.le, mul_inv_cancel₀ hm0.ne',
    ENNReal.ofReal_one, one_smul]

/-- **Paper `lem:CLT-cond`**, the first claim: the normalised images of `(2+a)μ^♭_𝒢` and of
`μ^♭_𝒢` under `𝓕_♭^k` are in `𝒰_{r_f}`, with `r_f` that does not depend on `𝒢`, `k`, `a`. -/
theorem Setup.cond_cls (h : T.Setup P w k₀ C₀ B Nc) {α F : ℝ} {f : E3 × E3 → ℝ} (hα : P.γ ≤ α)
    (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) : ∃ r : ℕ, ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 →
      (∀ i, T.IsPair P (𝒢.pair i)) → ∀ (k : ℕ) (a : E3 × E3 → ℝ), T.PastLip P.sf f k a →
      ∃ ν₁ ∈ T.cls P w B Nc r, ∃ ν₀ ∈ T.cls P w B Nc r,
        Measure.map (T.Fb P.sf)^[k] (T.flatMeasColl P.sf 𝒢) = ν₀ ∧
        Measure.map (T.Fb P.sf)^[k]
            ((T.flatMeasColl P.sf 𝒢).withDensity fun x => ENNReal.ofReal (2 + a x)) =
          ENNReal.ofReal (2 + ∫ x, a x ∂(T.flatMeasColl P.sf 𝒢)) • ν₁ := by
  obtain ⟨r, hr⟩ := h.cond_core hα hα1 hf
  refine ⟨r, fun 𝒢 h𝒢 hp k a ha => ?_⟩
  obtain ⟨ν₁, h1, e1⟩ := hr 𝒢 h𝒢 hp k a ha
  obtain ⟨ν₀, h0, e0⟩ := hr 𝒢 h𝒢 hp k (fun _ => 0) ⟨measurable_const, fun _ => by simp,
    fun _ _ _ _ => by simpa using Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  refine ⟨ν₁, h1, ν₀, h0, ?_, e1⟩
  have h2 : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.2 two_pos).ne'
  simp only [add_zero, integral_zero, withDensity_const] at e0
  rw [Measure.map_smul _ (h.adm.iterate_Fb_ae (h.adm.ae_sigma_coll hp) k).1] at e0
  have := congrArg (fun μ : Measure (E3 × E3) => (ENNReal.ofReal 2)⁻¹ • μ) e0
  simpa only [smul_smul, ENNReal.inv_mul_cancel h2 ENNReal.ofReal_ne_top, one_smul] using this

/-- The correlations with `a`, in terms of the measures of `Table.Setup.cond_cls`. -/
private lemma Setup.cond_key (h : T.Setup P w k₀ C₀ B Nc) {α F : ℝ} {f : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) : ∃ r : ℕ, ∀ 𝒢 : Coll,
      P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) → ∀ (k : ℕ) (a : E3 × E3 → ℝ),
      T.PastLip P.sf f k a → |∫ x, a x ∂(T.flatMeasColl P.sf 𝒢)| ≤ 1 ∧
        ∃ ν₁ ∈ T.cls P w B Nc r, ∃ ν₀ ∈ T.cls P w B Nc r, ∀ (g : E3 × E3 → ℝ) (G : ℝ),
          Measurable g → (∀ x ∈ T.Sigma P.sf, |g x| ≤ G) → ∀ n : ℕ,
          ∫ x, a x * g ((T.Fb P.sf)^[k + n] x) ∂(T.flatMeasColl P.sf 𝒢) =
            (2 + ∫ x, a x ∂(T.flatMeasColl P.sf 𝒢)) * ∫ x, g ((T.Fb P.sf)^[n] x) ∂ν₁ -
              2 * ∫ x, g ((T.Fb P.sf)^[n] x) ∂ν₀ := by
  have hT := h.adm
  obtain ⟨r, hr⟩ := h.cond_cls hα hα1 hf
  refine ⟨r, fun 𝒢 h𝒢 hp k a ha => ?_⟩
  obtain ⟨ν₁, h1, ν₀, h0, e0, e1⟩ := hr 𝒢 h𝒢 hp k a ha
  have := isProbabilityMeasure_coll hT h𝒢.toIsGenFamily hp
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = T.flatMeasColl P.sf 𝒢 := ⟨_, rfl⟩
  have hae := hT.ae_sigma_coll hp
  rw [← hμ] at this hae e0 e1 ⊢
  obtain ⟨hai, hab⟩ := ha.integrable μ
  refine ⟨hab, ν₁, h1, ν₀, h0, fun g G hg hG n => ?_⟩
  have ha2 : ∀ x, 0 ≤ 2 + a x := fun x => by linarith [(abs_le.1 (ha.abs_le x)).1]
  have hm0 : 0 ≤ 2 + ∫ x, a x ∂μ := by linarith [(abs_le.1 hab).1]
  -- the integrals with respect to the images
  have himg : ∀ σ : Measure (E3 × E3), (∀ᵐ x ∂σ, x ∈ T.Sigma P.sf) →
      AEStronglyMeasurable (fun x => g ((T.Fb P.sf)^[k + n] x)) σ ∧
      ∫ x, g ((T.Fb P.sf)^[n] x) ∂(Measure.map (T.Fb P.sf)^[k] σ) =
        ∫ x, g ((T.Fb P.sf)^[k + n] x) ∂σ := fun σ hσ => by
    obtain ⟨b1, b2⟩ := hT.iterate_Fb_ae hσ k
    refine ⟨(hg.comp_aemeasurable (hT.iterate_Fb_ae hσ (k + n)).1).aestronglyMeasurable, ?_⟩
    have b3 : AEStronglyMeasurable (fun x => g ((T.Fb P.sf)^[n] x))
        (Measure.map (T.Fb P.sf)^[k] σ) :=
      (hg.comp_aemeasurable (hT.iterate_Fb_ae b2 n).1).aestronglyMeasurable
    rw [integral_map b1 b3]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [add_comm k n, Function.iterate_add_apply])
  have hae' : ∀ᵐ x ∂(μ.withDensity fun x => ENNReal.ofReal (2 + a x)), x ∈ T.Sigma P.sf :=
    (withDensity_absolutelyContinuous _ _).ae_le hae
  have i0 := (himg μ hae).2
  have i1 := (himg _ hae').2
  rw [e0] at i0
  rw [e1, integral_smul_measure, ENNReal.toReal_ofReal hm0, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (ha.meas.const_add 2).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at i1
  have hgi : Integrable (fun x => g ((T.Fb P.sf)^[k + n] x)) μ := by
    refine Integrable.of_bound (himg μ hae).1 G ?_
    have := (ae_map_iff (hT.iterate_Fb_ae hae (k + n)).1 hT.measurableSet_sigma).1
      (hT.iterate_Fb_ae hae (k + n)).2
    exact this.mono fun x hx => hG _ hx
  have hagi : Integrable (fun x => a x * g ((T.Fb P.sf)^[k + n] x)) μ :=
    hgi.bdd_mul ha.meas.aestronglyMeasurable (.of_forall ha.abs_le)
  rw [i1, i0, ← integral_const_mul, ← integral_sub ?_ (hgi.const_mul 2)]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (ha2 x), smul_eq_mul]
    ring
  · refine ((hgi.const_mul 2).add hagi).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, ENNReal.toReal_ofReal (ha2 x), smul_eq_mul]
    ring

/-- **Paper `lem:CLT-cond`** (`eq:CLT-cond-a`) -/
theorem Setup.cond_dyn (h : T.Setup P w k₀ C₀ B Nc) {α F β G : ℝ} {f g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hg : T.DynHolder P.sf β G g) (hg0 : ∫ x, g x ∂(T.muFlat P.sf) = 0) :
    ∃ C ≥ 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 →
      (∀ i, T.IsPair P (𝒢.pair i)) → ∀ (k : ℕ) (a : E3 × E3 → ℝ), T.PastLip P.sf f k a → ∀ n : ℕ,
        |∫ x, a x * g ((T.Fb P.sf)^[k + n] x) ∂(T.flatMeasColl P.sf 𝒢)| ≤ C * θ ^ n := by
  obtain ⟨r, hr⟩ := h.cond_key hα hα1 hf
  obtain ⟨C, hC, θ, hθ, hθ1, he⟩ := h.equi_dyn hβ hβ1 hg
  obtain ⟨D, hD⟩ : ∃ D, D = C * θ ^ (-((r : ℝ) * Nc)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ mul_nonneg hC (Real.rpow_nonneg hθ.le _)
  refine ⟨5 * D, by positivity, θ, hθ, hθ1, fun 𝒢 h𝒢 hp k a ha n => ?_⟩
  obtain ⟨hab, ν₁, h1, ν₀, h0, e⟩ := hr 𝒢 h𝒢 hp k a ha
  rw [e g G hg.meas hg.bdd n]
  have hb : ∀ ν ∈ T.cls P w B Nc r, |∫ x, g ((T.Fb P.sf)^[n] x) ∂ν| ≤ D * θ ^ n := fun ν hν => by
    have := he r ν hν n
    rw [hg0, sub_zero, sub_eq_add_neg, Real.rpow_add hθ, Real.rpow_natCast] at this
    rw [hD]; linarith
  have b1 := hb ν₁ h1
  have b0 := hb ν₀ h0
  have hm : |2 + ∫ x, a x ∂(T.flatMeasColl P.sf 𝒢)| ≤ 3 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hab
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two]
  have := mul_le_mul hm b1 (abs_nonneg _) (by norm_num)
  linarith

/-- **Paper `lem:CLT-cond`** (`eq:CLT-cond-b`) -/
theorem Setup.cond_cont (h : T.Setup P w k₀ C₀ B Nc) {α F G : ℝ} {f g : E3 × E3 → ℝ}
    (hα : P.γ ≤ α) (hα1 : α ≤ 1) (hf : T.DynHolder P.sf α F f) {S : Set (E3 × E3)}
    (hg : Measurable g) (hper : ∀ v x, g (tshift v x) = g x) (hG : ∀ x ∈ T.Sigma P.sf, |g x| ≤ G)
    (hS : IsClosed S) (hSper : IsPeriodic S) (hS0 : T.muFlat P.sf S = 0)
    (hc : ∀ x ∈ T.Sigma P.sf \ S, ContinuousWithinAt g (T.Sigma P.sf) x) :
    ∀ ε > 0, ∃ N : ℕ, ∀ 𝒢 : Coll, P.IsStdFamily w B 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
      ∀ (k : ℕ) (a : E3 × E3 → ℝ), T.PastLip P.sf f k a → ∀ n ≥ N,
        |∫ x, a x * g ((T.Fb P.sf)^[k + n] x) ∂(T.flatMeasColl P.sf 𝒢) -
          (∫ x, a x ∂(T.flatMeasColl P.sf 𝒢)) * ∫ x, g x ∂(T.muFlat P.sf)| ≤ ε := by
  obtain ⟨r, hr⟩ := h.cond_key hα hα1 hf
  intro ε hε
  obtain ⟨N, hN⟩ := h.equi_cont hg hper hG hS hSper hS0 hc r (ε / 5) (by positivity)
  refine ⟨N, fun 𝒢 h𝒢 hp k a ha n hn => ?_⟩
  obtain ⟨hab, ν₁, h1, ν₀, h0, e⟩ := hr 𝒢 h𝒢 hp k a ha
  rw [e g G hg hG n]
  have b1 := hN ν₁ h1 n hn
  have b0 := hN ν₀ h0 n hn
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, a x ∂(T.flatMeasColl P.sf 𝒢) := ⟨_, rfl⟩
  rw [← hm] at hab ⊢
  have hm3 : |2 + m| ≤ 3 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hab
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [show ∀ x y z : ℝ, (2 + m) * x - 2 * y - m * z = (2 + m) * (x - z) - 2 * (y - z) from
    fun _ _ _ => by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two]
  have := mul_le_mul hm3 b1 (abs_nonneg _) (by norm_num)
  linarith

end Table

end Billiard3D
