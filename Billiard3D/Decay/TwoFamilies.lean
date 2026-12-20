module

public import Billiard3D.Decay.Scheme
public import Billiard3D.Decay.Decay

/-!
# Two families (Paper `lem:close`, `prop:two-families`)

The functions of `HolderOn` are replaced by the functions `Table.lift`, with values in `[0,∞]`,
measurable and periodic.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {w : WParams} {A C H θ ε₁ B CR K α F : ℝ} {Nc : ℕ} {X : Sides → Prop}
  {f : E3 × E3 → ℝ}

/-- `f + F` on `Σ_♭`, and zero outside. -/
def lift (T : Table) (P : Params) (F : ℝ) (f : E3 × E3 → ℝ) : E3 × E3 → ℝ≥0∞ :=
  (T.Sigma P.sf).indicator fun x => ENNReal.ofReal (f x + F)

lemma lift_of_mem {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) :
    T.lift P F f x = ENNReal.ofReal (f x + F) := indicator_of_mem hx _

lemma mem_sigma_tshift (hT : T.Adm P) (v : Fin 3 → ℤ) (x : E3 × E3) :
    tshift v x ∈ T.Sigma P.sf ↔ x ∈ T.Sigma P.sf :=
  isPeriodic_of_invariant (fun _ _ h => hT.const.sep.sigma_tshift P.sf_lt_τmin h) v x

lemma measurable_lift (hT : T.Adm P) (hα : 0 < α) (hf : HolderOn (T.Sigma P.sf) α F f) :
    Measurable (T.lift P F f) := by
  have hS := hT.measurableSet_sigma
  have hc := hf.continuousOn hα
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · have e : (T.Sigma P.sf).domRestrict (T.lift P F f) =
        fun x : T.Sigma P.sf => ENNReal.ofReal ((T.Sigma P.sf).domRestrict f x + F) :=
      funext fun x => lift_of_mem x.2
    rw [e]
    exact ((continuousOn_iff_continuous_domRestrict.1 hc).measurable.add_const F).ennreal_ofReal
  · have e : (T.Sigma P.sf)ᶜ.domRestrict (T.lift P F f) = fun _ => 0 :=
      funext fun x => by rw [domRestrict_apply, lift, indicator_of_notMem x.2]
    rw [e]; exact measurable_const

lemma lift_tshift (hT : T.Adm P) (hf : HolderOn (T.Sigma P.sf) α F f) (v : Fin 3 → ℤ)
    (x : E3 × E3) : T.lift P F f (tshift v x) = T.lift P F f x := by
  by_cases hx : x ∈ T.Sigma P.sf
  · rw [lift_of_mem hx, lift_of_mem ((mem_sigma_tshift hT v x).2 hx), hf.periodic]
  · rw [lift, indicator_of_notMem hx, indicator_of_notMem fun h => hx ((mem_sigma_tshift hT v x).1 h)]

lemma lift_le (hf : HolderOn (T.Sigma P.sf) α F f) {x : E3 × E3} (hx : x ∈ T.Sigma P.sf) :
    T.lift P F f x ≤ ENNReal.ofReal (2 * F) := by
  rw [lift_of_mem hx]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hf.bound x hx)).2])

/-- The integral of `f` in terms of that of `Table.lift`. -/
lemma lintegral_lift (hα : 0 < α) (hT : T.Adm P) (hf : HolderOn (T.Sigma P.sf) α F f)
    {μ : Measure (E3 × E3)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ T.Sigma P.sf) :
    0 ≤ ∫ x, f x ∂μ + F ∧ ∫⁻ x, T.lift P F f x ∂μ = ENNReal.ofReal (∫ x, f x ∂μ + F) := by
  have hm : AEStronglyMeasurable f μ := by
    have h1 := (hf.continuousOn hα).aestronglyMeasurable (μ := μ) hT.measurableSet_sigma
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h1
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ F := by
    filter_upwards [hμ] with x hx using hf.bound x hx
  have hi : Integrable f μ := Integrable.of_bound hm F hb
  have hn : 0 ≤ᵐ[μ] fun x => f x + F := by
    filter_upwards [hμ] with x hx
    have := (abs_le.1 (hf.bound x hx)).1
    change 0 ≤ f x + F
    linarith
  have e : ∫ x, f x ∂μ + F = ∫ x, (f x + F) ∂μ := by
    rw [integral_add hi (integrable_const F), integral_const]
    simp
  rw [e]
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal (f := fun x => f x + F)
    (hi.add (integrable_const F)) hn).symm
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with x hx using lift_of_mem hx

lemma Track.lev_eq {𝒜 : ℕ → Coll} {Q : ∀ k, (𝒜 k).ι → E2 → ℝ} {M : ℕ → ℝ}
    (h : T.Track P w A C H θ 𝒜 Q M) (hT : T.Adm P) (hH : 0 ≤ H) (hθ : 0 < θ) (k : ℕ) :
    T.lev P 𝒜 Q k = T.wMeas P (𝒜 k) (Q k) + T.wMeas P (𝒜 k) fun _ _ => rk k :=
  wMeas_add hT (h.pairs k) (h.continuousOn hH hθ k) (fun _ => continuousOn_const)
    (fun i ξ hξ => (h.mem k i ξ hξ).1) fun _ _ _ => (rk_pos k).le

/-- The measures of `𝒫_r` are probability measures on `Σ_♭`. -/
lemma Track.plev_prob {𝒜 : ℕ → Coll} {Q : ∀ k, (𝒜 k).ι → E2 → ℝ} {M : ℕ → ℝ}
    (h : T.Track P w A C H θ 𝒜 Q M) (hT : T.Adm P) (hH : 0 ≤ H) (hθ : 0 < θ) {k : ℕ}
    (hM : 0 ≤ M k) : IsProbabilityMeasure (T.plev P 𝒜 Q M k) ∧
      ∀ᵐ x ∂(T.plev P 𝒜 Q M k), x ∈ T.Sigma P.sf := by
  have hs := rk_pos k
  refine ⟨⟨?_⟩, Measure.ae_smul_measure (h.ae_sigma_lev hT k) _⟩
  rw [plev, smul_apply, h.lev_univ hT hH hθ hM, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

namespace SchemeHyp

variable (S : T.SchemeHyp P w A C H θ ε₁ B CR K Nc X)
include S

lemma coupled_prob {r : ℕ} {x : Measure (E3 × E3) × Measure (E3 × E3)}
    (hx : x ∈ T.coupled P X Nc r) :
    (IsProbabilityMeasure x.1 ∧ ∀ᵐ y ∂x.1, y ∈ T.Sigma P.sf) ∧
      IsProbabilityMeasure x.2 ∧ ∀ᵐ y ∂x.2, y ∈ T.Sigma P.sf := by
  obtain ⟨⟨𝒜, 𝒜', Q, Q', M⟩, hX, rfl⟩ := hx
  have h := S.paired _ hX
  dsimp only at h ⊢
  have hH : 0 ≤ H := by linarith [S.one_le_H]
  have hM : 0 ≤ M (r * Nc) := by linarith [h.masses.ge (r * Nc)]
  exact ⟨h.left.plev_prob S.adm hH S.θ_pos hM, h.right.plev_prob S.adm hH S.θ_pos hM⟩

/-- Paper `lem:close`, for the functions `Table.lift`. -/
lemma close_lift {r : ℕ} {x : Measure (E3 × E3) × Measure (E3 × E3)}
    (hx : x ∈ T.coupled P X Nc r) (hα : 0 < α) (hα1 : α ≤ 1) (hF : 0 ≤ F)
    (hf : HolderOn (T.Sigma P.sf) α F f) :
    ∫⁻ y, T.lift P F f y ∂x.1 ≤ ∫⁻ y, T.lift P F f y ∂x.2 +
        ENNReal.ofReal (2 * F * (max θ (1 / 2) ^ Nc) ^ (α * r)) ∧
      ∫⁻ y, T.lift P F f y ∂x.2 ≤ ∫⁻ y, T.lift P F f y ∂x.1 +
        ENNReal.ofReal (2 * F * (max θ (1 / 2) ^ Nc) ^ (α * r)) := by
  obtain ⟨⟨𝒜, 𝒜', Q, Q', M⟩, hX, rfl⟩ := hx
  have h := S.paired _ hX
  dsimp only at h ⊢
  have hT := S.adm
  have hθ := S.θ_pos
  have hH : 0 ≤ H := by linarith [S.one_le_H]
  obtain ⟨k, hk⟩ : ∃ k, k = r * Nc := ⟨_, rfl⟩
  rw [← hk]
  have hs := rk_pos k
  obtain ⟨a, ha⟩ : ∃ a, a = M k + rk k := ⟨_, rfl⟩
  have hM := h.masses.ge k
  have ha2 : 1 / 2 ≤ a := by rw [ha]; linarith
  have ha0 : 0 < a := by linarith
  have hMa : M k ≤ a := by rw [ha]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = F * (θ ^ k) ^ α := ⟨_, rfl⟩
  have hθk : 0 < θ ^ k := pow_pos hθ k
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hgm := measurable_lift hT hα hf
  have hcl := h.close k (T.lift P F f) (ENNReal.ofReal c) hgm (lift_tshift hT hf)
    fun x hx y hy hxy => by
      rw [lift_of_mem hx, lift_of_mem hy, ← ENNReal.ofReal_add
        (by linarith [(abs_le.1 (hf.bound y hy)).1]) hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (le_abs_self _).trans (hf.holder x hx y hy)
      have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxy hα.le) hF
      rw [← hc] at h2
      linarith
  -- the small uncoupled mass
  have small : ∀ {ℬ : ℕ → Coll} {R : ∀ k, (ℬ k).ι → E2 → ℝ}, T.Track P w A C H θ ℬ R M →
      ∫⁻ y, T.lift P F f y ∂(T.wMeas P (ℬ k) fun _ _ => rk k) ≤
        ENNReal.ofReal (2 * F * rk k) := fun {ℬ R} h' => by
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2 * F)) ?_).trans ?_
    · filter_upwards [ae_sigma_wMeas hT (h'.pairs k) _] with y hy using lift_le hf hy
    · rw [lintegral_const, wMeas_const_univ hT (h'.family k) (h'.pairs k) fun _ => rk k,
        ENNReal.tsum_mul_right, Coll.sum_p_eq (h'.family k), one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
  -- the number
  have num : a⁻¹ * (c * M k + 2 * F * rk k) ≤ 2 * F * (max θ (1 / 2) ^ Nc) ^ (α * r) := by
    obtain ⟨m, hm⟩ : ∃ m, m = max θ (1 / 2) ^ k := ⟨_, rfl⟩
    have hmax1 : max θ (1 / 2) ≤ 1 := max_le S.θ_le (by norm_num)
    have hmax0 : 0 < max θ (1 / 2) := hθ.trans_le (le_max_left _ _)
    have hm0 : 0 < m := by rw [hm]; positivity
    have hm1 : m ≤ 1 := by rw [hm]; exact pow_le_one₀ hmax0.le hmax1
    have e : (max θ (1 / 2) ^ Nc) ^ (α * r) = m ^ α := by
      rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, ← pow_mul, hm, hk,
        mul_comm Nc]
    have g1 : (θ ^ k) ^ α ≤ m ^ α := by
      rw [hm]
      exact Real.rpow_le_rpow hθk.le (pow_le_pow_left₀ hθ.le (le_max_left _ _) _) hα.le
    have g2 : rk k ≤ m ^ α / 256 := by
      have k1 : ((1 : ℝ) / 2) ^ k ≤ m := by
        rw [hm]; exact pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
      have k2 : m ≤ m ^ α := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hα1
        rwa [Real.rpow_one] at this
      unfold rk; linarith
    have g0 := Real.rpow_nonneg hm0.le α
    rw [e, inv_mul_le_iff₀ ha0]
    have g3 : c * M k ≤ F * m ^ α * a := by
      rw [hc]; gcongr
    have g4 : 2 * F * rk k ≤ 2 * F * (m ^ α / 256) := by gcongr
    have g5 : 0 ≤ F * m ^ α := by positivity
    have g6 : F * m ^ α * (1 / 2) ≤ F * m ^ α * a := by gcongr
    linarith
  -- one inequality
  have key : ∀ {ℬ ℬ' : ℕ → Coll} {R : ∀ k, (ℬ k).ι → E2 → ℝ} {R' : ∀ k, (ℬ' k).ι → E2 → ℝ},
      T.Track P w A C H θ ℬ R M → T.Track P w A C H θ ℬ' R' M →
      ∫⁻ x, T.lift P F f x ∂(T.wMeas P (ℬ k) (R k)) ≤
        ∫⁻ x, T.lift P F f x ∂(T.wMeas P (ℬ' k) (R' k)) + ENNReal.ofReal c * ENNReal.ofReal (M k) →
      ∫⁻ y, T.lift P F f y ∂(T.plev P ℬ R M k) ≤ ∫⁻ y, T.lift P F f y ∂(T.plev P ℬ' R' M k) +
        ENNReal.ofReal (2 * F * (max θ (1 / 2) ^ Nc) ^ (α * r)) := by
    intro ℬ ℬ' R R' t t' hle
    rw [plev, plev, lintegral_smul_measure, lintegral_smul_measure, t.lev_eq hT hH hθ,
      t'.lev_eq hT hH hθ, lintegral_add_measure, lintegral_add_measure, ← ha, smul_eq_mul,
      smul_eq_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_right le_self_add _) (ENNReal.ofReal_le_ofReal num))
    rw [ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), ← mul_add]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc0, ← add_assoc]
    exact add_le_add hle (small t)
  exact ⟨key h.left h.right hcl.1, key h.right h.left hcl.2⟩

/-- **Paper `lem:close`** The measures of a pair of `𝒫_r` are close, `ϑ_c = max{ϑ,1/2}^{N_c}`. -/
theorem close {r : ℕ} {π π' : Measure (E3 × E3)} (hx : (π, π') ∈ T.coupled P X Nc r)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HolderOn (T.Sigma P.sf) α F f) :
    |∫ y, f y ∂π - ∫ y, f y ∂π'| ≤ 2 * F * (max θ (1 / 2) ^ Nc) ^ (α * r) := by
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := S.coupled_prob hx
  dsimp only at p1 p2 p3 p4
  have hF : 0 ≤ F := by
    obtain ⟨y, hy⟩ := p2.exists
    exact (abs_nonneg _).trans (hf.bound y hy)
  obtain ⟨h1, h2⟩ := S.close_lift hx hα hα1 hF hf
  have hq : 0 ≤ 2 * F * (max θ (1 / 2) ^ Nc) ^ (α * r) := by
    have := S.θ_pos.trans_le (le_max_left θ (1 / 2))
    positivity
  obtain ⟨a1, a2⟩ := lintegral_lift hα S.adm hf p2
  obtain ⟨a3, a4⟩ := lintegral_lift hα S.adm hf p4
  dsimp only at h1 h2
  rw [a2, a4, ← ENNReal.ofReal_add a3 hq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [a2, a4, ← ENNReal.ofReal_add a1 hq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The two measures of a decomposition, tested with a Hölder function. -/
lemma decomp_le {ν ν' : Measure (E3 × E3)} [IsProbabilityMeasure ν] {c u : ℕ → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hD : T.Decomp P w B X Nc ν ν' c u) (hα : 0 < α)
    (hα1 : α ≤ 1) (hF : 0 ≤ F) (hf : HolderOn (T.Sigma P.sf) α F f) (hu : ∀ r, 0 ≤ u r) {a : ℝ}
    (ha : 0 ≤ a) (R : ℕ) (hsu : Summable u) (hua : ∑' s, u s ≤ a)
    (hca : ∑ s ∈ Finset.range (R + 1), c s ≤ 4 * (4 / 3) ^ R * a) :
    ∫⁻ y, T.lift P F f y ∂ν ≤ ∫⁻ y, T.lift P F f y ∂ν' +
      ENNReal.ofReal (2 * F * (5 * (4 / 3) ^ R * a + (max θ (1 / 2) ^ Nc) ^ (α * R))) ∧
    ∫⁻ y, T.lift P F f y ∂ν' ≤ ∫⁻ y, T.lift P F f y ∂ν +
      ENNReal.ofReal (2 * F * (5 * (4 / 3) ^ R * a + (max θ (1 / 2) ^ Nc) ^ (α * R))) := by
  obtain ⟨π, π', ω, ω', h1, h2, h3, h4⟩ := hD
  have hT := S.adm
  have hgm := measurable_lift hT hα hf
  have hgp := lift_tshift hT hf
  rw [h3 _ hgm hgp, h4 _ hgm hgp]
  obtain ⟨q, hq⟩ : ∃ q, q = max θ (1 / 2) ^ Nc := ⟨_, rfl⟩
  have hmax0 : 0 < max θ (1 / 2) := S.θ_pos.trans_le (le_max_left _ _)
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq]; exact pow_le_one₀ hmax0.le (max_le S.θ_le (by norm_num))
  rw [← hq]
  -- the total coupled mass
  have hmass : ∑' r, ENNReal.ofReal (c r) ≤ 1 := by
    have k1 := h3 (fun _ => 1) measurable_const fun _ _ => rfl
    rw [lintegral_one, measure_univ] at k1
    rw [k1]
    refine le_trans (le_of_eq (tsum_congr fun r => ?_)) le_self_add
    rcases (hc r).eq_or_lt with h | h
    · rw [← h]; simp
    · have := (S.coupled_prob (h1 r h)).1.1
      dsimp only at this
      rw [lintegral_one, measure_univ, mul_one]
  have hR0 : 0 ≤ q ^ (α * R) := by positivity
  have main : ∀ (μ μ' κ κ' : ℕ → Measure (E3 × E3)),
      (∀ r, 0 < c r → ∫⁻ y, T.lift P F f y ∂(μ r) ≤ ∫⁻ y, T.lift P F f y ∂(μ' r) +
        ENNReal.ofReal (2 * F * q ^ (α * r))) → (∀ r, 0 < u r → κ r ∈ T.cls P w B Nc r) →
      ∑' r, ENNReal.ofReal (c r) * ∫⁻ y, T.lift P F f y ∂(μ r) +
          ∑' r, ENNReal.ofReal (u r) * ∫⁻ y, T.lift P F f y ∂(κ r) ≤
        ∑' r, ENNReal.ofReal (c r) * ∫⁻ y, T.lift P F f y ∂(μ' r) +
          ∑' r, ENNReal.ofReal (u r) * ∫⁻ y, T.lift P F f y ∂(κ' r) +
        ENNReal.ofReal (2 * F * (5 * (4 / 3) ^ R * a + q ^ (α * R))) := by
    intro μ μ' κ κ' m1 m2
    have t1 : ∀ r, ENNReal.ofReal (c r) * ∫⁻ y, T.lift P F f y ∂(μ r) ≤
        ENNReal.ofReal (c r) * ∫⁻ y, T.lift P F f y ∂(μ' r) +
          ((if r ∈ Finset.range (R + 1) then ENNReal.ofReal (2 * F) * ENNReal.ofReal (c r) else 0) +
            ENNReal.ofReal (2 * F * q ^ (α * R)) * ENNReal.ofReal (c r)) := fun r => by
      rcases (hc r).eq_or_lt with h | h
      · rw [← h]; simp
      · refine (mul_le_mul_right (m1 r h) _).trans ?_
        rw [mul_add]
        refine add_le_add le_rfl ?_
        rw [mul_comm]
        split_ifs with hr
        · refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) le_self_add
          exact mul_le_of_le_one_right (by positivity)
            (Real.rpow_le_one hq0.le hq1 (by positivity))
        · rw [zero_add]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 ?_)
            (by positivity)
          have : R ≤ r := by rw [Finset.mem_range] at hr; omega
          have : (R : ℝ) ≤ r := by exact_mod_cast this
          gcongr
    have t2 : ∑' r, ENNReal.ofReal (u r) * ∫⁻ y, T.lift P F f y ∂(κ r) ≤
        ENNReal.ofReal (2 * F * a) := by
      calc _ ≤ ∑' r, ENNReal.ofReal (u r) * ENNReal.ofReal (2 * F) := by
            refine tsum_le_tsum fun r => ?_
            rcases (hu r).eq_or_lt with h | h
            · rw [← h]; simp
            · obtain ⟨g1, g2, -⟩ := m2 r h
              refine mul_le_mul_right ((lintegral_mono_ae
                (g := fun _ => ENNReal.ofReal (2 * F)) ?_).trans ?_) _
              · filter_upwards [g2] with y hy using lift_le hf hy
              · rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := by
            rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hu hsu,
              ← ENNReal.ofReal_mul (tsum_nonneg hu), mul_comm]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hua (by positivity))
    have t3 : ∑' r, (if r ∈ Finset.range (R + 1) then
        ENNReal.ofReal (2 * F) * ENNReal.ofReal (c r) else 0) ≤
        ENNReal.ofReal (2 * F * (4 * (4 / 3) ^ R * a)) := by
      rw [tsum_eq_sum (s := Finset.range (R + 1)) fun r hr => ite_eq_right hr,
        Finset.sum_congr rfl fun r hr => ite_eq_left hr, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg fun r _ => hc r, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hca (by positivity))
    have t4 : ∑' r, ENNReal.ofReal (2 * F * q ^ (α * R)) * ENNReal.ofReal (c r) ≤
        ENNReal.ofReal (2 * F * q ^ (α * R)) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_of_le_one_right' hmass
    have e1 : 2 * F * (4 * (4 / 3) ^ R * a) + 2 * F * q ^ (α * R) + 2 * F * a ≤
        2 * F * (5 * (4 / 3) ^ R * a + q ^ (α * R)) := by
      have : (1 : ℝ) ≤ (4 / 3) ^ R := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * F * a)
      linarith
    calc _ ≤ (∑' r, ENNReal.ofReal (c r) * ∫⁻ y, T.lift P F f y ∂(μ' r) +
          (ENNReal.ofReal (2 * F * (4 * (4 / 3) ^ R * a)) + ENNReal.ofReal (2 * F * q ^ (α * R)))) +
          ENNReal.ofReal (2 * F * a) := by
          refine add_le_add ((tsum_le_tsum t1).trans ?_) t2
          rw [tsum_add, tsum_add]
          exact add_le_add le_rfl (add_le_add t3 t4)
      _ = ∑' r, ENNReal.ofReal (c r) * ∫⁻ y, T.lift P F f y ∂(μ' r) +
          ENNReal.ofReal (2 * F * (4 * (4 / 3) ^ R * a) + 2 * F * q ^ (α * R) + 2 * F * a) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]
      _ ≤ _ := add_le_add le_self_add (ENNReal.ofReal_le_ofReal e1)
  refine ⟨main π π' ω ω' (fun r h => ?_) fun r h => (h2 r h).1,
    main π' π ω' ω (fun r h => ?_) fun r h => (h2 r h).2⟩
  · have := (S.close_lift (h1 r h) hα hα1 hF hf).1; rwa [← hq] at this
  · have := (S.close_lift (h1 r h) hα hα1 hF hf).2; rwa [← hq] at this

omit S in
/-- The integral of a Hölder function composed with `𝓕_♭^n`. -/
lemma integral_iterate (hT : T.Adm P) (hα : 0 < α) (hf : HolderOn (T.Sigma P.sf) α F f)
    {ν : Measure (E3 × E3)} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ T.Sigma P.sf) (n : ℕ) :
    ∫ x, f ((T.Fb P.sf)^[n] x) ∂ν = ∫ x, f x ∂(Measure.map (T.Fb P.sf)^[n] ν) ∧
      |∫ x, f x ∂(Measure.map (T.Fb P.sf)^[n] ν)| ≤ F := by
  obtain ⟨k1, k2⟩ := hT.iterate_Fb_ae hν n
  have hp : IsProbabilityMeasure (Measure.map (T.Fb P.sf)^[n] ν) :=
    (Measure.isProbabilityMeasure_map_iff k1).2 inferInstance
  have hm : AEStronglyMeasurable f (Measure.map (T.Fb P.sf)^[n] ν) := by
    have h1 := (hf.continuousOn hα).aestronglyMeasurable (μ := Measure.map (T.Fb P.sf)^[n] ν)
      hT.measurableSet_sigma
    rwa [Measure.restrict_eq_self_of_ae_mem k2] at h1
  refine ⟨(integral_map k1 hm).symm, ?_⟩
  have := norm_integral_le_of_norm_le_const (C := F) (μ := Measure.map (T.Fb P.sf)^[n] ν) (f := f)
    (by filter_upwards [k2] with x hx using hf.bound x hx)
  simpa using this

/-- A measure of the class `𝒰_r` becomes the measure of a standard family after `r` units of
time. -/
lemma map_zero (r : ℕ) : ∀ ν ∈ T.cls P w B Nc r,
    Measure.map (T.Fb P.sf)^[r * Nc] ν ∈ T.cls P w B Nc 0 := by
  induction r with
  | zero => intro ν hν; rw [zero_mul, Function.iterate_zero, Measure.map_id]; exact hν
  | succ r ih =>
    intro ν hν
    rw [add_mul, one_mul, add_comm, S.adm.map_iterate_add hν.2.1]
    exact ih _ (S.map_cls r ν hν)

/-- Paper `prop:two-families` (from the masses that enter the coupling, `Table.Enters`; `hstd` is
the remark that a standard family is standard after `N_c` collisions or more). -/
theorem twoFamilies {p : ℝ} {r₀ : ℕ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hE : T.Enters P w B X Nc p r₀) (hstd : ∀ j, Nc ≤ j → ∀ ν ∈ T.cls P w B Nc 0,
      Measure.map (T.Fb P.sf)^[j] ν ∈ T.cls P w B Nc 0) : T.TwoFamilies P w B Nc := by
  have hT := S.adm
  obtain ⟨K', hK'⟩ := S.scheme hp hp2 hE
  obtain ⟨ψ, υ, hψ, hυ0, hυ1, hcon⟩ := contraction K'
  -- the iteration
  have iter : ∀ ν ∈ T.cls P w B Nc 0, ∀ ν' ∈ T.cls P w B Nc 0, ∀ m : ℕ, ∃ c u : ℕ → ℝ,
      (∀ r, 0 ≤ c r) ∧ (∀ r, 0 ≤ u r) ∧ T.Decomp P w B X Nc
        (Measure.map (T.Fb P.sf)^[m * Nc] ν) (Measure.map (T.Fb P.sf)^[m * Nc] ν') c u ∧
        starNorm ψ c u ≤ ENNReal.ofReal (υ ^ m) := by
    intro ν hν ν' hν' m
    induction m with
    | zero =>
      refine ⟨fun _ => 0, fun r => if r = 0 then 1 else 0, fun _ => le_rfl, fun r => ?_,
        ⟨fun _ => 0, fun _ => 0, fun _ => ν, fun _ => ν', fun r h => absurd h (lt_irrefl _),
          fun r h => ?_, fun f _ _ => ?_, fun f _ _ => ?_⟩, ?_⟩
      · dsimp only; split_ifs <;> norm_num
      · dsimp only at h ⊢
        by_cases h' : r = 0
        · rw [h']; exact ⟨hν, hν'⟩
        · rw [ite_eq_right h'] at h; exact absurd h (lt_irrefl _)
      · rw [zero_mul, Function.iterate_zero, Measure.map_id,
          tsum_eq_single (f := fun r => ENNReal.ofReal (if r = 0 then 1 else 0) * _) 0
            fun r hr => by rw [ite_eq_right hr]; simp]
        simp
      · rw [zero_mul, Function.iterate_zero, Measure.map_id,
          tsum_eq_single (f := fun r => ENNReal.ofReal (if r = 0 then 1 else 0) * _) 0
            fun r hr => by rw [ite_eq_right hr]; simp]
        simp
      · rw [starNorm_start, pow_zero, ENNReal.ofReal_one]
    | succ m ih =>
      obtain ⟨c, u, h1, h2, h3, h4⟩ := ih
      obtain ⟨c', u', k1, k2⟩ := hK' _ _ c u (hT.iterate_Fb_ae hν.2.1 _).2
        (hT.iterate_Fb_ae hν'.2.1 _).2 h1 h2 h3
      obtain ⟨n1, n2⟩ := k1.nonneg h1 h2
      refine ⟨c', u', n1, n2, ?_, (hcon _ _ _ _ h1 h2 k1).trans ?_⟩
      · rw [add_mul, one_mul, hT.map_iterate_add hν.2.1, hT.map_iterate_add hν'.2.1]
        exact k2
      · rw [pow_succ', ENNReal.ofReal_mul hυ0.le]
        exact mul_le_mul_right h4 _
  intro α hα hα1
  have hN1 := S.one_le_Nc
  have hN : (1 : ℝ) ≤ Nc := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < Nc := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = υ ^ (α / (2 * Nc)) := ⟨_, rfl⟩
  refine ⟨38 / 3 * υ ^ (-α), by positivity, κ, by rw [hκ]; positivity, ?_, ?_⟩
  · rw [hκ]; exact Real.rpow_lt_one hυ0.le hυ1 (by positivity)
  intro r n ν hν ν' hν' f F hf
  have pν := hν.1
  have pν' := hν'.1
  obtain ⟨i1, b1⟩ := integral_iterate hT hα hf hν.2.1 n
  obtain ⟨i2, b2⟩ := integral_iterate hT hα hf hν'.2.1 n
  rw [i1, i2]
  have hF : 0 ≤ F := (abs_nonneg _).trans b1
  -- the rate
  have rate : ∀ x m : ℝ, x ≤ (m + 2) * Nc →
      38 / 3 * υ ^ (α * m / 2) * F ≤ 38 / 3 * υ ^ (-α) * F * κ ^ x := fun x m hx => by
    have e : κ ^ x = υ ^ (α / (2 * Nc) * x) := by rw [hκ, ← Real.rpow_mul hυ0.le]
    have h1 : α / (2 * Nc) * x ≤ α * m / 2 + α := by
      calc _ ≤ α / (2 * Nc) * ((m + 2) * Nc) := by gcongr
        _ = _ := by field_simp
    have h2 := Real.rpow_le_rpow_of_exponent_ge hυ0 hυ1.le h1
    rw [Real.rpow_add hυ0] at h2
    have h3 : υ ^ (-α) * υ ^ α = 1 := by rw [← Real.rpow_add hυ0]; simp
    have h4 := Real.rpow_pos_of_pos hυ0 (-α)
    have h5 : υ ^ (α * m / 2) ≤ υ ^ (-α) * κ ^ x := by
      rw [e]
      calc υ ^ (α * m / 2) = υ ^ (-α) * (υ ^ (α * m / 2) * υ ^ α) := by
            rw [mul_left_comm, h3, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 h4.le
    calc _ ≤ 38 / 3 * (υ ^ (-α) * κ ^ x) * F := by gcongr
      _ = _ := by ring
  rcases lt_or_ge n ((r + 1) * Nc) with hn | hn
  · have h1 : (n : ℝ) - r * Nc ≤ ((0 : ℝ) + 2) * Nc := by
      have : (n : ℝ) < (r + 1) * Nc := by exact_mod_cast hn
      linarith
    refine le_trans ?_ (rate _ 0 h1)
    rw [mul_zero, zero_div, Real.rpow_zero]
    have := abs_sub (∫ x, f x ∂(Measure.map (T.Fb P.sf)^[n] ν))
      (∫ x, f x ∂(Measure.map (T.Fb P.sf)^[n] ν'))
    linarith
  -- the times
  obtain ⟨l, rfl⟩ : ∃ l, n = r * Nc + l := ⟨n - r * Nc, by rw [add_mul] at hn; omega⟩
  have hl : Nc ≤ l := by rw [add_mul, one_mul] at hn; omega
  obtain ⟨m, hm⟩ : ∃ m, l / Nc = m + 1 :=
    ⟨l / Nc - 1, by have := Nat.div_pos hl (by omega); omega⟩
  obtain ⟨j, hj⟩ : ∃ j, j = l % Nc + Nc := ⟨_, rfl⟩
  have hlj : l = j + m * Nc := by
    have h1 := Nat.div_add_mod l Nc
    rw [hm, mul_add, mul_one, mul_comm Nc] at h1
    omega
  have hj2 : j < 2 * Nc := by have := Nat.mod_lt l (by omega : 0 < Nc); omega
  have hx : ((r * Nc + l : ℕ) : ℝ) - r * Nc ≤ ((m : ℝ) + 2) * Nc := by
    have : l ≤ (m + 2) * Nc := by rw [hlj, add_mul]; omega
    have : (l : ℝ) ≤ (m + 2) * Nc := by exact_mod_cast this
    push_cast
    linarith
  refine le_trans ?_ (rate _ m hx)
  have c1 := hstd j (by omega) _ (S.map_zero r ν hν)
  have c2 := hstd j (by omega) _ (S.map_zero r ν' hν')
  have e : ∀ μ ∈ T.cls P w B Nc r, Measure.map (T.Fb P.sf)^[r * Nc + l] μ =
      Measure.map (T.Fb P.sf)^[m * Nc] (Measure.map (T.Fb P.sf)^[j]
        (Measure.map (T.Fb P.sf)^[r * Nc] μ)) := fun μ hμ => by
    rw [hT.map_iterate_add hμ.2.1, hlj, hT.map_iterate_add (S.map_zero r μ hμ).2.1]
  obtain ⟨c, u, h1, h2, h3, h4⟩ := iter _ c1 _ c2 m
  rw [← e ν hν, ← e ν' hν'] at h3
  obtain ⟨g1, g2, g3⟩ := masses_le hψ.le (by positivity) h1 h2 h4
  have hmax : max θ (1 / 2) ^ Nc ≤ 1 / 2 := by
    rcases max_choice θ (1 / 2) with h | h <;> rw [h]
    · exact S.θ_pow
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hN1
      rwa [pow_one] at this
  have hmax0 : 0 ≤ max θ (1 / 2) ^ Nc := pow_nonneg (S.θ_pos.le.trans (le_max_left _ _)) _
  obtain ⟨R, hR⟩ := two_families_rate hυ0 hυ1 hmax0 hmax hα hα1 m
  obtain ⟨k1, k2⟩ := hT.iterate_Fb_ae hν.2.1 (r * Nc + l)
  obtain ⟨k1', k2'⟩ := hT.iterate_Fb_ae hν'.2.1 (r * Nc + l)
  have q1 : IsProbabilityMeasure (Measure.map (T.Fb P.sf)^[r * Nc + l] ν) :=
    (Measure.isProbabilityMeasure_map_iff k1).2 inferInstance
  have q2 : IsProbabilityMeasure (Measure.map (T.Fb P.sf)^[r * Nc + l] ν') :=
    (Measure.isProbabilityMeasure_map_iff k1').2 inferInstance
  obtain ⟨d1, d2⟩ := S.decomp_le h1 h3 hα hα1 hF hf h2 (by positivity) R g1 g2 (g3 R)
  obtain ⟨a1, a2⟩ := lintegral_lift hα hT hf k2
  obtain ⟨a3, a4⟩ := lintegral_lift hα hT hf k2'
  have hX : 0 ≤ 2 * F * (5 * (4 / 3) ^ R * υ ^ m + (max θ (1 / 2) ^ Nc) ^ (α * R)) := by
    positivity
  rw [a2, a4, ← ENNReal.ofReal_add a3 hX, ENNReal.ofReal_le_ofReal_iff (by positivity)] at d1
  rw [a2, a4, ← ENNReal.ofReal_add a1 hX, ENNReal.ofReal_le_ofReal_iff (by positivity)] at d2
  have := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * F)
  rw [abs_le]
  constructor <;> linarith

end SchemeHyp

end Table

end Billiard3D
