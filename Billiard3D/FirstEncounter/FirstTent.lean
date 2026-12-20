module

public import Billiard3D.FirstEncounter.FirstMass

/-!
# The tents and the coupling (proof of Paper `prop:first`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

section Density

variable {P : Params} {ℓ : StdPair}

lemma Params.IsStdPair.ρ_le_two (h : P.IsStdPair ℓ)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) {z w : E2} (hz : z ∈ ℓ.D) (hw : w ∈ ℓ.D) :
    ℓ.ρ z ≤ 2 * ℓ.ρ w := by
  have k : Real.exp (P.c * ‖ℓ.pos z - ℓ.pos w‖ ^ P.γ) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.2 (le_trans ?_ hδ)
    have := P.c_pos
    have := P.γ_pos
    gcongr
    exact (h.graph.norm_pos_sub_lt hz hw).le
  calc ℓ.ρ z ≤ ℓ.ρ w * _ := h.ρ_le hz hw
    _ ≤ ℓ.ρ w * 2 := mul_le_mul_of_nonneg_left k (h.ρ_pos w hw).le
    _ = _ := mul_comm _ _

/-- The bounds of the density: `1/(2πδ²) ≤ ρ`, and `ρ ≤ 2/(πr²)` if `D` contains a disc of
radius `r`. -/
lemma Params.IsStdPair.density_bounds (h : P.IsStdPair ℓ)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) :
    (∀ ξ ∈ ℓ.D, (2 * Real.pi * P.δ ^ 2)⁻¹ ≤ ℓ.ρ ξ) ∧
      ∀ ξ₀ r, 0 < r → ball ξ₀ r ⊆ ℓ.D → ∀ ξ ∈ ℓ.D, ℓ.ρ ξ ≤ 2 / (Real.pi * r ^ 2) := by
  have hδ0 := P.δ_pos
  have hπ := Real.pi_pos
  have hsub : ℓ.D ⊆ ball 0 P.δ := fun ξ hξ => by
    rw [mem_ball_zero_iff]; exact h.graph.norm_lt hξ
  have hfin : volume ℓ.D ≠ ∞ := ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hV : volume.real ℓ.D ≤ Real.pi * P.δ ^ 2 := by
    rw [← volume_real_ball 0 hδ0]
    exact measureReal_mono hsub measure_ball_lt_top.ne
  have hD := h.graph.measurableSet
  have hi := h.integrableOn_ρ
  have hc : ∀ c : ℝ, ∫ _ξ in ℓ.D, c = volume.real ℓ.D * c := fun c => by
    rw [setIntegral_const, smul_eq_mul]
  refine ⟨fun ξ hξ => ?_, fun ξ₀ r hr hb ξ hξ => ?_⟩
  · have h1 : 1 ≤ volume.real ℓ.D * (2 * ℓ.ρ ξ) := by
      rw [← hc, ← h.integral_one]
      exact setIntegral_mono_on hi (integrableOn_const hfin) hD fun ζ hζ => h.ρ_le_two hδ hζ hξ
    have h2 := h.ρ_pos ξ hξ
    have h3 := mul_le_mul_of_nonneg_right hV (by linarith : 0 ≤ 2 * ℓ.ρ ξ)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  · have h1 : volume.real ℓ.D * ℓ.ρ ξ ≤ 2 := by
      rw [← hc]
      calc ∫ _ζ in ℓ.D, ℓ.ρ ξ ≤ ∫ ζ in ℓ.D, 2 * ℓ.ρ ζ :=
            setIntegral_mono_on (integrableOn_const hfin) (hi.const_mul 2) hD
              fun ζ hζ => h.ρ_le_two hδ hξ hζ
        _ = 2 := by rw [integral_const_mul, h.integral_one, mul_one]
    have h2 : Real.pi * r ^ 2 ≤ volume.real ℓ.D := by
      rw [← volume_real_ball ξ₀ hr]
      exact measureReal_mono hb hfin
    have h3 := mul_le_mul_of_nonneg_right h2 (h.ρ_pos ξ hξ).le
    rw [le_div_iff₀ (by positivity)]
    linarith

end Density

/-- The tent `max{0, 1 - ‖ξ - ξ₀‖/r}`. -/
def tent (ξ₀ : E2) (r : ℝ) (ξ : E2) : ℝ := max 0 (1 - ‖ξ - ξ₀‖ / r)

section Tent

variable {ξ₀ : E2} {r : ℝ}

lemma continuous_tent : Continuous (tent ξ₀ r) := by
  unfold tent; fun_prop

lemma tent_nonneg (ξ : E2) : 0 ≤ tent ξ₀ r ξ := le_max_left _ _

lemma tent_le_one (hr : 0 < r) (ξ : E2) : tent ξ₀ r ξ ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tent_pos (hr : 0 < r) {ξ : E2} (h : 0 < tent ξ₀ r ξ) : ‖ξ - ξ₀‖ < r := by
  rcases lt_max_iff.1 h with h | h
  · exact absurd h (lt_irrefl _)
  · rwa [sub_pos, div_lt_one hr] at h

lemma abs_tent_sub_le (hr : 0 < r) (ξ ζ : E2) :
    |tent ξ₀ r ξ - tent ξ₀ r ζ| ≤ ‖ξ - ζ‖ / r := by
  have h := abs_max_sub_max_le_abs (1 - ‖ξ - ξ₀‖ / r) (1 - ‖ζ - ξ₀‖ / r) 0
  rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h
  refine h.trans ?_
  have e : 1 - ‖ξ - ξ₀‖ / r - (1 - ‖ζ - ξ₀‖ / r) = (‖ζ - ξ₀‖ - ‖ξ - ξ₀‖) / r := by ring
  rw [e, abs_div, abs_of_pos hr]
  gcongr
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_right, norm_sub_rev]

/-- The integral of the tent. -/
lemma Params.IsStdPair.lintegral_tent_ge {P : Params} {ℓ : StdPair} (h : P.IsStdPair ℓ)
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) (hr : 0 < r) (hb : ball ξ₀ r ⊆ ℓ.D) {α : ℝ}
    (hα : 0 ≤ α) : ENNReal.ofReal (α * (r ^ 2 / (16 * P.δ ^ 2))) ≤
      ∫⁻ ξ, ENNReal.ofReal (α * tent ξ₀ r ξ) ∂ℓ.chartMeas := by
  have hδ0 := P.δ_pos
  have hπ := Real.pi_pos
  have hbD : ball ξ₀ (r / 2) ⊆ ℓ.D := (ball_subset_ball (by linarith)).trans hb
  have h1 : ENNReal.ofReal (r ^ 2 / (8 * P.δ ^ 2)) ≤ ℓ.chartMeas (ball ξ₀ (r / 2)) := by
    rw [h.chartMeas_eq measurableSet_ball hbD]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r ^ 2 / (8 * P.δ ^ 2) = ∫ _ξ in ball ξ₀ (r / 2), (2 * Real.pi * P.δ ^ 2)⁻¹ := by
          rw [setIntegral_const, volume_real_ball _ (by positivity), smul_eq_mul]
          field_simp
          ring
      _ ≤ _ := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (h.integrableOn_ρ.mono_set hbD) measurableSet_ball
          fun ξ hξ => (h.density_bounds hδ).1 ξ (hbD hξ)
  calc _ = ENNReal.ofReal (α * (1 / 2)) * ENNReal.ofReal (r ^ 2 / (8 * P.δ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
    _ ≤ ENNReal.ofReal (α * (1 / 2)) * ℓ.chartMeas (ball ξ₀ (r / 2)) := by gcongr
    _ = ∫⁻ _ξ in ball ξ₀ (r / 2), ENNReal.ofReal (α * (1 / 2)) ∂ℓ.chartMeas :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ξ in ball ξ₀ (r / 2), ENNReal.ofReal (α * tent ξ₀ r ξ) ∂ℓ.chartMeas := by
        refine setLIntegral_mono' measurableSet_ball fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left (le_max_of_le_right ?_) hα
        have : ‖ξ - ξ₀‖ < r / 2 := by rwa [mem_ball, dist_eq_norm] at hξ
        have h2 : ‖ξ - ξ₀‖ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
        linarith
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- `φ μ ≤ α μ|_{φ > 0}`, for arbitrary sets. -/
lemma withDensity_tent_le {μ : Measure E2} [SFinite μ] (hr : 0 < r) {α : ℝ} (hα : 0 ≤ α)
    (S : Set E2) : (μ.withDensity fun ξ => ENNReal.ofReal (α * tent ξ₀ r ξ)) S ≤
      ENNReal.ofReal α * μ {ξ | ‖ξ - ξ₀‖ < r ∧ ξ ∈ S} := by
  have hm : MeasurableSet {ξ : E2 | ‖ξ - ξ₀‖ < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [withDensity_apply']
  calc _ ≤ ∫⁻ ξ in S, {ξ : E2 | ‖ξ - ξ₀‖ < r}.indicator (fun _ => ENNReal.ofReal α) ξ ∂μ := by
        refine lintegral_mono fun ξ => ?_
        by_cases h : ‖ξ - ξ₀‖ < r
        · rw [indicator_of_mem (show ξ ∈ {ξ : E2 | ‖ξ - ξ₀‖ < r} from h)]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hα (tent_le_one hr ξ))
        · have h0 : tent ξ₀ r ξ = 0 :=
            le_antisymm (not_lt.1 fun h' => h (tent_pos hr h')) (tent_nonneg ξ)
          rw [h0, mul_zero, ENNReal.ofReal_zero]
          exact zero_le
    _ = _ := by rw [lintegral_indicator_const hm, Measure.restrict_apply hm]; rfl

end Tent

/-- Sums over the pairs with a given first, or second, element. -/
lemma tsum_fst_fiber {α β : Type*} (f : α × β → ℝ≥0∞) (a : α) :
    ∑' j : {j : α × β // j.1 = a}, f j = ∑' b, f (a, b) := by
  let e : β ≃ {j : α × β // j.1 = a} :=
    ⟨fun b => ⟨(a, b), rfl⟩, fun j => j.1.2, fun _ => rfl, fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl⟩
  exact (e.tsum_eq fun j => f j).symm

lemma tsum_snd_fiber {α β : Type*} (f : α × β → ℝ≥0∞) (b : β) :
    ∑' j : {j : α × β // j.2 = b}, f j = ∑' a, f (a, b) := by
  let e : α ≃ {j : α × β // j.2 = b} :=
    ⟨fun a => ⟨(a, b), rfl⟩, fun j => j.1.1, fun _ => rfl, fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl⟩
  exact (e.tsum_eq fun j => f j).symm

open Classical in
/-- **The coupling** (last step of the proof of Paper `prop:first`). Let `L`, `L'` be sets of pairs of
`𝒢` and `𝒢'`, of weights at least `m`, such that the points of the disc of radius `ρ₀` of `ℓ ∈ L`
have partners in each `ℓ' ∈ L'`. Each `ℓ` is split into copies `(ℓ,ℓ')`, of weights proportional to
those of the pairs of `L'`, with the fraction `α φ_ℓ` (`0` if `ℓ ∉ L`), `φ_ℓ` the tent. -/
theorem exists_coupling {T : Table} {P : Params} {η : ℝ} {𝒢 𝒢' : Coll}
    (hδ : P.c * (2 * P.δ) ^ P.γ ≤ Real.log 2) (hG : P.IsGenFamily 𝒢) (hG' : P.IsGenFamily 𝒢')
    (hp : ∀ i, T.IsPair P (𝒢.pair i)) {L : Set 𝒢.ι} {L' : Set 𝒢'.ι}
    (ctr : 𝒢.ι → E2) (v : 𝒢.ι → 𝒢'.ι → Fin 3 → ℤ) (V : 𝒢.ι → 𝒢'.ι → E2 → E2)
    (u : 𝒢.ι → 𝒢'.ι → E2 → ℝ) {ρ₀ κ m : ℝ} (hρ : 0 < ρ₀) (hκ : 1 ≤ κ) (hm : 0 < m)
    (hb : ∀ i ∈ L, ball (ctr i) ρ₀ ⊆ (𝒢.pair i).D)
    (hpart : ∀ i ∈ L, ∀ i' ∈ L', ∀ ξ ∈ (𝒢.pair i).D, ‖ξ - ctr i‖ < ρ₀ →
      T.IsPartner P.sf (𝒢'.pair i').toStdGraph
          (tshift (v i i') (T.xf P.sf (𝒢.pair i).toStdGraph ξ)) (V i i' ξ) (u i i' ξ) ∧
        ‖(𝒢.pair i).vel ξ - (𝒢'.pair i').vel (V i i' ξ)‖ ≤ η ∧
        T.gapB P (𝒢.pair i).toStdGraph (𝒢'.pair i').toStdGraph ξ (V i i' ξ) (u i i' ξ) ≤ η)
    (hmap : ∀ i ∈ L, ∀ i' ∈ L', ∀ A : Set E2, (𝒢.pair i).chartMeas
      {ξ | ‖ξ - ctr i‖ < ρ₀ ∧ V i i' ξ ∈ A} ≤ ENNReal.ofReal κ * (𝒢'.pair i').chartMeas A)
    (hL : ENNReal.ofReal m ≤ ∑' i : L, ENNReal.ofReal (𝒢.p i))
    (hL' : ENNReal.ofReal m ≤ ∑' i : L', ENNReal.ofReal (𝒢'.p i)) :
    ∃ K : Coupling T P η (1 / 2) 𝒢 𝒢',
      ENNReal.ofReal (m * ρ₀ ^ 2 / (32 * κ * P.δ ^ 2)) ≤ K.mass ∧ (∀ j ξ, K.q j ξ ≤ 1 / 2) ∧
      ∀ j, (∃ ξ, 0 < K.q j ξ) → K.i j ∈ L ∧ K.i' j ∈ L' ∧ K.V j = V (K.i j) (K.i' j) ∧
        K.v j = v (K.i j) (K.i' j) ∧
        ∃ α > 0, K.q j = fun ξ => α * tent (ctr (K.i j)) ρ₀ ξ := by
  have hδ0 := P.δ_pos
  have hc := 𝒢.countable
  have hc' := 𝒢'.countable
  -- the masses `M`, `M'` of `L`, `L'`
  have mass : ∀ {𝒢 : Coll}, P.IsGenFamily 𝒢 → ∀ L : Set 𝒢.ι,
      ENNReal.ofReal m ≤ ∑' i : L, ENNReal.ofReal (𝒢.p i) →
      ∃ M, m ≤ M ∧ ENNReal.ofReal M = ∑' i, L.indicator (fun i => ENNReal.ofReal (𝒢.p i)) i := by
    intro 𝒢 hG L hL
    have hs : Summable fun i : L => 𝒢.p i := hG.hasSum.summable.subtype (· ∈ L)
    have e := ENNReal.ofReal_tsum_of_nonneg (fun i : L => (𝒢.p_pos i).le) hs
    refine ⟨∑' i : L, 𝒢.p i, ?_, ?_⟩
    · rw [← e] at hL
      exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i : L => (𝒢.p_pos i).le)).1 hL
    · rw [e, tsum_subtype L fun i => ENNReal.ofReal (𝒢.p i)]
  obtain ⟨M, hM, hMe⟩ := mass hG L hL
  obtain ⟨M', hM', hMe'⟩ := mass hG' L' hL'
  have hM0 := hm.trans_le hM
  have hM0' := hm.trans_le hM'
  obtain ⟨g, hg⟩ : ∃ g : 𝒢'.ι → ℝ, g = fun i' => if i' ∈ L' then 𝒢'.p i' / M' else 0 := ⟨_, rfl⟩
  have hg0 : ∀ i', 0 ≤ g i' := fun i' => by
    rw [hg]; dsimp only; split_ifs
    · exact div_nonneg (𝒢'.p_pos i').le hM0'.le
    · exact le_rfl
  have hgs : ∑' i', ENNReal.ofReal (g i') = 1 := by
    have e : ∀ i', ENNReal.ofReal (g i') =
        ENNReal.ofReal M'⁻¹ * L'.indicator (fun i => ENNReal.ofReal (𝒢'.p i)) i' := fun i' => by
      rw [hg]; dsimp only; split_ifs with h
      · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
      · rw [indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero]
    rw [tsum_congr e, ENNReal.tsum_mul_left, ← hMe', ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hM0'.ne', ENNReal.ofReal_one]
  -- the fraction
  obtain ⟨a, ha⟩ : ∃ a, a = (2 * κ * max M M')⁻¹ := ⟨_, rfl⟩
  have hmax : 0 < max M M' := hM0.trans_le (le_max_left _ _)
  have ha0 : 0 < a := by rw [ha]; positivity
  have haM : ∀ x, x ≤ max M M' → a * x * κ ≤ 1 / 2 := fun x hx => by
    have k : a * max M M' * κ = 1 / 2 := by rw [ha]; field_simp
    rw [← k]
    have := zero_le_one.trans hκ
    gcongr
  obtain ⟨α, hα⟩ : ∃ α, α = a * M' := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ mul_pos ha0 hM0'
  have hα1 : α ≤ 1 / 2 := by
    have := haM M' (le_max_right _ _)
    rw [← hα] at this
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q : 𝒢.ι × 𝒢'.ι → E2 → ℝ, q = fun j ξ =>
      if j.1 ∈ L ∧ j.2 ∈ L' then α * tent (ctr j.1) ρ₀ ξ else 0 := ⟨_, rfl⟩
  have hqin : ∀ j : 𝒢.ι × 𝒢'.ι, j.1 ∈ L → j.2 ∈ L' → q j = fun ξ => α * tent (ctr j.1) ρ₀ ξ :=
    fun j h1 h2 => by rw [hq]; funext ξ; exact ite_eq_left ⟨h1, h2⟩
  have hqout : ∀ j : 𝒢.ι × 𝒢'.ι, ¬ (j.1 ∈ L ∧ j.2 ∈ L') → q j = fun _ => 0 :=
    fun j h => by rw [hq]; funext ξ; exact ite_eq_right h
  have hqb : ∀ j ξ, 0 ≤ q j ξ ∧ q j ξ ≤ 1 / 2 := fun j ξ => by
    by_cases h : j.1 ∈ L ∧ j.2 ∈ L'
    · rw [hqin j h.1 h.2]
      exact ⟨mul_nonneg hα0.le (tent_nonneg ξ),
        (mul_le_of_le_one_right hα0.le (tent_le_one hρ ξ)).trans hα1⟩
    · rw [hqout j h]; norm_num
  have hqpos : ∀ j ξ, 0 < q j ξ → j.1 ∈ L ∧ j.2 ∈ L' ∧ ‖ξ - ctr j.1‖ < ρ₀ := fun j ξ h => by
    by_cases h' : j.1 ∈ L ∧ j.2 ∈ L'
    · rw [hqin j h'.1 h'.2] at h
      exact ⟨h'.1, h'.2, tent_pos hρ ((mul_pos_iff_of_pos_left hα0).1 h)⟩
    · rw [hqout j h'] at h; exact absurd h (lt_irrefl _)
  let K : Coupling T P η (1 / 2) 𝒢 𝒢' :=
    { J := 𝒢.ι × 𝒢'.ι
      i := fun j => j.1
      i' := fun j => j.2
      v := fun j => v j.1 j.2
      p := fun j => 𝒢.p j.1 * g j.2
      q := q
      V := fun j => V j.1 j.2
      u := fun j => u j.1 j.2
      p_nonneg := fun j => mul_nonneg (𝒢.p_pos _).le (hg0 _)
      split := fun i₀ => by
        rw [tsum_fst_fiber (fun j => ENNReal.ofReal (𝒢.p j.1 * g j.2))]
        simp_rw [ENNReal.ofReal_mul (𝒢.p_pos i₀).le]
        rw [ENNReal.tsum_mul_left, hgs, mul_one]
      meas_q := fun j => by
        by_cases h : j.1 ∈ L ∧ j.2 ∈ L'
        · rw [hqin j h.1 h.2]; exact (continuous_tent.measurable).const_mul α
        · rw [hqout j h]; exact measurable_const
      q_nonneg := fun j ξ => (hqb j ξ).1
      q_le := fun j ξ => (hqb j ξ).2.trans (by norm_num)
      partner := fun j ξ hξ h => by
        obtain ⟨h1, h2, h3⟩ := hqpos j ξ h
        exact hpart _ h1 _ h2 ξ hξ h3
      le := fun i₀ A hA => by
        rw [tsum_snd_fiber (fun j : 𝒢.ι × 𝒢'.ι => ENNReal.ofReal (𝒢.p j.1 * g j.2) *
          ((𝒢.pair j.1).chartMeas.withDensity fun ξ => ENNReal.ofReal (q j ξ)) (V j.1 j.2 ⁻¹' A))]
        by_cases hi : i₀ ∈ L'
        · have hgi : g i₀ = 𝒢'.p i₀ / M' := by rw [hg]; exact ite_eq_left hi
          calc _ ≤ ∑' i, L.indicator (fun i => ENNReal.ofReal (𝒢.p i)) i *
                (ENNReal.ofReal (g i₀ * α * κ) * (𝒢'.pair i₀).chartMeas A) := by
                refine tsum_le_tsum fun i => ?_
                by_cases h : i ∈ L
                · rw [indicator_of_mem h, ENNReal.ofReal_mul (𝒢.p_pos i).le, mul_assoc,
                    ENNReal.ofReal_mul (mul_nonneg (hg0 i₀) hα0.le), ENNReal.ofReal_mul (hg0 i₀),
                    mul_assoc, mul_assoc]
                  gcongr
                  rw [hqin (i, i₀) h hi]
                  refine (withDensity_tent_le hρ hα0.le _).trans ?_
                  gcongr
                  exact hmap i h i₀ hi A
                · rw [hqout (i, i₀) fun h' => h h'.1]
                  simp
            _ = ENNReal.ofReal (M * (g i₀ * α * κ)) * (𝒢'.pair i₀).chartMeas A := by
                rw [ENNReal.tsum_mul_right, ← hMe, ← mul_assoc, ← ENNReal.ofReal_mul hM0.le]
            _ ≤ _ := by
                gcongr ENNReal.ofReal ?_ * _
                have k := haM M (le_max_left _ _)
                have e : M * (g i₀ * α * κ) = a * M * κ * 𝒢'.p i₀ := by
                  rw [hgi, hα]; field_simp
                rw [e]
                exact mul_le_mul_of_nonneg_right k (𝒢'.p_pos i₀).le
        · have hgi : g i₀ = 0 := by rw [hg]; exact ite_eq_right hi
          simp [hgi] }
  refine ⟨K, ?_, fun j ξ => (hqb j ξ).2, fun j hj => ?_⟩
  · have hα2 : 0 ≤ α * (ρ₀ ^ 2 / (16 * P.δ ^ 2)) := by positivity
    calc ENNReal.ofReal (m * ρ₀ ^ 2 / (32 * κ * P.δ ^ 2)) ≤
          ENNReal.ofReal (M * (α * (ρ₀ ^ 2 / (16 * P.δ ^ 2)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmin : m ≤ 2 * κ * (a * (M * M')) := by
            have e : 2 * κ * (a * (M * M')) = min M M' := by
              rw [ha, ← min_mul_max M M']; field_simp
            rw [e]; exact le_min hM hM'
          have hκ0 : 0 < κ := by linarith
          have e2 : M * (α * (ρ₀ ^ 2 / (16 * P.δ ^ 2))) =
              2 * κ * (a * (M * M')) * (ρ₀ ^ 2 / (32 * κ * P.δ ^ 2)) := by
            rw [hα]; field_simp; ring
          rw [e2, mul_div_assoc]
          gcongr
      _ = ∑' i, ∑' i', L.indicator (fun i => ENNReal.ofReal (𝒢.p i)) i *
            (ENNReal.ofReal (g i') * ENNReal.ofReal (α * (ρ₀ ^ 2 / (16 * P.δ ^ 2)))) := by
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          rw [hgs, one_mul, ← hMe, ← ENNReal.ofReal_mul hM0.le]
      _ ≤ ∑' i, ∑' i', ENNReal.ofReal (𝒢.p i * g i') *
            ∫⁻ ξ, ENNReal.ofReal (q (i, i') ξ) ∂(𝒢.pair i).chartMeas := by
          refine tsum_le_tsum fun i => tsum_le_tsum fun i' => ?_
          by_cases h : i ∈ L
          · by_cases h' : i' ∈ L'
            · rw [indicator_of_mem h, ENNReal.ofReal_mul (𝒢.p_pos i).le, mul_assoc,
                hqin (i, i') h h']
              gcongr
              exact (hp i).std.lintegral_tent_ge hδ hρ (hb i h) hα0.le
            · have hgi : g i' = 0 := by rw [hg]; exact ite_eq_right h'
              simp [hgi]
          · simp [indicator_of_notMem h]
      _ = K.mass := (tsum_prod (f := fun i i' => ENNReal.ofReal (𝒢.p i * g i') *
            ∫⁻ ξ, ENNReal.ofReal (q (i, i') ξ) ∂(𝒢.pair i).chartMeas)).symm
  · obtain ⟨ξ, hξ⟩ := hj
    obtain ⟨h1, h2, -⟩ := hqpos j ξ hξ
    exact ⟨h1, h2, rfl, rfl, α, hα0, hqin j h1 h2⟩

end Billiard3D
