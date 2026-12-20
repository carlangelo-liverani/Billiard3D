module

public import Billiard3D.Equidistribution.RotatedPairs
public import Billiard3D.Equidistribution.Tent
public import Billiard3D.Decay.WeightedFamily

/-!
# The first couples for a moved piece (Paper `app:E`, "Back to the piece")

* `Table.exists_single_couples`: the couples between two pairs, from one partner map.
* `Table.rotated_partner`: the points of the moved piece, after the collision, have partners in the image of
  the piece itself.
* `Table.exists_bdry_le`: the boundary of the pairs on a disc.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

lemma Coll.tsum_single {ℓ : StdPair} (f : (Coll.single ℓ).ι → ℝ≥0∞) : ∑' i, f i = f () := by
  have h : ∑' i : Unit, f i = f () := tsum_eq_single () fun b hb => absurd rfl hb
  exact h

namespace Table

variable {T : Table} {P : Params}

/-- The measures `wMeas` of one pair. -/
lemma wMeas_single (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPair P ℓ) {d : E2 → ℝ}
    (hd : ContinuousOn d ℓ.D) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(T.wMeas P (.single ℓ) fun _ => d) =
      ∫⁻ ξ, ENNReal.ofReal (d ξ) * f (T.xf P.sf ℓ.toStdGraph ξ) ∂ℓ.chartMeas := by
  rw [lintegral_wMeas hT (𝒢 := .single ℓ) (fun _ => h) (fun _ => hd) hf, Coll.tsum_single]
  show ENNReal.ofReal 1 * _ = _
  rw [ENNReal.ofReal_one, one_mul]
  rfl

/-- The couples of two pairs, with one function and one partner map. -/
lemma exists_single_couples (_hT : T.Adm P) {ℓ ℓ' : StdPair} (h : T.IsPair P ℓ) {q : E2 → ℝ}
    {V : E2 → E2} {u : E2 → ℝ} {e hh Hq Hp G : ℝ} (hq : ∀ ζ ∈ ℓ.D, 0 ≤ q ζ ∧ q ζ ≤ 1) (_hG : 0 ≤ G)
    (hHq : 0 ≤ Hq) (hqc : ContinuousOn q ℓ.D)
    (hpos : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |q ξ - q ζ| ≤ Hp * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ)
    (hxf : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |q ξ - q ζ| ≤
      Hq * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ^ P.γ)
    (hpart : ∀ ζ ∈ ℓ.D, 0 < q ζ →
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) (V ζ) (u ζ) ∧
        |u ζ| ≤ e ^ (2 * P.bet) ∧ ‖ℓ.vel ζ - ℓ'.vel (V ζ)‖ ≤ e ∧
        T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ζ (V ζ) (u ζ) ≤ hh)
    (hdens : ∀ A : Set E2, MeasurableSet A → ℓ.chartMeas {ζ ∈ ℓ.D | 0 < q ζ ∧ V ζ ∈ A} ≤
      ENNReal.ofReal G * ℓ'.chartMeas A) :
    ∃ K : T.Couples P (.single ℓ) (.single ℓ') e hh Hq Hp 1 G,
      (K.q = fun _ _ => q) ∧ (K.V = fun _ _ => V) ∧ K.Dens G := by
  have hS : MeasurableSet (ℓ.D ∩ q ⁻¹' Ioi 0) :=
    (hqc.isOpen_inter_preimage h.std.isGen.graph.isOpen isOpen_Ioi).measurableSet
  change MeasurableSet {ζ ∈ ℓ.D | 0 < q ζ} at hS
  refine ⟨⟨fun _ _ => q, fun _ _ => V, fun _ _ => u, fun _ _ => ⟨fun ζ hζ => (hq ζ hζ).1,
    fun ζ hζ => (hq ζ hζ).2, hHq, hxf, fun ζ hζ h0 => (hpart ζ hζ h0).1,
    fun ζ hζ h0 => (hpart ζ hζ h0).2.2.1, fun ζ hζ h0 => (hpart ζ hζ h0).2.2.2⟩,
    fun _ _ ζ hζ => (hq ζ hζ).2, fun _ _ => hpos, fun _ _ ζ hζ h0 => (hpart ζ hζ h0).2.1,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ A hA => ?_⟩, rfl, rfl,
    fun _ A hA => ?_⟩
  · rw [Coll.tsum_single]
    show ENNReal.ofReal 1 * ∫⁻ ζ in {ζ ∈ ℓ.D | V ζ ∈ A}, ENNReal.ofReal (q ζ) ∂ℓ.chartMeas ≤
      ENNReal.ofReal (G * 1) * ℓ'.chartMeas A
    rw [ENNReal.ofReal_one, one_mul, mul_one]
    refine le_trans ?_ (hdens A hA)
    obtain ⟨B, hB⟩ : ∃ B, B = {ζ ∈ ℓ.D | V ζ ∈ A} := ⟨_, rfl⟩
    rw [← hB]
    calc ∫⁻ ζ in B, ENNReal.ofReal (q ζ) ∂ℓ.chartMeas
        ≤ ∫⁻ ζ in B, {ζ ∈ ℓ.D | 0 < q ζ}.indicator 1 ζ ∂ℓ.chartMeas := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [h.std.isGen.ae_chartMeas] with ζ hζ
          by_cases h0 : 0 < q ζ
          · rw [indicator_of_mem (show ζ ∈ {ζ ∈ ℓ.D | 0 < q ζ} from ⟨hζ, h0⟩)]
            exact ENNReal.ofReal_le_one.2 (hq ζ hζ).2
          · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)]; exact zero_le
      _ = ℓ.chartMeas ({ζ ∈ ℓ.D | 0 < q ζ} ∩ B) := by
          rw [lintegral_indicator_one hS, Measure.restrict_apply hS]
      _ ≤ _ := measure_mono fun ζ hζ => by
          rw [hB] at hζ; exact ⟨hζ.1.1, hζ.1.2, hζ.2.2⟩
  · rw [Coll.tsum_single]
    show ENNReal.ofReal 1 * ℓ.chartMeas {ζ ∈ ℓ.D | 0 < q ζ ∧ V ζ ∈ A} ≤
      ENNReal.ofReal (G * 1) * ℓ'.chartMeas A
    rw [ENNReal.ofReal_one, one_mul, mul_one]
    exact hdens A hA

lemma Rotated.norm_le {r K c₀ : ℝ} {ℓ ℓt : StdPair} {a : Fin T.k × (Fin 3 → ℤ)} {t : E3 × ℍ}
    {Y : E2 → E2} {m : ℝ} (h : T.Rotated P r K c₀ ℓ a t ℓt Y m) (hr : 0 < r) {ζ : E2}
    (hζ : ζ ∈ ℓt.D) : ‖Y ζ‖ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ K * ‖Y ζ‖ := by
  have h0 : (0 : E2) ∈ ℓt.D := h.dom ▸ mem_ball_self hr
  have k1 := h.contr ζ hζ 0 h0
  have k2 := h.expd ζ hζ 0 h0
  rw [h.zero, sub_zero, sub_zero] at k1 k2
  exact ⟨k1, k2⟩

lemma Rotated.ball_subset {r K c₀ : ℝ} {ℓ ℓt : StdPair} {a : Fin T.k × (Fin 3 → ℤ)} {t : E3 × ℍ}
    {Y : E2 → E2} {m : ℝ} (h : T.Rotated P r K c₀ ℓ a t ℓt Y m) (hr : 0 < r) (hK : 1 ≤ K) :
    ball 0 (r / (2 * K)) ⊆ Y '' ℓt.D := by
  have hK0 : 0 < K := by linarith
  rw [h.dom]
  refine ball_subset_image_of_expand (K := K) hr (by positivity) (h.dom ▸ h.link.cont)
    (fun U hU => h.link.opn U (h.dom.symm ▸ hU)) h.zero (fun ζ hζ => ?_) hK0.le ?_
  · rw [sub_zero]; exact (h.norm_le hr (h.dom.symm ▸ hζ)).2
  · have : K * (r / (2 * K)) = r / 2 := by field_simp
    linarith

/-- **Paper `eq:rot-partner`** The partners of the points of the moved piece. -/
lemma rotated_partner (hT : T.Adm P) : ∃ C ≥ 1, ∃ d₁ > 0, ∀ {r K c₀ d : ℝ} {ℓ ℓt ℓo : StdPair}
    {a : Fin T.k × (Fin 3 → ℤ)} {t : E3 × ℍ} {Y Yo : E2 → E2} {m mo : ℝ}, 0 < r → 1 ≤ K →
    T.Rotated P r K c₀ ℓ a t ℓt Y m → T.Rotated P r K c₀ ℓ a (0, 1) ℓo Yo mo → 0 < d → d ≤ d₁ →
    C * d ≤ r / 2 →
    (∀ ξ ∈ ℓ.D, ‖T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)) - T.hitO P.sf a (ℓ.phase ξ)‖ ≤ d) →
    ‖T.xf P.sf ℓt.toStdGraph 0 - T.xf P.sf ℓo.toStdGraph 0‖ ≤ d ∧
    ∀ ζ ∈ ℓt.D, ‖Y ζ‖ < r / (2 * K) → ∃ ζ₀ ∈ ℓo.D, Yo ζ₀ = Y ζ ∧ ∃ ζ' u,
      T.IsPartner P.sf ℓo.toStdGraph (T.xf P.sf ℓt.toStdGraph ζ) ζ' u ∧ ‖ζ' - ζ₀‖ ≤ C * d ∧
        |u| ≤ C * d ∧ ‖ℓt.vel ζ - ℓo.vel ζ'‖ ≤ C * d := by
  obtain ⟨C, d₁, hC, hd₁, hp⟩ := partner_exists T P.toTableConst P.a_pos P.b_pos P.Z_pos P.γ_pos
  refine ⟨C, hC, d₁, hd₁, ?_⟩
  intro r K c₀ d ℓ ℓt ℓo a t Y Yo m mo hr hK ht ho hd hdd hCd hcl
  have key : ∀ ζ ∈ ℓt.D, ∀ ζ₀ ∈ ℓo.D, Yo ζ₀ = Y ζ →
      ‖T.xf P.sf ℓt.toStdGraph ζ - T.xf P.sf ℓo.toStdGraph ζ₀‖ ≤ d := fun ζ hζ ζ₀ hζ₀ e => by
    rw [ht.xf_eq ζ hζ, ho.xf_eq ζ₀ hζ₀, e, move_zero_one]
    exact hcl _ (ht.link.maps hζ)
  refine ⟨key 0 (ht.dom ▸ mem_ball_self hr) 0 (ho.dom ▸ mem_ball_self hr) (by rw [ht.zero, ho.zero]),
    fun ζ hζ hY => ?_⟩
  obtain ⟨ζ₀, hζ₀, e⟩ := ho.ball_subset hr hK (mem_ball_zero_iff.2 hY)
  have hK0 : 0 < K := by linarith
  have hζ₀n : ‖ζ₀‖ < r / 2 := by
    refine (ho.norm_le hr hζ₀).2.trans_lt ?_
    rw [e]
    calc K * ‖Y ζ‖ < K * (r / (2 * K)) := mul_lt_mul_of_pos_left hY hK0
      _ = r / 2 := by field_simp
  obtain ⟨ζ', u, h1, h2, h3, h4⟩ := hp P ℓo rfl rfl rfl rfl rfl hT ho.pair _ ζ₀ d hd hdd
    (key ζ hζ ζ₀ hζ₀ e) (by
      rw [ho.dom]
      intro x hx
      rw [mem_ball_iff_norm] at hx
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' x ζ₀
      linarith)
  exact ⟨ζ₀, hζ₀, e, ζ', u, h1, h2, h3, h4⟩

/-- **Paper `lem:rotated`** (part 3 of 3: the last claim) The boundary of the standard pairs on a disc
of radius `r` is bounded by a constant that depends on `r`. -/
lemma exists_bdry_le (P : Params) {r : ℝ} (hr : 0 < r) : ∃ C ≥ 0, ∀ ℓ : StdPair, P.IsStdPair ℓ →
    ℓ.D = ball 0 r → ℓ.bdry ≤ C := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (P.c * (2 * P.δ) ^ P.γ) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hδ := P.δ_pos
  have hV : 0 < volume.real (ball (0 : E2) r) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  refine ⟨E / volume.real (ball (0 : E2) r) * μH[1].real (frontier (ball (0 : E2) r)),
    by positivity, fun ℓ h hD => ?_⟩
  have hg := h.toIsGenStdPair
  have k1 : ∀ z ∈ ℓ.D, ∀ x ∈ ℓ.D, ℓ.ρ z ≤ ℓ.ρ x * E := fun z hz x hx => by
    refine (hg.ρ_le' hz hx).trans (mul_le_mul_of_nonneg_left ?_ (hg.ρ_pos x hx).le)
    rw [hE]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h.lc_le (by positivity))
  have k2 : ∀ z ∈ closure ℓ.D, 0 ≤ ℓ.ρbar z ∧ ℓ.ρbar z ≤ E / volume.real (ball (0 : E2) r) := by
    intro z hz
    have hne : NeBot (𝓝[ℓ.D] z) := mem_closure_iff_nhdsWithin_neBot.1 hz
    refine ⟨ge_of_tendsto (hg.tendsto_ρbar hz) ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx using (hg.ρ_pos x hx).le
    have k3 : ∀ x ∈ ℓ.D, ℓ.ρbar z ≤ ℓ.ρ x * E := fun x hx => by
      refine le_of_tendsto (hg.tendsto_ρbar hz) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using k1 y hy x hx
    have k4 := setIntegral_mono_on (μ := volume) (s := ℓ.D) (f := fun _ => ℓ.ρbar z)
      (integrableOn_const (hs := by rw [hD]; exact measure_ball_lt_top.ne))
      (hg.integrableOn_ρ.mul_const E) hg.graph.measurableSet k3
    rw [setIntegral_const, integral_mul_const, hg.integral_one, one_mul, smul_eq_mul, hD] at k4
    rwa [le_div_iff₀' hV]
  have hf : μH[1] (frontier ℓ.D) < ∞ := hD ▸ (admissible_ball hr).length_lt_top
  have k5 := norm_setIntegral_le_of_norm_le_const (f := ℓ.ρbar) (μ := μH[1]) hf
    (C := E / volume.real (ball (0 : E2) r)) fun x hx => by
      obtain ⟨a, b⟩ := k2 x (frontier_subset_closure hx)
      rwa [Real.norm_eq_abs, abs_of_nonneg a]
  rw [hD] at k5
  have k6 := (le_abs_self _).trans k5
  rw [StdPair.bdry, hD]
  exact k6

end Table

end Billiard3D
