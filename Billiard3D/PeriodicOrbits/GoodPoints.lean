module

public import Billiard3D.CLT.EquiClass
public import Billiard3D.CLT.PositiveVarianceRev

/-!
# Paper, App. `app:periodic`. Good points: the orbit approaches the singular set slowly, in the past and in the future

* `Table.Good s β`: the distance from `𝔖_s` at the time `±j` is at least `β (1+j)⁻²`;
* `Table.exists_good`: for `β` small this set has positive measure (Borel–Cantelli);
* `Table.good_margin`: the margins along an orbit that goes from a good point to a good point.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- The points `z ∈ Σ_♭` such that `dist(𝓕_♭^{±j} z, 𝔖_s) ≥ β (1+j)⁻²` for all `j ≥ 0`. The past is
described by the time reversal: `𝓕_♭^{-j} z = (𝓕_♭^j z^*)^*`. -/
def Good (T : Table) (s β : ℝ) : Set (E3 × E3) :=
  {z ∈ T.Sigma s | ∀ j : ℕ, β / (1 + j) ^ 2 ≤ infDist ((T.Fbs s)^[j] z) (T.SingS s) ∧
    β / (1 + j) ^ 2 ≤ infDist (T.starb s ((T.Fbs s)^[j] (T.starb s z))) (T.SingS s)}

variable {T : Table} {τmin s : ℝ}
variable (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)

include hT hg h0 hs

/-- A state whose image in `Σ_♭` is not in `𝔖_s` is not tangent, and neither is its flight. -/
lemma regular_of_pos {x : E3 × E3} (hx : x ∈ T.M) (h : 0 < infDist (flow0 s x) (T.SingS s)) :
    x ∈ T.MPos ∧ T.NoTang x := by
  have hn : flow0 s x ∉ T.SingS s := fun hm => h.ne' (infDist_zero_of_mem hm)
  have hS := hg.flow0_mem_sigma hs hx
  have h1 : T.NoTang x := by
    by_contra hnt
    refine hn (Or.inl ⟨hS, fun hr => hnt ?_⟩)
    have e : T.Reg s (-1) = T.RegF s 1 := reg_neg s le_rfl
    rw [e] at hr
    exact (hg.noTang_flow0 h0 hs hx (hasCol_M hT hx)).1
      (fwd_succ.1 ((mem_regF_iff hT hg h0 hs).1 hr).2).1
  refine ⟨mem_MPos_iff.2 ⟨hx, ?_⟩, h1⟩
  refine lt_of_le_of_ne (mem_M_iff.1 hx).2.2 fun he => hn (Or.inr ⟨hS, ?_⟩)
  rw [cm, flow0_neg_flow0]
  exact he.symm

lemma good_periodic (β : ℝ) : IsPeriodic (T.Good s β) := by
  refine isPeriodic_of_invariant fun v x hx => ⟨hg.sigma_tshift hs hx.1, fun j => ?_⟩
  rw [PosVar.iterate_Fbs_tshift, starb_tshift, PosVar.iterate_Fbs_tshift, starb_tshift,
    infDist_tshift_singS hT hg h0 hs, infDist_tshift_singS hT hg h0 hs]
  exact hx.2 j

omit hT h0 in
lemma good_measurable (β : ℝ) : MeasurableSet (T.Good s β) := by
  have hd : Measurable fun z : E3 × E3 => infDist z (T.SingS s) :=
    (continuous_infDist_pt _).measurable
  have e : T.Good s β = T.Sigma s ∩ ⋂ j : ℕ,
      ({z | β / (1 + (j : ℝ)) ^ 2 ≤ infDist ((T.Fbs s)^[j] z) (T.SingS s)} ∩
        {z | β / (1 + (j : ℝ)) ^ 2 ≤
          infDist (T.starb s ((T.Fbs s)^[j] (T.starb s z))) (T.SingS s)}) := by
    ext z
    simp only [Good, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (hg.isClosed_sigma hs).measurableSet.inter (MeasurableSet.iInter fun j => ?_)
  exact (measurableSet_le measurable_const (hd.comp (measurable_Fbs.iterate j))).inter
    (measurableSet_le measurable_const (hd.comp ((measurable_starb s).comp
      ((measurable_Fbs.iterate j).comp (measurable_starb s)))))

set_option maxHeartbeats 1000000 in
/-- **Paper `txt:C.2` (part 1 of 3: Step 1)** For `β` small the good points have positive measure. -/
theorem exists_good : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < T.mu (flow0 s ⁻¹' T.Good s β) := by
  have hprob := isProbabilityMeasure_muFlat hg hs hT
  obtain ⟨C, hC0, hC⟩ := muFlat_near_singS hT hg h0 hs
  have hsum : Summable fun j : ℕ => (1 : ℝ) / (1 + j) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine this.congr fun j => ?_
    push_cast; rw [add_comm]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' j : ℕ, (1 : ℝ) / (1 + j) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun j => by positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 / (4 * (C * S + 1)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hCS : 0 ≤ C * S := mul_nonneg hC0 hS0
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  have hβC : C * S * β ≤ 1 / 4 := by
    rw [hβ, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  refine ⟨β, hβ0, hβ1, ?_⟩
  rw [← muFlat_apply hg hs (good_measurable hg hs β)]
  -- the bad sets
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun j : ℕ => β / (1 + (j : ℝ)) ^ 2 :=
    ⟨fun j : ℕ => β / (1 + (j : ℝ)) ^ 2, rfl⟩
  have hb0 : ∀ j, 0 < b j := fun j => by rw [hb]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set (E3 × E3), B = fun j => {z | infDist z (T.SingS s) < b j} :=
    ⟨_, rfl⟩
  have hBm : ∀ j, MeasurableSet (B j) := fun j => by
    rw [hB]; exact measurableSet_lt (continuous_infDist_pt _).measurable measurable_const
  have hBp : ∀ j, IsPeriodic (B j) := fun j v x => by
    rw [hB]
    show infDist (tshift v x) _ < _ ↔ infDist x _ < _
    rw [infDist_tshift_singS hT hg h0 hs]
  have hBμ : ∀ j, T.muFlat s (B j) ≤ ENNReal.ofReal (C * b j) := fun j => by
    refine le_trans (measure_mono_ae ?_) (hC (b j) (hb0 j))
    filter_upwards [ae_muFlat_sigma hg hs] with z hz hzB
    rw [hB] at hzB
    exact ⟨hz, le_of_lt hzB⟩
  have h1 : ∀ j, T.muFlat s ((T.Fbs s)^[j] ⁻¹' B j) ≤ ENNReal.ofReal (C * b j) := fun j =>
    (PosVar.muFlat_preimage_iterate hT hg h0 hs j (hBm j) (hBp j)).trans_le (hBμ j)
  have h2 : ∀ j, T.muFlat s ((fun z => T.starb s ((T.Fbs s)^[j] (T.starb s z))) ⁻¹' B j) ≤
      ENNReal.ofReal (C * b j) := fun j => by
    have hm : MeasurableSet ((fun x => T.starb s ((T.Fbs s)^[j] x)) ⁻¹' B j) :=
      ((measurable_starb s).comp (measurable_Fbs.iterate j)) (hBm j)
    exact ((muFlat_preimage_starb hg hs hm).trans
      (PosVar.muFlat_preimage_rev hT hg h0 hs j (hBm j) (hBp j))).trans_le (hBμ j)
  have hts : ∑' j, ENNReal.ofReal (C * b j) ≤ ENNReal.ofReal (1 / 4) := by
    have e : ∀ j, C * b j = C * β * (1 / (1 + (j : ℝ)) ^ 2) := fun j => by rw [hb]; ring
    have hs' : Summable fun j => C * b j := by simp only [e]; exact hsum.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC0 (hb0 j).le) hs']
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [e]
    rw [tsum_mul_left, ← hS]
    linarith
  obtain ⟨U, hU⟩ : ∃ U, U = (⋃ j, (T.Fbs s)^[j] ⁻¹' B j) ∪
      ⋃ j, (fun z => T.starb s ((T.Fbs s)^[j] (T.starb s z))) ⁻¹' B j := ⟨_, rfl⟩
  have hUμ : T.muFlat s U ≤ ENNReal.ofReal (1 / 2) := by
    rw [hU]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add ((measure_iUnion_le _).trans ((tsum_le_tsum h1).trans hts))
      ((measure_iUnion_le _).trans ((tsum_le_tsum h2).trans hts))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  by_contra hzero
  have hz : T.muFlat s (T.Good s β) = 0 := le_antisymm (not_lt.1 hzero) zero_le
  have hae : ∀ᵐ z ∂T.muFlat s, z ∈ T.Good s β ∪ U := by
    filter_upwards [ae_muFlat_sigma hg hs] with z hzS
    by_cases hzU : z ∈ U
    · exact Or.inr hzU
    · refine Or.inl ⟨hzS, fun j => ?_⟩
      rw [hU] at hzU
      have k1 : z ∉ (T.Fbs s)^[j] ⁻¹' B j := fun h => hzU (Or.inl (mem_iUnion.2 ⟨j, h⟩))
      have k2 : z ∉ (fun z => T.starb s ((T.Fbs s)^[j] (T.starb s z))) ⁻¹' B j :=
        fun h => hzU (Or.inr (mem_iUnion.2 ⟨j, h⟩))
      rw [hB] at k1 k2
      have k1' : b j ≤ infDist ((T.Fbs s)^[j] z) (T.SingS s) := not_lt.1 k1
      have k2' : b j ≤ infDist (T.starb s ((T.Fbs s)^[j] (T.starb s z))) (T.SingS s) :=
        not_lt.1 k2
      rw [hb] at k1' k2'
      exact ⟨k1', k2'⟩
  have hcov : T.muFlat s univ ≤ T.muFlat s (T.Good s β ∪ U) :=
    measure_mono_ae (hae.mono fun z hz _ => hz)
  rw [measure_univ] at hcov
  have := (hcov.trans (measure_union_le _ _)).trans (add_le_add hz.le hUμ)
  rw [zero_add, ← ENNReal.ofReal_one] at this
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
  norm_num at this

/-- The margins along an orbit that goes from a good point to a (translated) good point. -/
theorem good_margin {β : ℝ} (hβ : 0 < β) {a b : E3 × E3} (ha : flow0 s a ∈ T.Good s β)
    (hb : flow0 s b ∈ T.Good s β) {k : ℕ} {w : Fin 3 → ℤ} (hk : T.F^[k] a = tshift w b) :
    a ∈ T.M ∧ b ∈ T.M ∧ ∀ i ≤ k,
      β / (1 + (i : ℝ)) ^ 2 ≤ infDist (flow0 s (T.F^[i] a)) (T.SingS s) ∧
      β / (1 + ((k - i : ℕ) : ℝ)) ^ 2 ≤ infDist (flow0 s (T.F^[i] a)) (T.SingS s) := by
  have hM : ∀ {x : E3 × E3}, flow0 s x ∈ T.Sigma s → x ∈ T.M := fun {x} h => by
    have := (hg.mem_sigma_iff hs).1 h
    rwa [flow0_neg_flow0] at this
  have haM := hM ha.1
  have hfor : ∀ i : ℕ, β / (1 + (i : ℝ)) ^ 2 ≤ infDist (flow0 s (T.F^[i] a)) (T.SingS s) := by
    intro i
    have := (ha.2 i).1
    rwa [iterate_Fbs_eq hT hg h0 hs ha.1, Fb_iterate hT hg h0 hs haM] at this
  have hreg : ∀ i, T.F^[i] a ∈ T.MPos ∧ T.NoTang (T.F^[i] a) := fun i =>
    regular_of_pos hT hg h0 hs (iterate_mem_M haM i) (lt_of_lt_of_le (by positivity) (hfor i))
  refine ⟨haM, hM hb.1, fun i hi => ⟨hfor i, ?_⟩⟩
  have hbk : flow0 s (T.F^[k] a) ∈ T.Good s β := by
    rw [hk, flow0_tshift]; exact (good_periodic hT hg h0 hs β w _).2 hb
  have h1 := (hbk.2 (k - i)).2
  have hkM := iterate_mem_M haM k
  have hrev := PosVar.rev_point hT hg h0 hs (hreg 0).1 (L := k) (i := k - i)
    (fun j _ => (hreg j).2) (Nat.sub_le k i)
  rw [show k - (k - i) = i by omega] at hrev
  simp only [Function.iterate_zero, id] at hrev
  rw [Fb_iterate hT hg h0 hs haM, Fb_iterate hT hg h0 hs haM] at hrev
  rw [iterate_Fbs_eq hT hg h0 hs (starb_mem hg hs hbk.1), hrev,
    starb_starb hg hs (hg.flow0_mem_sigma hs (iterate_mem_M haM i))] at h1
  exact h1

end Table

end Billiard3D
