module

public import Billiard3D.Coupling.Grow
public import Billiard3D.Coupling.FirstDefs
public import Billiard3D.FirstEncounter.FirstMass

/-!
# The points of a good cell stay close (proof of Paper `prop:first`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

lemma Params.bet_pos (P : Params) : 0 < P.bet := by
  have := P.γ_pos
  unfold Params.bet; positivity

lemma Params.bet_lt_one (P : Params) : P.bet < 1 := by
  have := P.γ_pos
  rw [Params.bet, div_lt_one (by positivity)]
  linarith

section Numbers

variable (P : Params) {CG ρ₀ : ℝ}

lemma Params.rN_pos (h1 : 0 < CG) (h2 : 0 < ρ₀) (N : ℕ) : 0 < P.rN CG ρ₀ N :=
  mul_pos (mul_pos h1 h2) (pow_pos (P.νe_pos P.a_pos) N)

/-- `N r_N^θ → 0`. -/
lemma Params.tendsto_mul_rN (h1 : 0 < CG) (h2 : 0 < ρ₀) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => (N : ℝ) * P.rN CG ρ₀ N ^ θ) atTop (𝓝 0) := by
  have h0 := P.νe_pos P.a_pos
  have hν := P.νe_lt_one P.a_pos
  have k := (tendsto_self_mul_const_pow_of_lt_one (Real.rpow_nonneg h0.le θ)
    (Real.rpow_lt_one h0.le hν hθ)).const_mul ((CG * ρ₀) ^ θ)
  rw [mul_zero] at k
  refine k.congr fun N => ?_
  have e : (P.νe P.a ^ θ) ^ N = (P.νe P.a ^ N) ^ θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le,
      mul_comm θ]
  rw [Params.rN, Real.mul_rpow (x := CG * ρ₀) (by positivity) (pow_pos h0 N).le, e]
  ring

/-- `r_N^θ → 0`. -/
lemma Params.tendsto_rN (h1 : 0 < CG) (h2 : 0 < ρ₀) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => P.rN CG ρ₀ N ^ θ) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => Real.rpow_nonneg (P.rN_pos h1 h2 N).le θ) ?_
    (P.tendsto_mul_rN h1 h2 hθ)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact le_mul_of_one_le_left (Real.rpow_nonneg (P.rN_pos h1 h2 N).le θ) (by exact_mod_cast hN)

/-- The choice of `N` in the proof of Paper `prop:first`. -/
lemma Params.eventually_rN (h1 : 0 < CG) (h2 : 0 < ρ₀) (C X Y : ℝ) {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁)
    (he₂ : 0 < e₂) (he₃ : 0 < e₃) : ∀ᶠ N : ℕ in atTop, C * P.rN CG ρ₀ N ≤ e₁ ∧
      C * P.rN CG ρ₀ N ^ (1 - P.bet) ≤ e₂ ∧ P.rN CG ρ₀ N ^ (1 - P.bet) ≤ ρ₀ ∧
      N * (X * P.rN CG ρ₀ N ^ (1 - P.bet) + Y * P.rN CG ρ₀ N ^ (2 * P.bet)) ≤ e₃ := by
  have hb := P.bet_pos
  have hb1 : 0 < 1 - P.bet := sub_pos.2 P.bet_lt_one
  have t1 := (P.tendsto_rN h1 h2 one_pos).const_mul C
  have t2 := (P.tendsto_rN h1 h2 hb1).const_mul C
  have t3 := P.tendsto_rN h1 h2 hb1
  have t4 := ((P.tendsto_mul_rN h1 h2 hb1).const_mul X).add
    ((P.tendsto_mul_rN h1 h2 (by positivity : 0 < 2 * P.bet)).const_mul Y)
  simp only [mul_zero, add_zero] at t1 t2 t4
  filter_upwards [t1.eventually_le_const he₁, t2.eventually_le_const he₂,
    t3.eventually_le_const h2, t4.eventually_le_const he₃] with N k1 k2 k3 k4
  rw [Real.rpow_one] at k1
  exact ⟨k1, k2, k3, by linarith⟩

lemma sum_pow_le {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, ν ^ j ≤ (1 - ν)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun j _ => pow_nonneg h0.le j

end Numbers

namespace Table

variable {T : Table} {P : Params}

lemma RegPt.shift {N : ℕ} {r₁ r₂ H : ℝ} {ℓh ℓ : StdPair} {ζ ξ : E2} {v : Fin 3 → ℤ}
    (h : T.RegPt P N r₁ r₂ H ℓh ℓ ζ ξ) :
    T.RegPt P N r₁ r₂ H (ℓh.shift v) (ℓ.shift v) ζ ξ where
  pair := h.pair.shift
  anc := h.anc.shift
  mem := h.mem
  im := by
    obtain ⟨s, h1, h2, h3⟩ := h.im
    refine ⟨s, h1.shift, ?_, ?_⟩
    · rw [show (ℓ.shift v).phase ξ = _ from StdGraph.phase_shift (W := ℓ.toStdGraph) ξ,
        show (ℓh.shift v).phase ζ = _ from StdGraph.phase_shift (W := ℓh.toStdGraph) ζ,
        flow_tshift, h2]
    · rw [show T.xf P.sf (ℓ.shift v).toStdGraph ξ = _ from xf_shift _ ℓ.toStdGraph ξ,
        show T.xf P.sf (ℓh.shift v).toStdGraph ζ = _ from xf_shift _ ℓh.toStdGraph ζ,
        iterate_Fb_tshift, h3]
  ball := h.ball
  ball' := h.ball'
  bdry_le := h.bdry_le

/-- **The points of `Q` stay close** (proof of Paper `prop:first`): two regular points whose last `N`
collisions are close to those of a good point `z` stay close for `N` collisions. `Ch` is the
constant of `near_tangency`. -/
theorem stayClose_of_good (hT : T.Adm P) {Ch : ℝ} (hCh : 1 ≤ Ch)
    (hnt : ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma P.sf,
      (∀ w ∈ T.Sing P.sf (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
      ∃ i v, T.IsCol z i v (T.tau1 z) ∧
        ∀ z' ∈ T.Sigma P.sf, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
          T.IsCol z' i v (T.tau1 z') ∧
          c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫)
    {CG ρ₀ : ℝ} (hCG : 1 ≤ CG) (hρ : 0 < ρ₀) {N : ℕ} {σ H r₂ : ℝ} {τ : ℕ → ℝ}
    (hτ : ∀ j, τ j = Ch * (2 * (CG * (ρ₀ * P.νe P.a ^ j + P.rN CG ρ₀ N ^ (1 - P.bet))) +
      P.rN CG ρ₀ N ^ (2 * P.bet)))
    (hr₂ : r₂ = CG * P.rN CG ρ₀ N ^ (1 - P.bet)) {z : E3 × E3} (hz : z ∈ T.goodSet P.sf N σ τ)
    {ℓh₁ ℓ₁ ℓh₂ ℓ₂ : StdPair} {ζ₁ ξ₁ ζ₂ ξ₂ : E2}
    (h₁ : T.RegPt P N (CG * ρ₀) r₂ H ℓh₁ ℓ₁ ζ₁ ξ₁) (h₂ : T.RegPt P N (CG * ρ₀) r₂ H ℓh₂ ℓ₂ ζ₂ ξ₂)
    (c₁ : T.xf P.sf ℓ₁.toStdGraph ξ₁ ∈ T.RegB P.sf N ∧ ∀ j ≤ N,
      ‖T.Fbinv P.sf j (T.xf P.sf ℓ₁.toStdGraph ξ₁) - T.Fbinv P.sf j z‖ ≤ P.rN CG ρ₀ N / 2)
    (c₂ : T.xf P.sf ℓ₂.toStdGraph ξ₂ ∈ T.RegB P.sf N ∧ ∀ j ≤ N,
      ‖T.Fbinv P.sf j (T.xf P.sf ℓ₂.toStdGraph ξ₂) - T.Fbinv P.sf j z‖ ≤ P.rN CG ρ₀ N / 2) :
    T.StayClose P CG ρ₀ N ℓh₁ ℓ₁ ℓh₂ ℓ₂ ζ₁ ξ₁ ζ₂ ξ₂ := by
  have hg := hT.const.sep
  have hF := hT.const.finiteHorizon
  have hr := P.rN_pos (CG := CG) (by linarith) hρ N
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  -- the past of the two points, seen from `Σ_♭`
  have past : ∀ {ℓh ℓ : StdPair} {ζ ξ : E2}, T.RegPt P N (CG * ρ₀) r₂ H ℓh ℓ ζ ξ →
      T.xf P.sf ℓ.toStdGraph ξ ∈ T.RegB P.sf N → ∀ j ≤ N,
      T.Fbinv P.sf j (T.xf P.sf ℓ.toStdGraph ξ) =
        (T.Fb P.sf)^[N - j] (T.xf P.sf ℓh.toStdGraph ζ) := fun h hR j hj => by
    obtain ⟨s, -, -, e⟩ := h.im
    rw [e] at hR ⊢
    exact hT.Fbsinv_iterate (h.pair.flat_point hT h.mem.1).2.2.1 hR hj
  refine ⟨h₁.anc, h₂.anc, h₁.mem, h₁.im, h₂.im, fun k hk => ?_, fun j hj1 hj => ?_,
    h₂.ball, hr₂ ▸ h₂.ball'⟩
  · have e₁ := past h₁ c₁.1 (N - k) (Nat.sub_le _ _)
    have e₂ := past h₂ c₂.1 (N - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at e₁ e₂
    rw [← e₁, ← e₂]
    have k1 := c₁.2 (N - k) (Nat.sub_le _ _)
    have k2 := c₂.2 (N - k) (Nat.sub_le _ _)
    rw [norm_sub_rev] at k2
    linarith [norm_sub_le_norm_sub_add_norm_sub (T.Fbinv P.sf (N - k) (T.xf P.sf ℓ₁.toStdGraph ξ₁))
      (T.Fbinv P.sf (N - k) z) (T.Fbinv P.sf (N - k) (T.xf P.sf ℓ₂.toStdGraph ξ₂))]
  · rw [← past h₁ c₁.1 j hj]
    have k1 := c₁.2 j hj
    obtain ⟨A, hA⟩ : ∃ A, A = CG * (ρ₀ * P.νe P.a ^ j + P.rN CG ρ₀ N ^ (1 - P.bet)) := ⟨_, rfl⟩
    have hrA : P.rN CG ρ₀ N ≤ A := by
      have h3 : P.νe P.a ^ N ≤ P.νe P.a ^ j := pow_le_pow_of_le_one hν.le hν1.le hj
      have h4 := Real.rpow_nonneg hr.le (1 - P.bet)
      have h5 : CG * ρ₀ * P.νe P.a ^ N ≤ CG * ρ₀ * P.νe P.a ^ j := by gcongr
      have h6 : 0 ≤ CG * P.rN CG ρ₀ N ^ (1 - P.bet) := by positivity
      rw [hA, mul_add, ← mul_assoc]
      unfold Params.rN at h5 h6 ⊢
      linarith
    have hA0 : 0 < A := hr.trans_le hrA
    have hc0 : 0 < P.rN CG ρ₀ N ^ P.bet := Real.rpow_pos_of_pos hr _
    have hc2 : (P.rN CG ρ₀ N ^ P.bet) ^ 2 = P.rN CG ρ₀ N ^ (2 * P.bet) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm]; norm_num
    have hfar := hz.2.2 j (Finset.mem_Icc.2 ⟨hj1, hj⟩)
    rw [hτ, ← hA, ← hc2] at hfar
    have hzS := Fbinv_mem hF hg P.sf_pos P.sf_lt_τmin hz.1 j
    obtain ⟨i, v, -, h⟩ := hnt (2 * A) _ (by positivity) hc0 _ hzS fun w hw => by
      refine (hfar w hw).trans ?_
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    refine ⟨i, v, fun y hy hyd => ?_⟩
    rw [← hA] at hyd
    have hyz : ‖y - T.Fbinv P.sf j z‖ ≤ 2 * A := by
      linarith [norm_sub_le_norm_sub_add_norm_sub y
        (T.Fbinv P.sf j (T.xf P.sf ℓ₁.toStdGraph ξ₁)) (T.Fbinv P.sf j z)]
    refine ⟨?_, h y hy ((norm_fst_le _).trans hyz) ((norm_snd_le _).trans hyz)⟩
    by_contra hn
    have h7 := hfar y ((mem_sing_neg_one hF hg P.sf_pos P.sf_lt_τmin).2 ⟨hy, hn⟩)
    rw [norm_sub_rev] at h7
    have h8 : 0 < (P.rN CG ρ₀ N ^ P.bet) ^ 2 := by positivity
    have h9 : 1 * (2 * A + (P.rN CG ρ₀ N ^ P.bet) ^ 2) ≤
      Ch * (2 * A + (P.rN CG ρ₀ N ^ P.bet) ^ 2) := by gcongr
    linarith

/-- The partners in a translate of a pair. -/
lemma IsPartner.of_shift {s : ℝ} {W W' : StdGraph} {v w : Fin 3 → ℤ} {ξ ξ' : E2} {u : ℝ}
    (h : T.IsPartner s (W'.shift w) (T.xf s (W.shift v) ξ) ξ' u) :
    T.IsPartner s W' (tshift (v - w) (T.xf s W ξ)) ξ' u where
  mem := h.mem
  abs_le := h.abs_le
  pos := by
    have e := h.pos
    rw [xf_shift, xf_shift, flow0_tshift] at e
    have e' : (flow0 u (T.xf s W' ξ')).1 + lattice w = (T.xf s W ξ).1 + lattice v := e
    show _ = (T.xf s W ξ).1 + lattice (v - w)
    rw [lattice_sub, ← add_sub_assoc, ← e', add_sub_cancel_right]

/-- The families are standard after `k₀` collisions (remark after Paper `def:E`). -/
lemma Evolution.isStdFamily {w : WParams} {k₀ : ℕ} {C₀ B : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₀ 𝒜) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀) (hB : 2 * C₀ ≤ B)
    (h0 : P.IsStdFamily w B (𝒜 0)) {n : ℕ} (hn : k₀ ≤ n) : P.IsStdFamily w B (𝒜 n) where
  toIsGenFamily := hE.family n
  std := fun i => (hE.pairs n i).std.toIsStdPair
  W_le := by
    have hδ := inv_pos.2 P.δ_pos
    have h := hE.W_le 0 n
    rw [zero_add] at h
    refine h.trans ?_
    have h1 : ((1 : ℝ) / 2) ^ (n / k₀) ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        ((Nat.one_le_div_iff (by omega)).2 hn)
      rwa [pow_one] at this
    calc _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (P.δ⁻¹ * B) + ENNReal.ofReal (C₀ * P.δ⁻¹) := by
          gcongr; exact h0.W_le
      _ = ENNReal.ofReal (1 / 2 * (P.δ⁻¹ * B) + C₀ * P.δ⁻¹) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add _ (by positivity)]
          have : 0 < B := by linarith
          positivity
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

lemma Adm.ae_sigma_coll (hT : T.Adm P) {𝒢 : Coll} (h : ∀ i, T.IsPair P (𝒢.pair i)) :
    ∀ᵐ x ∂(T.flatMeasColl P.sf 𝒢), x ∈ T.Sigma P.sf := by
  have := 𝒢.countable
  rw [Table.flatMeasColl, Measure.ae_sum_iff]
  exact fun i => Measure.ae_smul_measure ((h i).ae_sigma hT) _

/-- The measure `μ^♭` of the family after `n + k` collisions. -/
lemma Evolution.meas_add (hT : T.Adm P) {w : WParams} {k₀ : ℕ} {C₀ : ℝ} {𝒜 : ℕ → Coll}
    (hE : T.Evolution P w k₀ C₀ 𝒜) (n k : ℕ) : T.flatMeasColl P.sf (𝒜 (n + k)) =
      Measure.map (T.Fb P.sf)^[k] (T.flatMeasColl P.sf (𝒜 n)) := by
  have hg := hT.const.sep
  have hF := hT.const.finiteHorizon
  have e : ∀ m j, Measure.map (T.Fb P.sf)^[j] (T.flatMeasColl P.sf (𝒜 m)) =
      Measure.map (T.Fbs P.sf)^[j] (T.flatMeasColl P.sf (𝒜 m)) := fun m j => by
    refine Measure.map_congr ?_
    filter_upwards [hT.ae_sigma_coll (hE.pairs m)] with x hx
    exact (iterate_Fbs_eq hF hg P.sf_pos P.sf_lt_τmin hx j).symm
  rw [e, hE.meas (n + k), hE.meas n, e, e,
    Measure.map_map (measurable_Fbs.iterate k) (measurable_Fbs.iterate n), ← Function.iterate_add,
    add_comm]

end Table

end Billiard3D
