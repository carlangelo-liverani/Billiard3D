module

public import Billiard3D.Persistence.CouplesStep
public import Billiard3D.Persistence.MismatchTube

/-!
# The couples after one collision: the Hölder constant (for Paper `prop:persistence`)

The cutoff near the boundary of the piece `U'`, read at the partner, acts as a cutoff on `U`, even
where the partner passes from a piece to another.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- If `x` has the partner `ξ'` in `ℓ'`, then a state `y` with position at distance at most `d` from
that of `x` has a partner in `ℓ'` at distance at most `C d` from `ξ'`, if the disc of this radius is
in the domain. -/
theorem partner_near (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C r₀, 1 ≤ C ∧ 0 < r₀ ∧ ∀ (P : Params) (ℓ' : StdPair),
      P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ → T.Adm P → T.IsPair P ℓ' →
      ∀ (x y : E3 × E3) (ξ' : E2) (u d : ℝ), T.IsPartner P.sf ℓ'.toStdGraph x ξ' u →
      |u| ≤ P.sf / 4 → 0 < d → C * d ≤ r₀ → ‖x.1 - y.1‖ ≤ d → Metric.ball ξ' (C * d) ⊆ ℓ'.D →
      ∃ ζ' v, T.IsPartner P.sf ℓ'.toStdGraph y ζ' v ∧ ‖ζ' - ξ'‖ ≤ C * d := by
  have hs := c.sf_pos
  have hτ := c.τmax_pos
  obtain ⟨K, r₁, hK, hr₁, -, htube⟩ := T.tube_chart c (U := c.τmax + c.sf) ha hb hZ hγ (by linarith)
  obtain ⟨C₁, hC₁, hchart⟩ := T.flat_chart c ha hb
  refine ⟨2 * K, min r₁ (c.sf / (4 * (1 + C₁))), by linarith, by positivity, ?_⟩
  rintro P ℓ' rfl rfl rfl rfl rfl hT h x y ξ' u d hp hu hd hd₀ hxy hD
  have hr1 := hd₀.trans (min_le_left _ _)
  have hr2 := hd₀.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hr2
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * K * d := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at hr1 hr2 hD ⊢
  obtain ⟨b1, b2, -⟩ := h.flat_point hT hp.mem
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = u + P.sf - T.back (ℓ'.phase ξ') := ⟨_, rfl⟩
  have etube : ∀ ξ v, ℓ'.tube (ξ, v + P.sf - T.back (ℓ'.phase ξ)) =
      (flow0 v (T.xf P.sf ℓ'.toStdGraph ξ)).1 := fun ξ v => by
    change ℓ'.pos ξ + (v + P.sf - T.back (ℓ'.phase ξ)) • ℓ'.vel ξ =
      (ℓ'.pos ξ + (P.sf - T.back (ℓ'.phase ξ)) • ℓ'.vel ξ) + v • ℓ'.vel ξ
    module
  have e0 : ℓ'.tube (ξ', u₀) = x.1 := by rw [hu₀, etube, hp.pos]
  obtain ⟨⟨ζ', v₀⟩, hz, hzq⟩ := ((htube P ℓ' rfl rfl rfl rfl rfl hT h).2.1 ξ' r u₀ hr0 hr1 hD
    (by rw [hu₀]; linarith) (abs_le.2 ⟨by rw [hu₀]; linarith, by rw [hu₀]; linarith⟩)).2 y.1 (by
      rw [e0, norm_sub_rev]
      refine hxy.trans_lt ?_
      rw [lt_div_iff₀ (by linarith), hr]
      nlinarith)
  rw [mem_ball_iff_norm] at hz
  have z1 : ‖ζ' - ξ'‖ < r := (norm_fst_le ((ζ', v₀) - (ξ', u₀))).trans_lt hz
  have z2 : |v₀ - u₀| < r := (norm_snd_le ((ζ', v₀) - (ξ', u₀))).trans_lt hz
  have hζ : ζ' ∈ ℓ'.D := hD (mem_ball_iff_norm.2 z1)
  have hb3 := (hchart P ℓ' rfl rfl rfl hT h ζ' hζ ξ' hp.mem).1
  have hb4 : C₁ * ‖ζ' - ξ'‖ ≤ C₁ * r := mul_le_mul_of_nonneg_left z1.le (by linarith)
  obtain ⟨c1, c2⟩ := abs_le.1 (hb3.trans hb4)
  obtain ⟨d1, d2⟩ := abs_lt.1 z2
  refine ⟨ζ', v₀ - P.sf + T.back (ℓ'.phase ζ'), ⟨hζ, abs_le.2 ⟨?_, ?_⟩, ?_⟩, z1.le⟩
  · linarith
  · linarith
  · rw [← etube, ← hzq]
    congr 2; ring

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

/-- A number in `[0,1]` at most `t/r` is at most `r^{-γ} t^γ`. -/
lemma le_inv_rpow {x t r γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 < r) (ht : 0 ≤ t)
    (h : x ≤ r⁻¹ * t) (h0 : 0 < γ) (h1 : γ ≤ 1) : x ≤ (r ^ γ)⁻¹ * t ^ γ := by
  refine (le_rpow_of_le_one hx0 hx1 h h0 h1).trans (le_of_eq ?_)
  rw [Real.mul_rpow (inv_pos.2 hr).le ht, Real.inv_rpow hr.le]

lemma rpow_mul_le {K t γ : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) (h1 : γ ≤ 1) :
    (K * t) ^ γ ≤ K * t ^ γ := by
  rw [Real.mul_rpow (by linarith) ht]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht _)
  conv_rhs => rw [← Real.rpow_one K]
  exact Real.rpow_le_rpow_of_exponent_le hK h1

namespace Step

variable (S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h H Hp M M' C C₀)

include S in
lemma M_nonneg (i : 𝒢.ι) (j : 𝒢'.ι) : 0 ≤ M :=
  ((S.K.part i j).nonneg 0 (S.gen.pairs i).std.graph.zero_mem).trans
    (S.K.le i j 0 (S.gen.pairs i).std.graph.zero_mem)

/-- The Hölder constant of the update, for the distance of the positions. -/
lemma hat_holder (i : 𝒢.ι) (j : 𝒢'.ι) {ξ ζ : E2} (hξ : ξ ∈ (𝒢.pair i).D) (hζ : ζ ∈ (𝒢.pair i).D) :
    |S.K.hat C i j ξ - S.K.hat C i j ζ| ≤ (Hp + P.Kf * M * ((e ^ (2 * P.bet)) ^ P.γ)⁻¹) *
      ‖(𝒢.pair i).pos ξ - (𝒢.pair i).pos ζ‖ ^ P.γ := by
  have hr : 0 < e ^ (2 * P.bet) := Real.rpow_pos_of_pos S.e_pos _
  have hp := S.K.part i j
  have hC : 0 ≤ C := by linarith [S.C_ge]
  have hM := S.M_nonneg i j
  have hε := epsStar_nonneg (P := P) hC S.e_pos hp.holder_nonneg
  have hγ1 : P.γ ≤ 1 := by linarith [P.γ_lt]
  have hcut := cutoff_holder (T := T) (P := P) (ℓ := 𝒢.pair i)
    (X := T.badSet P C e (𝒢.pair i) (𝒢'.pair j) (S.K.q i j) (S.K.V i j) (S.K.u i j))
    (ξ := ξ) (ζ := ζ) hr
  have hx := ((S.gen.pairs i).hasPast S.adm).norm_xf_sub_le S.adm (S.gen.pairs i).std.isGen hξ hζ
  have hx' := (Real.rpow_le_rpow (norm_nonneg _) hx P.γ_pos.le).trans
    (rpow_mul_le P.one_le_Kf (norm_nonneg _) hγ1)
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_left hx' (by positivity))
  unfold Couples.hat update
  refine (loss_b_aux (M := M) (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (dbar_nonneg hC S.e_pos S.h_nonneg)))
    (cutoff_nonneg hr) cutoff_le_one (le_max_right _ _)
    (max_le (by linarith [S.K.le i j ζ hζ]) hM) hcut'
    (((abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)).trans (S.K.hol i j ξ hξ ζ hζ))).trans
    (le_of_eq (by ring))
  · rw [sub_sub_sub_cancel_right]
  · rw [sub_self, abs_zero]; exact abs_nonneg _

/-- The same for the update read on the piece `U`: the distances contract. -/
lemma f_holder (hHp : 0 ≤ Hp) {U : 𝒢₁.ι} {U' : 𝒢₁'.ι} {w ζ : E2} (hw : w ∈ (𝒢₁.pair U).D)
    (hζ : ζ ∈ (𝒢₁.pair U).D) : |S.f U U' w - S.f U U' ζ| ≤
      P.νs P.a ^ P.γ * (Hp + P.Kf * M * ((e ^ (2 * P.bet)) ^ P.γ)⁻¹) *
        ‖(𝒢₁.pair U).pos w - (𝒢₁.pair U).pos ζ‖ ^ P.γ := by
  have hM := S.M_nonneg (S.π U) (S.π' U')
  have hK := P.one_le_Kf
  have hν := P.νs_pos P.a_pos
  have hr : 0 < e ^ (2 * P.bet) := Real.rpow_pos_of_pos S.e_pos _
  have h0 : 0 ≤ Hp + P.Kf * M * ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ := by positivity
  refine (S.hat_holder _ _ (S.gen.mem hw) (S.gen.mem hζ)).trans ?_
  have k := Real.rpow_le_rpow (norm_nonneg _) (S.gen.contr U w hw ζ hζ) P.γ_pos.le
  rw [Real.mul_rpow hν.le (norm_nonneg _)] at k
  exact (mul_le_mul_of_nonneg_left k h0).trans (le_of_eq (by ring))

/-- The difference of two products of three numbers. -/
lemma prod_sub_le {x x' y y' m m' M A B D : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hx0' : 0 ≤ x') (hx1' : x' ≤ 1) (hm0 : 0 ≤ m') (hm : m' ≤ M)
    (h1 : |x - x'| ≤ A) (h2 : |y - y'| ≤ B) (h3 : |m - m'| ≤ D) :
    x * y * m - x' * y' * m' ≤ D + M * A + M * B := by
  have e : x * y * m - x' * y' * m' =
      x * y * (m - m') + (x - x') * y * m' + x' * (y - y') * m' := by ring
  have a1 := (le_abs_self _).trans h1
  have a2 := (le_abs_self _).trans h2
  have a3 := (le_abs_self _).trans h3
  have A0 := (abs_nonneg _).trans h1
  have B0 := (abs_nonneg _).trans h2
  have D0 := (abs_nonneg _).trans h3
  have M0 := hm0.trans hm
  have hxy : x * y ≤ 1 := (mul_le_of_le_one_left hy0 hx1).trans hy1
  have c1 : x * y * (m - m') ≤ D := by
    calc x * y * (m - m') ≤ x * y * D := mul_le_mul_of_nonneg_left a3 (mul_nonneg hx0 hy0)
      _ ≤ 1 * D := mul_le_mul_of_nonneg_right hxy D0
      _ = D := one_mul D
  have c2 : (x - x') * y * m' ≤ M * A := by
    calc (x - x') * y * m' = (x - x') * (y * m') := by ring
      _ ≤ A * (y * m') := mul_le_mul_of_nonneg_right a1 (mul_nonneg hy0 hm0)
      _ ≤ A * (1 * M) := mul_le_mul_of_nonneg_left (mul_le_mul hy1 hm hm0 zero_le_one) A0
      _ = M * A := by ring
  have c3 : x' * (y - y') * m' ≤ M * B := by
    calc x' * (y - y') * m' = (y - y') * (x' * m') := by ring
      _ ≤ B * (x' * m') := mul_le_mul_of_nonneg_right a2 (mul_nonneg hx0' hm0)
      _ ≤ B * (1 * M) := mul_le_mul_of_nonneg_left (mul_le_mul hx1' hm hm0 zero_le_one) B0
      _ = M * B := by ring
  rw [e]; linarith

/-- One side of the Hölder estimate. `C₃`, `r₃` are the constants of `partner_near`. -/
lemma q_sub_le (hHp : 0 ≤ Hp) {C₃ r₃ r : ℝ} (hC₃ : 1 ≤ C₃) (hr : 0 < r) (hr3 : r ≤ r₃)
    (hnear : ∀ (ℓ' : StdPair), T.IsPair P ℓ' → ∀ (x y : E3 × E3) (ξ' : E2) (u d : ℝ),
      T.IsPartner P.sf ℓ'.toStdGraph x ξ' u → |u| ≤ P.sf / 4 → 0 < d → C₃ * d ≤ r₃ →
      ‖x.1 - y.1‖ ≤ d → Metric.ball ξ' (C₃ * d) ⊆ ℓ'.D →
      ∃ ζ' v, T.IsPartner P.sf ℓ'.toStdGraph y ζ' v ∧ ‖ζ' - ξ'‖ ≤ C₃ * d)
    (hu : C * e ^ (1 - P.bet) ≤ P.sf / 4) (hre : r ≤ e ^ (2 * P.bet))
    {U : 𝒢₁.ι} {U' : 𝒢₁'.ι} {w ζ : E2} (hw : w ∈ (𝒢₁.pair U).D) (hζ : ζ ∈ (𝒢₁.pair U).D) :
    S.q r U U' w - S.q r U U' ζ ≤ (P.νs P.a ^ P.γ * Hp + 4 * C₃ * P.Kf * M * (r ^ P.γ)⁻¹) *
      ‖(𝒢₁.pair U).pos w - (𝒢₁.pair U).pos ζ‖ ^ P.γ := by
  have hM := S.M_nonneg (S.π U) (S.π' U')
  have hK := P.one_le_Kf
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  have hγ0 := P.γ_pos
  have hγ1 : P.γ ≤ 1 := by linarith [P.γ_lt]
  have hrγ : 0 < (r ^ P.γ)⁻¹ := by positivity
  obtain ⟨d, hd⟩ : ∃ d, d = ‖(𝒢₁.pair U).pos w - (𝒢₁.pair U).pos ζ‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hdγ : 0 ≤ d ^ P.γ := Real.rpow_nonneg hd0 _
  have hνγ : 0 ≤ P.νs P.a ^ P.γ := Real.rpow_nonneg hν.le _
  have hνγ1 : P.νs P.a ^ P.γ ≤ 1 := Real.rpow_le_one hν.le hν1.le hγ0.le
  -- the Hölder estimate of `f`
  have hf : |S.f U U' w - S.f U U' ζ| ≤
      (P.νs P.a ^ P.γ * Hp + C₃ * P.Kf * M * (r ^ P.γ)⁻¹) * d ^ P.γ := by
    refine (S.f_holder hHp hw hζ).trans ?_
    rw [← hd]
    refine mul_le_mul_of_nonneg_right ?_ hdγ
    have k1 : ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ (r ^ P.γ)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hre hγ0.le)
    have k2 : P.Kf * M * ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ C₃ * P.Kf * M * (r ^ P.γ)⁻¹ := by
      have : P.Kf * M ≤ C₃ * P.Kf * M := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC₃
      have hE := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos S.e_pos (2 * P.bet)) P.γ
      exact mul_le_mul this k1 (inv_pos.2 hE).le (by positivity)
    have k3 : 0 ≤ P.Kf * M * ((e ^ (2 * P.bet)) ^ P.γ)⁻¹ := by
      have := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos S.e_pos (2 * P.bet)) P.γ
      positivity
    rw [mul_add]
    exact add_le_add le_rfl ((mul_le_of_le_one_left k3 hνγ1).trans k2)
  obtain ⟨B, hB⟩ : ∃ B, B = C₃ * P.Kf * (r ^ P.γ)⁻¹ * d ^ P.γ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = P.νs P.a ^ P.γ * Hp * d ^ P.γ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hf' : |S.f U U' w - S.f U U' ζ| ≤ N + M * B := hf.trans (le_of_eq (by rw [hN, hB]; ring))
  have hMB : 0 ≤ M * B := mul_nonneg hM hB0
  rw [← hd]
  refine le_trans ?_ (le_of_eq (show N + 4 * (M * B) = _ by rw [hN, hB]; ring))
  have hqζ := S.q_nonneg (U' := U') hr hζ
  have hfw : S.f U U' w ≤ M := (S.f_le hw).trans (S.K.le _ _ _ (S.gen.mem hw))
  have hfζ : S.f U U' ζ ≤ M := (S.f_le hζ).trans (S.K.le _ _ _ (S.gen.mem hζ))
  have hfw0 := S.f_nonneg (U' := U') hw
  have hfζ0 := S.f_nonneg (U' := U') hζ
  by_cases hg : S.Good U U' w
  swap
  · have : S.q r U U' w = 0 := ite_eq_right hg
    rw [this]; linarith
  -- the case of two equal points
  rcases hd0.eq_or_lt with hd00 | hd1
  · have : w = ζ := (𝒢₁.pair U).pos_injective
      (sub_eq_zero.1 (norm_le_zero_iff.1 (by rw [← hd, ← hd00])))
    subst this
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = C₃ * (P.Kf * d) := ⟨_, rfl⟩
  have hKd : 0 < P.Kf * d := by positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have htB : ∀ x, 0 ≤ x → x ≤ 1 → x ≤ r⁻¹ * t → x ≤ B := fun x h0 h1 h2 => by
    refine (le_inv_rpow h0 h1 hr ht0.le h2 hγ0 hγ1).trans ?_
    have k1 : t ^ P.γ ≤ C₃ * P.Kf * d ^ P.γ := by
      rw [ht, ← mul_assoc]; exact rpow_mul_le (by nlinarith) hd0 hγ1
    exact (mul_le_mul_of_nonneg_left k1 hrγ.le).trans (le_of_eq (by rw [hB]; ring))
  have hqf := S.q_le (U' := U') hr hw
  have hdK : ‖w - ζ‖ ≤ t := by
    have k1 := (𝒢₁.pair U).norm_sub_le_norm_pos_sub ζ w
    rw [← hd] at k1
    rw [ht]; nlinarith
  by_cases hrt : t ≤ r
  swap
  · -- the points are far
    have k := htB 1 zero_le_one le_rfl (by
      rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact (not_le.1 hrt).le)
    have : M * 1 ≤ M * B := mul_le_mul_of_nonneg_left k hM
    linarith
  have hqw : S.q r U U' w =
      (𝒢₁.pair U).edge r w * (𝒢₁'.pair U').edge r (S.V U U' w) * S.f U U' w := ite_eq_left hg
  have e1 := StdPair.edge_nonneg (ℓ := 𝒢₁.pair U) (ξ := w) hr
  have e2 := StdPair.edge_le_one (ℓ := 𝒢₁.pair U) (r := r) (ξ := w)
  have e3 := StdPair.edge_nonneg (ℓ := 𝒢₁'.pair U') (ξ := S.V U U' w) hr
  have e4 := StdPair.edge_le_one (ℓ := 𝒢₁'.pair U') (r := r) (ξ := S.V U U' w)
  by_cases hball : Metric.ball (S.V U U' w) t ⊆ (𝒢₁'.pair U').D
  swap
  · -- the partner is near the boundary of `U'`
    have k := htB _ e3 e4 (StdPair.edge_le.trans
      (mul_le_mul_of_nonneg_left (infDist_le_of_not_subset hball) (inv_pos.2 hr).le))
    have : S.q r U U' w ≤ M * B := by
      rw [hqw]
      calc _ ≤ 1 * (𝒢₁'.pair U').edge r (S.V U U' w) * S.f U U' w := by gcongr
        _ ≤ 1 * B * M := by gcongr
        _ = M * B := by ring
    linarith
  -- the partner of the second point is in `U'`
  have hxf := (((S.gen.pairs₁ U).hasPast S.adm).norm_xf_sub_le S.adm (S.gen.pairs₁ U).std.isGen
    hw hζ)
  rw [← hd] at hxf
  obtain ⟨ζ', v, hp, hζ'⟩ := hnear _ (S.gen'.pairs₁ U') _ (T.xf P.sf (𝒢₁.pair U).toStdGraph ζ) _ _
    (P.Kf * d) (hg.partner hw) ((S.hat.u_le _ _ _ (S.gen.mem hw) hg.1).trans hu) hKd
    (by rw [← ht]; linarith)
    ((norm_fst_le (T.xf P.sf (𝒢₁.pair U).toStdGraph w - T.xf P.sf (𝒢₁.pair U).toStdGraph ζ)).trans
      hxf) (by rw [← ht]; exact hball)
  rw [← ht] at hζ'
  rcases hfζ0.eq_or_lt with h0 | h0
  · -- the update vanishes at the second point
    have k1 : S.q r U U' w ≤ N + M * B := by
      refine hqf.trans ((le_abs_self _).trans ?_)
      rw [← h0, sub_zero] at hf'
      exact hf'
    linarith
  have hR : S.Rel U U' ζ ζ' := rel_of_partner hζ h0 hp
  have hqz : S.q r U U' ζ =
      (𝒢₁.pair U).edge r ζ * (𝒢₁'.pair U').edge r ζ' * S.f U U' ζ := by
    rw [← hR.V_eq]; exact ite_eq_left ⟨h0, ζ', hR⟩
  have l1 : |(𝒢₁.pair U).edge r w - (𝒢₁.pair U).edge r ζ| ≤ B := by
    refine htB _ (abs_nonneg _) ?_ ((StdPair.edge_lip hr).trans
      (mul_le_mul_of_nonneg_left hdK (inv_pos.2 hr).le))
    have e1' := StdPair.edge_nonneg (ℓ := 𝒢₁.pair U) (ξ := ζ) hr
    have e2' := StdPair.edge_le_one (ℓ := 𝒢₁.pair U) (r := r) (ξ := ζ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have l2 : |(𝒢₁'.pair U').edge r (S.V U U' w) - (𝒢₁'.pair U').edge r ζ'| ≤ B := by
    refine htB _ (abs_nonneg _) ?_ ((StdPair.edge_lip hr).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hζ') (inv_pos.2 hr).le))
    have e1' := StdPair.edge_nonneg (ℓ := 𝒢₁'.pair U') (ξ := ζ') hr
    have e2' := StdPair.edge_le_one (ℓ := 𝒢₁'.pair U') (r := r) (ξ := ζ')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [hqw, hqz]
  have := prod_sub_le e1 e2 e3 e4 (StdPair.edge_nonneg hr) StdPair.edge_le_one hfζ0 hfζ l1 l2 hf'
  linarith

end Step

end Table

end Billiard3D
