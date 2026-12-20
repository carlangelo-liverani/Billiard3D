module

public import Billiard3D.Equidistribution.Clearance
public import Billiard3D.Persistence.CouplesCos
public import Billiard3D.Equidistribution.BounceLip
public import Billiard3D.Equidistribution.MovedPair

/-!
# The rotated pairs (Paper `lem:rotated`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- (For Paper `lem:rotated` (first statement).) `ℓt` is the pair of the points of the moved piece after the next
collision, with the obstacle `a`; `Y` is the inverse map, in the charts. -/
structure Rotated (T : Table) (P : Params) (r K c₀ : ℝ) (ℓ : StdPair) (a : Fin T.k × (Fin 3 → ℤ))
    (t : E3 × ℍ) (ℓt : StdPair) (Y : E2 → E2) (m : ℝ) : Prop where
  pair : T.IsPair P ℓt
  dom : ℓt.D = Metric.ball 0 r
  zero : Y 0 = 0
  link : (ℓ.moved t).Link ℓt Y m
  xf_eq : ∀ ζ ∈ ℓt.D, T.xf P.sf ℓt.toStdGraph ζ = T.hitO P.sf a (move ℓ.center t (ℓ.phase (Y ζ)))
  contr : ∀ ζ ∈ ℓt.D, ∀ ζ' ∈ ℓt.D, ‖Y ζ - Y ζ'‖ ≤ ‖ζ - ζ'‖
  expd : ∀ ζ ∈ ℓt.D, ∀ ζ' ∈ ℓt.D, ‖ζ - ζ'‖ ≤ K * ‖Y ζ - Y ζ'‖
  cos : ∀ ζ ∈ ℓt.D, T.LastCos c₀ ℓt ζ

/-- The next collision of `π_♭(x)`, `x` in the leaf, in terms of `x`. -/
lemma IsPre.col_data (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPre P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D) {i : Fin T.k}
    {z : Fin 3 → ℤ} (hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ))) :
    T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
      T.cosN (T.xf P.sf ℓ.toStdGraph ξ) i z = T.cosN (ℓ.phase ξ) i z ∧
      T.cp P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.cosN (ℓ.phase ξ) i z ∧
      T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.hitO P.sf (i, z) (ℓ.phase ξ) := by
  obtain ⟨h1, h2, h3, -⟩ := h.flat_next hT hξ
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have k1 := (h1 i z).2 hc
  have k2 : T.cosN (T.xf P.sf ℓ.toStdGraph ξ) i z = T.cosN (ℓ.phase ξ) i z := by
    have e : (ℓ.phase ξ).1 + T.tau1 (ℓ.phase ξ) • (ℓ.phase ξ).2 =
        ℓ.pos ξ + T.tau1 (ℓ.phase ξ) • ℓ.vel ξ := rfl
    have e' : (ℓ.phase ξ).2 = ℓ.vel ξ := rfl
    rw [cosN, cosN, e, e', h2, h3]
  refine ⟨k1, k2, ?_, ?_⟩
  · rw [cp_eq_hit hF hg P.sf_pos P.sf_lt_τmin (h.xf_mem hT hξ) k1, ← k2]
    rfl
  · rw [(Fb_eq_hitO hF hg P.sf_pos P.sf_lt_τmin (h.xf_mem hT hξ) k1).1]
    have hv : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
    rw [xf, piFlat]
    exact hitO_flow0 hv _ _ _

/-- **Paper `lem:rotated`** (part 1 of 3: first statement, the next collision) The moved pieces are ready, all their
points collide next with the same obstacle, which does not depend on the motion, with the cosine bounded
away from zero and no tangent contact before it. -/
lemma moved_pre (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) : ∃ c₀ > 0, ∃ r₁ > 0, ∃ θ > 0, θ ≤ 1 / 2 ∧
    ∀ {r : ℝ} {ℓ : StdPair}, 0 < r → r ≤ r₁ → T.ReadyPiece P σ r ℓ → ∃ i z, ∀ t : E3 × ℍ,
      ‖t - (0, 1)‖ ≤ θ → T.IsPre P (ℓ.moved t) ∧ ∀ ξ ∈ ℓ.D, T.NoTang ((ℓ.moved t).phase ξ) ∧
        T.IsCol ((ℓ.moved t).phase ξ) i z (T.tau1 ((ℓ.moved t).phase ξ)) ∧
        c₀ ≤ T.cosN ((ℓ.moved t).phase ξ) i z := by
  obtain ⟨c₀, hc₀, ε, hε, hreg⟩ := exists_near_regular hT hσ
  obtain ⟨η, hη, hcl⟩ := clear_near hT
  have hb := P.b_pos
  have h0 := P.sf_pos
  have hsf : P.sf = P.τmin / 4 := rfl
  obtain ⟨L, hL⟩ : ∃ L, L = 2 + 2 * P.b⁻¹ := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  refine ⟨c₀, hc₀, ε / (2 * L), by positivity, min (1 / 2) (min (η / 5) (ε / 20)), by positivity,
    min_le_left _ _, fun {r ℓ} hr hr1 hℓ => ?_⟩
  have hD : (0 : E2) ∈ ℓ.D := hℓ.dom ▸ Metric.mem_ball_self hr
  have hpre : T.IsPre P ℓ := ⟨hℓ.init.isStdPairOf, ℓ, 0, hℓ.init, hℓ.ready, .refl⟩
  have hpast : ∀ ξ ∈ ℓ.D, ∃ w ∈ T.M, ∃ u ∈ Icc (2 * P.sf) (5 / 2 * P.sf), ℓ.phase ξ = flow0 u w ∧
      T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf w := fun ξ hξ => by
    obtain ⟨w, u, hw⟩ := hpre.past hT hξ
    have hu := hw.back_eq h0
    exact ⟨w, MPos_subset_M hw.mem, u, ⟨hu ▸ hℓ.back_ge ξ hξ, hu ▸ hℓ.back_le ξ hξ⟩, hw.eq,
      hw.piFlat_eq h0⟩
  obtain ⟨w, hw, u, hu, e1, e2⟩ := hpast 0 hD
  obtain ⟨i, z, hiz⟩ := hreg _ (hpre.xf_mem hT hD) hℓ.reg (u - P.sf)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have e3 : flow0 (u - P.sf) (T.xf P.sf ℓ.toStdGraph 0) = ℓ.phase 0 := by
    rw [e2, flow0_flow0, add_sub_cancel, e1]
  rw [e3] at hiz
  have hS := hℓ.init.graph.smallLeaf P.aplus_pos.le
  refine ⟨i, z, fun t ht => ?_⟩
  have ht1 : ‖t - (0, 1)‖ ≤ 1 / 2 := ht.trans (min_le_left _ _)
  have ht2 : ‖t - (0, 1)‖ ≤ η / 5 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : ‖t - (0, 1)‖ ≤ ε / 20 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmv : ∀ ξ ∈ ℓ.D, ‖(ℓ.moved t).phase ξ - ℓ.phase ξ‖ ≤ 5 * ‖t - (0, 1)‖ := fun ξ hξ => by
    rw [ℓ.moved_phase t]
    refine norm_move_sub_le ht1 ?_ (ℓ.norm_vel ξ).le
    have k1 := hℓ.init.graph.dist_lt hξ
    have k2 := hT.const.two_δ_le i
    exact k1.le.trans (by linarith [P.δ_pos])
  have hpt : ∀ ξ ∈ ℓ.D, ∀ v, |v| ≤ P.sf → ∀ j z', T.radius j <
      ‖((ℓ.moved t).phase ξ).1 + v • ((ℓ.moved t).phase ξ).2 - T.ctr j z'‖ := fun ξ hξ => by
    obtain ⟨w, hw, u, hu, e1, -⟩ := hpast ξ hξ
    refine hcl w hw u hu _ ?_
    rw [← e1]
    linarith [hmv ξ hξ]
  have hpt0 : ∀ ξ ∈ ℓ.D, ∀ j z', T.radius j < ‖(ℓ.moved t).pos ξ - T.ctr j z'‖ := fun ξ hξ j z' => by
    have := hpt ξ hξ 0 (by rw [abs_zero]; exact h0.le) j z'
    rwa [zero_smul, add_zero] at this
  have hin := hℓ.init.toIsInitialPair.moved t
  have hmc : (ℓ.moved t).InConfig T := fun ξ hξ => mem_config_iff.2 fun j z' => (hpt0 ξ hξ j z').le
  have hmr : T.IsReady P.toTableConst (ℓ.moved t).toStdGraph := by
    refine ⟨fun ξ hξ => ?_, fun ξ hξ j z' s hs => ?_, fun ξ hξ => ?_⟩
    · rintro ⟨j, z', h, -⟩
      exact (hpt0 ξ hξ j z').ne' h
    · by_contra hlt
      push Not at hlt
      have k := hpt ξ hξ (-s) (by rw [abs_neg, abs_of_pos hs.1]; exact hlt.le) j z'
      have e : ((ℓ.moved t).pos ξ, -(ℓ.moved t).vel ξ).1 + s • ((ℓ.moved t).pos ξ, -(ℓ.moved t).vel ξ).2
          = ((ℓ.moved t).phase ξ).1 + (-s) • ((ℓ.moved t).phase ξ).2 := by
        show (ℓ.moved t).pos ξ + s • -(ℓ.moved t).vel ξ = (ℓ.moved t).pos ξ + (-s) • (ℓ.moved t).vel ξ
        module
      have k2 := hs.2.1
      rw [e] at k2
      exact k.ne' k2
    · refine not_colBy_iff.2 fun j z' s hs => ?_
      by_contra hlt
      push Not at hlt
      exact (hpt ξ hξ s (by rw [abs_of_pos hs.1]; exact hlt) j z').ne' hs.2.1
  have hmi : P.IsInitialPairOf T (ℓ.moved t) := ⟨hin, hmc⟩
  refine ⟨⟨hmi.isStdPairOf, ℓ.moved t, 0, hmi, hmr, .refl⟩, fun ξ hξ => ?_⟩
  have hd : ‖ℓ.phase ξ - ℓ.phase 0‖ ≤ L * ‖ξ‖ := by
    have k1 := hS.norm_pos_sub_le hD hξ
    have k2 := hS.norm_vel_sub_le hD hξ
    rw [sub_zero] at k1 k2
    have k3 : 0 ≤ P.b⁻¹ * ‖ξ‖ := by positivity
    have k4 := norm_nonneg ξ
    refine norm_prod_le_iff.2 ⟨k1.trans ?_, k2.trans ?_⟩ <;> rw [hL] <;> nlinarith
  obtain ⟨m1, m2, m3⟩ := hiz ((ℓ.moved t).phase ξ) ((ℓ.moved t).norm_vel ξ) (by
    have k1 := norm_sub_le_norm_sub_add_norm_sub ((ℓ.moved t).phase ξ) (ℓ.phase ξ) (ℓ.phase 0)
    have k2 := hmv ξ hξ
    have k3 : ‖ξ‖ < r := by rw [hℓ.dom] at hξ; exact mem_ball_zero_iff.1 hξ
    have k4 : L * ‖ξ‖ < ε / 2 := by
      have := mul_lt_mul_of_pos_left (k3.trans_le hr1) hL0
      have e : L * (ε / (2 * L)) = ε / 2 := by field_simp
      linarith
    linarith)
  exact ⟨m2, m1, m3⟩

/-- **Paper `lem:rotated`** (part 2 of 3: first statement, the dependence on the point and on the motion, and second statement) The
images of the moved pieces after the next collision are pairs `ℓt`, on a disc of radius `r` in their own
chart; `Y` is the inverse of the parametrisation, with the Lipschitz bounds in both directions. -/
theorem rotated_pairs (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {σ : ℝ} (hσ : 0 < σ) : ∃ K ≥ 1, ∃ c₀ > 0, ∃ r₁ > 0, ∃ θ > 0, ∀ {r : ℝ} {ℓ : StdPair},
      0 < r → r ≤ r₁ → T.ReadyPiece P σ r ℓ → ∃ a : Fin T.k × (Fin 3 → ℤ),
      ‖T.ctr a.1 a.2 - ℓ.center‖ ≤ K ∧
      (∀ ξ ∈ ℓ.D, T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.hitO P.sf a (ℓ.phase ξ)) ∧
      ∀ t : E3 × ℍ, ‖t - (0, 1)‖ ≤ θ →
        (∀ ξ ∈ ℓ.D, move ℓ.center t (ℓ.phase ξ) ∈ T.meetsO a ∧
          T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)) ∈ T.Sigma P.sf ∧
          ‖T.hitO P.sf a (move ℓ.center t (ℓ.phase ξ)) - T.hitO P.sf a (ℓ.phase ξ)‖ ≤
            K * ‖t - (0, 1)‖) ∧
        ∃ ℓt Y m, T.Rotated P r K c₀ ℓ a t ℓt Y m := by
  obtain ⟨c₀, hc₀, r₁, hr₁, θ, hθ, hθ1, hmp⟩ := moved_pre hT hσ
  obtain ⟨r₂, hr₂, -, hstep⟩ := disc_dens_collision' hT hc hc₀
  obtain ⟨C, hC, hch⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hb := P.b_pos
  obtain ⟨ρ, hρ, hρi⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hR := P.R₀_pos
  obtain ⟨L, hL, hLip⟩ := T.hitO_lipschitz (R := P.R₀) (m := ρ * c₀) hR.le (by positivity) h0.le
  have hν1 := P.νe_lt_one P.a_pos
  have hC0 : 0 < C := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + P.R₀ + L * 5 + C * (L * (2 + 2 * P.b⁻¹)) := ⟨_, rfl⟩
  have q1 : 0 < L * 5 := by positivity
  have q2 : 0 < C * (L * (2 + 2 * P.b⁻¹)) := by positivity
  refine ⟨K, by linarith, c₀, hc₀, min r₁ r₂, lt_min hr₁ hr₂, θ, hθ, fun {r ℓ} hr hr0 hℓ => ?_⟩
  obtain ⟨i, z, hiz⟩ := hmp hr (hr0.trans (min_le_left _ _)) hℓ
  have hD : (0 : E2) ∈ ℓ.D := hℓ.dom ▸ Metric.mem_ball_self hr
  have h1 : ‖((0, 1) : E3 × ℍ) - (0, 1)‖ ≤ θ := by rw [sub_self, norm_zero]; exact hθ.le
  have hid : ∀ ξ, (ℓ.moved (0, 1)).phase ξ = ℓ.phase ξ := fun ξ => by
    rw [ℓ.moved_phase, move_zero_one]
  have hpre : T.IsPre P ℓ := ⟨hℓ.init.isStdPairOf, ℓ, 0, hℓ.init, hℓ.ready, .refl⟩
  -- the bounds that give the Lipschitz constant
  have key : ∀ t : E3 × ℍ, ‖t - (0, 1)‖ ≤ θ → ∀ ξ ∈ ℓ.D, ‖(move ℓ.center t (ℓ.phase ξ)).2‖ = 1 ∧
      ‖(move ℓ.center t (ℓ.phase ξ)).1 - T.ctr i z‖ ≤ P.R₀ ∧
      tanH (T.ctr i z) (T.radius i) (move ℓ.center t (ℓ.phase ξ)) ≤ -(ρ * c₀) ^ 2 ∧
      move ℓ.center t (ℓ.phase ξ) ∈ T.meetsO (i, z) := by
    intro t ht ξ hξ
    obtain ⟨hp, hcol⟩ := hiz t ht
    obtain ⟨-, c1, c2⟩ := hcol ξ hξ
    have hΩ := hp.mem_Omega hT (ξ := ξ) hξ
    rw [ℓ.moved_phase t] at c1 c2 hΩ
    obtain ⟨x, hx⟩ : ∃ x, x = move ℓ.center t (ℓ.phase ξ) := ⟨_, rfl⟩
    rw [← hx] at c1 c2 hΩ ⊢
    obtain ⟨d1, d2⟩ := tanH_of_isCol hΩ.2.1 c1
    refine ⟨hΩ.2.1, ?_, ?_, d1⟩
    · have e : x.1 - T.ctr i z = (x.1 + T.tau1 x • x.2 - T.ctr i z) - T.tau1 x • x.2 := by abel
      have k1 := (hT.const.flight x hΩ).2
      have k2 : T.radius i ≤ P.κ⁻¹ := (le_inv_comm₀ (T.radius_pos i) P.κ_pos).2 (hT.const.curv i)
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [c1.2.1, norm_smul, hΩ.2.1, mul_one, Real.norm_eq_abs, abs_of_pos c1.1]
      unfold TableConst.R₀; linarith
    · rw [d2]
      have := mul_le_mul (hρi i (Finset.mem_univ i)) c2 hc₀.le (T.radius_pos i).le
      exact neg_le_neg (pow_le_pow_left₀ (by positivity) this 2)
  have key0 := key (0, 1) h1
  simp only [move_zero_one] at key0
  refine ⟨(i, z), ?_, fun ξ hξ => ?_, fun t ht => ⟨fun ξ hξ => ?_, ?_⟩⟩
  · obtain ⟨-, k, -⟩ := key0 0 hD
    have e : (ℓ.phase 0).1 = ℓ.center := (hℓ.init.graph.smallLeaf P.aplus_pos.le).pos_zero
    rw [e, norm_sub_rev] at k
    exact k.trans (by linarith)
  · have k := ((hiz (0, 1) h1).2 ξ hξ).2.1
    rw [hid] at k
    exact (hpre.col_data hT hξ k).2.2.2
  · obtain ⟨hp, hcol⟩ := hiz t ht
    obtain ⟨b1, b2, b3, b4⟩ := key t ht ξ hξ
    obtain ⟨a1, a2, a3, -⟩ := key0 ξ hξ
    have k := (hp.col_data hT (ξ := ξ) hξ (hcol ξ hξ).2.1).2.2.2
    rw [ℓ.moved_phase t] at k
    refine ⟨b4, ?_, ?_⟩
    · rw [← k]
      exact Fb_iterate_mem hF hg h0 hs (hp.xf_mem hT (ξ := ξ) hξ) 1
    · refine (hLip (i, z) _ _ b1 a1 b2 a2 b3 a3).trans ?_
      have k1 : ‖(ℓ.phase ξ).1 - ℓ.center‖ ≤ 1 :=
        (hℓ.init.graph.dist_lt hξ).le.trans (by linarith [hT.const.two_δ_le (P := P) i, P.δ_pos])
      have k2 := norm_move_sub_le (ht.trans hθ1) k1 (ℓ.norm_vel ξ).le
      calc _ ≤ L * (5 * ‖t - (0, 1)‖) := mul_le_mul_of_nonneg_left k2 hL.le
        _ = L * 5 * ‖t - (0, 1)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · obtain ⟨hp, hcol⟩ := hiz t ht
    have hdat := fun ξ (hξ : ξ ∈ ℓ.D) => hp.col_data hT (ξ := ξ) hξ (hcol ξ hξ).2.1
    obtain ⟨ℓt, Y, m, a1, a2, a3, a4, a5, a6, -⟩ := hstep (ξ₀ := 0) hp hr (hr0.trans (min_le_right _ _))
      hℓ.dom.ge fun ξ hξ => by
        have hξ' : ξ ∈ ℓ.D := hℓ.dom.ge hξ
        refine ⟨(hcol ξ hξ').1, (hdat ξ hξ').1, ?_⟩
        rw [(hdat ξ hξ').2.2.1]
        exact (hcol ξ hξ').2.2
    have hYD : ∀ ζ ∈ ℓt.D, Y ζ ∈ ℓ.D := fun ζ hζ => a4.maps hζ
    have hxf : ∀ ζ ∈ ℓt.D, T.xf P.sf ℓt.toStdGraph ζ =
        T.hitO P.sf (i, z) (move ℓ.center t (ℓ.phase (Y ζ))) := fun ζ hζ => by
      rw [(a5 ζ hζ).2, (hdat _ (hYD ζ hζ)).2.2.2, ℓ.moved_phase t]
    refine ⟨ℓt, Y, m, a1, a2, a3, a4, hxf, fun ζ hζ ζ' hζ' => ?_, fun ζ hζ ζ' hζ' => ?_,
      fun ζ hζ => ?_⟩
    · exact (a6 ζ hζ ζ' hζ').trans (mul_le_of_le_one_left (norm_nonneg _) hν1.le)
    · have k1 := (hch P ℓt rfl rfl rfl hT a1 ζ hζ ζ' hζ').2.1
      rw [hxf ζ hζ, hxf ζ' hζ', inv_mul_le_iff₀ hC0] at k1
      obtain ⟨b1, b2, b3, -⟩ := key t ht _ (hYD ζ hζ)
      obtain ⟨b1', b2', b3', -⟩ := key t ht _ (hYD ζ' hζ')
      have k2 := hLip (i, z) _ _ b1 b1' b2 b2' b3 b3'
      rw [norm_move_sub_move] at k2
      have k3 : ‖ℓ.phase (Y ζ) - ℓ.phase (Y ζ')‖ ≤ (2 + 2 * P.b⁻¹) * ‖Y ζ - Y ζ'‖ := by
        have hS := hℓ.init.graph.smallLeaf P.aplus_pos.le
        have k1 := hS.norm_pos_sub_le (hYD ζ' hζ') (hYD ζ hζ)
        have k2 := hS.norm_vel_sub_le (hYD ζ' hζ') (hYD ζ hζ)
        have k3 : 0 ≤ P.b⁻¹ * ‖Y ζ - Y ζ'‖ := by positivity
        have k4 := norm_nonneg (Y ζ - Y ζ')
        refine norm_prod_le_iff.2 ⟨k1.trans ?_, k2.trans ?_⟩ <;> nlinarith
      calc _ ≤ C * (L * ((2 + 2 * P.b⁻¹) * ‖Y ζ - Y ζ'‖)) :=
            k1.trans (mul_le_mul_of_nonneg_left (k2.trans (mul_le_mul_of_nonneg_left k3 hL.le)) hC0.le)
        _ = C * (L * (2 + 2 * P.b⁻¹)) * ‖Y ζ - Y ζ'‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · have hm := hYD ζ hζ
      refine lastCos_of_next hT (x := T.xf P.sf (ℓ.moved t).toStdGraph (Y ζ)) ?_ (a5 ζ hζ).2
        (hdat _ hm).1 ?_
      · rw [(hp.flat_next hT (ξ := Y ζ) hm).2.1]; exact (ℓ.moved t).norm_vel _
      · rw [(hdat _ hm).2.1]; exact (hcol _ hm).2.2

end Table

end Billiard3D
