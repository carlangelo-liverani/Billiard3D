module

public import Billiard3D.Persistence.MismatchTube
public import Billiard3D.Coupling.Fronts

/-!
# The points with a given partner (for Paper `prop:persistence`)

If `y` is the partner in `ℓ'` of the point `w` of `ℓ`, then each point `y₂` of `ℓ'` near `y` is the
partner of a point of `ℓ` near `w`, as long as the disc about `w` is in the domain.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

set_option maxHeartbeats 1000000 in
/-- See the docstring of the file. -/
theorem partner_back (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C r₀ e₀, 1 ≤ C ∧ 0 < r₀ ∧ 0 < e₀ ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
      T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' → ∀ (w y y₂ : E2) (u d : ℝ), w ∈ ℓ.D →
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph w) y u → |u| ≤ P.sf / 4 → y₂ ∈ ℓ'.D →
      0 < d → C * d ≤ r₀ → ‖y - y₂‖ ≤ d → Metric.ball w (C * d) ⊆ ℓ.D →
      ‖ℓ.vel w - ℓ'.vel y‖ ≤ e₀ → ∃ w₂ ∈ ℓ.D, ∃ v,
        T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph w₂) y₂ v ∧ ‖w - w₂‖ ≤ C * d := by
  have hs := c.sf_pos
  have hτ := c.τmax_pos
  have hbi := inv_pos.2 hb
  obtain ⟨K, r₁, hK, hr₁, -, htube⟩ := T.tube_chart c (U := c.τmax + c.sf) ha hb hZ hγ (by linarith)
  obtain ⟨C₁, hC₁, hchart⟩ := T.flat_chart c ha hb
  have hK0 : 0 < K := by linarith
  -- the constants
  obtain ⟨C₅, hC₅⟩ : ∃ C₅, C₅ = C₁ + c.sf * (2 * b⁻¹) := ⟨_, rfl⟩
  have hC₅0 : 0 < C₅ := by rw [hC₅]; positivity
  obtain ⟨C₆, hC₆⟩ : ∃ C₆, C₆ = (1 + C₁) * K * C₅ := ⟨_, rfl⟩
  have hC₆0 : 0 < C₆ := by rw [hC₆]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = K * (C₅ + 2 * C₆) + 1 := ⟨_, rfl⟩
  have hKC₅ : 0 < K * C₅ := by positivity
  have hC6 : 2 * C₆ ≤ K * (2 * C₆) := le_mul_of_one_le_left (by positivity) hK
  have hC1 : 1 ≤ C := by rw [hC]; nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = (2 * ((1 + C₁) * K))⁻¹ := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηK : (1 + C₁) * K * η = 1 / 2 := by rw [hη]; field_simp
  refine ⟨C, min (min r₁ (c.sf / 4)) (η / (4 * b⁻¹)), η / 2, hC1, by positivity, by positivity, ?_⟩
  rintro P ℓ ℓ' rfl rfl rfl rfl rfl hT h h' w y y₂ u d hw hp hu hy₂ hd hd₀ hyy hball hgap
  have q1 := hd₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 := hd₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 := hd₀.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at q3
  obtain ⟨r, hr⟩ : ∃ r, r = C * d := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at q1 q2 q3 hball ⊢
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * C₆ * d := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hrK : K * (C₅ * d + σ) < r := by rw [hr, hC, hσ]; linarith
  have hrK' : K * (C₅ * d) + σ < r := by nlinarith
  have hσr : σ ≤ r := by linarith [(by positivity : 0 < K * (C₅ * d))]
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨b1, b2, -⟩ := h.flat_point hT hw
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = P.sf - T.back (ℓ.phase w) := ⟨_, rfl⟩
  obtain ⟨l1, l2⟩ := (htube P ℓ rfl rfl rfl rfl rfl hT h).2.1 w r v₀ hr0 q1 hball
    (by rw [hv₀]; linarith) (abs_le.2 ⟨by rw [hv₀]; linarith, by rw [hv₀]; linarith⟩)
  have hcen : (w, v₀) ∈ Metric.ball (w, v₀) r := Metric.mem_ball_self hr0
  -- the positions
  obtain ⟨p₂, hp₂⟩ : ∃ p₂, p₂ = ℓ'.vel y₂ := ⟨_, rfl⟩
  have hp₂1 : ‖p₂‖ = 1 := by rw [hp₂]; exact ℓ'.norm_vel _
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = (T.xf P.sf ℓ'.toStdGraph y₂).1 + u • p₂ := ⟨_, rfl⟩
  have hvel : ‖ℓ'.vel y - p₂‖ ≤ 2 * P.b⁻¹ * d := by
    rw [hp₂]
    exact ((h'.std.isGen.graph.smallLeaf P.a_pos.le).norm_vel_sub_le hy₂ hp.mem).trans
      (mul_le_mul_of_nonneg_left hyy (by positivity))
  have htw : ℓ.tube (w, v₀) = (T.xf P.sf ℓ'.toStdGraph y).1 + u • ℓ'.vel y := by
    rw [hv₀]
    exact hp.pos.symm
  have hq : ‖q₀ - ℓ.tube (w, v₀)‖ ≤ C₅ * d := by
    have e : q₀ - ℓ.tube (w, v₀) =
        -((T.xf P.sf ℓ'.toStdGraph y - T.xf P.sf ℓ'.toStdGraph y₂).1 + u • (ℓ'.vel y - p₂)) := by
      rw [htw, hq₀, Prod.fst_sub]; module
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have k1 := (norm_fst_le _).trans (hchart P ℓ' rfl rfl rfl hT h' y hp.mem y₂ hy₂).2.2
    have k2 := mul_le_mul_of_nonneg_left hyy (by linarith : 0 ≤ C₁)
    rw [norm_smul, Real.norm_eq_abs]
    have k3 := mul_le_mul (hu.trans (by linarith : P.sf / 4 ≤ P.sf)) hvel (norm_nonneg _) hs.le
    rw [hC₅]; linarith
  -- the solutions
  have hex : ∀ s, |s| ≤ σ → ∃ x ∈ Metric.ball (w, v₀) r, ℓ.tube x = q₀ + s • p₂ := fun s hs => by
    refine l2 _ ?_
    rw [lt_div_iff₀ hK0]
    have e : q₀ + s • p₂ - ℓ.tube (w, v₀) = (q₀ - ℓ.tube (w, v₀)) + s • p₂ := by abel
    have k : ‖q₀ + s • p₂ - ℓ.tube (w, v₀)‖ ≤ C₅ * d + σ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add hq ?_)
      rw [norm_smul, hp₂1, mul_one]; exact hs
    nlinarith
  choose! x hx1 hx2 using hex
  have hxD : ∀ s, |s| ≤ σ → (x s).1 ∈ ℓ.D := fun s hs => by
    have := hx1 s hs
    rw [← ball_prod_same] at this
    exact hball this.1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = (x s).2 - (P.sf - T.back (ℓ.phase (x s).1)) :=
    ⟨_, fun _ => rfl⟩
  -- the function `(ξ,v) ↦ v - (s_♭ - back ξ)` is Lipschitz
  have hlip : ∀ X X' : E2 × ℝ, X.1 ∈ ℓ.D → X'.1 ∈ ℓ.D →
      |(X.2 - (P.sf - T.back (ℓ.phase X.1))) - (X'.2 - (P.sf - T.back (ℓ.phase X'.1)))| ≤
        (1 + C₁) * ‖X - X'‖ := fun X X' h1 h2 => by
    have e : (X.2 - (P.sf - T.back (ℓ.phase X.1))) - (X'.2 - (P.sf - T.back (ℓ.phase X'.1))) =
        (X - X').2 + (T.back (ℓ.phase X.1) - T.back (ℓ.phase X'.1)) := by
      rw [Prod.snd_sub]; ring
    rw [e]
    have k1 : |(X - X').2| ≤ ‖X - X'‖ := norm_snd_le (X - X')
    have k2 := (hchart P ℓ rfl rfl rfl hT h _ h1 _ h2).1.trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (X - X')) (by linarith : 0 ≤ C₁))
    exact (abs_add_le _ _).trans (by linarith)
  have hσσ : |(0 : ℝ)| ≤ σ := by rw [abs_zero]; exact hσ0.le
  have x0 : ‖x 0 - (w, v₀)‖ ≤ K * (C₅ * d) := by
    refine (l1 _ (hx1 0 hσσ) _ hcen).trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
    rw [hx2 0 hσσ, zero_smul, add_zero]; exact hq
  have g0 : |g 0| ≤ C₆ * d := by
    have k := hlip (x 0) (w, v₀) (hxD 0 hσσ) hw
    have e : v₀ - (P.sf - T.back (ℓ.phase w)) = 0 := by rw [hv₀]; ring
    rw [← hg] at k
    change |g 0 - (v₀ - (P.sf - T.back (ℓ.phase w)))| ≤ _ at k
    rw [e, sub_zero] at k
    refine k.trans ((mul_le_mul_of_nonneg_left x0 (by linarith)).trans (le_of_eq ?_))
    rw [hC₆]; ring
  have hslope : ∀ s, |s| ≤ σ → |g s - g 0 - s| ≤ |s| / 2 := fun s hs => by
    obtain ⟨X, hX⟩ : ∃ X : E2 × ℝ, X = ((x 0).1, (x 0).2 + s) := ⟨_, rfl⟩
    have eX : X - (w, v₀) = (x 0 - (w, v₀)) + (0, s) := by
      rw [hX]; ext <;> simp; ring
    have hXb : X ∈ Metric.ball (w, v₀) r := by
      rw [mem_ball_iff_norm, eX]
      refine (norm_add_le _ _).trans_lt ((add_le_add x0 ?_).trans_lt hrK')
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact hs
    have tX : ℓ.tube X = q₀ + s • ℓ.vel (x 0).1 := by
      have k := hx2 0 hσσ
      rw [zero_smul, add_zero] at k
      rw [← k, hX]
      change ℓ.pos (x 0).1 + ((x 0).2 + s) • ℓ.vel (x 0).1 =
        ℓ.pos (x 0).1 + (x 0).2 • ℓ.vel (x 0).1 + s • ℓ.vel (x 0).1
      module
    have hpp : ‖p₂ - ℓ.vel (x 0).1‖ ≤ η := by
      have e : p₂ - ℓ.vel (x 0).1 = -(ℓ'.vel y - p₂) - (ℓ.vel w - ℓ'.vel y) -
        (ℓ.vel (x 0).1 - ℓ.vel w) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      rw [norm_neg]
      have k1 := (h.std.isGen.graph.smallLeaf P.a_pos.le).norm_vel_sub_le hw (hxD 0 hσσ)
      have k2 : ‖(x 0).1 - w‖ ≤ K * (C₅ * d) := (norm_fst_le (x 0 - (w, v₀))).trans x0
      have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * P.b⁻¹)
      have k4 : d + K * (C₅ * d) ≤ r := by
        have e1 : r = d + K * (C₅ * d) + K * (2 * C₆) * d := by rw [hr, hC]; ring
        rw [e1]; exact le_add_of_nonneg_right (by positivity)
      have k5 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 2 * P.b⁻¹)
      linarith
    have k1 : ‖x s - X‖ ≤ K * (|s| * η) := by
      refine (l1 _ (hx1 s hs) _ hXb).trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
      have e : q₀ + s • p₂ - (q₀ + s • ℓ.vel (x 0).1) = s • (p₂ - ℓ.vel (x 0).1) := by module
      rw [hx2 s hs, tX, e, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hpp (abs_nonneg _)
    have k2 := hlip (x s) X (hxD s hs) (by rw [hX]; exact hxD 0 hσσ)
    have e : (x s).2 - (P.sf - T.back (ℓ.phase (x s).1)) -
        (X.2 - (P.sf - T.back (ℓ.phase X.1))) = g s - g 0 - s := by
      rw [hg, hg, hX]; ring
    rw [e] at k2
    refine k2.trans ((mul_le_mul_of_nonneg_left k1 (by linarith)).trans (le_of_eq ?_))
    linear_combination |s| * hηK
  have hcont : ContinuousOn g (Icc (-σ) σ) := by
    have hL : LipschitzOnWith (Real.toNNReal ((1 + C₁) * K)) g (Icc (-σ) σ) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      have hs' := abs_le.2 hs
      have ht' := abs_le.2 ht
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hg, hg]
      refine (hlip _ _ (hxD s hs') (hxD t ht')).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((l1 _ (hx1 s hs') _ (hx1 t ht')).trans
        (mul_le_mul_of_nonneg_left (le_of_eq ?_) hK0.le)) (by linarith)
      have e : q₀ + s • p₂ - (q₀ + t • p₂) = (s - t) • p₂ := by module
      rw [hx2 s hs', hx2 t ht', e, norm_smul, hp₂1, mul_one, Real.dist_eq, Real.norm_eq_abs]
    exact hL.continuousOn
  have g0' := abs_le.1 g0
  have s1 := hslope σ (abs_of_pos hσ0).le
  have s2 := hslope (-σ) (by rw [abs_neg, abs_of_pos hσ0])
  rw [abs_of_pos hσ0] at s1
  rw [abs_neg, abs_of_pos hσ0] at s2
  have s1' := abs_le.1 s1
  have s2' := abs_le.1 s2
  obtain ⟨s, hs', hs0⟩ := intermediate_value_Icc (by linarith : -σ ≤ σ) hcont
    (show (0 : ℝ) ∈ Icc (g (-σ)) (g σ) from ⟨by linarith, by linarith⟩)
  have hss := abs_le.2 hs'
  have hzb := hx1 s hss
  rw [← ball_prod_same] at hzb
  refine ⟨(x s).1, hxD s hss, u + s, ⟨hy₂, ?_, ?_⟩, ?_⟩
  · exact abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · have e1 : (x s).2 = P.sf - T.back (ℓ.phase (x s).1) := by
      rw [hg] at hs0; linarith
    have e2 : (T.xf P.sf ℓ.toStdGraph (x s).1).1 = ℓ.tube (x s) := by
      change ℓ.pos (x s).1 + (P.sf - T.back (ℓ.phase (x s).1)) • ℓ.vel (x s).1 =
        ℓ.pos (x s).1 + (x s).2 • ℓ.vel (x s).1
      rw [e1]
    rw [e2, hx2 s hss, hq₀, hp₂]
    change (T.xf P.sf ℓ'.toStdGraph y₂).1 + (u + s) • ℓ'.vel y₂ = _
    module
  · rw [norm_sub_rev]
    exact (mem_ball_iff_norm.1 hzb.1).le

end Table

end Billiard3D
