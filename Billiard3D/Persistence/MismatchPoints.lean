module

public import Billiard3D.Persistence.MismatchLocal

/-!
# The points near two partners (for Paper `lem:mismatch`)

* `exists_hat`: the point `ξ̂` of `ℓ` whose position on `Σ_♭` is on the line of a given point of
  `ℓ'`;
* `noTang_of_partner`: `x` has no tangential contact before its next collision if the points of a
  disc of `ℓ'` about its partner have none;
* `curv_shift`: the curvature of the front of a pair near `Σ_♭` is Hölder.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ : E2}

/-- The point `ξ̂` (Paper, proof of `lem:mismatch`), by the intermediate value theorem along the line
of `y`. `K`, `r` are given by `tube_chart`, `C` by `flat_chart`. -/
lemma exists_hat {K C r e e' H u : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hr : 0 < r)
    (hD : Metric.ball ξ r ⊆ ℓ.D)
    (hlip : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |T.back (ℓ.phase ζ) - T.back (ℓ.phase ζ')| ≤ C * ‖ζ - ζ'‖)
    (hinj : ∀ x ∈ Metric.ball (ξ, P.sf - T.back (ℓ.phase ξ)) r,
      ∀ y ∈ Metric.ball (ξ, P.sf - T.back (ℓ.phase ξ)) r, ‖x - y‖ ≤ K * ‖ℓ.tube x - ℓ.tube y‖)
    (hsurj : ∀ q, ‖q - ℓ.tube (ξ, P.sf - T.back (ℓ.phase ξ))‖ < r / K →
      ∃ x ∈ Metric.ball (ξ, P.sf - T.back (ℓ.phase ξ)) r, ℓ.tube x = q) {y : E3 × E3}
    (hy : ‖y.2‖ = 1) (he : ‖(flow0 u y).1 - (T.xf P.sf ℓ.toStdGraph ξ).1‖ ≤ e)
    (he' : ‖y.2 - ℓ.vel ξ‖ ≤ e') (hH : H = 2 * ((1 + C) * K) * e) (hs : (1 + C) * K * e' ≤ 1 / 2)
    (hsm : (e + H) * K < r) : ∃ ξh ∈ ℓ.D, ∃ v, |v - u| ≤ H ∧ ‖ξh - ξ‖ ≤ K * (e + H) ∧
      (flow0 v y).1 = (T.xf P.sf ℓ.toStdGraph ξh).1 := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hK0 : 0 < K := by linarith
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = (ξ, P.sf - T.back (ℓ.phase ξ)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (T.xf P.sf ℓ.toStdGraph ξ).1 := ⟨_, rfl⟩
  have hq' : ℓ.tube X₀ = q := by rw [hq, hX₀]; rfl
  rw [← hX₀] at hinj hsurj
  rw [hq'] at hsurj
  rw [← hq] at he
  have hyh : ∀ h, (flow0 (u + h) y).1 - q = ((flow0 u y).1 - q) + h • y.2 := fun h => by
    simp only [flow0]; module
  have hyn : ∀ h ∈ Icc (-H) H, ‖(flow0 (u + h) y).1 - q‖ ≤ e + H := fun h hh => by
    rw [hyh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
    exact add_le_add he (abs_le.2 hh)
  have hex : ∀ h ∈ Icc (-H) H, ∃ x ∈ Metric.ball X₀ r, ℓ.tube x = (flow0 (u + h) y).1 :=
    fun h hh => hsurj _ ((hyn h hh).trans_lt ((lt_div_iff₀ hK0).2 hsm))
  choose! X hX1 hX2 using hex
  have hXD : ∀ x ∈ Metric.ball X₀ r, x.1 ∈ ℓ.D := fun x hx => hD (by
    rw [hX₀, ← ball_prod_same] at hx; exact hx.1)
  have hX₀m : X₀ ∈ Metric.ball X₀ r := Metric.mem_ball_self hr
  -- the function `F`, whose zeros are the points of `Σ_♭`
  obtain ⟨F, hF⟩ : ∃ F : E2 × ℝ → ℝ, F = fun x => x.2 - (P.sf - T.back (ℓ.phase x.1)) := ⟨_, rfl⟩
  have hFl : ∀ x ∈ Metric.ball X₀ r, ∀ x' ∈ Metric.ball X₀ r,
      |F x - F x'| ≤ (1 + C) * K * ‖ℓ.tube x - ℓ.tube x'‖ := fun x hx x' hx' => by
    have h1 := hlip _ (hXD x hx) _ (hXD x' hx')
    have h2 : ‖x.1 - x'.1‖ ≤ ‖x - x'‖ := norm_fst_le (x - x')
    have h3 : |x.2 - x'.2| ≤ ‖x - x'‖ := norm_snd_le (x - x')
    have h4 := hinj x hx x' hx'
    have h5 : |F x - F x'| ≤ |x.2 - x'.2| + |T.back (ℓ.phase x.1) - T.back (ℓ.phase x'.1)| := by
      rw [hF]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ C)
    have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + C)
    linarith
  -- comparison with the flow of `X₀`
  have hcmp : ∀ h ∈ Icc (-H) H, |F (X h) - h| ≤ H := fun h hh => by
    have hha : |h| ≤ H := abs_le.2 hh
    have hHr : H < r := by nlinarith
    have hm : (ξ, X₀.2 + h) ∈ Metric.ball X₀ r := by
      rw [hX₀, ← ball_prod_same]
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      rw [mem_ball_iff_norm, Real.norm_eq_abs]
      simpa using hha.trans_lt hHr
    have h1 : F (ξ, X₀.2 + h) = h := by rw [hF, hX₀]; simp
    have h2 := hFl _ (hX1 h hh) _ hm
    rw [h1, hX2 h hh] at h2
    refine h2.trans ?_
    have h3 : (flow0 (u + h) y).1 - ℓ.tube (ξ, X₀.2 + h) =
        ((flow0 u y).1 - q) + h • (y.2 - ℓ.vel ξ) := by
      rw [← hq', hX₀]
      simp only [flow0, StdGraph.tube]; module
    rw [h3]
    have h4 := norm_add_le ((flow0 u y).1 - q) (h • (y.2 - ℓ.vel ξ))
    rw [norm_smul, Real.norm_eq_abs] at h4
    have h5 := mul_le_mul hha he' (norm_nonneg _) hH0
    have hCK : 0 ≤ (1 + C) * K := by positivity
    have h6 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add he h5)) hCK
    have h7 := mul_le_mul_of_nonneg_left hs hH0
    linarith
  have hcont : ContinuousOn (fun h => F (X h)) (Icc (-H) H) := by
    have : LipschitzOnWith ⟨(1 + C) * K, by positivity⟩ (fun h => F (X h)) (Icc (-H) H) :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
        rw [Real.dist_eq, Real.dist_eq]
        refine (hFl _ (hX1 a ha) _ (hX1 b hb)).trans (le_of_eq ?_)
        have : (flow0 (u + a) y).1 - (flow0 (u + b) y).1 = (a - b) • y.2 := by
          simp only [flow0]; module
        rw [hX2 a ha, hX2 b hb, this, norm_smul, hy, mul_one]; rfl
    exact this.continuousOn
  have l1 := (abs_le.1 (hcmp (-H) ⟨le_rfl, by linarith⟩)).2
  have l2 := (abs_le.1 (hcmp H ⟨by linarith, le_rfl⟩)).1
  obtain ⟨h, hh, h0⟩ := intermediate_value_Icc (by linarith : -H ≤ H) hcont
    (show (0 : ℝ) ∈ Icc (F (X (-H))) (F (X H)) from ⟨by linarith, by linarith⟩)
  have hXh := hX1 h hh
  refine ⟨(X h).1, hXD _ hXh, u + h, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact abs_le.2 hh
  · have h1 : ‖(X h).1 - ξ‖ ≤ ‖X h - X₀‖ := by rw [hX₀]; exact norm_fst_le (X h - (ξ, _))
    refine h1.trans ((hinj _ hXh _ hX₀m).trans ?_)
    rw [hX2 h hh, hq']
    exact mul_le_mul_of_nonneg_left (hyn h hh) hK0.le
  · rw [← hX2 h hh]
    have h1 : F (X h) = 0 := h0
    rw [hF] at h1
    have h2 : X h = ((X h).1, P.sf - T.back (ℓ.phase (X h).1)) := by
      refine Prod.ext rfl ?_
      simp only at h1 ⊢
      linarith
    conv_lhs => rw [h2]
    rfl

/-- Before the collision with the obstacle `(i,v)` at the time `τ`, a tangential contact takes place
at least `τmin` before `τ`. -/
lemma tang_time {c : TableConst} (hc : T.IsConst c) {x : E3 × E3} (hx : ‖x.2‖ = 1) {i : Fin T.k}
    {v : Fin 3 → ℤ} {τ t : ℝ} (hk : T.IsCol x i v τ) (ht : t < τ)
    {j : Fin T.k} {w : Fin 3 → ℤ} (h1 : ‖x.1 + t • x.2 - T.ctr j w‖ = T.radius j)
    (h2 : ⟪x.2, x.1 + t • x.2 - T.ctr j w⟫ = 0) : t + c.τmin ≤ τ := by
  have e : x.1 + τ • x.2 - T.ctr j w = (x.1 + t • x.2 - T.ctr j w) + (τ - t) • x.2 := by module
  have hne : (i, v) ≠ (j, w) := by
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h3 := hk.2.1
    have h4 : ‖x.1 + τ • x.2 - T.ctr i v‖ ^ 2 = T.radius i ^ 2 + (τ - t) ^ 2 := by
      rw [e, norm_add_sq_real, h1, real_inner_smul_right, real_inner_comm, h2, norm_smul, hx,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [h3] at h4
    nlinarith [pow_pos (sub_pos.2 ht) 2]
  have h3 := hc.sep.far hk.2.1 hne
  rw [e] at h3
  have h4 := norm_add_le (x.1 + t • x.2 - T.ctr j w) ((τ - t) • x.2)
  rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.2 ht), h1] at h4
  linarith

/-- There are points inside a sphere at any distance from a point of the sphere. -/
lemma exists_inside {o a : E3} {r d : ℝ} (hr0 : 0 < r) (hd0 : 0 < d) (t1 : ‖a - o‖ = r) :
    ∃ q, ‖q - o‖ < r ∧ ‖q - a‖ ≤ d := by
  obtain ⟨η, hη⟩ : ∃ η, η = min d r := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min hd0 hr0
  have hηd : η ≤ d := hη ▸ min_le_left _ _
  have hηr : η ≤ r := hη ▸ min_le_right _ _
  refine ⟨a - (η / r) • (a - o), ?_, ?_⟩
  · have : a - (η / r) • (a - o) - o = (1 - η / r) • (a - o) := by module
    have h1 : η / r ≤ 1 := (div_le_one hr0).2 hηr
    rw [this, norm_smul, t1, Real.norm_eq_abs, abs_of_nonneg (by linarith), sub_mul, one_mul,
      div_mul_cancel₀ _ hr0.ne']
    linarith
  · have : a - (η / r) • (a - o) - a = -((η / r) • (a - o)) := by abel
    rw [this, norm_neg, norm_smul, t1, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hr0.ne']
    exact hηd

/-- The orbit of `y` meets the sphere at the time `τ' + u`. A nearby orbit cannot meet it at a time
`τ` smaller by `t₀/2`. -/
lemma no_early_col {y y' : E3 × E3} {o : E3} {r κ u τ τ' ε m M t₀ : ℝ} (hy : ‖y.2‖ = 1)
    (hk2 : ‖(flow0 u y).1 + τ' • (flow0 u y).2 - o‖ = r)
    (hk3 : ⟪(flow0 u y).2, (flow0 u y).1 + τ' • (flow0 u y).2 - o⟫ < 0)
    (h1 : ‖y'.1 + τ • y'.2 - o‖ = r) (h2 : ‖y' - y‖ ≤ m) (hτ0 : 0 ≤ τ) (hτM : τ ≤ M) (hM : 0 ≤ M)
    (hε : (1 + M) * m ≤ ε) (hr : r ≤ κ) (hε1 : ε ≤ 1) (hε2 : (2 * κ + 1) * ε < t₀ ^ 2 / 4)
    (ht₀ : 0 ≤ t₀) (hσ0 : t₀ / 2 ≤ τ' + u - τ) : False := by
  simp only [flow0] at hk2 hk3
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = τ' + u - τ := ⟨_, rfl⟩
  rw [← hσ] at hσ0
  have hm0 : 0 ≤ m := (norm_nonneg _).trans h2
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hb : ‖(y.1 + τ • y.2) - o‖ ≤ r + ε := by
    have e : (y.1 + τ • y.2) - o = (y'.1 + τ • y'.2 - o) - ((y' - y).1 + τ • (y' - y).2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]; module
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add h1.le ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
    have h3 := (norm_fst_le (y' - y)).trans h2
    have h4 := mul_le_mul hτM ((norm_snd_le (y' - y)).trans h2) (norm_nonneg _) hM
    linarith
  have e : (y.1 + τ • y.2) - o = (y.1 + u • y.2 + τ' • y.2 - o) - σ • y.2 := by rw [hσ]; module
  have hσ' : 0 ≤ σ := by linarith
  have hlow : r ^ 2 + σ ^ 2 ≤ ‖(y.1 + τ • y.2) - o‖ ^ 2 := by
    rw [e, norm_sub_sq_real, hk2, real_inner_smul_right, norm_smul, hy,
      Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm]
    nlinarith
  have hup : ‖(y.1 + τ • y.2) - o‖ ^ 2 ≤ (r + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hσ2 : (t₀ / 2) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by linarith) hσ0 2
  nlinarith [mul_le_mul_of_nonneg_right hr hε0, mul_le_mul_of_nonneg_left hε1 hε0]

/-- If `x` had a tangential contact with an obstacle, the points of `ℓ'` near its partner would fill
a neighbourhood of the point of contact, and some of them would be inside the obstacle. -/
lemma noTang_of_partner {c : TableConst} (hc : P.toTableConst = c) (hT : T.Adm P)
    (h' : T.IsPair P ℓ') {x : E3 × E3} (hx : x ∈ T.Sigma c.sf) {i : Fin T.k} {v : Fin 3 → ℤ}
    (hk : T.IsCol x i v (T.tau1 x)) {ξ' : E2} {u d g ρ K C ε : ℝ}
    (hpart : T.IsPartner c.sf ℓ'.toStdGraph x ξ' u)
    (hk' : T.IsCol (flow0 u (T.xf c.sf ℓ'.toStdGraph ξ')) i v
      (T.tau1 (flow0 u (T.xf c.sf ℓ'.toStdGraph ξ'))))
    (hτ : |T.tau1 x - T.tau1 (flow0 u (T.xf c.sf ℓ'.toStdGraph ξ'))| ≤ g)
    (hd0 : 0 < d) (hd : ‖x.2 - ℓ'.vel ξ'‖ ≤ d) (hK : 1 ≤ K) (hC : 1 ≤ C) (hρ : 0 < ρ)
    (hdisc : ∀ ζ ∈ Metric.ball ξ' ρ, ζ ∈ ℓ'.D ∧ T.NoTang (T.xf c.sf ℓ'.toStdGraph ζ) ∧
      T.IsCol (T.xf c.sf ℓ'.toStdGraph ζ) i v (T.tau1 (T.xf c.sf ℓ'.toStdGraph ζ)))
    (hchart : ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D,
      |T.back (ℓ'.phase ζ) - T.back (ℓ'.phase ζ')| ≤ C * ‖ζ - ζ'‖ ∧
      ‖T.xf c.sf ℓ'.toStdGraph ζ - T.xf c.sf ℓ'.toStdGraph ζ'‖ ≤ C * ‖ζ - ζ'‖)
    (htube : ∀ u₀, c.sf / 2 ≤ T.back (ℓ'.phase ξ') + u₀ → |u₀| ≤ 3 * c.τmax →
      (∀ x ∈ Metric.ball (ξ', u₀) ρ, ∀ y ∈ Metric.ball (ξ', u₀) ρ,
          ‖x - y‖ ≤ K * ‖ℓ'.tube x - ℓ'.tube y‖) ∧
        ∀ q, ‖q - ℓ'.tube (ξ', u₀)‖ < ρ / K → ∃ x ∈ Metric.ball (ξ', u₀) ρ, ℓ'.tube x = q)
    (hε : ε = (1 + c.τmax) * ((1 + C) * (K * ((1 + c.τmax) * d))))
    (hρd : K * ((1 + c.τmax) * d) < ρ) (hε1 : ε ≤ 1) (hε2 : (2 * c.κ⁻¹ + 1) * ε < c.τmin ^ 2 / 4)
    (hε3 : g + ε ≤ c.τmin / 2) (hε4 : ε < c.sf / 2) : T.NoTang x := by
  subst hc
  intro t ht0 ht ⟨j, w, t1, t2⟩
  have hs := P.sf_pos
  have hsτ : P.τmin = 4 * P.sf := by unfold TableConst.sf; ring
  have hτm := P.τmin_le
  have hc := hT.const
  have hxΩ := sigma_subset_Omega hs.le hx
  have hx1 : ‖x.2‖ = 1 := hxΩ.2.1
  have hξ' := hpart.mem
  obtain ⟨y, hy⟩ : ∃ y, y = T.xf P.sf ℓ'.toStdGraph ξ' := ⟨_, rfl⟩
  have hy2 : y.2 = ℓ'.vel ξ' := by rw [hy]; rfl
  have hupos : (flow0 u y).1 = x.1 := by rw [hy]; exact hpart.pos
  rw [← hy] at hk' hτ
  have hu := abs_le.1 hpart.abs_le
  simp only [flow0] at t1 t2
  have htm := tang_time hc hx1 hk ht t1 t2
  have hτx := (hc.flight x hxΩ).2
  obtain ⟨b1, b2, -, -⟩ := h'.flat_point hT hξ'
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < P.τmax := P.τmax_pos
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = (1 + P.τmax) * d := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by rw [he₁]; positivity
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = (1 + C) * (K * e₁) := ⟨_, rfl⟩
  have he₂0 : 0 < e₂ := by rw [he₂]; positivity
  rw [← he₁] at hε hρd
  rw [← he₂] at hε
  have hee : e₂ ≤ ε := by rw [hε]; nlinarith
  -- a point inside the obstacle
  obtain ⟨r, hr⟩ : ∃ r, r = T.radius j := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ T.radius_pos j
  obtain ⟨o, ho⟩ : ∃ o, o = T.ctr j w := ⟨_, rfl⟩
  rw [← ho, ← hr] at t1
  obtain ⟨a, ha⟩ : ∃ a, a = x.1 + t • x.2 := ⟨_, rfl⟩
  rw [← ha] at t1
  obtain ⟨q, hqo, hqa⟩ := exists_inside hr0 hd0 t1
  -- the tube about the orbit of the partner
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = P.sf - T.back (ℓ'.phase ξ') + (u + t) := ⟨_, rfl⟩
  have hpy : ∀ ζ (r' : ℝ), ℓ'.tube (ζ, P.sf - T.back (ℓ'.phase ζ) + r') =
      (T.xf P.sf ℓ'.toStdGraph ζ).1 + r' • ℓ'.vel ζ := fun ζ r' => by
    rw [xf_fst]; simp only [StdGraph.tube]; module
  have hq0 : ‖q - ℓ'.tube (ξ', u₀)‖ ≤ e₁ := by
    have h1 : q - ℓ'.tube (ξ', u₀) = (q - a) + t • (x.2 - ℓ'.vel ξ') := by
      rw [hu₀, hpy, ← hy, ha, ← hupos, ← hy2]
      simp only [flow0]; module
    rw [h1, he₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have := mul_le_mul (by linarith : t ≤ P.τmax) hd (norm_nonneg _) hM0.le
    linarith
  obtain ⟨hinj, hsurj⟩ := htube u₀ (by rw [hu₀]; linarith) (by
    rw [hu₀, abs_le]; constructor <;> linarith)
  obtain ⟨X, hX, hXq⟩ := hsurj q (hq0.trans_lt ((lt_div_iff₀ hK0).2 (by linarith)))
  have hX0 := hinj X hX _ (Metric.mem_ball_self hρ)
  rw [hXq] at hX0
  have hX1 : ‖X - (ξ', u₀)‖ ≤ K * e₁ := hX0.trans (mul_le_mul_of_nonneg_left hq0 hK0.le)
  obtain ⟨ζ, u₁⟩ := X
  have hζ1 : ‖ζ - ξ'‖ ≤ K * e₁ := (norm_fst_le ((ζ, u₁) - (ξ', u₀))).trans hX1
  have hu₁ : |u₁ - u₀| ≤ K * e₁ := (norm_snd_le ((ζ, u₁) - (ξ', u₀))).trans hX1
  obtain ⟨hζD, hζn, hζk⟩ := hdisc ζ (by rw [← ball_prod_same] at hX; exact hX.1)
  obtain ⟨c1, c2⟩ := hchart ζ hζD ξ' hξ'
  have hC1 := mul_le_mul_of_nonneg_left hζ1 (by linarith : 0 ≤ C)
  obtain ⟨t', ht'⟩ : ∃ t', t' = u₁ - (P.sf - T.back (ℓ'.phase ζ)) := ⟨_, rfl⟩
  have htt : |t' - (u + t)| ≤ e₂ := by
    have e : t' - (u + t) = (u₁ - u₀) + (T.back (ℓ'.phase ζ) - T.back (ℓ'.phase ξ')) := by
      rw [ht', hu₀]; ring
    rw [e, he₂]
    refine (abs_add_le _ _).trans ?_
    linarith
  obtain ⟨yζ, hyζ⟩ : ∃ yζ, yζ = T.xf P.sf ℓ'.toStdGraph ζ := ⟨_, rfl⟩
  have hyζ2 : yζ.2 = ℓ'.vel ζ := by rw [hyζ]; rfl
  have hqt : yζ.1 + t' • yζ.2 = q := by
    rw [← hXq, hyζ2, hyζ, ← hpy, ht']; congr 2; ring
  rw [← hyζ] at hζn hζk c2
  rw [← hy] at c2
  have hζS : yζ ∈ T.Sigma P.sf := hyζ ▸ (h'.flat_point hT hζD).2.2.1
  have hζΩ := sigma_subset_Omega hs.le hζS
  have htb := abs_le.1 htt
  rcases le_or_gt t' 0 with h0 | h0
  · -- before `Σ_♭`
    obtain ⟨w₀, hw₀, hw₁⟩ := hc.sep.exists_base P.sf_lt_τmin hζS
    have := hc.sep.out hw₀ (u := P.sf + t') (by linarith) (by linarith) j w
    have e : w₀.1 + (P.sf + t') • w₀.2 = q := by
      rw [← hqt, hw₁]; simp only [flow0]; module
    rw [e, ← ho, ← hr] at this
    linarith
  rcases lt_or_ge t' (T.tau1 yζ) with h1 | h1
  · have := hζn.out hζΩ h0 h1 j w
    rw [hqt, ← ho, ← hr] at this
    linarith
  -- the orbit of `ζ` would collide too early
  refine no_early_col (by rw [hy2]; exact ℓ'.norm_vel ξ') hk'.2.1 hk'.2.2 hζk.2.1 (c2.trans hC1)
    hζk.1.le (hc.flight _ hζΩ).2 hM0.le ?_ (hc.radius_le i) hε1 hε2 P.τmin_pos.le ?_
  · rw [hε, he₂]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [(by positivity : 0 ≤ K * e₁)]
  · have := (abs_le.1 hτ).2
    linarith

/-- The curvature of the front at the time `s_♭ + u` after the last collision. -/
lemma IsPair.curv_eq (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {u : ℝ}
    (hu : |u| ≤ P.sf / 2) :
    IsUnit (1 + u • T.Bf P.sf ℓ.toStdGraph ξ) ∧ Uop u (T.Bf P.sf ℓ.toStdGraph ξ) =
      Uop (P.sf + u - T.back (ℓ.phase ξ)) (ℓ.B ξ : E3 →ₗ[ℝ] E3) := by
  have hs := P.sf_pos
  have hu' := abs_le.1 hu
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have k := Uop_Uop_sub (hw.isUnit hs.le) (hw.isUnit (by linarith : 0 ≤ P.sf + u))
  rw [add_sub_cancel_left, ← (hw.flat hs).2] at k
  exact ⟨k.1, k.2.trans (hw.carry hs.le (by linarith)).symm⟩

/-- The curvature of the front of a pair near `Σ_♭` is Hölder. -/
theorem curv_shift (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) (hγ1 : γ < 1) : ∃ K r₀, 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
      T.Adm P → T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ u v r, |u| ≤ P.sf / 2 → |v| ≤ P.sf / 2 →
      0 < r → r ≤ r₀ → ‖ξ - ζ‖ ≤ r → |u - v| ≤ r →
      opN (Uop u (T.Bf P.sf ℓ.toStdGraph ξ) - Uop v (T.Bf P.sf ℓ.toStdGraph ζ)) ≤ K * r ^ γ := by
  have hs := c.sf_pos
  have hM := c.τmax_pos
  obtain ⟨C, hC, hchart⟩ := T.flat_chart c ha hb
  obtain ⟨k, hk⟩ : ∃ k, k = c.sf / 4 / (c.sf / 4 + (c.τmax + 2 * c.sf)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + (k⁻¹ ^ 2 * (Z * 2) + (Z * k⁻¹) ^ 2 * (1 + C)) := ⟨_, rfl⟩
  refine ⟨K, min 1 (c.sf / (4 * C)), by rw [hK]; linarith [(by positivity :
    0 ≤ k⁻¹ ^ 2 * (Z * 2) + (Z * k⁻¹) ^ 2 * (1 + C))], by positivity, min_le_left _ _, ?_⟩
  rintro P ℓ rfl rfl rfl rfl rfl hT h ξ hξ ζ hζ u v r hu hv hr hrr h1 h2
  have hg := h.std.isGen.graph
  have r1 : r ≤ 1 := hrr.trans (min_le_left _ _)
  have r2 : r * (4 * C) ≤ P.sf := (le_div_iff₀ (by positivity)).1 (hrr.trans (min_le_right _ _))
  rw [(h.curv_eq hT hξ hu).2, (h.curv_eq hT hζ hv).2]
  obtain ⟨b1, b2, -, b4⟩ := h.flat_point hT hξ
  obtain ⟨b1', b2', -, b4'⟩ := h.flat_point hT hζ
  have hb := (hchart P ℓ rfl rfl rfl hT h ξ hξ ζ hζ).1.trans
    (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hb' := abs_le.1 hb
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  have hrγ : r ≤ r ^ P.γ := Real.self_le_rpow_of_le_one hr.le r1 hγ1.le
  have hBB : ‖ℓ.B ξ - ℓ.B ζ‖ ≤ P.Z * 2 * r ^ P.γ := by
    refine (hg.holder_B_le hξ hζ).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ P.Z_pos.le
    have h3 := (hg.smallLeaf P.a_pos.le).norm_pos_sub_le hζ hξ
    calc _ ≤ (2 * r) ^ P.γ := Real.rpow_le_rpow (norm_nonneg _) (by linarith) hγ.le
      _ = 2 ^ P.γ * r ^ P.γ := Real.mul_rpow zero_le_two hr.le
      _ ≤ 2 * r ^ P.γ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ P.γ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ1.le
          _ = 2 := Real.rpow_one 2
  refine opN_le (by rw [hK]; positivity) fun w => ?_
  have key := norm_Uop_sub_le (κ := k) (m := P.Z) (d := P.Z * 2 * r ^ P.γ)
    (t := P.sf + u - T.back (ℓ.phase ξ)) (t' := P.sf + v - T.back (ℓ.phase ζ))
    (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) (B' := (ℓ.B ζ : E3 →ₗ[ℝ] E3)) hk0 P.Z_pos.le (by
      have := P.Z_pos; positivity)
    (fun w => (ℓ.B ζ).le_of_opNorm_le (hg.norm_B_le hζ) w)
    (fun w => (ℓ.B ξ - ℓ.B ζ).le_of_opNorm_le hBB w)
    (fun w => by
      rw [hk]
      exact coercive_one_add_smul (hs.trans_le b1) (by positivity) (by linarith)
        (by rw [abs_le]; constructor <;> linarith) (hg.B_nonneg' P.a_pos.le hξ) b4 w)
    (fun w => by
      rw [hk]
      exact coercive_one_add_smul (hs.trans_le b1') (by positivity) (by linarith)
        (by rw [abs_le]; constructor <;> linarith) (hg.B_nonneg' P.a_pos.le hζ) b4' w)
    (fun w => by
      rw [hk]
      exact coercive_one_add_smul (hs.trans_le b1') (by positivity) (by linarith)
        (by rw [abs_le]; constructor <;> linarith) (hg.B_nonneg' P.a_pos.le hζ) b4' w) w
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h3 : |P.sf + u - T.back (ℓ.phase ξ) - (P.sf + v - T.back (ℓ.phase ζ))| ≤
      (1 + C) * r ^ P.γ := by
    have e : P.sf + u - T.back (ℓ.phase ξ) - (P.sf + v - T.back (ℓ.phase ζ)) =
      (u - v) - (T.back (ℓ.phase ξ) - T.back (ℓ.phase ζ)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (P.Z * k⁻¹))
  rw [hK]
  have h5 : 0 ≤ r ^ P.γ := by positivity
  linarith

end Table

end Billiard3D
