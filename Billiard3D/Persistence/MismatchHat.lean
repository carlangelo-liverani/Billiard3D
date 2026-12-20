module

public import Billiard3D.Persistence.MismatchBack
public import Billiard3D.Coupling.Coupling
public import Billiard3D.Persistence.MismatchPoints
public import Billiard3D.Persistence.MismatchTube

/-!
# The points of the proof of Paper `lem:mismatch`

For a good partner `x' = π_♭(𝔾'(ξ'))` of `x = π_♭(𝔾(ξ))` the partner of `𝓕_♭x` is `𝓕_♭x̂'`, `x̂' =
π_♭(𝔾'(w))`, and `x̂'` is the partner of `x̂ = π_♭(𝔾(ξ̂))`. `HatData` contains the bounds, in terms
of `h = C 𝔢/c`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

/-- The points `x̂' = π_♭(𝔾'(w))`, `x̂ = π_♭(𝔾(ξ̂))`; `h` bounds all the gaps, `û` is the flight
time from `x̂'` to `x̂`, and `u₁` the one from `𝓕_♭x̂'` to `𝓕_♭x`. -/
structure HatData (T : Table) (P : Params) (ℓ ℓ' : StdPair) (ξ ξ' w ξh : E2) (i : Fin T.k)
    (v : Fin 3 → ℤ) (u u₁ uh c h : ℝ)
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    (hw : T.IsCol (T.xf P.sf ℓ'.toStdGraph w) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph w))) : Prop where
  mem_w : w ∈ ℓ'.D
  mem_h : ξh ∈ ℓ.D
  noTang : T.NoTang (T.xf P.sf ℓ.toStdGraph ξ)
  noTang' : T.NoTang (T.xf P.sf ℓ'.toStdGraph w)
  cos : c ≤ -⟪ℓ.vel ξ, (hit hk).normal⟫
  cos' : c / 2 ≤ -⟪ℓ'.vel w, (hit hw).normal⟫
  pos₁ : (flow0 u₁ (T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph w))).1 =
    (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)).1
  pos : (flow0 uh (T.xf P.sf ℓ'.toStdGraph w)).1 = (T.xf P.sf ℓ.toStdGraph ξh).1
  u₁_le : |u₁| ≤ h
  uh_le : |uh| ≤ 3 * P.sf / 8
  uh_sub : |uh - u| ≤ h
  w_sub : ‖w - ξ'‖ ≤ h
  ξh_sub : ‖ξh - ξ‖ ≤ h
  vel_hat : ‖ℓ.vel ξh - ℓ'.vel w‖ ≤ h
  vel : ‖ℓ.vel ξ - ℓ'.vel w‖ ≤ h
  tau : |T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) - (T.tau1 (T.xf P.sf ℓ'.toStdGraph w) - uh)| ≤ h
  cos_sub : |(-⟪ℓ.vel ξ, (hit hk).normal⟫) - (-⟪ℓ'.vel w, (hit hw).normal⟫)| ≤ h
  normal : ‖(hit hk).normal - (hit hw).normal‖ ≤ h
  pout : ‖reflOp (hit hk).normal (ℓ.vel ξ) - reflOp (hit hw).normal (ℓ'.vel w)‖ ≤ h

/-- The flight times of `x` and `x̂` to their collisions are close. -/
lemma abs_flight_sub_le {a a' b p q : E3} {τ τ' uh g₁ g₂ : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ' - uh) (h : b + uh • q = a')
    (h1 : ‖(a + τ • p) - (b + τ' • q)‖ ≤ g₁) (h2 : ‖a - a'‖ ≤ g₂) : |τ - (τ' - uh)| ≤ g₁ + g₂ := by
  have e : τ • p - (τ' - uh) • q = (a + τ • p) - (b + τ' • q) - (a - a') := by rw [← h]; module
  have k := abs_norm_sub_norm_le (τ • p) ((τ' - uh) • q)
  rw [norm_smul, norm_smul, hp, hq, mul_one, mul_one, Real.norm_of_nonneg hτ,
    Real.norm_of_nonneg hτ', e] at k
  exact k.trans ((norm_sub_le _ _).trans (add_le_add h1 h2))

lemma abs_cos_sub_le {p n p' n' : E3} (hn : ‖n‖ = 1) (hp' : ‖p'‖ = 1) :
    |(-⟪p, n⟫) - (-⟪p', n'⟫)| ≤ ‖p - p'‖ + ‖n - n'‖ := by
  have e : (-⟪p, n⟫) - (-⟪p', n'⟫) = -(⟪p - p', n⟫ + ⟪p', n - n'⟫) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [hn] using abs_real_inner_le_norm (p - p') n
  · simpa [hp'] using abs_real_inner_le_norm p' (n - n')

/-- The distance between the collision points of `x` and of `x̂' = y'`; `y` is `x'`, and `z = Φ_u y`
has the position of `x`. -/
lemma colPoint_sub_le {T : Table} {x y y' : E3 × E3} {u M S K ε : ℝ} {i : Fin T.k} {v : Fin 3 → ℤ}
    (hpos : (flow0 u y).1 = x.1) (hy : T.IsCol y i v (T.tau1 y))
    (hw : T.IsCol y' i v (T.tau1 y'))
    (e1 : T.tau1 (flow0 u y) = T.tau1 y - u) (h1 : T.tau1 (flow0 u y) ≤ M) (hx : ‖x.2‖ = 1)
    (hp : ‖x.2 - y.2‖ ≤ ε) (hτ : |T.tau1 x - T.tau1 (flow0 u y)| ≤ S * ε)
    (hq : ‖(hit hw).point - (hit hy).point‖ ≤ K * ε) :
    ‖(x.1 + T.tau1 x • x.2) - (y'.1 + T.tau1 y' • y'.2)‖ ≤ (S + M + K) * ε := by
  obtain ⟨τz, hτz⟩ : ∃ τz, τz = T.tau1 (flow0 u y) := ⟨_, rfl⟩
  have h0 : 0 ≤ T.tau1 (flow0 u y) := tau1_nonneg _
  have q1 : (hit hy).point = x.1 + τz • y.2 := by
    rw [← hpos, hτz, e1]
    change y.1 + T.tau1 y • y.2 = y.1 + u • y.2 + _ • y.2
    module
  rw [← hτz] at hτ h0 h1
  have e : x.1 + T.tau1 x • x.2 - (y'.1 + T.tau1 y' • y'.2) =
      (T.tau1 x - τz) • x.2 + τz • (x.2 - y.2) - ((hit hw).point - (hit hy).point) := by
    rw [q1, show (hit hw).point = y'.1 + T.tau1 y' • y'.2 from rfl]; module
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hq).trans ?_)
  rw [norm_smul, norm_smul, hx, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg h0]
  have := mul_le_mul h1 hp (norm_nonneg _) (h0.trans h1)
  linarith

set_option maxHeartbeats 1000000 in
/-- The points `ξ̂`, `w` for a good partner. -/
theorem exists_hatData (T : Table) (c₀ : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ K, 1 ≤ K ∧ ∀ᶠ C : ℝ in atTop,
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
    T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' → ∀ (c d : ℝ) (ξ ξ' : E2) (u : ℝ), 0 < c → c ≤ 1 →
    0 < d → T.GoodPartner P C c d ℓ ℓ' ξ ξ' u → ∃ (w ξh : E2) (i : Fin T.k) (v : Fin 3 → ℤ)
      (u₁ uh : ℝ) (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
      (hw : T.IsCol (T.xf P.sf ℓ'.toStdGraph w) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph w))),
      T.HatData P ℓ ℓ' ξ ξ' w ξh i v u u₁ uh c (K * (d / c)) hk hw := by
  obtain ⟨S, hS, HS⟩ := T.exists_reg_gap c₀
  obtain ⟨K₁, hK₁, H1⟩ := T.exists_back c₀ ha hb hZ hγ
  obtain ⟨B, hB, HB⟩ := T.flat_chart c₀ ha hb
  have hs := c₀.sf_pos
  have hτ := c₀.τmax_pos
  have hτm := c₀.τmin_pos
  have hκ := inv_pos.2 c₀.κ_pos
  obtain ⟨K, r₀, hK, hr₀, -, HK⟩ := T.tube_chart c₀ (U := 3 * c₀.τmax) ha hb hZ hγ (by linarith)
  have hQ := StdGraph.two_le_Cab a b
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = StdGraph.Cab a b := ⟨_, rfl⟩
  rw [← hQe] at hQ
  have hS0 : 0 < S := by linarith
  have hK₁0 : 0 < K₁ := by linarith
  have hB0 : 0 < B := by linarith
  have hK0 : 0 < K := by linarith
  have hQ0 : 0 < Q := by linarith
  -- the constants
  obtain ⟨E, hE⟩ : ∃ E, E = (1 + c₀.sf) * (B * K₁) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨H, hH⟩ : ∃ H, H = 2 * ((1 + B) * K) * E := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = K * (E + H) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (K * (1 + c₀.τmax)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + c₀.τmax) * ((1 + B) * (K * (1 + c₀.τmax))) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hp1 : 0 < B * D := by positivity
  have hp2 : 0 < Q * D := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = S + c₀.τmax + c₀.sf + 2 * K₁ + 1 + H + D + B * D + Q * D := ⟨_, rfl⟩
  have a1 : K₁ ≤ A := by linarith
  have a2 : H ≤ A := by linarith
  have a3 : D ≤ A := by linarith
  have a4 : Q * D + (K₁ + 1) ≤ A := by linarith
  have a5 : K₁ + 1 ≤ A := by linarith
  have a6 : S + (c₀.τmax + c₀.sf) + K₁ + B * D ≤ A := by linarith
  have a7 : S + 2 * K₁ ≤ A := by linarith
  have a8 : S + K₁ ≤ A := by linarith
  have a9 : 1 ≤ A := by linarith
  clear hA
  refine ⟨A, a9, ?_⟩
  filter_upwards [H1, eventually_ge_atTop 1, eventually_ge_atTop (D + 1),
    eventually_ge_atTop ((D + 1) / r₀), eventually_ge_atTop ((1 + B) * K * (K₁ + 1) / (1 / 2)),
    eventually_ge_atTop (H / (c₀.sf / 8)), eventually_ge_atTop (1 / (1 / 8)),
    eventually_ge_atTop (192 * c₀.κ⁻¹ / (c₀.sf / 2)), eventually_ge_atTop M,
    eventually_ge_atTop (M / r₀), eventually_ge_atTop (N / 1),
    eventually_ge_atTop ((2 * c₀.κ⁻¹ + 1) * N / (c₀.τmin ^ 2 / 8)),
    eventually_ge_atTop ((S + N) / (c₀.τmin / 2)), eventually_ge_atTop (N / (c₀.sf / 4)),
    eventually_ge_atTop (2 * K₁ / (1 / 2))] with C H1 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
  rintro P ℓ ℓ' rfl rfl rfl rfl rfl hT h h' c d ξ ξ' u hc hc1 hd hg
  obtain ⟨hε, hdε, -, hsm⟩ := small_of_large hc hc1 hd hg.small
  obtain ⟨i, v, hk, hcx, hz, hcz, hdisc⟩ := hg.col
  obtain ⟨w, u₁, hy, hw, hwD, hnt, hu₁, hpos₁, d1, d2, d3, d4, d5⟩ := H1 P ℓ ℓ' rfl rfl rfl rfl rfl
    hT h h' c d ξ ξ' u i v hk hz hc hc1 hd hg.small hg.mem hg.partner hg.gap_le hg.far' hcx hcz
    hdisc
  have hfar := hg.far
  have hfar' := hg.far'
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ (by assumption) two_ne_zero
  obtain ⟨ε, he⟩ : ∃ ε, ε = d / c := ⟨_, rfl⟩
  simp only [← he] at hε hdε hsm hfar hfar' hdisc hu₁ d1 d2 d3 d4 d5 ⊢
  have hξ := hg.mem
  have hξ' := hg.partner.mem
  obtain ⟨hxS, t1, t2⟩ := h.point_data hT hξ
  obtain ⟨hyS, t1', t2'⟩ := h'.point_data hT hξ'
  obtain ⟨hwS, t1w, t2w⟩ := h'.point_data hT hwD
  obtain ⟨-, -, -, e1, -, -⟩ := hT.const.sigma_shift hyS hg.partner.abs_le
  have hu := abs_le.1 hg.partner.abs_le
  have hnz := (state_flow0 hy hz e1 0 0).1
  have hgap := hg.gap_le
  -- the gaps at the collisions of `x`, `z`
  obtain ⟨hSr, hSi, HS⟩ := HS i
  have ep : (T.xf P.sf ℓ.toStdGraph ξ).1 - (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')).1 = 0 :=
    sub_eq_zero.2 hg.partner.pos.symm
  obtain ⟨s1, s2, s3, s4⟩ := HS _ _ _ (hit hk) (hit hz) c d (ℓ.norm_vel ξ) (ℓ'.norm_vel ξ')
    (by rw [hit_τ]; linarith) (by rw [hit_τ, e1]; linarith) hc hcx hcz
    (by rw [ep, norm_zero]; exact hd.le) hgap
  rw [hit_τ, hit_τ] at s1
  rw [hnz] at s2 s3 s4
  change |_ - (-⟪ℓ'.vel ξ', _⟫)| ≤ _ at s2
  change ‖_ - reflOp _ (ℓ'.vel ξ')‖ ≤ _ at s4
  rw [← he] at s1 s2 s3 s4
  have hmono : ∀ {X : ℝ}, X ≤ A → X * ε ≤ A * ε := fun hX => mul_le_mul_of_nonneg_right hX hε.le
  -- the point `ξ̂`
  have hu4 : |u| ≤ P.sf / 4 := abs_partner_time_le hT.const hxS hyS hg.partner.abs_le
    hg.partner.pos hgap (by linarith [(hsm (by norm_num) g6).2]) (by
      have := (hsm (half_pos hs) g7).2
      have := mul_le_mul_of_nonneg_left hdε (by positivity : 0 ≤ 192 * P.κ⁻¹)
      linarith)
  have hty := (HB P ℓ' rfl rfl rfl hT h' w hwD ξ' hξ').2.2
  have e2 : ‖(flow0 u (T.xf P.sf ℓ'.toStdGraph w)).1 - (T.xf P.sf ℓ.toStdGraph ξ).1‖ ≤ E * ε := by
    rw [← hg.partner.pos]
    obtain ⟨X, hX⟩ : ∃ X, X = T.xf P.sf ℓ'.toStdGraph w - T.xf P.sf ℓ'.toStdGraph ξ' := ⟨_, rfl⟩
    have e : (flow0 u (T.xf P.sf ℓ'.toStdGraph w)).1 - (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')).1 =
        X.1 + u • X.2 := by
      rw [hX]; simp only [flow0, Prod.fst_sub, Prod.snd_sub, smul_sub]; abel
    rw [← hX] at hty
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have k1 := norm_fst_le X
    have k2 := mul_le_mul (hu4.trans (by linarith : P.sf / 4 ≤ P.sf)) (norm_snd_le X)
      (norm_nonneg _) hs.le
    have k5 : ‖X.1‖ + |u| * ‖X.2‖ ≤ (1 + P.sf) * ‖X‖ := by linarith
    have k3 := hty.trans (mul_le_mul_of_nonneg_left d1 hB0.le)
    have k4 := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ 1 + P.sf)
    exact k5.trans (k4.trans (le_of_eq (by rw [hE]; ring)))
  have e3 : ‖ℓ.vel ξ - ℓ'.vel w‖ ≤ (K₁ + 1) * ε := by
    have e : ℓ.vel ξ - ℓ'.vel w = (ℓ.vel ξ - ℓ'.vel ξ') - (ℓ'.vel w - ℓ'.vel ξ') := by abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨b1, b2, -⟩ := h.flat_point hT hξ
  have hball : Metric.ball ξ ((D + 1) * ε) ⊆ ℓ.D := (Metric.ball_subset_ball
    (mul_le_mul_of_nonneg_right (g2.trans hC2) hε.le)).trans hfar
  obtain ⟨q1, q2⟩ := (HK P ℓ rfl rfl rfl rfl rfl hT h).2.1 ξ ((D + 1) * ε)
    (P.sf - T.back (ℓ.phase ξ)) (by positivity) (hsm hr₀ g3).2 hball (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨ξh, hξh, uh, v1, v2, v3⟩ := exists_hat (H := H * ε) (e' := (K₁ + 1) * ε)
    (y := T.xf P.sf ℓ'.toStdGraph w)
    hK hB (by positivity) hball
    (fun ζ hζ ζ' hζ' => (HB P ℓ rfl rfl rfl hT h ζ hζ ζ' hζ').1) q1 q2 (ℓ'.norm_vel w) e2
    (by rw [norm_sub_rev]; exact e3) (by rw [hH]; ring) (by
      have := (hsm (by norm_num) g4).2
      linarith) (by
      have : (E * ε + H * ε) * K = D * ε := by rw [hD]; ring
      rw [this]; exact mul_lt_mul_of_pos_right (by linarith) hε)
  have v2' : ‖ξh - ξ‖ ≤ D * ε := v2.trans (le_of_eq (by rw [hD]; ring))
  have hH8 := (hsm (by linarith : 0 < P.sf / 8) g5).2
  have huh : |uh| ≤ 3 * P.sf / 8 := by
    have := abs_add_le (uh - u) u
    rw [sub_add_cancel] at this
    linarith
  have huh' := abs_le.1 huh
  -- no tangency before the collision of `x`
  have hMρ : Metric.ball ξ' (M * ε) ⊆ Metric.ball ξ' (C ^ 2 * ε) := Metric.ball_subset_ball
    (mul_le_mul_of_nonneg_right (g8.trans hC2) hε.le)
  have hNd : N * d ≤ N * ε := mul_le_mul_of_nonneg_left hdε hN0.le
  have hntx : T.NoTang (T.xf P.sf ℓ.toStdGraph ξ) := by
    refine noTang_of_partner (P := P) rfl hT h' (g := S * ε) (d := d) (ρ := M * ε) (K := K) (C := B)
      (ε := N * d) hxS hk hg.partner hz s1 hd hgap hK hB (by positivity)
      (fun ζ hζ => ⟨hfar' (hMρ hζ), hdisc ζ (hMρ hζ)⟩)
      (fun ζ hζ ζ' hζ' => ?_) (fun u₀ h1 h2 => ?_) (by rw [hN]; ring) ?_ ?_ ?_ ?_ ?_
    · have := HB P ℓ' rfl rfl rfl hT h' ζ hζ ζ' hζ'
      exact ⟨this.1, this.2.2⟩
    · exact (HK P ℓ' rfl rfl rfl rfl rfl hT h').2.1 ξ' (M * ε) u₀ (by positivity) (hsm hr₀ g9).2
        (hMρ.trans hfar') h1 h2
    · have : M * d ≤ M * ε := mul_le_mul_of_nonneg_left hdε hM0.le
      have h3 : 0 < M * d := by positivity
      rw [hM] at this h3 ⊢
      linarith
    · linarith [(hsm one_pos g10).2]
    · have h1 := (hsm (by positivity : 0 < P.τmin ^ 2 / 8) g11).2
      have h2 := mul_le_mul_of_nonneg_left hNd (by positivity : 0 ≤ 2 * P.κ⁻¹ + 1)
      have h3 : 0 < P.τmin ^ 2 := by positivity
      linarith
    · have := (hsm (half_pos hτm) g12).2
      linarith
    · have := (hsm (by linarith : 0 < P.sf / 4) g13).2
      linarith
  -- the gaps between `x` and `x̂'`
  have hcos : |(-⟪ℓ'.vel ξ', (hit hy).normal⟫) - (-⟪ℓ'.vel w, (hit hw).normal⟫)| ≤
      2 * K₁ * ε := by
    have k := abs_cos_sub_le (p := ℓ'.vel ξ') (p' := ℓ'.vel w) (n' := (hit hw).normal)
      ((hit hy).norm_normal (T.radius_pos i)) (ℓ'.norm_vel w)
    rw [norm_sub_rev, norm_sub_rev (hit hy).normal] at k
    linarith
  have hhat := (h.std.isGen.graph.C2bound P.a_pos hξh hξ).1.2
  rw [← hQe] at hhat
  have hflat := (HB P ℓ rfl rfl rfl hT h ξ hξ ξh hξh).2.2
  rw [norm_sub_rev ξ ξh] at hflat
  have w1 := mul_le_mul_of_nonneg_left v2' hQ0.le
  have w2 := mul_le_mul_of_nonneg_left v2' hB0.le
  refine ⟨w, ξh, i, v, u₁, uh, hk, hw, hwD, hξh, hntx, hnt, hcx, ?_, hpos₁, v3,
    hu₁.trans (hmono a1), huh, v1.trans (hmono a2), d1.trans (hmono a1), v2'.trans (hmono a3), ?_,
    e3.trans (hmono a5), ?_, ?_, ?_, ?_⟩
  · have k1 := (hsm (by norm_num) g14).1
    have k2 : c ^ 2 ≤ c := pow_le_of_le_one hc.le hc1 two_ne_zero
    have k3 := (abs_le.1 hcos).2
    have k4 : c ≤ -⟪ℓ'.vel ξ', (hit hy).normal⟫ := hnz ▸ hcz
    linarith
  · have e : ℓ.vel ξh - ℓ'.vel w = (ℓ.vel ξh - ℓ.vel ξ) + (ℓ.vel ξ - ℓ'.vel w) := by abel
    rw [e]
    refine (norm_add_le _ _).trans (le_trans ?_ (hmono a4))
    linarith
  · have k1 : ‖((T.xf P.sf ℓ.toStdGraph ξ).1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) • ℓ.vel ξ) -
        ((T.xf P.sf ℓ'.toStdGraph w).1 + T.tau1 (T.xf P.sf ℓ'.toStdGraph w) • ℓ'.vel w)‖ ≤
        (S + (P.τmax + P.sf) + K₁) * ε :=
      colPoint_sub_le (x := T.xf P.sf ℓ.toStdGraph ξ) hg.partner.pos hy hw e1
        (by rw [e1]; linarith) (ℓ.norm_vel ξ) (hgap.trans hdε) s1 d2
    refine (abs_flight_sub_le (ℓ.norm_vel ξ) (ℓ'.norm_vel w) (by linarith) (by linarith) v3 k1
      ((norm_fst_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξh)).trans
        (hflat.trans w2))).trans ?_
    refine le_trans ?_ (hmono a6)
    linarith
  · refine (abs_sub_le _ (-⟪ℓ'.vel ξ', (hit hy).normal⟫) _).trans ?_
    exact (add_le_add s2 hcos).trans (by
      rw [← add_mul]; exact hmono a7)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (hit hy).normal _).trans ?_
    rw [norm_sub_rev (hit hy).normal]
    exact (add_le_add s3 d3).trans (by rw [← add_mul]; exact hmono a8)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (reflOp (hit hy).normal (ℓ'.vel ξ')) _).trans ?_
    rw [norm_sub_rev (reflOp (hit hy).normal _)]
    exact (add_le_add s4 d4).trans (by rw [← add_mul]; exact hmono a8)

end Table

end Billiard3D
