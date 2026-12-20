module

public import Billiard3D.Coupling.GrowChain
public import Billiard3D.Coupling.DiscCollision
public import Mathlib

/-!
# One step of the induction in the proof of Paper `lem:grow`
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

variable (T P) in
/-- The points of `Σ_♭` within `d` of `x` have their next collision with the same obstacle, with
`cos φ ≥ c` and no tangential contact before it (Paper `def:close`(b)). -/
def NiceNear (c d : ℝ) (x : E3 × E3) : Prop := ∃ i v, ∀ y ∈ T.Sigma P.sf, ‖y - x‖ ≤ d →
  T.NoTang y ∧ T.IsCol y i v (T.tau1 y) ∧
    c ≤ -⟪y.2, (T.radius i)⁻¹ • (y.1 + T.tau1 y • y.2 - T.ctr i v)⟫

variable (T P) in
/-- The induction hypothesis in the proof of Paper `lem:grow`, at the time `k`: the point `x_k = 𝓕_♭^k
x̂` has a partner `ξ'` in a descendant `ℓ'` of `ℓ̂₂`, with the disc of radius `R` around it
contained in the domain, and gaps at most `e, g`; the orbit of the partner is within `V` of that of
`x̂`. The curvature at `x_k` is that of a pair `m`: this gives the bounds `eq:B-section`. -/
def GrowInv (ℓh : StdPair) (xh : E3 × E3) (B₀ : E3 →ₗ[ℝ] E3) (k : ℕ) (R e g V U : ℝ) : Prop :=
  ∃ (ℓ' m : StdPair) (ξ' η : E2) (u : ℝ), T.IsPair P ℓ' ∧ T.IsPair P m ∧ T.IsAncestor P k ℓh ℓ' ∧
    Metric.ball ξ' R ⊆ ℓ'.D ∧ T.IsPartner P.sf ℓ'.toStdGraph ((T.Fb P.sf)^[k] xh) ξ' u ∧ |u| ≤ U ∧
    η ∈ m.D ∧ T.xf P.sf m.toStdGraph η = (T.Fb P.sf)^[k] xh ∧
    T.CurvN P.sf xh B₀ k (T.Bf P.sf m.toStdGraph η) ∧
    ‖((T.Fb P.sf)^[k] xh).2 - ℓ'.vel ξ'‖ ≤ e ∧
    opN (T.Bf P.sf m.toStdGraph η - Uop u (T.Bf P.sf ℓ'.toStdGraph ξ')) ≤ g ∧
    ∀ ζ ∈ ℓh.D, (T.Fb P.sf)^[k] (T.xf P.sf ℓh.toStdGraph ζ) = T.xf P.sf ℓ'.toStdGraph ξ' →
      ∀ i ≤ k, ‖(T.Fb P.sf)^[i] (T.xf P.sf ℓh.toStdGraph ζ) - (T.Fb P.sf)^[i] xh‖ ≤ V

/-- The distance on `Σ_♭` of a point from its partner. -/
lemma IsPartner.norm_sub_le {W : StdGraph} {x : E3 × E3} {ξ : E2} {u e U : ℝ} {s : ℝ}
    (h : T.IsPartner s W x ξ u) (he : ‖x.2 - W.vel ξ‖ ≤ e) (heU : e ≤ U) (hu : |u| ≤ U) :
    ‖T.xf s W ξ - x‖ ≤ U := by
  have h1 : (T.xf s W ξ).1 + u • W.vel ξ = x.1 := h.pos
  refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
  · have e1 : (T.xf s W ξ - x).1 = -(u • W.vel ξ) := by
      rw [Prod.fst_sub, ← h1]; abel
    rw [e1, norm_neg, norm_smul, W.norm_vel, mul_one]
    exact hu
  · change ‖W.vel ξ - x.2‖ ≤ U
    rw [norm_sub_rev]; exact he.trans heU

/-- The curvature at `𝓕_♭ x` is that of a pair: a small disc around `x` is followed through the
collision. -/
lemma exists_curv_pair (hT : T.Adm P) {m : StdPair} (hm : T.IsPair P m) {η : E2} (hη : η ∈ m.D)
    {i : Fin T.k} {v : Fin 3 → ℤ} {d : ℝ} (hd : 0 < d)
    (hfar : ∀ y ∈ T.Sigma P.sf, ‖y - T.xf P.sf m.toStdGraph η‖ ≤ d →
      T.NoTang y ∧ T.IsCol y i v (T.tau1 y)) :
    ∃ (m' : StdPair) (η' : E2), T.IsPair P m' ∧ η' ∈ m'.D ∧
      T.xf P.sf m'.toStdGraph η' = T.Fb P.sf (T.xf P.sf m.toStdGraph η) ∧
      ∀ hk : T.IsCol (T.xf P.sf m.toStdGraph η) i v (T.tau1 (T.xf P.sf m.toStdGraph η)),
        T.Bf P.sf m'.toStdGraph η' = Bnext P.sf hk (T.Bf P.sf m.toStdGraph η) := by
  obtain ⟨C, hC, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hm.std.graph.isOpen η hη
  have hδ := P.δ_pos
  have hCd : 0 < d / C := div_pos hd (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min r (min (P.δ / 4) (d / C)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min hr (lt_min (by linarith) hCd)
  have h1 : ρ ≤ r := hρ ▸ min_le_left _ _
  have h2 : ρ ≤ P.δ / 4 := hρ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ d / C := hρ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hball : Metric.ball η ρ ⊆ m.D := (Metric.ball_subset_ball h1).trans hrD
  obtain ⟨m', Y, s, hm', hD, hY, -, hdat, -⟩ := disc_collision hT hm hρ0 h2 hball (i := i) (z := v)
    fun ξ hξ => by
      refine hfar _ (hm.flat_point hT (hball hξ)).2.2.1 ?_
      refine (hchart P m rfl rfl rfl hT hm ξ (hball hξ) η hη).2.2.trans ?_
      have : ‖ξ - η‖ ≤ d / C := (mem_ball_iff_norm.1 hξ).le.trans h3
      rwa [le_div_iff₀' (by linarith)] at this
  have h0 : (0 : E2) ∈ m'.D := hD ▸ Metric.mem_ball_self hρ0
  obtain ⟨-, -, k1, k2⟩ := hdat 0 h0
  rw [hY] at k1 k2
  exact ⟨m', 0, hm', h0, k1, k2⟩

/-- **One step of the induction in the proof of Paper `lem:grow`.** -/
theorem exists_grow_step (hT : T.Adm P) : ∃ C R₀ W d₁ Cf, 1 ≤ C ∧ 0 < R₀ ∧ 1 ≤ W ∧ 0 < d₁ ∧ 1 ≤ Cf ∧
    (∀ (ℓ : StdPair), T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ Cf * ‖ξ - ξ'‖) ∧
    ∀ (ℓh : StdPair) (xh : E3 × E3) (B₀ : E3 →ₗ[ℝ] E3) (k : ℕ) (c R e g V U e₁ g₁ d : ℝ),
      T.IsPair P ℓh → T.GrowInv P ℓh xh B₀ k R e g V U →
      T.NiceNear P c d ((T.Fb P.sf)^[k] xh) → 0 < c → Cf * R + U ≤ d → C * e ≤ c ^ 3 →
      C * (e / c) < R → R ≤ R₀ → R ≤ P.δ / 4 → C * (e / c) ≤ d₁ → C * (e / c) ≤ U → e ≤ U → e₁ ≤ U →
      U ≤ V →
      (∀ e' g', 0 ≤ e' → e' ≤ e → g' ≤ g → (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e' +
          C * (g' * e' + (e' / c) ^ (1 + P.γ) + e' ^ 2 / c ^ 3) ≤ e₁ ∧
        (1 + 1 / 2 * P.τmin * P.a)⁻¹ * g' + C * (e' / c + (e' / c) ^ P.γ) ≤ g₁) →
      T.GrowInv P ℓh xh B₀ (k + 1) (R - C * (e / c)) e₁ g₁ (V + W * (e / c)) U := by
  obtain ⟨C, R₀, hC, hR₀, hone⟩ := one_collision_pairs T P.toTableConst P.a_pos P.b_pos P.Z_pos
      P.γ_pos
  obtain ⟨Cm, d₁, hCm, hd₁, hmom⟩ := exists_mom_lipschitz T P.toTableConst
  obtain ⟨Cf, hCf, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hK := P.one_le_Kf
  have hCab := StdGraph.two_le_Cab P.a P.b
  obtain ⟨Ca, hCa⟩ : ∃ Ca, Ca = StdGraph.Cab P.a P.b := ⟨_, rfl⟩
  rw [← hCa] at hCab
  have hν := P.νs_pos P.a_pos
  have hν1 := P.νs_lt_one P.a_pos
  have hs := P.sf_pos
  have hW : 1 ≤ P.Kf * (Ca * (Ca * (Cm * C))) := by
    have a1 : 1 ≤ Cm * C := one_le_mul_of_one_le_of_one_le hCm hC
    have a2 : 1 ≤ Ca * (Cm * C) := one_le_mul_of_one_le_of_one_le (by linarith) a1
    exact one_le_mul_of_one_le_of_one_le hK (one_le_mul_of_one_le_of_one_le (by linarith) a2)
  refine ⟨C, R₀, P.Kf * (Ca * (Ca * (Cm * C))), d₁, Cf, hC, hR₀, hW, hd₁, hCf,
    fun ℓ hℓ ξ hξ ξ' hξ' => (hchart P ℓ rfl rfl rfl hT hℓ ξ hξ ξ' hξ').2.2, ?_⟩
  obtain ⟨W, hWe⟩ : ∃ W, W = P.Kf * (Ca * (Ca * (Cm * C))) := ⟨_, rfl⟩
  rw [← hWe] at hW ⊢
  rintro ℓh xh B₀ k c R e g V U e₁ g₁ d hℓh ⟨ℓ', m, ξ', η, u, hℓ', hm, hanc, hball, hpart, hu, hη,
      hxη,
    hcurv, he, hg, hV⟩ ⟨i, v, hnice⟩ hc hd hec heR hRR₀ hRδ hed heU heU' he₁ hUV hnum
  obtain ⟨x, hx⟩ : ∃ x, x = (T.Fb P.sf)^[k] xh := ⟨_, rfl⟩
  rw [← hx] at hpart hxη he hnice
  obtain ⟨e', he'⟩ : ∃ e', e' = ‖x.2 - ℓ'.vel ξ'‖ := ⟨_, rfl⟩
  have he0 : 0 ≤ e' := he' ▸ norm_nonneg _
  rw [← he'] at he
  have he2 : 0 ≤ e := he0.trans he
  have hec' : e' / c ≤ e / c := div_le_div_of_nonneg_right he hc.le
  have hCe : C * (e' / c) ≤ C * (e / c) := mul_le_mul_of_nonneg_left hec' (by linarith)
  have hR : 0 < R := lt_of_le_of_lt (by positivity) heR
  have hξ' : ξ' ∈ ℓ'.D := hpart.mem
  have hxS : x ∈ T.Sigma P.sf := hxη ▸ (hm.flat_point hT hη).2.2.1
  have hxξ : ‖T.xf P.sf ℓ'.toStdGraph ξ' - x‖ ≤ U :=
    hpart.norm_sub_le (he' ▸ he : ‖x.2 - ℓ'.vel ξ'‖ ≤ e) heU' hu
  have hU : 0 ≤ U := (abs_nonneg u).trans hu
  have hCfR : 0 < Cf * R := by positivity
  -- the collisions of `x`, of its partner and of the disc
  obtain ⟨-, hk, hcx⟩ := hnice x hxS (by rw [sub_self, norm_zero]; linarith)
  obtain ⟨-, hk₀, hcz⟩ := hnice _ (hℓ'.flat_point hT hξ').2.2.1 (by linarith)
  have hk' : ∃ hk' : T.IsCol (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) i v
      (T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ'))), (hit hk').normal = (hit hk₀).normal := by
    obtain ⟨w, hw, hxf, -⟩ := (hℓ'.hasPast hT).base hξ'
    revert hk₀
    rw [hxf]
    exact fun hk₀ => hT.isCol_flow0 hw hpart.abs_le hk₀
  obtain ⟨hk', hn'⟩ := hk'
  have hdisc : ∀ ζ ∈ Metric.ball ξ' R, T.NoTang (T.xf P.sf ℓ'.toStdGraph ζ) ∧
      T.IsCol (T.xf P.sf ℓ'.toStdGraph ζ) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ζ)) := fun ζ hζ => by
    have h1 := (hchart P ℓ' rfl rfl rfl hT hℓ' ζ (hball hζ) ξ' hξ').2.2
    have h2 := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hζ).le (by linarith : 0 ≤ Cf)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ'.toStdGraph ζ)
      (T.xf P.sf ℓ'.toStdGraph ξ') x
    obtain ⟨k1, k2, -⟩ := hnice _ (hℓ'.flat_point hT (hball hζ)).2.2.1 (by linarith)
    exact ⟨k1, k2⟩
  obtain ⟨b1, b2, b3, b4, -⟩ := hm.B_section hT hη
  have hvel : m.vel η = x.2 := by rw [← hxη]; rfl
  rw [hvel] at b2 b3
  obtain ⟨ℓ'', ζ, u₁, hℓ'', hanc', hball', hpart', hu₁, hdist, hgap₁, hgap₂⟩ :=
    hone P ℓ' rfl rfl rfl rfl rfl hT hℓ' x (T.Bf P.sf m.toStdGraph η) ξ' u c R i v hk hk' hxS b1 b2
        b3 b4
      hpart hc hcx (by rw [hn']; exact hcz)
      (by rw [← he']; exact (mul_le_mul_of_nonneg_left he (by linarith)).trans hec)
      (by rw [← he']; exact hCe.trans_lt heR) hRR₀ hRδ hball hdisc
  rw [← he'] at hball' hu₁ hdist hgap₁ hgap₂
  obtain ⟨num1, num2⟩ := hnum e' _ he0 he hg
  -- the curvature at `𝓕_♭ x`
  obtain ⟨m', η', hm', hη', hxη', hBη'⟩ := exists_curv_pair hT hm hη (i := i) (v := v) (d := d)
    (by linarith) fun y hy hyd => by
      rw [hxη] at hyd
      obtain ⟨k1, k2, -⟩ := hnice y hy hyd
      exact ⟨k1, k2⟩
  have hBx : T.Bf P.sf m'.toStdGraph η' = Bnext P.sf hk (T.Bf P.sf m.toStdGraph η) := by
    revert hBη'
    rw [hxη]
    exact fun h => h hk
  have hsucc : (T.Fb P.sf)^[k + 1] xh = T.Fb P.sf x := by rw [Function.iterate_succ_apply', hx]
  rw [hxη] at hxη'
  refine ⟨ℓ'', m', ζ, η', u₁, hℓ'', hm', hanc.trans hT.const hanc',
    (Metric.ball_subset_ball (by linarith)).trans hball', by rw [hsucc]; exact hpart',
    hu₁.trans (hCe.trans heU), hη', by rw [hsucc]; exact hxη', ?_,
    by rw [hsucc]; exact hgap₁.trans num1,
    by rw [hBx]; exact hgap₂.trans num2, ?_⟩
  · rw [hBx]
    clear hBx hBη' hgap₂ hone
    subst hx
    exact hcurv.succ hk
  -- the orbit of the new partner
  intro ζ₀ hζ₀ hζe j hj
  obtain ⟨Y₁, hY₁⟩ := hanc'.chain hT hℓ' hℓ''
  obtain ⟨Y, hY⟩ := hanc.chain hT hℓh hℓ'
  obtain ⟨y1, y2, -⟩ := hY₁ ζ hpart'.mem
  rw [Function.iterate_one] at y2
  have hcpos : 0 ≤ e / c := by positivity
  rcases Nat.lt_or_ge k j with hlt | hge
  · obtain rfl : j = k + 1 := by omega
    rw [hζe, hsucc]
    refine (hpart'.norm_sub_le (hgap₁.trans num1) he₁ (hu₁.trans (hCe.trans heU))).trans ?_
    linarith [mul_nonneg (zero_le_one.trans hW) hcpos]
  have hmm : ‖ℓ'.vel (Y₁ ζ) - ℓ'.vel ξ'‖ ≤ Cm * (C * (e / c)) := by
    obtain ⟨w, hw, hxf, -⟩ := (hℓ'.hasPast hT).base y1
    obtain ⟨w', hw', hxf', -⟩ := (hℓ'.hasPast hT).base hξ'
    have f1 : T.Fb P.sf (flow0 P.sf w) = flow0 P.sf (T.F w) := hT.iterate_Fb hw 1
    have f2 : T.Fb P.sf (flow0 P.sf w') = flow0 P.sf (T.F w') := hT.iterate_Fb hw' 1
    have h1 := hdist.trans hCe
    rw [y2, hxf, hxf', f1, f2] at h1
    have h2 := hmom P rfl hT w hw w' hw' (h1.trans hed)
    have g1 : ℓ'.vel (Y₁ ζ) = w.2 := (Prod.ext_iff.1 hxf).2
    have g2 : ℓ'.vel ξ' = w'.2 := (Prod.ext_iff.1 hxf').2
    rw [g1, g2]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hpp : ‖ℓ'.pos (Y₁ ζ) - ℓ'.pos ξ'‖ ≤ Ca * (Ca * (Cm * (C * (e / c)))) := by
    obtain ⟨⟨c1, -⟩, -, c2⟩ := hℓ'.std.isGen.graph.C2bound P.a_pos y1 hξ'
    rw [← hCa] at c1 c2
    have hCa0 : 0 < Ca := by linarith
    rw [inv_mul_le_iff₀ hCa0] at c1
    exact c2.trans (mul_le_mul_of_nonneg_left
      (c1.trans (mul_le_mul_of_nonneg_left hmm hCa0.le)) hCa0.le)
  obtain ⟨z1, z2, -, z4⟩ := hY _ y1
  obtain ⟨x1, x2, -, -⟩ := hY _ hξ'
  have huniq : T.xf P.sf ℓh.toStdGraph ζ₀ = T.xf P.sf ℓh.toStdGraph (Y (Y₁ ζ)) := by
    refine hℓh.eq_of_iterate hT hζ₀ z1 (k := k + 1) ?_
    rw [hζe, y2, z2, Function.iterate_succ_apply']
  rw [huniq]
  have h1 := z4 ξ' hξ' j hge
  have h2 := hV _ x1 x2.symm j hge
  have h3 : P.Kf * P.νs P.a ^ (k - j) * ‖ℓ'.pos (Y₁ ζ) - ℓ'.pos ξ'‖ ≤ W * (e / c) := by
    have hp1 : P.Kf * P.νs P.a ^ (k - j) ≤ P.Kf :=
      mul_le_of_le_one_right (by linarith) (pow_le_one₀ hν.le hν1.le)
    refine (mul_le_mul hp1 hpp (norm_nonneg _) (by linarith)).trans (le_of_eq ?_)
    rw [hWe]; ring
  have h4 := norm_sub_le_norm_sub_add_norm_sub
    ((T.Fb P.sf)^[j] (T.xf P.sf ℓh.toStdGraph (Y (Y₁ ζ))))
    ((T.Fb P.sf)^[j] (T.xf P.sf ℓh.toStdGraph (Y ξ'))) ((T.Fb P.sf)^[j] xh)
  linarith

end Table

end Billiard3D
