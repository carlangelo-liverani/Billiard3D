module

public import Billiard3D.Coupling.Beta
public import Billiard3D.Coupling.GrowLoop
public import Billiard3D.Coupling.GrowMeet

/-!
# Coupling of two pairs that stay close (Paper `def:close`, `lem:grow`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `r_N = C_G ρ₀ ν^N`. In the paper the rate is `λ`, the contraction of the curves going back one collision; here
it is the larger `ν = νe a = λ^{1/4}` of Paper `lem:expansion`, because the distances are estimated along chords
(`BackTo.dist_le`). The rate is used only in the proof of Paper `prop:first`, and any rate `< 1` is enough. -/
def Params.rN (P : Params) (CG ρ₀ : ℝ) (N : ℕ) : ℝ := CG * ρ₀ * P.νe P.a ^ N

/-- **Paper `def:close`** The points `x_j = 𝓕_♭^N(x̂_j)` of `ℓ_j^♭`, `j = 1,2`, stay close for `N`
collisions, where `x̂_j = π_♭(𝔾(ζ_j))` belongs to the ancestor `ℓ̂_j`. In (b) also the absence of
tangential contacts before the next collision is required; in (c) the distances from the boundary
are measured in the charts. -/
structure Table.StayClose (T : Table) (P : Params) (CG ρ₀ : ℝ) (N : ℕ) (ℓh₁ ℓ₁ ℓh₂ ℓ₂ : StdPair)
    (ζ₁ ξ₁ ζ₂ ξ₂ : E2) : Prop where
  anc₁ : T.IsAncestor P N ℓh₁ ℓ₁
  anc₂ : T.IsAncestor P N ℓh₂ ℓ₂
  mem₁ : ζ₁ ∈ ℓh₁.D ∧ ξ₁ ∈ ℓ₁.D
  im₁ : ∃ s, T.Descends P ℓh₁ s ℓ₁ ∧ ℓ₁.phase ξ₁ = T.flow s (ℓh₁.phase ζ₁) ∧
    T.xf P.sf ℓ₁.toStdGraph ξ₁ = (T.Fb P.sf)^[N] (T.xf P.sf ℓh₁.toStdGraph ζ₁)
  im₂ : ∃ s, T.Descends P ℓh₂ s ℓ₂ ∧ ℓ₂.phase ξ₂ = T.flow s (ℓh₂.phase ζ₂) ∧
    T.xf P.sf ℓ₂.toStdGraph ξ₂ = (T.Fb P.sf)^[N] (T.xf P.sf ℓh₂.toStdGraph ζ₂)
  close : ∀ k ≤ N, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁) -
    (T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph ζ₂)‖ ≤ P.rN CG ρ₀ N
  far : ∀ j, 1 ≤ j → j ≤ N → ∃ i v, ∀ y ∈ T.Sigma P.sf,
    ‖y - (T.Fb P.sf)^[N - j] (T.xf P.sf ℓh₁.toStdGraph ζ₁)‖ ≤
      CG * (ρ₀ * P.νe P.a ^ j + P.rN CG ρ₀ N ^ (1 - P.bet)) →
    T.NoTang y ∧ T.IsCol y i v (T.tau1 y) ∧
      P.rN CG ρ₀ N ^ P.bet ≤ -⟪y.2, (T.radius i)⁻¹ • (y.1 + T.tau1 y • y.2 - T.ctr i v)⟫
  bdry : Metric.ball ξ₂ (CG * ρ₀) ⊆ ℓ₂.D ∧
    Metric.ball ζ₂ (CG * P.rN CG ρ₀ N ^ (1 - P.bet)) ⊆ ℓh₂.D

namespace Table

variable {T : Table} {P : Params}

lemma IsPair.iterate_mem_sigma (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPair P ℓ) {ξ : E2}
    (hξ : ξ ∈ ℓ.D) (k : ℕ) : (T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph ξ) ∈ T.Sigma P.sf := by
  obtain ⟨w, hw, e, -⟩ := (h.hasPast hT).base hξ
  rw [e, hT.iterate_Fb hw]
  exact hT.const.sep.flow0_mem_sigma P.sf_lt_τmin (MPos_subset_M (hT.iterate_F_mem hw k))

/-- Going back, the distances contract by `ν = νe a` at each collision, up to one constant. -/
lemma BackTo.dist_le {ℓ₀ ℓ : StdPair} {N : ℕ} {Y : E2 → E2} (hY : T.BackTo P N Y ℓ₀ ℓ)
    (hℓ : T.IsPair P ℓ) {ζ ζ' : E2} (hζ : ζ ∈ ℓ.D) (hζ' : ζ' ∈ ℓ.D) {ρ : ℝ} (hρ : ‖ζ - ζ'‖ ≤ ρ)
        {k : ℕ}
    (hk : k ≤ N) : ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) -
      (T.Fb P.sf)^[k] (T.xf P.sf ℓ₀.toStdGraph (Y ζ'))‖ ≤
        P.Kf * StdGraph.Cab P.a P.b * ρ * P.νe P.a ^ (N - k) := by
  have hK := P.one_le_Kf
  have hC := StdGraph.Cab_pos P.a P.b
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  have hνs := P.νs_pos P.a_pos
  have h1 : P.νs P.a ^ (N - k) ≤ P.νe P.a ^ (N - k) := by
    refine pow_le_pow_left₀ hνs.le ?_ _
    rw [← P.νe_mul_self P.a_pos]
    exact mul_le_of_le_one_right hν.le hν1.le
  have h2 : ‖ℓ.pos ζ - ℓ.pos ζ'‖ ≤ StdGraph.Cab P.a P.b * ρ :=
    (hℓ.std.isGen.graph.C2bound P.a_pos hζ hζ').2.2.trans (mul_le_mul_of_nonneg_left hρ hC.le)
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ P.Kf)
  refine ((hY ζ hζ).2.2.2 ζ' hζ' k hk).trans
    ((mul_le_mul h3 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))

/-- The gaps at two pairs with the same point of `Σ_♭`. -/
lemma IsPartner.time_eq {W W' : StdGraph} {x : E3 × E3} {ξ ξ' : E2} {u u' s : ℝ}
    (h : T.IsPartner s W x ξ u) (h' : T.IsPartner s W' x ξ' u') (he : T.xf s W ξ = T.xf s W' ξ') :
    u = u' := by
  have e := h.pos.trans h'.pos.symm
  rw [he] at e
  have e2 : u • W'.vel ξ' = u' • W'.vel ξ' := add_left_cancel e
  have hne : W'.vel ξ' ≠ 0 := fun h0 => by have := W'.norm_vel ξ'; rw [h0, norm_zero] at this
                                           exact zero_ne_one this
  exact smul_left_injective ℝ hne e2

end Table

/-- **Paper `lem:grow`** If `C_G` is large and `ρ₀` small, for each `η > 0` there is `N_η` such that,
if two points of `ℓ₁^♭`, `ℓ₂^♭` stay close for `N ≥ N_η` collisions, then each point of `ℓ₁^♭` at
distance at most `ρ₀` from the first one has a partner in `ℓ₂^♭` with both gaps at most `η`. The
last two bounds are those used in the proof of Paper `prop:first`. -/
theorem grow (T : Table) (P₀ : Params) : ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
    ∃ CG C ρ₁, 1 ≤ CG ∧ 1 ≤ C ∧ 0 < ρ₁ ∧ ∀ ρ₀, 0 < ρ₀ → ρ₀ ≤ ρ₁ → ∀ η > 0, ∃ Nη : ℕ, ∀ N ≥ Nη,
    ∀ (ℓh₁ ℓ₁ ℓh₂ ℓ₂ : StdPair) (ζ₁ ξ₁ ζ₂ ξ₂ : E2), T.IsPair P ℓh₁ → T.IsPair P ℓ₁ →
    T.IsPair P ℓh₂ → T.IsPair P ℓ₂ → T.StayClose P CG ρ₀ N ℓh₁ ℓ₁ ℓh₂ ℓ₂ ζ₁ ξ₁ ζ₂ ξ₂ →
    ∀ ξ ∈ ℓ₁.D, ‖ξ - ξ₁‖ ≤ ρ₀ → ∃ ξ' u,
      T.IsPartner P.sf ℓ₂.toStdGraph (T.xf P.sf ℓ₁.toStdGraph ξ) ξ' u ∧
      ‖ℓ₁.vel ξ - ℓ₂.vel ξ'‖ ≤ η ∧
      opN (T.Bf P.sf ℓ₁.toStdGraph ξ - Uop u (T.Bf P.sf ℓ₂.toStdGraph ξ')) ≤ η ∧
      ‖ℓ₁.vel ξ - ℓ₂.vel ξ'‖ ≤ C * P.rN CG ρ₀ N ∧
      ‖T.xf P.sf ℓ₁.toStdGraph ξ - T.xf P.sf ℓ₂.toStdGraph ξ'‖ ≤
        C * P.rN CG ρ₀ N ^ (1 - P.bet) := by
  refine ⟨1, one_pos, fun P _ _ hT => ?_⟩
  obtain ⟨M, A, V, hM, hA, hV, hloop⟩ := Table.exists_grow_loop hT
  obtain ⟨Ce, d₀, hCe, hd₀, hpe⟩ := partner_exists T P.toTableConst P.a_pos P.b_pos P.Z_pos P.γ_pos
  obtain ⟨Cf, hCf, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hs := P.sf_pos
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  obtain ⟨ν, hνe⟩ : ∃ ν, ν = P.νe P.a := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = P.Kf * StdGraph.Cab P.a P.b := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ one_le_mul_of_one_le_of_one_le P.one_le_Kf
    (by linarith [StdGraph.two_le_Cab P.a P.b])
  rw [← hνe] at hν hν1
  have h1ν : 0 < 1 - ν := by linarith
  -- `K'` bounds the orbit of the partner in `ℓ₂`
  obtain ⟨K', hK'⟩ : ∃ K', K' = K * (Ce * (K + 1)) := ⟨_, rfl⟩
  have hK'1 : 0 < K' := by rw [hK']; positivity
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = 2 * (1 + P.sf) * ((K + K') * (1 - ν)⁻¹) + Cf * Cf * (K + K') :=
    ⟨_, rfl⟩
  have hS₁0 : 0 < S₁ := by rw [hS₁]; have : 0 < K + K' := by linarith
                           positivity
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = (2 * (1 + P.sf) + Cf * Cf) * (V + 1) := ⟨_, rfl⟩
  have hS₂0 : 0 < S₂ := by rw [hS₂]; positivity
  have hCK : 0 < Ce * (K + 1) := by positivity
  obtain ⟨CG, hCG⟩ : ∃ CG, CG = A + K + K' + Ce * (K + 1) + V := ⟨_, rfl⟩
  have hCG1 : 1 ≤ CG := by linarith
  refine ⟨CG, M + V, min (d₀ / (K + 1)) (P.sf / 8 / S₁), hCG1, by linarith,
    lt_min (by positivity) (by positivity), fun ρ₀ hρ₀ hρ₁ η hη => ?_⟩
  have hρd : (K + 1) * ρ₀ ≤ d₀ := by
    have := hρ₁.trans (min_le_left _ _)
    rwa [le_div_iff₀' (by linarith)] at this
  have hρS : S₁ * ρ₀ ≤ P.sf / 8 := by
    have := hρ₁.trans (min_le_right _ _)
    rwa [le_div_iff₀' hS₁0] at this
  obtain ⟨ε, hε, hloop⟩ := hloop (η / 2) (half_pos hη)
  -- the choice of `N_η`
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + 1 / 2 * P.τmin * P.a)⁻¹ := ⟨_, rfl⟩
  rw [← hl] at hloop
  have hta : 0 < 1 / 2 * P.τmin * P.a := by have := P.τmin_pos; have := P.a_pos; positivity
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l < 1 := by rw [hl]; exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨-, hβ1, -, -⟩ := bet_spec P.γ_pos P.γ_lt (β := P.bet) rfl
  obtain ⟨ε', hε', i1, i2, i3, i4, i5⟩ : ∃ ε' > 0, ε' ≤ ε ∧ A * ε' ≤ ε ∧ ε' ≤ 1 ∧ M * ε' ≤ η ∧
      ε' ≤ ρ₀ := by
    have hA0 : 0 < A := by linarith
    have hM0 : 0 < M := by linarith
    refine ⟨min (ε / A) (min 1 (min (η / M) ρ₀)), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (div_le_self hε.le hA)
    · rw [← le_div_iff₀' hA0]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀' hM0]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAρ : 0 < CG * ρ₀ := by positivity
  have ev1 := (tendsto_geom_pos hAρ hν hν1).eventually
    (eventually_small P.γ_pos P.γ_lt (β := P.bet) (M := M) rfl (by linarith) hε')
  have ev2 := (tendsto_mul_geom hAρ hν hν1 (sub_pos.2 hβ1)).eventually_le_const
    (by positivity : 0 < P.sf / 8 / S₂)
  have ev3 : ∀ᶠ N : ℕ in atTop, 3 * P.sf⁻¹ * l ^ N ≤ η / 2 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hl0.le hl1).const_mul (3 * P.sf⁻¹)
    rw [mul_zero] at this
    exact this.eventually_le_const (half_pos hη)
  obtain ⟨Nη, hNη⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (eventually_ge_atTop 1))))
  refine ⟨Nη, fun N hN ℓh₁ ℓ₁ ℓh₂ ℓ₂ ζ₁ ξ₁ ζ₂ ξ₂ hh₁ h₁ hh₂ h₂ hst ξ hξ hξρ => ?_⟩
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩, n2, n3, hN1⟩ := hNη N hN
  have hrN : P.rN CG ρ₀ N = CG * ρ₀ * ν ^ N := by rw [hνe]; rfl
  rw [← hrN] at r0 r1 r2 r3 r4 r5 r6 r7 r8 n2
  obtain ⟨r, hr⟩ : ∃ r, r = P.rN CG ρ₀ N := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = r ^ (1 - P.bet) := ⟨_, rfl⟩
  simp only [← hr] at r0 r1 r2 r3 r4 r5 r6 r7 r8 n2 hrN ⊢
  simp only [← hL] at r3 r4 r5 r7 r8 n2 ⊢
  have hc0 : 0 < r ^ P.bet := Real.rpow_pos_of_pos r0 _
  have hL0 : 0 < L := hL ▸ Real.rpow_pos_of_pos r0 _
  have hrL : r ≤ L := r5.trans (mul_le_of_le_one_left hL0.le i3)
  rw [le_div_iff₀' hS₂0] at n2
  have hclose := hst.close
  have hfar := hst.far
  have hbd := hst.bdry
  rw [← hr, ← hL] at hbd
  rw [← hr] at hclose
  -- the orbits of `ξ` and of `ξ₁`
  obtain ⟨Y₁, hY₁⟩ := hst.anc₁.chain hT hh₁ h₁
  obtain ⟨Y₂, hY₂⟩ := hst.anc₂.chain hT hh₂ h₂
  obtain ⟨hζ₁, hξ₁⟩ := hst.mem₁
  obtain ⟨-, -, -, im₁⟩ := hst.im₁
  obtain ⟨-, -, -, im₂⟩ := hst.im₂
  have hCGρ : 0 < CG * ρ₀ := hAρ
  have hξ₂ : ξ₂ ∈ ℓ₂.D := hbd.1 (Metric.mem_ball_self hCGρ)
  have hCGL : 0 < CG * L := by positivity
  have hζ₂ : ζ₂ ∈ ℓh₂.D := hbd.2 (Metric.mem_ball_self hCGL)
  have o₁ : T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ₁) = T.xf P.sf ℓh₁.toStdGraph ζ₁ :=
    hh₁.eq_of_iterate hT (hY₁ ξ₁ hξ₁).1 hζ₁ ((hY₁ ξ₁ hξ₁).2.1.symm.trans im₁)
  have o₂ : T.xf P.sf ℓh₂.toStdGraph (Y₂ ξ₂) = T.xf P.sf ℓh₂.toStdGraph ζ₂ :=
    hh₂.eq_of_iterate hT (hY₂ ξ₂ hξ₂).1 hζ₂ ((hY₂ ξ₂ hξ₂).2.1.symm.trans im₂)
  have back₁ : ∀ k ≤ N, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ)) -
      (T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁)‖ ≤ K * ρ₀ * ν ^ (N - k) := fun k hk => by
    have := hY₁.dist_le h₁ hξ hξ₁ hξρ hk
    rwa [o₁, ← hK, ← hνe] at this
  have hνp : ∀ k : ℕ, 0 < ν ^ k ∧ ν ^ k ≤ 1 := fun k => ⟨pow_pos hν k, pow_le_one₀ hν.le hν1.le⟩
  have hKA : K * ρ₀ * ν ^ N ≤ r := by
    rw [hrN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρ₀.le) (hνp N).1.le
  -- forward in time
  have hnice : ∀ k < N, T.NiceNear P (r ^ P.bet) (A * L)
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ))) := fun k hk => by
    obtain ⟨i, v, hiv⟩ := hfar (N - k) (by omega) (by omega)
    rw [← hr, ← hL, ← hνe, Nat.sub_sub_self hk.le] at hiv
    refine ⟨i, v, fun y hy hyd => hiv y hy ?_⟩
    have h1 := back₁ k hk.le
    have h2 := norm_sub_le_norm_sub_add_norm_sub y
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ)))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁))
    have h3 : 0 < ρ₀ * ν ^ (N - k) := mul_pos hρ₀ (hνp _).1
    have h4 : A * L ≤ CG * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
    have h5 : K * (ρ₀ * ν ^ (N - k)) ≤ CG * (ρ₀ * ν ^ (N - k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h3.le
    linarith
  have hc₀ : ‖T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ) - T.xf P.sf ℓh₂.toStdGraph ζ₂‖ ≤ 2 * r := by
    have h1 := back₁ 0 (Nat.zero_le _)
    have h2 := hclose 0 (Nat.zero_le _)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ))
      (T.xf P.sf ℓh₁.toStdGraph ζ₁) (T.xf P.sf ℓh₂.toStdGraph ζ₂)
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at h1 h2
    linarith
  obtain ⟨x1, x2, x3, -⟩ := hY₁ ξ hξ
  obtain ⟨R, ℓ', m, ξ', θ, u, hℓ', hm, hanc, -, hpart, -, hθ, hxθ, hcurv, he, hg, hdist⟩ :=
    hloop A r (r ^ P.bet) L le_rfl r0 hc0 (by rw [r3]) (r1.trans i1) (r2.trans i1)
      ((mul_le_mul_of_nonneg_left r4 (by linarith)).trans i2) (r6.trans i1) (r7.trans i1)
      (r8.trans i1) N ℓh₁ ℓh₂ (Y₁ ξ) ζ₂ hh₁ hh₂ x1 hc₀ ((Metric.ball_subset_ball
        (mul_le_mul_of_nonneg_right (by linarith) hL0.le)).trans hbd.2) hnice
  rw [← x2] at hpart hxθ he
  -- the partner in `ℓ₂`
  have hxx : ‖T.xf P.sf ℓ₁.toStdGraph ξ - T.xf P.sf ℓ₂.toStdGraph ξ₂‖ ≤ (K + 1) * ρ₀ := by
    have h1 := back₁ N le_rfl
    have h2 := hclose N le_rfl
    rw [← x2, ← im₁, Nat.sub_self, pow_zero, mul_one] at h1
    rw [← im₁, ← im₂] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ₁.toStdGraph ξ)
      (T.xf P.sf ℓ₁.toStdGraph ξ₁) (T.xf P.sf ℓ₂.toStdGraph ξ₂)
    linarith
  obtain ⟨ξ'', u'', hpart', hξ'', -, -⟩ := hpe P ℓ₂ rfl rfl rfl rfl rfl hT h₂
    (T.xf P.sf ℓ₁.toStdGraph ξ) ξ₂ ((K + 1) * ρ₀) (by positivity) hρd hxx
    ((Metric.ball_subset_ball (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hρ₀.le)).trans hbd.1)
  obtain ⟨y1, y2, y3, -⟩ := hY₂ ξ'' hpart'.mem
  obtain ⟨Y', hY'⟩ := hanc.chain hT hh₂ hℓ'
  obtain ⟨z1, z2, z3, -⟩ := hY' ξ' hpart.mem
  have back₂ : ∀ k ≤ N, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y₂ ξ'')) -
      (T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph ζ₂)‖ ≤ K' * ρ₀ * ν ^ (N - k) := fun k hk => by
    have := hY₂.dist_le h₂ hpart'.mem hξ₂ hξ'' hk
    rw [o₂, ← hK, ← hνe] at this
    refine this.trans (le_of_eq ?_)
    rw [hK']; ring
  have hdist := hdist _ z1 z2.symm
  -- the two orbits from `ℓ̂₂` stay close
  have hzz : ∀ k ≤ N, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y' ξ')) -
        (T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁)‖ ≤ V * L + K * ρ₀ * ν ^ (N - k) ∧
      ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y₂ ξ'')) -
        (T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁)‖ ≤ L + K' * ρ₀ * ν ^ (N - k) := fun k hk => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y' ξ')))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph (Y₁ ξ)))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁))
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y₂ ξ'')))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph ζ₂))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁))
    have h3 := hclose k hk
    rw [norm_sub_rev] at h3
    exact ⟨by linarith [hdist k hk, back₁ k hk], by linarith [back₂ k hk]⟩
  have hdd : ∀ k ≤ N, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y' ξ')) -
      (T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y₂ ξ''))‖ ≤
        (V + 1) * L + (K + K') * ρ₀ * ν ^ (N - k) := fun k hk => by
    obtain ⟨h1, h2⟩ := hzz k hk
    rw [norm_sub_rev] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y' ξ')))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₁.toStdGraph ζ₁))
      ((T.Fb P.sf)^[k] (T.xf P.sf ℓh₂.toStdGraph (Y₂ ξ'')))
    linarith
  have hKρ : 0 < (K + K') * ρ₀ := by positivity
  have hsum : 2 * (1 + P.sf) * ∑ k ∈ Finset.range (N + 1),
      ((V + 1) * L + (K + K') * ρ₀ * ν ^ (N - k)) +
      |T.back (ℓh₂.phase (Y' ξ')) - T.back (ℓh₂.phase (Y₂ ξ''))| ≤ P.sf / 4 := by
    obtain ⟨b1, b2, -⟩ := hchart P ℓh₂ rfl rfl rfl hT hh₂ _ z1 _ y1
    have b3 := hdd 0 (Nat.zero_le _)
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at b3
    have b4 : (K + K') * ρ₀ * ν ^ N ≤ (K + K') * ρ₀ := mul_le_of_le_one_right hKρ.le (hνp N).2
    have hCf0 : 0 < Cf := by linarith
    rw [inv_mul_le_iff₀ hCf0] at b2
    have b5 : L ≤ (N + 1) * L := le_mul_of_one_le_left hL0.le (by linarith [N.cast_nonneg (α := ℝ)])
    have b6 : (V + 1) * L ≤ (V + 1) * ((N + 1) * L) := mul_le_mul_of_nonneg_left b5 (by linarith)
    have b7 : |T.back (ℓh₂.phase (Y' ξ')) - T.back (ℓh₂.phase (Y₂ ξ''))| ≤
        Cf * (Cf * ((V + 1) * ((N + 1) * L) + (K + K') * ρ₀)) :=
      b1.trans (mul_le_mul_of_nonneg_left (b2.trans
        (mul_le_mul_of_nonneg_left (by linarith) hCf0.le)) hCf0.le)
    have b8 : ∑ k ∈ Finset.range (N + 1), ((V + 1) * L + (K + K') * ρ₀ * ν ^ (N - k)) ≤
        (V + 1) * ((N + 1) * L) + (K + K') * ρ₀ * (1 - ν)⁻¹ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ←
          Finset.mul_sum]
      push_cast
      have := mul_le_mul_of_nonneg_left (sum_geom_le hν.le hν1 N) hKρ.le
      linarith
    have b9 := mul_le_mul_of_nonneg_left b8 (by linarith : 0 ≤ 2 * (1 + P.sf))
    have c1 : S₂ * ((N + 1) * L) + S₁ * ρ₀ = 2 * (1 + P.sf) * ((V + 1) * ((N + 1) * L) +
        (K + K') * ρ₀ * (1 - ν)⁻¹) + Cf * (Cf * ((V + 1) * ((N + 1) * L) + (K + K') * ρ₀)) := by
      rw [hS₁, hS₂]; ring
    linarith
  -- they have the same itinerary, hence they coincide
  have hmeet : Y' ξ' = Y₂ ξ'' := by
    refine hh₂.eq_of_meet hT z1 y1 hN1 (fun k hk => ?_) hdd hsum hpart.abs_le hpart'.abs_le ?_
    · obtain ⟨i, v, hiv⟩ := hfar (N - k) (by omega) (by omega)
      rw [← hr, ← hL, ← hνe, Nat.sub_sub_self hk.le] at hiv
      obtain ⟨h1, h2⟩ := hzz k hk.le
      have h3 : 0 < ρ₀ * ν ^ (N - k) := mul_pos hρ₀ (hνp _).1
      have a1 : V * L ≤ CG * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
      have a2 : L ≤ CG * L := le_mul_of_one_le_left hL0.le hCG1
      have a3 : K * (ρ₀ * ν ^ (N - k)) ≤ CG * (ρ₀ * ν ^ (N - k)) :=
        mul_le_mul_of_nonneg_right (by linarith) h3.le
      have a4 : K' * (ρ₀ * ν ^ (N - k)) ≤ CG * (ρ₀ * ν ^ (N - k)) :=
        mul_le_mul_of_nonneg_right (by linarith) h3.le
      exact ⟨i, v, (hiv _ (hh₂.iterate_mem_sigma hT z1 k) (by linarith)).2.1,
        (hiv _ (hh₂.iterate_mem_sigma hT y1 k) (by linarith)).2.1⟩
    · rw [← z2, ← y2, hpart.pos, hpart'.pos]
  have hpt : T.xf P.sf ℓ'.toStdGraph ξ' = T.xf P.sf ℓ₂.toStdGraph ξ'' := by rw [z2, y2, hmeet]
  have hvel : ℓ'.vel ξ' = ℓ₂.vel ξ'' := congrArg Prod.snd hpt
  obtain rfl : u = u'' := hpart.time_eq hpart' hpt
  rw [hmeet] at z3
  rw [hvel] at he
  rw [z3.unique y3, ← x3.unique hcurv] at hg
  have hMr : M * r ≤ η := (mul_le_mul_of_nonneg_left r1 (by linarith)).trans i4
  refine ⟨ξ'', u, hpart', he.trans hMr, hg.trans (by linarith), he.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) r0.le
  · have h1 := hdist N le_rfl
    rw [← z2, ← x2, hpt, norm_sub_rev] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hL0.le)

end Billiard3D
