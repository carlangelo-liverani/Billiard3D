module

public import Billiard3D.Coupling.DiscCollisionPartner
public import Billiard3D.Coupling.DiscCollisionCore

/-!
# A disc of a pair through one collision, and Paper `lem:one-collision` for pairs
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- A disc `B(ξ₀,R)` of a pair `ℓ`, whose points have their next collision with the same obstacle
and no tangential contact before it, is carried by the steps through this collision: there is a pair
`ℓ₁`, a descendant of `ℓ`, whose domain is the disc `B(0,R)`, centred at the image of `ξ₀`. The
inverse `Y` contracts by `νe a`. -/
theorem disc_collision {T : Table} {P : Params} (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPair P ℓ)
    {ξ₀ : E2} {R : ℝ} (hR : 0 < R) (hRδ : R ≤ P.δ / 4) (hball : Metric.ball ξ₀ R ⊆ ℓ.D)
    {i : Fin T.k} {z : Fin 3 → ℤ}
    (hcol : ∀ ξ ∈ Metric.ball ξ₀ R, T.NoTang (T.xf P.sf ℓ.toStdGraph ξ) ∧
      T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ))) :
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (s : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 R ∧ Y 0 = ξ₀ ∧
      T.Descends P ℓ s ℓ₁ ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball ξ₀ R ∧ ℓ₁.phase ζ = T.flow s (ℓ.phase (Y ζ)) ∧
        T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ)) ∧
        ∀ hk : T.IsCol (T.xf P.sf ℓ.toStdGraph (Y ζ)) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph (Y ζ))),
          T.Bf P.sf ℓ₁.toStdGraph ζ = Bnext P.sf hk (T.Bf P.sf ℓ.toStdGraph (Y ζ))) ∧
      ∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  have hτ := P.τmin_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (T.tau1 (ℓ.phase ξ₀) / (P.τmin / 4))
  obtain ⟨ℓ₁, Y, s, h1, h2, h3, -, h4, h5, h6⟩ :=
    IsPair.disc_iterate hT hR hRδ n ℓ ξ₀ h hball hcol ((div_le_iff₀ (by linarith)).1 hn)
  exact ⟨ℓ₁, Y, s, h1, h2, h3, h4, h5, h6⟩

end Table

/-- **Paper `lem:one-collision`** Let `x ∈ Σ_♭`, with a curvature `B` as in `eq:B-section`, have the
partner `x' = π_♭(𝔾'(ξ'))` in the pair `ℓ'`, and let `z = Φ_u x'` be the point with the position of
`x`. Assume that `x`, `z` and the points of the disc `B(ξ',R)` of `ℓ'` have their next collision
with the same obstacle, with `cos φ ≥ c` at `x` and `z`, that the points of the disc have no
tangential contact before it, and that `C 𝔢 ≤ c³`, `C 𝔢/c < R` (the distance from the boundary).
Then `𝓕_♭ x` has a partner in a descendant `ℓ''` of `ℓ'`, one collision later, at distance at most
`C 𝔢/c` from `𝓕_♭ x'` and at distance at least `R - C 𝔢/c` from the boundary of `ℓ''` in the chart,
and the gaps `𝔢₁, 𝔥₁` at `𝓕_♭ x` satisfy the bounds of the paper. -/
theorem one_collision_pairs (T : Table) (c₀ : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C R₀, 1 ≤ C ∧ 0 < R₀ ∧
    ∀ (P : Params) (ℓ' : StdPair), P.toTableConst = c₀ → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
    T.Adm P → T.IsPair P ℓ' →
    ∀ (x : E3 × E3) (B : E3 →ₗ[ℝ] E3) (ξ' : E2) (u c R : ℝ) (i : Fin T.k) (v : Fin 3 → ℤ)
      (hk : T.IsCol x i v (T.tau1 x))
      (hk' : T.IsCol (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) i v
        (T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')))),
      x ∈ T.Sigma P.sf → (∀ w w', ⟪B w, w'⟫ = ⟪w, B w'⟫) → B x.2 = 0 →
      (∀ w, ⟪w, x.2⟫ = 0 → P.a * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ P.sf⁻¹ →
      T.IsPartner P.sf ℓ'.toStdGraph x ξ' u → 0 < c →
      c ≤ -⟪x.2, (Table.hit hk).normal⟫ → c ≤ -⟪ℓ'.vel ξ', (Table.hit hk').normal⟫ →
      let e := ‖x.2 - ℓ'.vel ξ'‖
      let g := opN (B - Uop u (T.Bf P.sf ℓ'.toStdGraph ξ'))
      C * e ≤ c ^ 3 → C * (e / c) < R → R ≤ R₀ → R ≤ P.δ / 4 → Metric.ball ξ' R ⊆ ℓ'.D →
      (∀ ζ ∈ Metric.ball ξ' R, T.NoTang (T.xf P.sf ℓ'.toStdGraph ζ) ∧
        T.IsCol (T.xf P.sf ℓ'.toStdGraph ζ) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ζ))) →
      ∃ (ℓ'' : StdPair) (ζ : E2) (u₁ : ℝ), T.IsPair P ℓ'' ∧ T.IsAncestor P 1 ℓ' ℓ'' ∧
        Metric.ball ζ (R - C * (e / c)) ⊆ ℓ''.D ∧
        T.IsPartner P.sf ℓ''.toStdGraph (T.Fb P.sf x) ζ u₁ ∧ |u₁| ≤ C * (e / c) ∧
        ‖T.xf P.sf ℓ''.toStdGraph ζ - T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph ξ')‖ ≤ C * (e / c) ∧
        ‖(T.Fb P.sf x).2 - ℓ''.vel ζ‖ ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e +
          C * (g * e + (e / c) ^ (1 + γ) + e ^ 2 / c ^ 3) ∧
        opN (Table.Bnext P.sf hk B - Uop u₁ (T.Bf P.sf ℓ''.toStdGraph ζ)) ≤
          (1 + 1 / 2 * P.τmin * P.a)⁻¹ * g + C * (e / c + (e / c) ^ γ) := by
  obtain ⟨S, hS, hgap⟩ := T.exists_gap_consts c₀
  obtain ⟨F, R₀, hF, hR₀, hRs, hfront⟩ := T.exists_pair_front c₀ ha hb hZ hγ
  have p1 : 0 ≤ F * S := by positivity
  have p2 : 0 ≤ F * (F * S) := by positivity
  have p3 : S ≤ F * S := le_mul_of_one_le_left (by linarith) hF
  refine ⟨S + F * S + F * (F * S), R₀, by linarith, hR₀, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = S + F * S + F * (F * S) := ⟨_, rfl⟩
  rw [← hC]
  rintro P ℓ' rfl rfl rfl rfl rfl hT h x B ξ' u c R i v hk hk' hx hBs hBp hB hBm hpart hc hcx hcz
    e g hsm hR hRR₀ hRδ hball hcol
  have hs := P.sf_pos
  have he : 0 ≤ e := norm_nonneg _
  have hg : 0 ≤ g := opN_nonneg _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = e / c := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε] at hR ⊢
  have hle : ∀ {K : ℝ}, K ≤ C → K * ε ≤ C * ε := fun k => mul_le_mul_of_nonneg_right k hε0
  have hRpos : 0 < R := lt_of_le_of_lt (mul_nonneg (by linarith) hε0) hR
  have hξ' := Metric.mem_ball_self (x := ξ') hRpos
  have h0 : (0 : E2) ∈ Metric.ball (0 : E2) R := Metric.mem_ball_self hRpos
  -- the pair after the collision
  obtain ⟨ℓ₁, Y, s, h₁, hD, hY, hdesc, hp, -⟩ := Table.disc_collision hT h hRpos hRδ hball hcol
  obtain ⟨-, -, y1, y2⟩ := hp 0 (hD ▸ h0)
  rw [hY] at y1 y2
  have hk0 := (hcol ξ' hξ').2
  -- the two collisions
  have hy := (h.flat_point hT (hball hξ')).2.2.1
  obtain ⟨-, a1, a2, a3, -, -⟩ := hT.const.sigma_shift hy hpart.abs_le
  obtain ⟨-, b1, b2, -⟩ := hT.const.sigma_shift (u := 0) hx (by rw [abs_zero]; linarith)
  have hu := abs_le.1 hpart.abs_le
  have hx1 : ‖x.2‖ = 1 := (Table.sigma_subset_Omega hs.le hx).2.1
  obtain ⟨g1, g2⟩ := hgap i _ x _ (Table.hit hk) (Table.hit hk') c hpart.pos.symm hx1
    (ℓ'.norm_vel ξ') b1 b2 (by rw [Table.hit_τ, a3]; linarith) hc hcx hcz
  obtain ⟨d, hd⟩ : ∃ d, d = T.tau1 x - T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) := ⟨_, rfl⟩
  change |T.tau1 x - T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ'))| ≤ S * (e / c) at g1
  rw [← hd, ← hε] at g1
  have hdR : |d| ≤ P.sf / 4 := by linarith [hle (K := S) (by linarith)]
  have hd' := abs_le.1 hdR
  obtain ⟨n1, n2⟩ := Table.state_flow0 hk0 hk' a3 (T.tau1 x + P.sf) P.sf
  rw [← hT.const.Fb_eq_state hy hk0, ← y1, show T.tau1 x + P.sf -
    T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) - P.sf = d by rw [hd]; ring] at n2
  -- the front after the collision
  obtain ⟨f1, Q, q1, q2, q3, q4⟩ :=
    hfront P ℓ₁ rfl rfl rfl rfl rfl hT h₁ R d hRpos hRR₀ hD.ge hdR
  rw [← n2] at q1 q2 q3 q4
  obtain ⟨c1, c2, c3, c4, -⟩ := h.B_section hT (hball hξ')
  obtain ⟨s1, s2, s3, s4, s5⟩ := Uop_section (ℓ'.norm_vel ξ') P.a_pos.le hs c1 c2 c3 c4 hpart.abs_le
  have hcurv := Uop_after (κ := (T.radius i)⁻¹) (s := P.sf) (d := d) s1 s2
    (T.tau1_nonneg (T.xf P.sf ℓ'.toStdGraph ξ')) (ℓ'.norm_vel ξ')
    ((Table.hit hk').norm_normal (T.radius_pos i)) (by linarith)
    (inv_pos.2 (T.radius_pos i)).le hs.le (by linarith)
  have hSF : S * (e / c) < R / F := by
    rw [← hε, lt_div_iff₀ (by linarith)]
    linarith [hle (K := F * S) (by linarith)]
  have q3' : (fderiv ℝ Q ((Table.hit hk').state (T.tau1 x + P.sf)).1 : E3 →ₗ[ℝ] E3) =
      Uop (T.tau1 x + P.sf - T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')))
        (thetaOp (T.radius i)⁻¹ (Table.hit hk').normal (ℓ'.vel ξ')
          (Uop (T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')))
            (Uop u (T.Bf P.sf ℓ'.toStdGraph ξ')))) := by
    rw [q3, y2 hk0, Table.Bnext, ← n1]
    refine hcurv.trans ?_
    rw [← a3, show P.sf + d = T.tau1 x + P.sf -
      T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) by rw [hd]; ring]
  obtain ⟨r1, r2, r3⟩ := g2 P.a P.γ F F (R / F) B (Uop u (T.Bf P.sf ℓ'.toStdGraph ξ')) Q
    ((mul_le_mul_of_nonneg_right (by linarith) he).trans hsm) P.a_pos hBs hBp hB hBm s3
    (Uop_apply_of_eq_zero c2) s4 s5 hγ (by linarith) q1 q2 q3' hSF
  change ‖((Table.hit hk).state (T.tau1 x + P.sf)).1 -
    ((Table.hit hk').state (T.tau1 x + P.sf)).1‖ ≤ S * (e / c) at r1
  change ‖((Table.hit hk).state (T.tau1 x + P.sf)).2 -
    Q ((Table.hit hk).state (T.tau1 x + P.sf)).1‖ ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e +
      S * (g * e + F * (e / c) ^ (1 + P.γ) + e ^ 2 / c ^ 3) at r2
  change opN (Table.Bnext P.sf hk B -
    (fderiv ℝ Q ((Table.hit hk).state (T.tau1 x + P.sf)).1 : E3 →ₗ[ℝ] E3)) ≤
      (1 + 1 / 2 * P.τmin * P.a)⁻¹ * g + S * (e / c + F * (e / c) ^ P.γ) at r3
  rw [← hT.const.Fb_eq_state hx hk] at r1 r2 r3
  -- the partner
  obtain ⟨ζ, hζ, u₁, m1, m2, m3, m4⟩ := q4 _ (mem_ball_iff_norm.2 (r1.trans_lt hSF))
  rw [← hε] at r1 r2 r3
  have hFr := mul_le_mul_of_nonneg_left r1 (by linarith : 0 ≤ F)
  have m1' : ‖ζ‖ ≤ F * S * ε := by linarith
  have hu₁ : |u₁| ≤ C * ε := by
    have := abs_add_le (u₁ - d) d
    rw [sub_add_cancel] at this
    have := hle (K := F * S + S) (by linarith)
    linarith
  have hu₁' : |u₁| ≤ P.sf / 2 := by linarith
  have hvel : ℓ₁.vel ζ = Q (T.Fb P.sf x).1 := congrArg Prod.snd m3
  have hSC : S * F ≤ C := by linarith [mul_comm S F]
  have hmono : ∀ {A X W : ℝ}, 0 ≤ A → 0 ≤ X → 0 ≤ W → S * (A + F * X + W) ≤ C * (A + X + W) :=
    fun {A X W} hA hX hW => by
      have k1 := mul_le_mul_of_nonneg_right (by linarith : S ≤ C) (add_nonneg hA hW)
      have k2 := mul_le_mul_of_nonneg_right hSC hX
      linarith
  refine ⟨ℓ₁, ζ, u₁, h₁, ⟨s, hdesc, fun η hη => ?_⟩, ?_, ⟨hD ▸ hζ, hu₁', (Prod.ext_iff.1 m3).1⟩,
    hu₁, ?_, ?_, ?_⟩
  · obtain ⟨j1, j2, j3, -⟩ := hp η hη
    exact ⟨Y η, hball j1, j2, j3⟩
  · rw [hD]
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hle (K := F * S) (by linarith)]
  · rw [← y1]
    refine (f1 ζ hζ).trans ((mul_le_mul_of_nonneg_left m1' (by linarith)).trans ?_)
    linarith [hle (K := F * (F * S)) (by linarith)]
  · rw [hvel]
    refine r2.trans (add_le_add le_rfl (hmono (by positivity) (by positivity) (by positivity)))
  · rw [← m4 hu₁']
    refine r3.trans (add_le_add le_rfl ?_)
    simpa using hmono (W := 0) hε0 (by positivity : 0 ≤ ε ^ P.γ) le_rfl

end Billiard3D
