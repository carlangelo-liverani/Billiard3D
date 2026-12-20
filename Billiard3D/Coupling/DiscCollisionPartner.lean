module

public import Billiard3D.Coupling.GraphFront
public import Billiard3D.Coupling.OneCollision
public import Billiard3D.Coupling.FlatPairs

/-!
# The partner after one collision: preliminaries (for Paper `lem:one-collision`)

* `Table.IsConst.sigma_shift`: the next collision of the points near `Σ_♭` on the orbits.
* `Uop_section`: the operators `𝐔_u(B)`, `|u| ≤ s_♭/2`, for `B` as in `eq:B-section`.
* `Table.exists_gap_consts`: `reg_gap` and `one_collision`, with constants uniform in the obstacle.
* `Uop_after`, `Table.state_flow0`: two points of the same orbit, after a collision.
* `Table.exists_pair_front`: `graph_front` in terms of the section `Σ_♭`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- For `B` as in `eq:B-section` and `|u| ≤ s/2`: `Id + uB` is invertible, and `𝐔_u(B)` is
symmetric, with `0 ≤ 𝐔_u(B) ≤ 2 s⁻¹`. -/
lemma Uop_section {B : E3 →ₗ[ℝ] E3} {p : E3} {a s u : ℝ} (hp : ‖p‖ = 1) (ha : 0 ≤ a) (hs : 0 < s)
    (hBs : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hBp : B p = 0)
    (hB : ∀ w, ⟪w, p⟫ = 0 → a * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) (hBm : opN B ≤ s⁻¹) (hu : |u| ≤ s / 2) :
    (∀ w, 0 ≤ ⟪w, B w⟫) ∧ IsUnit (1 + u • B) ∧ (∀ v w, ⟪Uop u B v, w⟫ = ⟪v, Uop u B w⟫) ∧
      (∀ w, 0 ≤ ⟪w, Uop u B w⟫) ∧ opN (Uop u B) ≤ 2 * s⁻¹ := by
  have h0 := nonneg_of_perp hp ha hBs hBp hB
  have hm : ∀ w, ‖B w‖ ≤ s⁻¹ * ‖w‖ := fun w =>
    (norm_apply_le_opN B w).trans (mul_le_mul_of_nonneg_right hBm (norm_nonneg _))
  have hu' := abs_le.1 hu
  have hc : ∀ w, 1 / 2 * ‖w‖ ^ 2 ≤ ⟪w, w + u • B w⟫ := fun w => by
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    have h1 : ⟪w, B w⟫ ≤ s⁻¹ * ‖w‖ ^ 2 := by
      have := (real_inner_le_norm w (B w)).trans
        (mul_le_mul_of_nonneg_left (hm w) (norm_nonneg _))
      linarith
    have h2 : |u * ⟪w, B w⟫| ≤ s / 2 * (s⁻¹ * ‖w‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (h0 w)]
      exact mul_le_mul hu h1 (h0 w) (by positivity)
    have h3 : s / 2 * (s⁻¹ * ‖w‖ ^ 2) = 1 / 2 * ‖w‖ ^ 2 := by field_simp
    linarith [(abs_le.1 h2).1]
  have hunit := isUnit_of_coercive (by norm_num) hc
  refine ⟨h0, hunit, Uop_symm hunit hBs, Uop_nonneg_of_le hs (by linarith) h0 hBs hm hunit, ?_⟩
  refine opN_le (by positivity) fun v => ?_
  have := norm_Uop_le_of_coercive (by norm_num) (inv_pos.2 hs).le hm hc v
  rw [show s⁻¹ * (1 / 2 : ℝ)⁻¹ = 2 * s⁻¹ by ring] at this
  exact this

/-- The curvature after a collision, for two points of the same orbit at times that differ by `u`
before it and by `d` after it. -/
lemma Uop_after {B : E3 →ₗ[ℝ] E3} {p n : E3} {κ s d τ u : ℝ} (hB : ∀ w, 0 ≤ ⟪w, B w⟫)
    (hu : IsUnit (1 + u • B)) (hτ : 0 ≤ τ) (hp : ‖p‖ = 1) (hn : ‖n‖ = 1) (hpn : ⟪p, n⟫ < 0)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hsd : 0 ≤ s + d) :
    Uop d (Uop s (thetaOp κ n p (Uop τ B))) =
      Uop (s + d) (thetaOp κ n p (Uop (τ - u) (Uop u B))) := by
  have hτu := isUnit_one_add_smul hτ hB
  rw [(Uop_Uop_sub hu hτu).2]
  have hΘ : ∀ w, 0 ≤ ⟪w, thetaOp κ n p (Uop τ B) w⟫ := fun w => by
    rw [thetaOp_eq_Kop hn hp hpn.ne]
    exact Kop_nonneg hn hpn hκ (Uop_nonneg hτ hτu hB) w
  have := (Uop_Uop_sub (isUnit_one_add_smul hs hΘ) (isUnit_one_add_smul hsd hΘ)).2
  rwa [add_sub_cancel_left] at this

namespace Table

variable {T : Table} {P : Params} {i : Fin T.k} {v : Fin 3 → ℤ}

/-- The next collision of `Φ_u(y)`, `y ∈ Σ_♭`, `|u| ≤ s_♭/2`, is that of `y`. -/
lemma IsConst.sigma_shift {c : TableConst} (hP : T.IsConst c) {y : E3 × E3} (hy : y ∈ T.Sigma c.sf)
    {u : ℝ} (hu : |u| ≤ c.sf / 2) : T.HasCol y ∧ 3 * c.sf ≤ T.tau1 y ∧ T.tau1 y ≤ c.τmax ∧
      T.tau1 (flow0 u y) = T.tau1 y - u ∧ T.F (flow0 u y) = T.F y ∧
      ∀ i z, T.IsCol (flow0 u y) i z (T.tau1 (flow0 u y)) ↔ T.IsCol y i z (T.tau1 y) := by
  have hs := c.sf_pos
  have h4 : c.τmin = 4 * c.sf := by unfold TableConst.sf; ring
  have hu' := abs_le.1 hu
  obtain ⟨w, hw, rfl⟩ := hP.sep.exists_base c.sf_lt_τmin hy
  obtain ⟨h1, h2⟩ := hP.tau1_mem_Icc hw
  have hc := (hP.flight w (M_subset_Omega hw)).1
  have n1 : ¬ T.ColBy w c.sf := hP.sep.not_colBy hw c.sf_lt_τmin
  have n2 : ¬ T.ColBy w (c.sf + u) := hP.sep.not_colBy hw (by linarith)
  have hsu : 0 ≤ c.sf + u := by linarith
  have e1 := tau1_flow0 hs.le n1 hc
  rw [flow0_flow0, tau1_flow0 hsu n2 hc, e1]
  refine ⟨(hasCol_flow0 hs.le n1).2 hc, by linarith, by linarith, by ring, ?_, fun i z => ?_⟩
  · exact (post_flow0 hsu n2 hc).trans (post_flow0 hs.le n1 hc).symm
  · rw [← e1, ← tau1_flow0 hsu n2 hc, isCol_tau1_flow0 hsu n2 hc, isCol_tau1_flow0 hs.le n1 hc]

/-- `𝓕_♭` in terms of the `Hit`. -/
lemma IsConst.Fb_eq_state {c : TableConst} (hP : T.IsConst c) {y : E3 × E3}
    (hy : y ∈ T.Sigma c.sf) (hk : T.IsCol y i v (T.tau1 y)) :
    T.Fb c.sf y = (hit hk).state (T.tau1 y + c.sf) := by
  have hc : T.HasCol y := ⟨_, i, v, hk⟩
  have hM := MPos_subset_M (post_mem_MPos hc (sigma_subset_Omega c.sf_pos.le hy).2.1)
  rw [Fb, F, hP.sep.flow_eq c.sf_lt_τmin hM, post_eq hk]
  simp only [flow0, Hit.state, hit_τ, sub_self, zero_smul, add_zero, add_sub_cancel_left]

/-- The states after the collision of the points of the same orbit. -/
lemma state_flow0 {y : E3 × E3} {u : ℝ} (hk : T.IsCol y i v (T.tau1 y))
    (hk' : T.IsCol (flow0 u y) i v (T.tau1 (flow0 u y)))
    (he : T.tau1 (flow0 u y) = T.tau1 y - u) (t r : ℝ) :
    (hit hk').normal = (hit hk).normal ∧
      (hit hk').state t = flow0 (t - T.tau1 (flow0 u y) - r) ((hit hk).state (T.tau1 y + r)) := by
  have hp : (hit hk').point = (hit hk).point := by
    change y.1 + u • y.2 + T.tau1 (flow0 u y) • y.2 = y.1 + T.tau1 y • y.2
    rw [he]; module
  have hn : (hit hk').normal = (hit hk).normal := by rw [Hit.normal, Hit.normal, hp]
  have ho : (hit hk').pout = (hit hk).pout := by rw [Hit.pout, Hit.pout, hn]; rfl
  refine ⟨hn, Prod.ext ?_ ho⟩
  change (hit hk').point + (t - T.tau1 (flow0 u y)) • (hit hk').pout =
    (hit hk).point + (T.tau1 y + r - T.tau1 y) • (hit hk).pout +
      (t - T.tau1 (flow0 u y) - r) • (hit hk).pout
  rw [hp, ho]; module

/-- `reg_gap` and `one_collision`, for two points with the same position and with the same next
obstacle, with a constant that does not depend on the obstacle. -/
lemma exists_gap_consts (T : Table) (c₀ : TableConst) : ∃ C, 1 ≤ C ∧
    ∀ (i : Fin T.k) (o : E3) (x z : E3 × E3) (h : Hit o (T.radius i) x) (h' : Hit o (T.radius i) z)
      (c : ℝ), x.1 = z.1 → ‖x.2‖ = 1 → ‖z.2‖ = 1 → 3 * c₀.sf ≤ h.τ → h.τ ≤ c₀.τmax →
      h'.τ ≤ c₀.τmax + c₀.sf → 0 < c → c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ →
      let e := ‖x.2 - z.2‖
      |h.τ - h'.τ| ≤ C * (e / c) ∧ ∀ (b γ m H R : ℝ) (B B' : E3 →ₗ[ℝ] E3) (Q : E3 → E3),
        C * e ≤ c ^ 3 → 0 < b → (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) → B x.2 = 0 →
        (∀ w, ⟪w, x.2⟫ = 0 → b * ‖w‖ ^ 2 ≤ ⟪w, B w⟫) → opN B ≤ c₀.sf⁻¹ →
        (∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫) → B' z.2 = 0 → (∀ w, 0 ≤ ⟪w, B' w⟫) →
        opN B' ≤ 2 * c₀.sf⁻¹ → 0 < γ → 0 ≤ H →
        let t := h.τ + c₀.sf
        let g := opN (B - B')
        IsFront Q (h'.state t).1 R m H γ → Q (h'.state t).1 = (h'.state t).2 →
        (fderiv ℝ Q (h'.state t).1 : E3 →ₗ[ℝ] E3) =
          Uop (t - h'.τ) (thetaOp (T.radius i)⁻¹ h'.normal z.2 (Uop h'.τ B')) →
        C * (e / c) < R →
        ‖(h.state t).1 - (h'.state t).1‖ ≤ C * (e / c) ∧
        ‖(h.state t).2 - Q (h.state t).1‖ ≤ (1 + 1 / 2 * c₀.τmin * b)⁻¹ * e +
          C * (g * e + H * (e / c) ^ (1 + γ) + e ^ 2 / c ^ 3) ∧
        opN (Uop c₀.sf (thetaOp (T.radius i)⁻¹ h.normal x.2 (Uop h.τ B)) -
            (fderiv ℝ Q (h.state t).1 : E3 →ₗ[ℝ] E3)) ≤
          (1 + 1 / 2 * c₀.τmin * b)⁻¹ * g + C * (e / c + H * (e / c) ^ γ) := by
  have hs := c₀.sf_pos
  have hTm : 0 ≤ c₀.τmax + c₀.sf := by linarith [c₀.τmax_pos]
  choose G hG hgap using fun i : Fin T.k => reg_gap (E := E3) (T.radius_pos i) hTm
  choose K hK hone using fun i : Fin T.k => one_collision (T.radius_pos i) c₀.τmin_pos hTm
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + ∑ j, (G j + K j) := ⟨_, rfl⟩
  have hGK : ∀ j, 0 ≤ G j + K j := fun j => by linarith [hG j, hK j]
  have hle : ∀ j, G j + K j ≤ C := fun j => by
    have := Finset.single_le_sum (f := fun j => G j + K j) (fun j _ => hGK j) (Finset.mem_univ j)
    rw [hC]; linarith
  refine ⟨C, by rw [hC]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hGK j], ?_⟩
  rintro i o ⟨q, p⟩ ⟨q', p'⟩ h h' c hq hp hp' h3 hτ hτ' hc hk hk' e
  obtain rfl : q = q' := hq
  have he : 0 ≤ e := norm_nonneg _
  have hec : 0 ≤ e / c := by positivity
  have hGC : G i ≤ C := by linarith [hle i, hK i]
  have hKC : K i ≤ C := by linarith [hle i, hG i]
  refine ⟨?_, ?_⟩
  · exact ((hgap i o (q, p) (q, p') h h' c e hp hp' (by linarith) hτ' hc hk hk'
      (by simpa using he) le_rfl).1).trans (mul_le_mul_of_nonneg_right hGC hec)
  intro b γ m H R B B' Q hsm hb hBs hBp hB hBm hB's hB'p hB' hB'm hγ hH t g hQ hQz hQd hR
  have hg : 0 ≤ g := opN_nonneg _
  obtain ⟨r1, r2, r3⟩ := hone i o q p p' h h' c b γ m H R B B' Q hp hp' h3 (by linarith) hτ' hc hk
    hk' ((mul_le_mul_of_nonneg_right hKC he).trans hsm) hb hBs hBp hB hBm hB's hB'p hB' hB'm hγ hH
    hQ hQz hQd ((mul_le_mul_of_nonneg_right hKC hec).trans_lt hR)
  exact ⟨r1.trans (mul_le_mul_of_nonneg_right hKC hec),
    r2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKC (by positivity))),
    r3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKC (by positivity)))⟩

/-- `graph_front` for a pair, in terms of the section `Σ_♭`: the front of `ℓ` near the position of
`Φ_d(y)`, `y` the centre of a disc of `ℓ^♭`. -/
lemma exists_pair_front (T : Table) (c₀ : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C R₀, 1 ≤ C ∧ 0 < R₀ ∧ R₀ ≤ c₀.sf / 4 ∧
    ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c₀ → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
    T.Adm P → T.IsPair P ℓ → ∀ R d : ℝ, 0 < R → R ≤ R₀ → Metric.ball 0 R ⊆ ℓ.D → |d| ≤ P.sf / 4 →
    (∀ ζ ∈ Metric.ball (0 : E2) R,
      ‖T.xf P.sf ℓ.toStdGraph ζ - T.xf P.sf ℓ.toStdGraph 0‖ ≤ C * ‖ζ‖) ∧
    ∃ Q : E3 → E3,
      let y := flow0 d (T.xf P.sf ℓ.toStdGraph 0)
      IsFront Q y.1 (R / C) C C γ ∧ Q y.1 = y.2 ∧
      (fderiv ℝ Q y.1 : E3 →ₗ[ℝ] E3) = Uop d (T.Bf P.sf ℓ.toStdGraph 0) ∧
      ∀ q ∈ Metric.ball y.1 (R / C), ∃ ζ ∈ Metric.ball (0 : E2) R, ∃ u,
        ‖ζ‖ ≤ C * ‖q - y.1‖ ∧ |u - d| ≤ C * ‖q - y.1‖ ∧
        flow0 u (T.xf P.sf ℓ.toStdGraph ζ) = (q, Q q) ∧
        (|u| ≤ P.sf / 2 →
          (fderiv ℝ Q q : E3 →ₗ[ℝ] E3) = Uop u (T.Bf P.sf ℓ.toStdGraph ζ)) := by
  have hs := c₀.sf_pos
  have hτ := c₀.τmax_pos
  obtain ⟨K, hK, hchart⟩ := T.flat_chart c₀ ha hb
  obtain ⟨F, r₀, hF, hr₀, hfront⟩ := graph_front (σ₀ := c₀.sf / 2) (U := c₀.τmax + c₀.sf)
    hb hZ hγ (by linarith) (by linarith)
  refine ⟨F + K * F + K, min r₀ (c₀.sf / (4 * K)), by nlinarith, lt_min hr₀ (by positivity), ?_, ?_⟩
  · refine (min_le_right _ _).trans ?_
    exact div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith)
  obtain ⟨C, hC⟩ : ∃ C, C = F + K * F + K := ⟨_, rfl⟩
  rw [← hC]
  have hKF : 0 ≤ K * F := by positivity
  have hFC : F ≤ C := by linarith
  have hKC : K ≤ C := by linarith
  rintro P ℓ rfl rfl rfl rfl rfl hT h R d hR hR₀ hball hd
  have h0 : (0 : E2) ∈ Metric.ball (0 : E2) R := Metric.mem_ball_self hR
  have hKR : K * R ≤ P.sf / 4 := by
    have := (le_div_iff₀ (by positivity)).1 (hR₀.trans (min_le_right _ _))
    linarith
  have hback : ∀ ζ ∈ Metric.ball (0 : E2) R,
      |T.back (ℓ.phase ζ) - T.back (ℓ.phase 0)| ≤ K * ‖ζ‖ := fun ζ hζ => by
    simpa using (hchart P ℓ rfl rfl rfl hT h ζ (hball hζ) 0 (hball h0)).1
  refine ⟨fun ζ hζ => ?_, ?_⟩
  · have := (hchart P ℓ rfl rfl rfl hT h ζ (hball hζ) 0 (hball h0)).2.2
    rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hKC (norm_nonneg _))
  obtain ⟨β, hβ⟩ : ∃ β, β = T.back (ℓ.phase 0) := ⟨_, rfl⟩
  have hβ1 : P.sf ≤ β := hβ ▸ (h.flat_point hT (hball h0)).1
  have hβ2 : β ≤ P.τmax := hβ ▸ (h.flat_point hT (hball h0)).2.1
  have hd' := abs_le.1 hd
  -- the curvature of the leaf, in terms of that on `Σ_♭`
  have hcurv : ∀ ζ ∈ ℓ.D, ∀ u, |u| ≤ P.sf / 2 →
      Uop (u - (T.back (ℓ.phase ζ) - P.sf)) (ℓ.B ζ : E3 →ₗ[ℝ] E3) =
        Uop u (T.Bf P.sf ℓ.toStdGraph ζ) := fun ζ hζ u hu => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := h.B_section hT hζ
    obtain ⟨s1, s2, -⟩ := Uop_section (ℓ.norm_vel ζ) P.a_pos.le hs b1 b2 b3 b4 hu
    rw [← b5]
    exact (Uop_Uop_sub (isUnit_one_add_smul
      (sub_nonneg.2 (h.flat_point hT hζ).1) s1) s2).2
  have hflow : ∀ ζ u, flow0 u (T.xf P.sf ℓ.toStdGraph ζ) =
      flow0 (u - (T.back (ℓ.phase ζ) - P.sf)) (ℓ.phase ζ) := fun ζ u => by
    rw [xf, piFlat, flow0_flow0]; congr 1; ring
  obtain ⟨Q, q1, q2, q3, q4⟩ := hfront P P.a ℓ.toStdGraph rfl rfl rfl P.a_pos h.std.isGen.graph 0 R
    (β - P.sf / 4) (d - (β - P.sf)) hR (hR₀.trans (min_le_left _ _)) hball (by linarith)
    (fun ζ hζ w => by
      have k1 := (h.flat_point hT (hball hζ)).2.2.2 w
      have k2 := (abs_le.1 (hback ζ hζ)).1
      have k3 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hζ).le (by linarith : 0 ≤ K)
      refine k1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) ?_) (norm_nonneg _))
      rw [hβ]; linarith)
    (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
  have ey : flow0 d (T.xf P.sf ℓ.toStdGraph 0) =
      (ℓ.pos 0 + (d - (β - P.sf)) • ℓ.vel 0, ℓ.vel 0) := by rw [hflow, ← hβ]; rfl
  have hsub : R / C ≤ R / F := div_le_div_of_nonneg_left hR.le (by linarith) hFC
  refine ⟨Q, ?_⟩
  simp only [ey]
  have hCF : ∀ x : E3, F * ‖x‖ ≤ C * ‖x‖ := fun x =>
    mul_le_mul_of_nonneg_right hFC (norm_nonneg _)
  refine ⟨?_, q2, ?_, fun q hq => ?_⟩
  · have hb := Metric.ball_subset_ball (x := ℓ.pos 0 + (d - (β - P.sf)) • ℓ.vel 0) hsub
    exact
      { norm_eq := fun q hq => q1.norm_eq q (hb hq)
        diff := fun q hq => q1.diff q (hb hq)
        symm := fun q hq => q1.symm q (hb hq)
        nonneg := fun q hq => q1.nonneg q (hb hq)
        norm_le := fun q hq => (q1.norm_le q (hb hq)).trans hFC
        holder := fun q hq q' hq' => (q1.holder q (hb hq) q' (hb hq')).trans
          (mul_le_mul_of_nonneg_right hFC (by positivity)) }
  · rw [q3, hβ]
    exact hcurv 0 (hball h0) d (by linarith)
  · obtain ⟨ζ, hζ, u, m1, m2, m3, m4⟩ := q4 q (Metric.ball_subset_ball hsub hq)
    rw [sub_zero] at m1
    refine ⟨ζ, hζ, u + (T.back (ℓ.phase ζ) - P.sf), m1.trans (hCF _), ?_, ?_, fun hu => ?_⟩
    · have k1 := (hback ζ hζ).trans (mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ K))
      rw [← hβ] at k1
      have k2 := abs_add_le (u - (d - (β - P.sf))) (T.back (ℓ.phase ζ) - β)
      rw [show u + (T.back (ℓ.phase ζ) - P.sf) - d =
        u - (d - (β - P.sf)) + (T.back (ℓ.phase ζ) - β) by ring]
      refine k2.trans ((add_le_add m2 k1).trans ?_)
      rw [hC]
      nlinarith [norm_nonneg (q - (ℓ.pos 0 + (d - (β - P.sf)) • ℓ.vel 0))]
    · rw [hflow, add_sub_cancel_right]; exact m3
    · rw [← hcurv ζ (hball hζ) _ hu, add_sub_cancel_right]; exact m4

end Table

end Billiard3D
