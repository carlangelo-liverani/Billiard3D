module

public import Billiard3D.Coupling.Coupling
public import Billiard3D.Persistence.UpdateCore
public import Billiard3D.Coupling.PartnerMap

/-!
# Uniqueness of the partner after a collision, and injectivity of the partner map (Paper `lem:update`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

/-- The hit of the point `Φ_u x`, before the collision. -/
def Hit.shift {o : E3} {r : ℝ} {x : E3 × E3} (h : Hit o r x) {u : ℝ} (hu : u ≤ h.τ) :
    Hit o r (flow0 u x) where
  τ := h.τ - u
  τ_nonneg := sub_nonneg.2 hu
  on_sphere := by
    have : (flow0 u x).1 + (h.τ - u) • (flow0 u x).2 = x.1 + h.τ • x.2 := by
      simp only [flow0]; module
    rw [this]; exact h.on_sphere
  incoming := by
    have : (flow0 u x).1 + (h.τ - u) • (flow0 u x).2 = x.1 + h.τ • x.2 := by
      simp only [flow0]; module
    rw [this]; exact h.incoming

lemma Hit.shift_pout {o : E3} {r : ℝ} {x : E3 × E3} (h : Hit o r x) {u : ℝ} (hu : u ≤ h.τ) :
    (h.shift hu).pout = h.pout := by
  have e : (h.shift hu).point = h.point := by
    change (x.1 + u • x.2) + (h.τ - u) • x.2 = x.1 + h.τ • x.2; module
  unfold Hit.pout Hit.normal
  rw [e]; rfl

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair}

/-- Points of two obstacles at distance less than `τmin` are on the same obstacle. -/
lemma SepBound.same_obs {τm : ℝ} (hg : T.SepBound τm) {y y' : E3} {i j : Fin T.k}
    {v w : Fin 3 → ℤ} (h : ‖y - T.ctr i v‖ = T.radius i) (h' : ‖y' - T.ctr j w‖ = T.radius j)
    (hd : ‖y - y'‖ < τm) : (i, v) = (j, w) := by
  by_contra hne
  have h1 := hg.far h hne
  have h2 := norm_sub_le_norm_sub_add_norm_sub y y' (T.ctr j w)
  linarith

/-- The image under `𝓕_♭` of a point of `ℓ^♭`, in terms of its collision. -/
lemma IsPair.fb_point (hT : T.Adm P) (h : T.IsPair P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D) :
    ∃ i v, ∃ hc : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)),
      3 * P.sf ≤ (hit hc).τ ∧ (hit hc).τ ≤ P.τmax ∧ T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) =
        ((hit hc).point + P.sf • (hit hc).pout, (hit hc).pout) := by
  have hs := P.sf_pos
  have hsm := P.sf_lt_τmin
  have hsig := (h.flat_point hT hξ).2.2.1
  have hΩ := sigma_subset_Omega hs.le hsig
  obtain ⟨hcol, hle⟩ := hT.const.flight _ hΩ
  obtain ⟨i, v, hc⟩ := isCol_tau1 hcol
  refine ⟨i, v, hc, (h.flat_next hT hξ).2.2.1, hle, ?_⟩
  have hM := MPos_subset_M (post_mem_MPos hcol (ℓ.norm_vel ξ))
  unfold Fb F
  rw [hT.const.sep.flow_eq hsm hM, post_eq hc]
  simp only [flow0, Hit.state, hit_τ, sub_self, zero_smul, add_zero]

lemma IsPair.fm_nonneg (hT : T.Adm P) (h : T.IsPair P ℓ) {ξ ζ : E2} (hξ : ξ ∈ ℓ.D)
    (hζ : ζ ∈ ℓ.D) : 0 ≤ fm (T.xf P.sf ℓ.toStdGraph ξ) (T.xf P.sf ℓ.toStdGraph ζ) :=
  (mul_nonneg P.sf_pos.le (sq_nonneg _)).trans (h.flat_cone hT hξ hζ)

/-- The momentum determines the point of a pair. -/
lemma IsPair.eq_of_vel (h : T.IsPair P ℓ) {ξ ζ : E2} (hξ : ξ ∈ ℓ.D) (hζ : ζ ∈ ℓ.D)
    (he : ℓ.vel ξ = ℓ.vel ζ) : ξ = ζ := by
  have k := (h.std.isGen.graph.C2bound P.a_pos hξ hζ).1.1
  have hK := StdGraph.two_le_Cab P.a P.b
  rw [he, sub_self, norm_zero, inv_mul_le_iff₀ (by linarith), mul_zero] at k
  exact sub_eq_zero.1 (norm_le_zero_iff.1 k)

/-- The partner after the collision is unique. -/
theorem partner₁_unique (hT : T.Adm P) (h : T.IsPair P ℓ') {y : E3 × E3} {w w' : E2} {u u' : ℝ}
    (p : T.IsPartner₁ P.sf ℓ'.toStdGraph y w u) (p' : T.IsPartner₁ P.sf ℓ'.toStdGraph y w' u') :
    w = w' := by
  have hs := P.sf_pos
  have hsτ : P.τmin = 4 * P.sf := by unfold TableConst.sf; ring
  obtain ⟨i, v, hc, -, -, e⟩ := h.fb_point hT p.mem
  obtain ⟨j, z, hc', -, -, e'⟩ := h.fb_point hT p'.mem
  have n1 := (hit hc).norm_pout (T.radius_pos i) (ℓ'.norm_vel w)
  have n2 := (hit hc').norm_pout (T.radius_pos j) (ℓ'.norm_vel w')
  have hu := abs_le.1 p.abs_le
  have hu' := abs_le.1 p'.abs_le
  have e1 : (hit hc).point + (P.sf + u) • (hit hc).pout =
      (hit hc').point + (P.sf + u') • (hit hc').pout := by
    have := p.pos.trans p'.pos.symm
    rw [e, e'] at this
    simp only [flow0] at this
    rw [add_smul, add_smul, ← add_assoc, ← add_assoc]; exact this
  have hd : ‖(hit hc).point - (hit hc').point‖ < P.τmin := by
    have : (hit hc).point - (hit hc').point =
        (P.sf + u') • (hit hc').pout - (P.sf + u) • (hit hc).pout := by
      rw [sub_eq_sub_iff_add_eq_add, e1]; abel
    rw [this]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, n1, n2, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (hT.const.sep.same_obs (hit hc).on_sphere (hit hc').on_sphere hd)
  exact h.eq_of_vel p.mem p'.mem ((hit hc).eq_of_meet (T.radius_pos i) (hit hc') (ℓ'.norm_vel w)
    (ℓ'.norm_vel w') (h.fm_nonneg hT p.mem p'.mem) (by linarith) e1)

/-- The partner map after the collision is injective on the points with `cos φ ≥ k`, if the partner
is at distance at most `d`, before the collision, with `K d < k²`. -/
theorem partner₁_injective (T : Table) (c : TableConst) : ∃ K, 1 ≤ K ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ ξ₁ ∈ ℓ.D, ∀ ξ₂ ∈ ℓ.D, ∀ (w : E2) (u₁ u₂ v₁ v₂ k d : ℝ),
      T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ₁)) w u₁ →
      T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ₂)) w u₂ → 0 < k →
      (∃ i v, T.IsCol (T.xf P.sf ℓ.toStdGraph ξ₁) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ₁)) ∧
        k ≤ T.cosN (T.xf P.sf ℓ.toStdGraph ξ₁) i v) →
      (∃ i v, T.IsCol (T.xf P.sf ℓ.toStdGraph ξ₂) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ₂)) ∧
        k ≤ T.cosN (T.xf P.sf ℓ.toStdGraph ξ₂) i v) →
      |v₁| ≤ P.sf → |v₂| ≤ P.sf →
      ‖T.xf P.sf ℓ.toStdGraph ξ₁ - flow0 v₁ (T.xf P.sf ℓ'.toStdGraph w)‖ ≤ d →
      ‖T.xf P.sf ℓ.toStdGraph ξ₂ - flow0 v₂ (T.xf P.sf ℓ'.toStdGraph w)‖ ≤ d →
      K * d < k ^ 2 → ξ₁ = ξ₂ := by
  have hτ0 := c.τmax_pos
  choose G hG hgap using fun i : Fin T.k =>
    pout_gap (T.radius_pos i) (by positivity : 0 ≤ 2 * c.τmax)
  have hG0 : ∀ i, 0 ≤ G i := fun i => zero_le_one.trans (hG i)
  refine ⟨1 + 2 * ∑ i, G i, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hG0 i],
    ?_⟩
  rintro P ℓ ℓ' rfl hT h h' ξ₁ hξ₁ ξ₂ hξ₂ w u₁ u₂ v₁ v₂ k d p₁ p₂ hk c₁ c₂ hv₁ hv₂ hd₁ hd₂ hKd
  have hs := P.sf_pos
  have hsτ : P.τmin = 4 * P.sf := by unfold TableConst.sf; ring
  have hττ := P.τmin_le
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd₁
  -- the collision of the partner
  obtain ⟨i, z, hw, w1, w2, ew⟩ := h'.fb_point hT p₁.mem
  have nw := (hit hw).norm_pout (T.radius_pos i) (ℓ'.norm_vel w)
  -- each of the two points collides with the same obstacle
  have key : ∀ ξ ∈ ℓ.D, ∀ u v, T.IsPartner₁ P.sf ℓ'.toStdGraph
      (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)) w u →
      (∃ i v, T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        k ≤ T.cosN (T.xf P.sf ℓ.toStdGraph ξ) i v) → |v| ≤ P.sf →
      ‖T.xf P.sf ℓ.toStdGraph ξ - flow0 v (T.xf P.sf ℓ'.toStdGraph w)‖ ≤ d →
      ∃ hc : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)),
        (hit hc).point + P.sf • (hit hc).pout =
          (hit hw).point + (P.sf + u) • (hit hw).pout ∧
        2 * (G i * (d / k)) < -⟪ℓ.vel ξ, (hit hc).normal⟫ ∧
        ‖(hit hc).pout - (hit hw).pout‖ ≤ G i * (d / k) := by
    intro ξ hξ u v p hcos hv hd
    obtain ⟨j, z', hc, -, t2, e⟩ := h.fb_point hT hξ
    have n1 := (hit hc).norm_pout (T.radius_pos j) (ℓ.norm_vel ξ)
    have hu := abs_le.1 p.abs_le
    have e1 : (hit hc).point + P.sf • (hit hc).pout =
        (hit hw).point + (P.sf + u) • (hit hw).pout := by
      have := p.pos
      rw [e, ew] at this
      simp only [flow0] at this
      rw [add_smul, ← add_assoc]; exact this.symm
    have hdist : ‖(hit hc).point - (hit hw).point‖ < P.τmin := by
      have : (hit hc).point - (hit hw).point =
          (P.sf + u) • (hit hw).pout - P.sf • (hit hc).pout := by
        rw [sub_eq_sub_iff_add_eq_add, e1]; abel
      rw [this]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, n1, nw, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_pos hs]
      linarith
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      (hT.const.sep.same_obs (hit hc).on_sphere (hit hw).on_sphere hdist)
    obtain ⟨j', z'', hc', hk'⟩ := hcos
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (isCol_obstacle_unique hc hc')
    have hk1 : k ≤ -⟪ℓ.vel ξ, (hit hc).normal⟫ := hk'
    have hGi : 2 * G j * d < k ^ 2 := by
      have := Finset.single_le_sum (f := G) (fun i _ => hG0 i) (Finset.mem_univ j)
      nlinarith [mul_le_mul_of_nonneg_right this hd0]
    have hv' := abs_le.1 hv
    have hle : v ≤ (hit hw).τ := by linarith
    have g := hgap j _ _ _ (hit hc) ((hit hw).shift hle) k d (ℓ.norm_vel ξ) (ℓ'.norm_vel w)
      (by linarith) (by change (hit hw).τ - v ≤ _; linarith) hk hk1 hd
      (by nlinarith [mul_nonneg (hG0 j) hd0])
    rw [Hit.shift_pout] at g
    refine ⟨hc, e1, lt_of_lt_of_le ?_ hk1, g⟩
    have : 2 * (G j * (d / k)) = 2 * G j * d / k := by ring
    rw [this, div_lt_iff₀ hk, ← sq]; exact hGi
  obtain ⟨a, a1, a2, a3⟩ := key ξ₁ hξ₁ u₁ v₁ p₁ c₁ hv₁ hd₁
  obtain ⟨b, b1, b2, b3⟩ := key ξ₂ hξ₂ u₂ v₂ p₂ c₂ hv₂ hd₂
  refine h.eq_of_vel hξ₁ hξ₂ ((hit a).eq_of_line (T.radius_pos i) (hit b) (ℓ.norm_vel ξ₁)
    (ℓ.norm_vel ξ₂) (h.fm_nonneg hT hξ₁ hξ₂) hs (v := u₂ - u₁) nw ?_ a3 b3 a2 b2)
  rw [a1, b1]; module

end Table

end Billiard3D
