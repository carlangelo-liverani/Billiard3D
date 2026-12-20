module

public import Billiard3D.Persistence.BackGradient
public import Billiard3D.Persistence.CouplesStep

/-!
# The angle at the last collision, for the couples of the next level (for Paper `prop:persistence`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

lemma LastCos.mono {c c' : ℝ} {ℓ : StdPair} {ξ : E2} (h : T.LastCos c ℓ ξ) (hc : c' ≤ c) :
    T.LastCos c' ℓ ξ := fun i z hi =>
  (mul_le_mul_of_nonneg_right hc (T.radius_pos i).le).trans (h i z hi)

/-- At the points with `q > 0` the cosine of the angle at the last collision is at least `c`. -/
def Couples.Cos (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (c : ℝ) : Prop :=
  ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.q i j ξ → T.LastCos c (𝒢.pair i) ξ

/-- The last collision of `𝓕_♭ x` is the first collision of `x`. -/
lemma lastCos_of_next (hT : T.Adm P) {ℓ : StdPair} {w : E2} {x : E3 × E3} (hx : ‖x.2‖ = 1)
    (hw : T.xf P.sf ℓ.toStdGraph w = T.Fb P.sf x) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hc : T.IsCol x i z (T.tau1 x)) {c : ℝ} (hcos : c ≤ T.cosN x i z) : T.LastCos c ℓ w := by
  have hcol : T.HasCol x := ⟨_, i, z, hc⟩
  have hM : T.F x ∈ T.M := MPos_subset_M (post_mem_MPos hcol hx)
  have e1 : T.lastCol ℓ w = T.F x := by
    have h1 : flow0 (-P.sf) (T.xf P.sf ℓ.toStdGraph w) = T.lastCol ℓ w := by
      change flow0 (-P.sf) (flow0 (P.sf - T.back (ℓ.phase w)) (ℓ.phase w)) = _
      rw [flow0_flow0, lastCol]
      congr 1; ring
    rw [← h1, hw, Fb, hT.const.sep.flow_eq P.sf_lt_τmin hM, flow0_flow0, add_neg_cancel,
      flow0_zero']
  have e2 : ℓ.vel w = (T.F x).2 := by rw [← e1]; rfl
  intro j v hj
  rw [e1] at hj ⊢
  rw [e2]
  have e3 : (T.F x).1 = x.1 + T.tau1 x • x.2 := post_fst hcol
  rw [e3] at hj ⊢
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.obstacle_unique hj hc.2.1)
  have hr := T.radius_pos j
  obtain ⟨y, hy⟩ : ∃ y, y = x.1 + T.tau1 x • x.2 - T.ctr j v := ⟨_, rfl⟩
  have hyn : ‖y‖ = T.radius j := by rw [hy]; exact hc.2.1
  have k : ⟪(T.F x).2, y⟫ = -⟪x.2, y⟫ := by
    rw [F, post_eq hc]
    simp only [Hit.state, Hit.pout, Hit.normal, Hit.point, hit_τ, ← hy, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hyn]
    field_simp; ring
  rw [← hy, k]
  rw [cosN, ← hy, real_inner_smul_right, ← mul_neg, inv_mul_eq_div, le_div_iff₀ hr] at hcos
  exact hcos

lemma hat_col (_hT : T.Adm P) (he : 0 < e) (hC : 0 ≤ C) (K : T.Couples P 𝒢 𝒢' e h H Hp M M')
    (i : 𝒢.ι) (j : 𝒢'.ι) {ξ : E2} (hξ : ξ ∈ (𝒢.pair i).D) (h0 : 0 < K.hat C i j ξ) :
    ∃ a v, T.IsCol (T.xf P.sf (𝒢.pair i).toStdGraph ξ) a v
      (T.tau1 (T.xf P.sf (𝒢.pair i).toStdGraph ξ)) ∧
      e ^ P.bet ≤ T.cosN (T.xf P.sf (𝒢.pair i).toStdGraph ξ) a v := by
  have k := (Part.of_update_pos (K.part i j) hC he hξ h0).1
  obtain ⟨a, v, h1, h2, -⟩ := k.col
  exact ⟨a, v, h1, h2⟩

namespace Step

variable {S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h H Hp M M' C C₀} {U : 𝒢₁.ι} {U' : 𝒢₁'.ι} {w : E2}

/-- The collisions of the points with a good partner are not grazing. -/
lemma Good.lastCos (hw : w ∈ (𝒢₁.pair U).D) (hg : S.Good U U' w) :
    T.LastCos (e ^ P.bet) (𝒢₁.pair U) w := by
  obtain ⟨i, v, h1, h2⟩ := hat_col S.adm S.e_pos (by linarith [S.C_ge]) S.K _ _ (S.gen.mem hw) hg.1
  obtain ⟨x, hx⟩ : ∃ x, x = T.xf P.sf (𝒢.pair (S.π U)).toStdGraph (S.Y U w) := ⟨_, rfl⟩
  have hx1 : ‖x.2‖ = 1 := by rw [hx]; exact (𝒢.pair (S.π U)).norm_vel (S.Y U w)
  have hx2 : T.xf P.sf (𝒢₁.pair U).toStdGraph w = T.Fb P.sf x := by rw [hx]; exact S.gen.xf_eq hw
  rw [← hx] at h1 h2
  exact lastCos_of_next S.adm hx1 hx2 h1 h2

end Step

end Table

end Billiard3D
