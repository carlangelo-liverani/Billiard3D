module

public import Billiard3D.Coupling.CountsCore
public import Billiard3D.Coupling.GrowOrbit
public import Billiard3D.Coupling.Partners

/-!
# The present time in the proof of Paper `lem:grow`: the two partners coincide
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- Let two points of `ℓ^♭` collide `N` times with the same obstacles and stay within `d_k` after
`k` collisions, with `∑ d_k` small. If their images are partners of the same point, then the two
points coincide. -/
theorem IsPair.eq_of_meet (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPair P ℓ) {y y' : E2} (hy : y ∈ ℓ.D)
    (hy' : y' ∈ ℓ.D) {N : ℕ} (hN : 1 ≤ N)
    (hobs : ∀ k < N, ∃ i v,
      T.IsCol ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph y)) i v
        (T.tau1 ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph y))) ∧
      T.IsCol ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph y')) i v
        (T.tau1 ((T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph y'))))
    {d : ℕ → ℝ} (hd : ∀ k ≤ N, ‖(T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph y) -
      (T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph y')‖ ≤ d k)
    (hsum : 2 * (1 + P.sf) * ∑ k ∈ Finset.range (N + 1), d k +
      |T.back (ℓ.phase y) - T.back (ℓ.phase y')| ≤ P.sf / 4)
    {u u' : ℝ} (hu : |u| ≤ P.sf / 2) (hu' : |u'| ≤ P.sf / 2)
    (hq : (flow0 u ((T.Fb P.sf)^[N] (T.xf P.sf ℓ.toStdGraph y))).1 =
      (flow0 u' ((T.Fb P.sf)^[N] (T.xf P.sf ℓ.toStdGraph y'))).1) : y = y' := by
  have hs := P.sf_pos
  have h4 := P.four_sf
  obtain ⟨ℓ₀, s₀, h₀, hr₀, W₀, hW₀, hleaf, hor⟩ := h.exists_origin hT
  obtain ⟨x₁, hx₁, e₁⟩ := hleaf (ℓ.mem_leaf hy)
  obtain ⟨x₂, hx₂, e₂⟩ := hleaf (ℓ.mem_leaf hy')
  obtain ⟨n, hn, hit₀, hc₁, hc₂⟩ := hor x₁ hx₁ x₂ hx₂ (e₁ ▸ ℓ.mem_leaf hy)
  have hp₁ : ‖x₁.2‖ = 1 := by obtain ⟨ξ, -, rfl⟩ := hW₀ hx₁; exact ℓ₀.norm_vel ξ
  have hp₂ : ‖x₂.2‖ = 1 := by obtain ⟨ξ, -, rfl⟩ := hW₀ hx₂; exact ℓ₀.norm_vel ξ
  obtain ⟨w, hw, hxf, hph, hfree, hle⟩ := (h.hasPast hT).base hy
  obtain ⟨w', hw', hxf', hph', hfree', hle'⟩ := (h.hasPast hT).base hy'
  obtain ⟨v, hv⟩ : ∃ v, v = T.back (ℓ.phase y) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v, v = T.back (ℓ.phase y') := ⟨_, rfl⟩
  rw [← hv] at hph hfree hle hsum
  rw [← hv'] at hph' hfree' hle' hsum
  rw [hxf] at hobs hd hq
  rw [hxf'] at hobs hd hq
  have hv0 := hs.le.trans hle
  have hv0' := hs.le.trans hle'
  have hd0 : ∀ k ≤ N, 0 ≤ d k := fun k hk => (norm_nonneg _).trans (hd k hk)
  -- the collision times
  have hct : ∀ k ≤ N, |(T.cTime w k - v) - (T.cTime w' k - v')| ≤ P.sf / 4 := fun k hk => by
    have a1 := hT.cTime_sub_le hw hw' k fun j hj => hd j (hj.trans hk)
    have a2 : ∑ j ∈ Finset.range (k + 1), d j ≤ ∑ j ∈ Finset.range (N + 1), d j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j hj _ =>
        hd0 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 2 * (1 + P.sf))
    have a4 := abs_sub (T.cTime w k - T.cTime w' k) (v - v')
    rw [show T.cTime w k - v - (T.cTime w' k - v') = T.cTime w k - T.cTime w' k - (v - v') by ring]
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = max (T.cTime w N - v) (T.cTime w' N - v') + P.sf / 2 := ⟨_, rfl⟩
  have hS1 : T.cTime w N - v + P.sf / 2 ≤ S := hS ▸ by gcongr; exact le_max_left _ _
  have hS2 : T.cTime w' N - v' + P.sf / 2 ≤ S := hS ▸ by gcongr; exact le_max_right _ _
  obtain ⟨t1, t2⟩ := abs_le.1 (hct N le_rfl)
  have hS3 : S ≤ T.cTime w N - v + P.sf := by
    rw [hS]
    have : max (T.cTime w N - v) (T.cTime w' N - v') ≤ T.cTime w N - v + P.sf / 4 :=
      max_le (by linarith) (by linarith)
    linarith
  have g1 := hT.le_tau1 (hT.iterate_F_mem hw N)
  have g2 := hT.le_tau1 (hT.iterate_F_mem hw' N)
  have hpos : 0 ≤ T.cTime w N - v := by
    have a1 := T.cTime_mono w hN
    have a2 : T.cTime w 1 = T.tau1 w := by simp [cTime]
    have a3 : v < T.tau1 w := by
      by_contra hlt
      exact hfree ⟨hT.hasCol hw, not_lt.1 hlt⟩
    linarith
  have e1 : T.cTime w (N + 1) = T.cTime w N + T.tau1 (T.F^[N] w) := rfl
  have e2 : T.cTime w' (N + 1) = T.cTime w' N + T.tau1 (T.F^[N] w') := rfl
  have hit := hT.sameItinN hw hw' (n := N) (S := S) hv0 hv0' hfree hfree' (fun k hk => by
      obtain ⟨i, z, a, a'⟩ := hobs k hk
      rw [hT.iterate_Fb hw, isCol_tau1_flow0 hs.le (hT.not_colBy (hT.iterate_F_mem hw k)
        (by linarith)) (hT.hasCol (hT.iterate_F_mem hw k))] at a
      rw [hT.iterate_Fb hw', isCol_tau1_flow0 hs.le (hT.not_colBy (hT.iterate_F_mem hw' k)
        (by linarith)) (hT.hasCol (hT.iterate_F_mem hw' k))] at a'
      exact ⟨i, z, a, a'⟩)
    (fun k _ hk => (hct k hk).trans_lt (by linarith)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [← hph, ← hph'] at hit
  have hs₀ : 0 ≤ s₀ := (T.cTime_nonneg x₁ n).trans hc₁.le
  have hS0 : 0 ≤ S := by linarith
  have hit' := hit₀.concat (m := N) (t := S) (by rw [e₁, e₂]; exact hit)
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have c1 : T.cTime (ℓ.phase y) (j + 1) = T.cTime w (j + 1) - v := by
    rw [hph, cTime_flow0 hv0 hfree (hT.hasCol hw)]
  have c2 : T.cTime (ℓ.phase y') (j + 1) = T.cTime w' (j + 1) - v' := by
    rw [hph', cTime_flow0 hv0' hfree' (hT.hasCol hw')]
  have hC : ∀ x ∈ ℓ₀.leaf, ∀ k, T.HasCol (T.F^[k] x) := fun x hx k => by
    have hΩ : x ∈ T.Omega := by
      obtain ⟨ξ, hξ, rfl⟩ := hx
      exact h₀.isStdPairOf.isGen.mem_Omega hr₀.not_colNow hξ
    cases k with
    | zero => exact (hT.const.flight x hΩ).1
    | succ k =>
      exact hT.hasCol (hT.iterate_F_mem (post_mem_MPos (hT.const.flight x hΩ).1 hΩ.2.1) k)
  have k1 : T.cTime x₁ (n + (j + 1)) < s₀ + S := by
    rw [hit₀.1.restart_cTime (hC x₁ (hW₀ hx₁) n), e₁, c1]; linarith
  have k2 : T.cTime x₂ (n + (j + 1)) < s₀ + S := by
    rw [hit₀.2.1.restart_cTime (hC x₂ (hW₀ hx₂) n), e₂, c2]; linarith
  obtain ⟨b1, b2⟩ := back_flow_eq (x := ℓ.phase y) (ℓ.norm_vel y) (by omega) hit.1
      (by rw [c1]; linarith)
  obtain ⟨b1', b2'⟩ := back_flow_eq (x := ℓ.phase y') (ℓ.norm_vel y') (by omega) hit.2.1
      (by rw [c2]; linarith)
  have f1 : T.flow (s₀ + S) x₁ = T.flow S (ℓ.phase y) := by
    rw [flow_add_const hT.const hp₁ hs₀ hS0, e₁]
  have f2 : T.flow (s₀ + S) x₂ = T.flow S (ℓ.phase y') := by
    rw [flow_add_const hT.const hp₂ hs₀ hS0, e₂]
  have i1 : T.piFlat P.sf (T.flow S (ℓ.phase y)) = (T.Fb P.sf)^[j + 1] (flow0 P.sf w) := by
    rw [b2, hT.iterate_Fb hw, hph, iterate_F_flow0 hv0 hfree (hT.hasCol hw)]
  have i2 : T.piFlat P.sf (T.flow S (ℓ.phase y')) = (T.Fb P.sf)^[j + 1] (flow0 P.sf w') := by
    rw [b2', hT.iterate_Fb hw', hph', iterate_F_flow0 hv0' hfree' (hT.hasCol hw')]
  have hfin := no_crossing hT h₀ hr₀ (hW₀ hx₁) (hW₀ hx₂) (by omega) hit' k1 k2
    (by rw [f1, f2, b1, b1', c1, c2]; exact abs_le.2 ⟨by linarith, by linarith⟩) hu hu'
    (by rw [f1, f2, i1, i2]; exact hq)
  exact ℓ.phase_injective (by rw [← e₁, ← e₂, hfin])

end Table

end Billiard3D
