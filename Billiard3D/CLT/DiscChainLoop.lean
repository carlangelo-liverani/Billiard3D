module

public import Billiard3D.Equidistribution.DiscCollisionDens
public import Billiard3D.CLT.DiscChainOrbit

/-!
# The chain of the discs along a periodic orbit (for Paper `lem:CLT-tube`)

* `Table.Chain`: a disc of radius `r`, image after `n` collisions of a piece of a disc `ℓ₀`;
* `Table.track_step`: one collision near a track, with the points that remain in the new disc;
* `Table.Chain.next`, `Table.exists_chain`: the chain exists as long as the centre follows the
  orbit, and it contains all the points that follow the orbit.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- `ℓ` is the disc of radius `r` centred at the image, after `n` collisions, of the centre of `ℓ₀`;
`Y` is the inverse map, and the piece `Y(D)` contains `A`. -/
structure Chain (T : Table) (P : Params) (Ch : ℝ) (A : Set E2) (ℓ₀ ℓ : StdPair) (Y : E2 → E2)
    (m : ℝ) (n : ℕ) (r : ℝ) : Prop where
  pair : T.IsPair P ℓ
  dom : ℓ.D = ball 0 r
  base : Y 0 = 0
  link : ℓ₀.Link ℓ Y m
  map : ∀ ζ ∈ ℓ.D, T.xf P.sf ℓ.toStdGraph ζ = (T.Fb P.sf)^[n] (T.xf P.sf ℓ₀.toStdGraph (Y ζ))
  hist : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, ∀ j, 1 ≤ j → j ≤ n →
    ‖(T.Fb P.sf)^[j] (T.xf P.sf ℓ₀.toStdGraph (Y ζ)) -
      (T.Fb P.sf)^[j] (T.xf P.sf ℓ₀.toStdGraph (Y ζ'))‖ ≤
      Ch * P.νe P.a ^ (n - j) * ‖ζ - ζ'‖
  cover : A ⊆ Y '' ℓ.D

/-- A point is in the image of a disc if the preimages of the points of the segment that joins it to
the image of the centre are far from the boundary. -/
lemma mem_image_of_segment {Y : E2 → E2} {r r' : ℝ} {ξ₁ : E2} (hc : ContinuousOn Y (ball 0 r))
    (ho : IsOpen (Y '' ball 0 r')) (hY : Y 0 = 0) (h0 : 0 < r') (hr : r' < r)
    (hb : ∀ ζ ∈ ball (0 : E2) r, ‖Y ζ‖ ≤ ‖ξ₁‖ → ‖ζ‖ < r') : ξ₁ ∈ Y '' ball 0 r' := by
  have hK : IsClosed (Y '' closedBall 0 r') :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (hc.mono (closedBall_subset_ball hr))).isClosed
  have h := (convex_segment (𝕜 := ℝ) (0 : E2) ξ₁).isPreconnected.subset_left_of_subset_union ho
    hK.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) ?_
    ⟨0, left_mem_segment _ _ _, 0, mem_ball_self h0, hY⟩
  · exact h (right_mem_segment _ _ _)
  · intro x hx
    by_cases hxK : x ∈ Y '' closedBall 0 r'
    · left
      obtain ⟨ζ, hζ, rfl⟩ := hxK
      refine ⟨ζ, mem_ball_zero_iff.2 (hb ζ (closedBall_subset_ball hr hζ) ?_), rfl⟩
      rw [segment_eq_image] at hx
      obtain ⟨t, ht, e⟩ := hx
      simp only [smul_zero, zero_add] at e
      rw [← e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    · exact Or.inr hxK

/-- One collision near a track. -/
theorem track_step (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {O : ℕ → E3 × E3} {ρ c Λ : ℝ} (h : T.IsTrack P.sf O ρ c Λ) {Ch : ℝ} (hCh1 : 1 ≤ Ch)
    (hCh : ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖ξ - ξ'‖ ≤ Ch * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖) :
    ∃ r₁ > 0, ∀ {ℓ : StdPair} {r : ℝ} {n : ℕ} {v : Fin 3 → ℤ}, T.IsPre P ℓ → 0 < r → r ≤ r₁ →
      ball 0 r ⊆ ℓ.D →
      (∀ ξ ∈ ball (0 : E2) r, ‖T.xf P.sf ℓ.toStdGraph ξ - tshift v (O n)‖ ≤ ρ) →
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = ball 0 r ∧ Y 0 = 0 ∧
      ℓ.Link ℓ₁ Y m ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ ball (0 : E2) r ∧
        T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
      (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖) ∧
      ∀ ξ₁ b, (∀ ξ ∈ ball (0 : E2) r, ‖ξ‖ ≤ ‖ξ₁‖ →
        ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph 0‖ ≤ b) → Ch * Λ * b < r / 2 →
        ξ₁ ∈ Y '' ℓ₁.D := by
  obtain ⟨r₁, hr₁, -, hs⟩ := disc_dens_collision hT hc h.c_pos
  refine ⟨r₁, hr₁, fun {ℓ r n v} hℓ hr hr1 hsub hnear => ?_⟩
  obtain ⟨i, u, hiu⟩ := h.near n v
  obtain ⟨ℓ₁, Y, m, a1, a2, a3, a4, a5, a6⟩ := hs hℓ hr hr1 hsub
    fun ξ hξ => hiu _ (hℓ.xf_mem hT (hsub hξ)) (hnear ξ hξ)
  refine ⟨ℓ₁, Y, m, a1, a2, a3, a4, a5, a6, fun ξ₁ b hb hbr => ?_⟩
  have h0 : (0 : E2) ∈ ball (0 : E2) r := mem_ball_self hr
  have hhalf : ball (0 : E2) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  rw [a2]
  refine image_mono hhalf (mem_image_of_segment (r := r) (r' := r / 2) (a2 ▸ a4.cont)
    (a4.opn _ (a2 ▸ hhalf) isOpen_ball) a3 (by linarith) (by linarith) fun ζ hζ hle => ?_)
  rw [← a2] at hζ h0
  have hYζ := (a5 ζ hζ).1
  have hY0 := (a5 0 h0).1
  have k1 := hCh ℓ₁ a1 ζ hζ 0 h0
  rw [(a5 ζ hζ).2, (a5 0 h0).2, sub_zero] at k1
  have k2 := h.lip n v _ (hℓ.xf_mem hT (hsub hYζ)) _ (hℓ.xf_mem hT (hsub hY0)) (hnear _ hYζ)
    (hnear _ hY0)
  have k3 := hb _ hYζ hle
  rw [a3] at k1 k2
  have hΛ := h.one_le
  calc ‖ζ‖ ≤ Ch * (Λ * b) := k1.trans (mul_le_mul_of_nonneg_left
        (k2.trans (mul_le_mul_of_nonneg_left k3 (by linarith))) (by linarith))
    _ < r / 2 := by rw [← mul_assoc]; exact hbr

/-- The chain of the discs. The constants: `r₁`, `K₁` depend on the orbit; then `η` is small. -/
theorem exists_chain (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {O : ℕ → E3 × E3} {ρ c Λ : ℝ} (h : T.IsTrack P.sf O ρ c Λ) {Ch : ℝ} (hCh1 : 1 ≤ Ch)
    (hCh : ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖ξ - ξ'‖ ≤ Ch * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ∧
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ Ch * ‖ξ - ξ'‖) :
    ∃ r₁ > 0, ∀ R₀ K₁ : ℝ, 0 < R₀ → R₀ ≤ r₁ → 0 ≤ K₁ → ∃ κ > 0, ∃ ε₁ > 0, ∀ ε > 0, ε ≤ ε₁ →
      ∀ {ℓ₀ : StdPair} {v : Fin 3 → ℤ} {N : ℕ} {A : Set E2}, T.IsPre P ℓ₀ → ℓ₀.D = ball 0 R₀ →
      (∀ ξ ∈ ℓ₀.D, ‖T.xf P.sf ℓ₀.toStdGraph ξ - T.xf P.sf ℓ₀.toStdGraph 0‖ ≤ K₁ * √‖ξ‖ ∧
        ‖T.xf P.sf ℓ₀.toStdGraph ξ - tshift v (O 0)‖ ≤ ρ) →
      (∀ j, 1 ≤ j → j ≤ N + 1 →
        ‖(T.Fb P.sf)^[j] (T.xf P.sf ℓ₀.toStdGraph 0) - tshift v (O j)‖ ≤ ε) →
      (∀ ξ ∈ A, ‖ξ‖ ≤ κ ∧ ξ ∈ ℓ₀.D ∧ ∀ j, 1 ≤ j → j ≤ N + 1 →
        ‖(T.Fb P.sf)^[j] (T.xf P.sf ℓ₀.toStdGraph ξ) -
          (T.Fb P.sf)^[j] (T.xf P.sf ℓ₀.toStdGraph 0)‖ ≤ 2 * ε) →
      ∃ ℓ Y m, T.Chain P Ch A ℓ₀ ℓ Y m (N + 2) (8 * Ch ^ 3 * Λ * ε) := by
  have hΛ := h.one_le
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  obtain ⟨r₁, hr₁, hs⟩ := track_step hT hc h hCh1 fun ℓ hℓ ξ hξ ξ' hξ' => (hCh ℓ hℓ ξ hξ ξ' hξ').1
  refine ⟨r₁, hr₁, fun R₀ K₁ hR₀ hR₁ hK₁ => ?_⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 8 * Ch ^ 3 * Λ := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  have hρ := h.ρ_pos
  obtain ⟨κ, hκ, hκK⟩ : ∃ κ > 0, Ch * Λ * (K₁ * √κ) < R₀ / 2 := by
    have : Tendsto (fun x : ℝ => Ch * Λ * (K₁ * √x)) (𝓝[>] 0) (𝓝 0) := by
      have k : Continuous fun x : ℝ => Ch * Λ * (K₁ * √x) := by fun_prop
      have := k.tendsto 0
      simp only [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨x, h1, h2⟩ := ((this.eventually (gt_mem_nhds (half_pos hR₀))).and
      self_mem_nhdsWithin).exists
    exact ⟨x, h2, h1⟩
  refine ⟨κ, hκ, min (R₀ / C₂) (ρ / (Ch * C₂ + 1)), by positivity, fun ε hε hε1 => ?_⟩
  rw [← hC₂]
  have e1 : C₂ * ε ≤ R₀ := (le_div_iff₀' hC₂0).1 (hε1.trans (min_le_left _ _))
  have e2 : Ch * (C₂ * ε) + ε ≤ ρ := by
    have := (le_div_iff₀ (by positivity)).1 (hε1.trans (min_le_right _ _))
    linarith
  have hr : 0 < C₂ * ε := by positivity
  intro ℓ₀ v N A hℓ₀ hD hfirst hcen hA
  -- the induction
  have key : ∀ n, n ≤ N + 1 → ∃ ℓ Y m R, C₂ * ε ≤ R ∧ (1 ≤ n → R = C₂ * ε) ∧
      T.Chain P Ch A ℓ₀ ℓ Y m (n + 1) R := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨ℓ, Y, m, b1, b2, b3, b4, b5, b6, b7⟩ := hs (n := 0) (v := v) hℓ₀ hR₀ hR₁ hD.ge
        fun ξ hξ => (hfirst ξ (hD ▸ hξ)).2
      refine ⟨ℓ, Y, m, R₀, e1, fun h => absurd h (by norm_num), b1, b2, b3, b4,
        fun ζ hζ => (b5 ζ hζ).2, fun ζ hζ ζ' hζ' j hj hj' => ?_, fun ξ hξ => ?_⟩
      · obtain rfl : j = 1 := by omega
        have := (hCh ℓ b1 ζ hζ ζ' hζ').2
        rw [(b5 ζ hζ).2, (b5 ζ' hζ').2] at this
        simpa using this
      · refine b7 ξ (K₁ * √κ) (fun x hx hle => ?_) hκK
        exact (hfirst x (hD ▸ hx)).1.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hle.trans (hA ξ hξ).1)) hK₁)
    | succ n ih =>
      intro hn
      obtain ⟨ℓ, Y, m, R, hR, -, H⟩ := ih (by omega)
      have hsub : ball (0 : E2) (C₂ * ε) ⊆ ℓ.D := H.dom ▸ ball_subset_ball hR
      have h0 : (0 : E2) ∈ ℓ.D := hsub (mem_ball_self hr)
      have hc0 : ‖T.xf P.sf ℓ.toStdGraph 0 - tshift v (O (n + 1))‖ ≤ ε := by
        rw [H.map 0 h0, H.base]
        exact hcen (n + 1) (by omega) (by omega)
      obtain ⟨ℓ₁, Y₁, m₁, b1, b2, b3, b4, b5, b6, b7⟩ := hs (n := n + 1) (v := v) H.pair.isPre hr
        (e1.trans hR₁) hsub fun ξ hξ => by
          have k1 := (hCh ℓ H.pair ξ (hsub hξ) 0 h0).2
          rw [sub_zero] at k1
          have k2 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ.toStdGraph ξ)
            (T.xf P.sf ℓ.toStdGraph 0) (tshift v (O (n + 1)))
          have k3 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hξ).le
            (by linarith : 0 ≤ Ch)
          linarith
      have hmap : ∀ ζ ∈ ℓ₁.D, T.xf P.sf ℓ₁.toStdGraph ζ =
          (T.Fb P.sf)^[n + 1 + 1] (T.xf P.sf ℓ₀.toStdGraph (Y (Y₁ ζ))) := fun ζ hζ => by
        rw [(b5 ζ hζ).2, H.map _ (hsub (b5 ζ hζ).1), Function.iterate_succ_apply' _ (n + 1)]
      refine ⟨ℓ₁, Y ∘ Y₁, m * m₁, C₂ * ε, le_rfl, fun _ => rfl, b1, b2, ?_,
        H.link.trans b4 (b2 ▸ isOpen_ball) (H.dom ▸ isOpen_ball), hmap,
        fun ζ hζ ζ' hζ' j hj hj' => ?_, fun ξ hξ => ?_⟩
      · rw [Function.comp_apply, b3, H.base]
      · simp only [Function.comp_apply]
        rcases eq_or_lt_of_le hj' with rfl | hlt
        · have := (hCh ℓ₁ b1 ζ hζ ζ' hζ').2
          rw [hmap ζ hζ, hmap ζ' hζ'] at this
          simpa using this
        · refine (H.hist _ (hsub (b5 ζ hζ).1) _ (hsub (b5 ζ' hζ').1) j hj (by omega)).trans ?_
          rw [show n + 1 + 1 - j = n + 1 - j + 1 by omega, pow_succ, mul_assoc, mul_assoc,
            mul_assoc]
          have := b6 ζ hζ ζ' hζ'
          gcongr
      · obtain ⟨ζ, hζ, rfl⟩ := H.cover hξ
        obtain ⟨-, -, hA2⟩ := hA _ hξ
        have k1 := (hCh ℓ H.pair ζ hζ 0 h0).1
        have k2 := hA2 (n + 1) (by omega) (by omega)
        rw [sub_zero, H.map ζ hζ, H.map 0 h0, H.base] at k1
        have k3 : ‖ζ‖ ≤ Ch * (2 * ε) := k1.trans (mul_le_mul_of_nonneg_left k2 (by linarith))
        rw [image_comp]
        refine mem_image_of_mem _ (b7 ζ (Ch * (Ch * (2 * ε))) (fun x hx hle => ?_) ?_)
        · have k4 := (hCh ℓ H.pair x (hsub hx) 0 h0).2
          rw [sub_zero] at k4
          exact k4.trans (mul_le_mul_of_nonneg_left (hle.trans k3) (by linarith))
        · rw [hC₂]
          have : 0 < Ch ^ 3 * Λ * ε := by positivity
          nlinarith
  obtain ⟨ℓ, Y, m, R, -, hR, H⟩ := key (N + 1) le_rfl
  exact ⟨ℓ, Y, m, hR (by omega) ▸ H⟩

end Table

end Billiard3D
