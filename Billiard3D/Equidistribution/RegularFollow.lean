module

public import Billiard3D.Equidistribution.ReadyPieces

/-!
# A small disc around a good centre (Paper `lem:regular-points` (first statement))

`Table.regular_near` is Paper `eq:near-regular`. `Table.regular_follow`: the points of a small disc around a
good centre have the same obstacles for `M + 2` collisions, and the iterates of `𝓕_♭` are Lipschitz there.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- **Paper `eq:near-regular`** The points of `Σ_♭` near a `σ`-regular point have their next collision
with the same obstacle, with the cosine bounded away from zero and no tangent contact before it. -/
lemma regular_near (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) : ∃ c₀ > 0, ∃ η > 0,
    ∀ x ∈ T.Sigma P.sf, (∀ w ∈ T.Sing P.sf (-1), σ ≤ dist x w) →
      ∃ i z, ∀ y ∈ T.Sigma P.sf, ‖y - x‖ ≤ η →
        T.NoTang y ∧ T.IsCol y i z (T.tau1 y) ∧ c₀ ≤ T.cp P.sf y := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨Ch, hCh, hn⟩ := near_tangency hF hg h0 hs
  obtain ⟨a, ha⟩ : ∃ a, a = min (σ / 2) (σ / (2 * Ch)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ σ / 2 := ha ▸ min_le_left _ _
  have ha2 : Ch * a ≤ σ / 2 := by
    have := mul_le_mul_of_nonneg_left (ha ▸ min_le_right _ _ : a ≤ σ / (2 * Ch)) hCh.le
    have e : Ch * (σ / (2 * Ch)) = σ / 2 := by field_simp
    linarith
  refine ⟨√a, Real.sqrt_pos.2 ha0, a, ha0, fun x hx hreg => ?_⟩
  obtain ⟨i, v, -, h⟩ := hn a (√a) ha0 (Real.sqrt_pos.2 ha0) _ hx fun w hw => by
    rw [Real.sq_sqrt ha0.le]
    have := (hreg w hw).trans (dist_le_add_norm _ _)
    linarith
  refine ⟨i, v, fun y hy hl => ?_⟩
  obtain ⟨k1, k2⟩ := h _ hy ((norm_fst_le (y - x)).trans hl) ((norm_snd_le (y - x)).trans hl)
  refine ⟨?_, k1, ?_⟩
  · by_contra hnt
    have k := hreg _ ((mem_sing_neg_one hF hg h0 hs).2 ⟨hy, hnt⟩)
    rw [dist_comm, dist_eq_norm] at k
    linarith
  · rw [cp_eq_hit hF hg h0 hs hy k1]
    exact k2

/-- **Paper `lem:regular-points`** (part 1 of 2: first statement) Let `c` be a good centre: the disc `B(c,r)` is in the
domain and the points `𝓕_♭^j x_c`, `j ≤ M + 1`, are `σ`-regular. If `r` is small, depending on `σ`, the maps
`ξ ↦ 𝓕_♭^j x_ξ`, `j ≤ M + 2`, are Lipschitz on the disc and, for `j ≤ M + 1`, the points `𝓕_♭^j x_ξ` have their
next collision with the same obstacle, with the cosine bounded away from zero and no tangent contact
before it. -/
theorem regular_follow (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) : ∃ c₀ > 0, ∃ r₀ > 0, ∃ K ≥ 1,
    ∀ {ℓ : StdPair} {c : E2} {r : ℝ}, T.IsPair P ℓ → 0 < r → r ≤ r₀ → Metric.ball c r ⊆ ℓ.D →
      (∀ j ≤ P.M + 1, ∀ w ∈ T.Sing P.sf (-1),
        σ ≤ dist ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)) w) →
      (∀ j ≤ P.M + 2, ∀ ξ ∈ Metric.ball c r, ∀ ξ' ∈ Metric.ball c r,
        ‖(T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ) - (T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ')‖ ≤
          K * ‖ξ - ξ'‖) ∧
      ∀ j ≤ P.M + 1, ∃ i z, ∀ ξ ∈ Metric.ball c r,
        T.NoTang ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        T.IsCol ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ)) i z
          (T.tau1 ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ))) ∧
        c₀ ≤ T.cp P.sf ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ)) := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨c₀, hc₀, η, hη, hnear⟩ := regular_near hT hσ
  obtain ⟨L, hL, hLip⟩ := hT.Fb_lipschitz hc₀
  obtain ⟨C, hC, hch⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = L ^ (P.M + 2) * C := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hC
  have hA0 : 0 < A := by linarith
  have hpow : ∀ j ≤ P.M + 2, L ^ j * C ≤ A := fun j hj => by
    rw [hA]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj) hC0.le
  refine ⟨c₀, hc₀, η / A, by positivity, A, hA1, fun {ℓ c r} hℓ hr hr0 hb hreg => ?_⟩
  have hc := Metric.mem_ball_self (x := c) hr
  have hmem : ∀ j, ∀ ξ ∈ Metric.ball c r,
      (T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ) ∈ T.Sigma P.sf := fun j ξ hξ =>
    Fb_iterate_mem hF hg h0 hs (hℓ.isPre.xf_mem hT (hb hξ)) j
  -- the next collision, once the points are close to the orbit of the centre
  have hcol : ∀ j ≤ P.M + 1, (∀ ξ ∈ Metric.ball c r,
      ‖(T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ) - (T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)‖ ≤
        L ^ j * C * ‖ξ - c‖) → ∃ i z, ∀ ξ ∈ Metric.ball c r,
        T.NoTang ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        T.IsCol ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ)) i z
          (T.tau1 ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ))) ∧
        c₀ ≤ T.cp P.sf ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ)) := fun j hj hcl => by
    obtain ⟨i, z, h⟩ := hnear _ (hmem j c hc) (hreg j hj)
    refine ⟨i, z, fun ξ hξ => h _ (hmem j ξ hξ) ((hcl ξ hξ).trans ?_)⟩
    have k1 : ‖ξ - c‖ ≤ η / A := (mem_ball_iff_norm.1 hξ).le.trans hr0
    calc L ^ j * C * ‖ξ - c‖ ≤ A * (η / A) :=
          mul_le_mul (hpow j (by omega)) k1 (norm_nonneg _) hA0.le
      _ = η := by field_simp
  have key : ∀ j ≤ P.M + 2, ∀ ξ ∈ Metric.ball c r, ∀ ξ' ∈ Metric.ball c r,
      ‖(T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ) - (T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph ξ')‖ ≤
        L ^ j * C * ‖ξ - ξ'‖ := by
    intro j
    induction j with
    | zero =>
      intro _ ξ hξ ξ' hξ'
      simpa using (hch P ℓ rfl rfl rfl hT hℓ ξ (hb hξ) ξ' (hb hξ')).2.2
    | succ j ih =>
      intro hj ξ hξ ξ' hξ'
      have ih := ih (by omega)
      obtain ⟨i, z, h⟩ := hcol j (by omega) fun ξ hξ => ih ξ hξ c hc
      obtain ⟨-, a2, a3⟩ := h ξ hξ
      obtain ⟨-, b2, b3⟩ := h ξ' hξ'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (hLip _ (hmem j ξ hξ) _ (hmem j ξ' hξ') i z a2 b2 a3 b3).trans ?_
      calc _ ≤ L * (L ^ j * C * ‖ξ - ξ'‖) := mul_le_mul_of_nonneg_left (ih ξ hξ ξ' hξ') hL0.le
        _ = _ := by ring
  exact ⟨fun j hj ξ hξ ξ' hξ' => (key j hj ξ hξ ξ' hξ').trans
      (mul_le_mul_of_nonneg_right (hpow j hj) (norm_nonneg _)),
    fun j hj => hcol j hj fun ξ hξ => key j (by omega) ξ hξ c hc⟩

end Table

end Billiard3D
