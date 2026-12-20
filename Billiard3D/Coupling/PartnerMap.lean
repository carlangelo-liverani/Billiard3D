module

public import Billiard3D.Coupling.FlatPairs

/-!
# The partner map (Paper `lem:partner-map`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' ℓ₀ : StdPair}

/-- The secants of the leaf of `ℓ`: `⟪q'-q, p'-p⟫ ≥ ½(σ+σ')‖p'-p‖²`, where `σ, σ'` are the times
since the last collision. It is the finite form of `B ≤ σ⁻¹` (Paper `eq:bound`). -/
def BackCone (T : Table) (ℓ : StdPair) : Prop := ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D,
  (T.back (ℓ.phase ξ) + T.back (ℓ.phase ζ)) / 2 * ‖ℓ.vel ζ - ℓ.vel ξ‖ ^ 2 ≤
    fm (ℓ.phase ξ) (ℓ.phase ζ)

/-- `BackCone` after a step without collisions. -/
lemma StarStep.backCone_free {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
    (h : T.StarStep P ℓ t i z Ds) (hno : ∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t)
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) (hp : T.HasPast P ℓ)
    (hc : T.BackCone ℓ) : T.BackCone ℓ' := by
  have hs := P.sf_pos
  have key : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ ℓ.D, ℓ'.phase ζ = flow0 t (ℓ.phase ξ) ∧
      T.back (ℓ'.phase ζ) = T.back (ℓ.phase ξ) + t := fun ζ hζ => by
    obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
    obtain ⟨w, Θ, hw⟩ := hp.past ξ (h.subset hξ)
    rw [flow_eq_flow0 (hno ξ hξ)] at he
    exact ⟨ξ, h.subset hξ, he, by
      rw [he]; exact (hw.free_flight hs.le h.t_nonneg (hno ξ hξ)).back_eq hs⟩
  intro ζ hζ ζ' hζ'
  obtain ⟨ξ, hξ, e, b⟩ := key ζ hζ
  obtain ⟨ξ', hξ', e', b'⟩ := key ζ' hζ'
  have v : ℓ'.vel ζ = ℓ.vel ξ := congrArg Prod.snd e
  have v' : ℓ'.vel ζ' = ℓ.vel ξ' := congrArg Prod.snd e'
  have k := hc ξ hξ ξ' hξ'
  rw [b, b', v, v', e, e', fm_flow0]
  change _ ≤ _ + t * ‖ℓ.vel ξ' - ℓ.vel ξ‖ ^ 2
  linarith

/-- One step: `BackCone` holds after a collision (by Paper `eq:m-identity`), and it is preserved by the
free flights. -/
lemma StarStep.backCone {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
    (h : T.StarStep P ℓ t i z Ds) (hℓ' : P.IsGenStdPairOf T ℓ')
    (hsub : ∀ ζ ∈ ℓ'.D, ∃ ξ ∈ Ds, ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) :
    (T.HasPast P ℓ' ∧ T.BackCone ℓ') ∨ ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∧
      (T.HasPast P ℓ ∧ T.BackCone ℓ → T.HasPast P ℓ' ∧ T.BackCone ℓ')) := by
  have hs := P.sf_pos
  have hτ := P.τmin_pos
  rcases h.hasPast hℓ' hsub with k | ⟨hno, k⟩
  · rcases (h.star.dichotomy h.const h.gen h.small₀ h.step).2 with hno | hcb
    · refine .inr ⟨hno, fun hp => ⟨k, ?_⟩⟩
      exact h.backCone_free hno hsub hp.1 hp.2
    refine .inl ⟨k, fun ζ hζ ζ' hζ' => ?_⟩
    obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
    obtain ⟨ξ', hξ', he'⟩ := hsub ζ' hζ'
    have hw := (h.child_col hℓ' hsub hζ hξ he (hcb ξ hξ)).2
    have hw' := (h.child_col hℓ' hsub hζ' hξ' he' (hcb ξ' hξ')).2
    have hc := (h.step.col ξ (h.subset hξ) ((hcb ξ hξ).mono (by linarith))).1
    have hc' := (h.step.col ξ' (h.subset hξ') ((hcb ξ' hξ').mono (by linarith))).1
    have e1 : ℓ'.phase ζ = (hit hc).state t := by rw [hit_state_eq]; exact hw.eq
    have e2 : ℓ'.phase ζ' = (hit hc').state t := by rw [hit_state_eq]; exact hw'.eq
    have key := (hit hc).secantCone_m_identity (T.radius_pos i) (hit hc') (ℓ.norm_vel ξ)
      (ℓ.norm_vel ξ') t
    have v1 : ℓ'.vel ζ = (hit hc).pout := congrArg Prod.snd e1
    have v2 : ℓ'.vel ζ' = (hit hc').pout := congrArg Prod.snd e2
    have h0 : 0 ≤ fm (ℓ.phase ξ) (ℓ.phase ξ') :=
      (abs_nonneg _).trans (h.gen.graph.monotone _ (ℓ.mem_leaf (h.subset hξ)) _
        (ℓ.mem_leaf (h.subset hξ')))
    have n1 : 0 ≤ -⟪(ℓ.phase ξ).2, (hit hc).normal⟫ := neg_nonneg.2 (hit hc).incoming
    have n2 : 0 ≤ -⟪(ℓ.phase ξ').2, (hit hc').normal⟫ := neg_nonneg.2 (hit hc').incoming
    have hr := (inv_pos.2 (T.radius_pos i)).le
    have t1 := (hit hc).τ_nonneg
    have t2 := (hit hc').τ_nonneg
    have p1 : 0 ≤ ((hit hc).τ + (hit hc').τ) / 2 * ‖(ℓ.phase ξ').2 - (ℓ.phase ξ).2‖ ^ 2 := by
      positivity
    have p2 : 0 ≤ (T.radius i)⁻¹ / 2 * (-⟪(ℓ.phase ξ).2, (hit hc).normal⟫ +
        -⟪(ℓ.phase ξ').2, (hit hc').normal⟫) * ‖(hit hc').point - (hit hc).point‖ ^ 2 := by
      positivity
    rw [hw.back_eq hs, hw'.back_eq hs, v1, v2, e1, e2, key]
    have e3 : (t - T.tau1 (ℓ.phase ξ) + (t - T.tau1 (ℓ.phase ξ'))) / 2 =
        t - ((hit hc).τ + (hit hc').τ) / 2 := by
      linarith [hit_τ hc, hit_τ hc']
    rw [e3]
    linarith
  · exact .inr ⟨hno, fun hp => ⟨k hp.1, h.backCone_free hno hsub hp.1 hp.2⟩⟩

/-- The points of a descendant of `ℓ₀` either are as in `HasPast` and `BackCone`, or are all
reached from `ℓ₀` without collisions. -/
lemma Descends.backCone_or (hT : T.Adm P) {s : ℝ} (h : T.Descends P ℓ₀ s ℓ)
    (hℓ : P.IsGenStdPairOf T ℓ) : (T.HasPast P ℓ ∧ T.BackCone ℓ) ∨
      ∀ ξ ∈ ℓ.D, ∃ x ∈ ℓ₀.leaf, ¬ T.ColBy x s ∧ ℓ.phase ξ = flow0 s x := by
  induction h with
  | refl => exact .inr fun ξ hξ => ⟨_, ℓ₀.mem_leaf hξ, not_colBy_zero _, (flow0_zero' _).symm⟩
  | @child s t ℓ ℓ' hd h' ih =>
    obtain ⟨i, z, Ds, hst, hsub⟩ := h'.exists_starStep hT
    have hs0 := hd.time_nonneg
    rcases hst.backCone hℓ hsub with k | ⟨hno, k⟩
    · exact .inl k
    rcases ih h'.gen with k' | k'
    · exact .inl (k k')
    refine .inr fun ζ hζ => ?_
    obtain ⟨ξ, hξ, he⟩ := hsub ζ hζ
    obtain ⟨x, hx, hn, hxe⟩ := k' ξ (hst.subset hξ)
    refine ⟨x, hx, ?_, by rw [he, flow_eq_flow0 (hno ξ hξ), hxe, flow0_flow0]⟩
    rw [not_colBy_iff]
    intro j v r hr
    have h1 := not_colBy_iff.1 hn j v r hr
    have h2 : T.IsCol (ℓ.phase ξ) j v (r - s) := by
      rw [hxe, isCol_flow0 hs0 (by linarith), add_sub_cancel]; exact hr
    linarith [not_colBy_iff.1 (hno ξ hξ) j v _ h2]

/-- `BackCone` for the points of a pair. -/
theorem IsPair.backCone (hT : T.Adm P) (h : T.IsPair P ℓ) : T.BackCone ℓ := by
  obtain ⟨ℓ₀, s, h₀, hr, hd, hc⟩ := h.desc
  rcases hd.backCone_or hT h.std.isGen with k | k
  · exact k.2
  have h0 := h.std.isGen.graph.zero_mem
  obtain ⟨x, ⟨η, hη, rfl⟩, hn, hx⟩ := k 0 h0
  obtain ⟨x', ⟨η', hη', rfl⟩, hcb, hx'⟩ := hc _ (ℓ.mem_leaf h0)
  have hΩ := h₀.isStdPairOf.isGen.mem_Omega hr.not_colNow hη
  have hg := hT.const.gapBound
  have hm := post_mem_MPos hcb.1 (ℓ₀.norm_vel η')
  obtain ⟨n, hn'⟩ := exists_nat_gt ((s - T.tau1 (ℓ₀.phase η')) / P.τmin)
  have hset := hg.settled hm.1 ((div_lt_iff₀ P.τmin_pos).1 hn')
  obtain ⟨w, hw, r, r0, r1, e⟩ := exists_last_col n _ _ hm (sub_nonneg.2 hcb.2) hset
  refine absurd ?_ (free_ne_col hΩ hn hw (r := r) (by linarith [tau1_pos hcb.1]) r0)
  rw [← hx, ← hx', flow_of_colBy hcb hset, e]

/-- **Paper `eq:flat-cone`** On `Σ_♭` the front expands: `⟪q'-q, p'-p⟫ ≥ s_♭ ‖p'-p‖²` for any two points of `ℓ^♭`. -/
theorem IsPair.flat_cone (hT : T.Adm P) (h : T.IsPair P ℓ) {ξ ζ : E2} (hξ : ξ ∈ ℓ.D)
    (hζ : ζ ∈ ℓ.D) : P.sf * ‖ℓ.vel ζ - ℓ.vel ξ‖ ^ 2 ≤
      ⟪(T.xf P.sf ℓ.toStdGraph ζ).1 - (T.xf P.sf ℓ.toStdGraph ξ).1, ℓ.vel ζ - ℓ.vel ξ⟫ := by
  have k := h.backCone hT ξ hξ ζ hζ
  have n1 := ℓ.norm_vel ξ
  have n2 := ℓ.norm_vel ζ
  have e1 : ‖ℓ.vel ζ - ℓ.vel ξ‖ ^ 2 = 2 - 2 * ⟪ℓ.vel ζ, ℓ.vel ξ⟫ := by
    rw [@norm_sub_sq_real, n1, n2]; ring
  have e2 : ⟪(T.xf P.sf ℓ.toStdGraph ζ).1 - (T.xf P.sf ℓ.toStdGraph ξ).1, ℓ.vel ζ - ℓ.vel ξ⟫ =
      fm (ℓ.phase ξ) (ℓ.phase ζ) + (P.sf - (T.back (ℓ.phase ξ) + T.back (ℓ.phase ζ)) / 2) *
        ‖ℓ.vel ζ - ℓ.vel ξ‖ ^ 2 := by
    have : (T.xf P.sf ℓ.toStdGraph ζ).1 - (T.xf P.sf ℓ.toStdGraph ξ).1 =
        (ℓ.pos ζ - ℓ.pos ξ) + ((P.sf - T.back (ℓ.phase ζ)) • ℓ.vel ζ -
          (P.sf - T.back (ℓ.phase ξ)) • ℓ.vel ξ) := by
      change (ℓ.pos ζ + (P.sf - T.back (ℓ.phase ζ)) • ℓ.vel ζ) -
        (ℓ.pos ξ + (P.sf - T.back (ℓ.phase ξ)) • ℓ.vel ξ) = _
      module
    rw [this, inner_add_left, e1]
    change fm (ℓ.phase ξ) (ℓ.phase ζ) + _ = _
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      n1, n2, real_inner_comm (ℓ.vel ζ) (ℓ.vel ξ)]
    ring
  rw [e2]
  linarith

end Table

/-- The elementary inequality behind `lem:partner-map`: `Δ = q̃ - q`, `w` its component orthogonal
to `p`. If `⟪Δ, p̃-p⟫ ≥ s‖p̃-p‖²` and `‖Δ‖ ≤ s`, then `‖p̃-p‖ ≤ (2/s)‖w‖`. -/
lemma norm_sub_le_of_cone {p p' Δ : E3} {s : ℝ} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    (h : s * ‖p' - p‖ ^ 2 ≤ ⟪Δ, p' - p⟫) (hΔ : ‖Δ‖ ≤ s) :
    s / 2 * ‖p' - p‖ ≤ ‖Δ - ⟪Δ, p⟫ • p‖ := by
  have e : ⟪p, p' - p⟫ = -(‖p' - p‖ ^ 2 / 2) := by
    rw [@norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hp, hp',
      real_inner_comm p p']
    ring
  have h1 : ⟪Δ, p' - p⟫ = ⟪Δ - ⟪Δ, p⟫ • p, p' - p⟫ - ⟪Δ, p⟫ * (‖p' - p‖ ^ 2 / 2) := by
    rw [inner_sub_left, real_inner_smul_left, e]; ring
  have h2 := real_inner_le_norm (Δ - ⟪Δ, p⟫ • p) (p' - p)
  have h3 : -⟪Δ, p⟫ ≤ s := by
    have := abs_real_inner_le_norm Δ p
    rw [hp, mul_one] at this
    linarith [neg_abs_le ⟪Δ, p⟫]
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ‖p' - p‖ ^ 2 / 2)
  rcases (norm_nonneg (p' - p)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith

/-- The second elementary inequality: `Δ = v p₂ + e` with `p₂` within `η` of `p`. -/
lemma norm_perp_le_of_eq {p p₂ Δ e : E3} {v η : ℝ} (hp : ‖p‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (h : Δ = v • p₂ + e) (hη : ‖p₂ - p‖ ≤ η) :
    ‖Δ - ⟪Δ, p⟫ • p‖ ≤ 2 * η * (‖Δ‖ + ‖e‖) + 2 * ‖e‖ := by
  have hproj : ∀ x : E3, ‖x - ⟪x, p⟫ • p‖ ≤ 2 * ‖x‖ := fun x => by
    refine (norm_sub_le _ _).trans ?_
    have := abs_real_inner_le_norm x p
    rw [hp, mul_one] at this
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs]
    linarith
  have hv : |v| ≤ ‖Δ‖ + ‖e‖ := by
    have : v • p₂ = Δ - e := by rw [h]; abel
    have := (congrArg norm this).trans_le (norm_sub_le _ _)
    rwa [norm_smul, hp₂, mul_one, Real.norm_eq_abs] at this
  have e1 : Δ - ⟪Δ, p⟫ • p = v • ((p₂ - p) - ⟪p₂ - p, p⟫ • p) + (e - ⟪e, p⟫ • p) := by
    rw [h]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
    module
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hproj e))
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := (hproj (p₂ - p)).trans (mul_le_mul_of_nonneg_left hη two_pos.le)
  calc |v| * _ ≤ (‖Δ‖ + ‖e‖) * (2 * η) := mul_le_mul hv h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The inverse of the partner map is Lipschitz on small sets (first part of the proof of the paper
`lem:partner-map`). Here `ξ, ζ` are points of `ℓ` and `ξ', ζ'` their partners in `ℓ'`. -/
theorem partner_lipschitz (T : Table) (c : TableConst) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ηv C, 0 < ηv ∧ 1 ≤ C ∧ ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c →
      P.a = a → P.b = b → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D,
      ∀ ξ' ζ' u v,
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u →
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) ζ' v →
      ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ ηv → ‖ℓ.vel ζ - ℓ'.vel ζ'‖ ≤ ηv →
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ ηv →
      ‖ξ - ζ‖ ≤ C * ‖ξ' - ζ'‖ := by
  have hs := c.sf_pos
  obtain ⟨C, hC, hchart⟩ := T.flat_chart c ha hb
  have hK := StdGraph.two_le_Cab a b
  obtain ⟨K, eK⟩ : ∃ K, K = StdGraph.Cab a b := ⟨_, rfl⟩
  rw [← eK] at hK
  -- `‖ξ - ζ‖ ≤ L ‖w‖`
  obtain ⟨L, eL⟩ : ∃ L, L = K * (2 / c.sf) := ⟨_, rfl⟩
  have hL : 0 < L := by rw [eL]; positivity
  obtain ⟨N, eN⟩ : ∃ N, N = (1 + c.sf) * C := ⟨_, rfl⟩
  have hN : 0 < N := by rw [eN]; positivity
  obtain ⟨η, eη⟩ : ∃ η, η = min (min c.sf 1) (8 * C * L)⁻¹ := ⟨_, rfl⟩
  have hη : 0 < η := by rw [eη]; positivity
  have η1 : η ≤ c.sf := by rw [eη]; exact (min_le_left _ _).trans (min_le_left _ _)
  have η2 : η ≤ 1 := by rw [eη]; exact (min_le_left _ _).trans (min_le_right _ _)
  have η3 : η * (8 * C * L) ≤ 1 := by
    have : η ≤ (8 * C * L)⁻¹ := by rw [eη]; exact min_le_right _ _
    exact (le_mul_inv_iff₀ (by positivity)).1 (by rwa [one_mul])
  refine ⟨η, 12 * N * L + 1, hη, by nlinarith [mul_pos hN hL], ?_⟩
  rintro P ℓ ℓ' rfl rfl rfl hT h h' ξ hξ ζ hζ ξ' ζ' u v hu hv gξ gζ hd
  obtain ⟨Δ, eΔ⟩ : ∃ Δ, Δ = (T.xf P.sf ℓ.toStdGraph ζ).1 - (T.xf P.sf ℓ.toStdGraph ξ).1 := ⟨_, rfl⟩
  have d1 : ‖Δ‖ ≤ ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ := by
    rw [eΔ, norm_sub_rev]; exact norm_fst_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ)
  have d2 : ‖ℓ.vel ξ - ℓ.vel ζ‖ ≤ ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ :=
    norm_snd_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ)
  have d3 := (hchart P ℓ rfl rfl rfl hT h ξ hξ ζ hζ).2.2
  -- `w` controls `ξ - ζ`
  obtain ⟨w, ew⟩ : ∃ w, w = ‖Δ - ⟪Δ, ℓ.vel ξ⟫ • ℓ.vel ξ‖ := ⟨_, rfl⟩
  have w1 := norm_sub_le_of_cone (ℓ.norm_vel ξ) (ℓ.norm_vel ζ)
    (by rw [eΔ]; exact h.flat_cone hT hξ hζ) ((d1.trans hd).trans η1)
  rw [← ew] at w1
  have w2 : ‖ξ - ζ‖ ≤ L * w := by
    have k := (h.std.isGen.graph.C2bound ha hζ hξ).1.1
    rw [← eK, inv_mul_le_iff₀ (by linarith), norm_sub_rev] at k
    calc ‖ξ - ζ‖ ≤ K * ‖ℓ.vel ζ - ℓ.vel ξ‖ := k
      _ = L * (P.sf / 2 * ‖ℓ.vel ζ - ℓ.vel ξ‖) := by rw [eL]; field_simp
      _ ≤ L * w := mul_le_mul_of_nonneg_left w1 hL.le
  -- the partners
  obtain ⟨-, k2, k3⟩ := hchart P ℓ' rfl rfl rfl hT h' ξ' hu.mem ζ' hv.mem
  obtain ⟨y, ey⟩ : ∃ y, y = T.xf P.sf ℓ'.toStdGraph ξ' - T.xf P.sf ℓ'.toStdGraph ζ' := ⟨_, rfl⟩
  rw [← ey] at k3
  obtain ⟨e, ee⟩ : ∃ e : E3, e = -y.1 - u • y.2 := ⟨_, rfl⟩
  have hdec : Δ = (v - u) • ℓ'.vel ζ' + e := by
    rw [eΔ, ← hu.pos, ← hv.pos, ee, ey]
    change (T.xf P.sf ℓ'.toStdGraph ζ').1 + v • ℓ'.vel ζ' -
      ((T.xf P.sf ℓ'.toStdGraph ξ').1 + u • ℓ'.vel ξ') =
      (v - u) • ℓ'.vel ζ' + (-((T.xf P.sf ℓ'.toStdGraph ξ').1 - (T.xf P.sf ℓ'.toStdGraph ζ').1) -
        u • (ℓ'.vel ξ' - ℓ'.vel ζ'))
    module
  have he : ‖e‖ ≤ N * ‖ξ' - ζ'‖ := by
    have a1 := norm_fst_le y
    have a2 := norm_snd_le y
    have a3 : |u| ≤ P.sf := hu.abs_le.trans (by linarith)
    have a4 := mul_le_mul a3 a2 (norm_nonneg _) hs.le
    have a5 := mul_le_mul_of_nonneg_left k3 (by linarith : (0 : ℝ) ≤ 1 + P.sf)
    rw [ee]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, eN]
    linarith
  have hp : ‖ℓ'.vel ζ' - ℓ.vel ξ‖ ≤ 2 * η := by
    have := norm_sub_le_norm_sub_add_norm_sub (ℓ'.vel ζ') (ℓ.vel ζ) (ℓ.vel ξ)
    rw [norm_sub_rev (ℓ'.vel ζ') (ℓ.vel ζ), norm_sub_rev (ℓ.vel ζ) (ℓ.vel ξ)] at this
    linarith
  have w3 := norm_perp_le_of_eq (ℓ.norm_vel ξ) (ℓ'.norm_vel ζ') hdec hp
  rw [← ew] at w3
  have w0 : 0 ≤ w := by rw [ew]; exact norm_nonneg _
  have w4 : ‖Δ‖ ≤ C * (L * w) := (d1.trans d3).trans (mul_le_mul_of_nonneg_left w2 (by linarith))
  have w5 : 2 * (2 * η) * ‖Δ‖ ≤ w / 2 := by
    have := mul_le_mul_of_nonneg_left w4 hη.le
    have := mul_le_mul_of_nonneg_right η3 w0
    linarith
  have w6 : 2 * (2 * η) * ‖e‖ ≤ 4 * ‖e‖ := by
    have := mul_le_mul_of_nonneg_right η2 (norm_nonneg e)
    linarith
  have w7 : w ≤ 12 * (N * ‖ξ' - ζ'‖) := by linarith
  have w8 := mul_le_mul_of_nonneg_left w7 hL.le
  linarith [norm_nonneg (ξ' - ζ')]

/-- The area of a set is at most `C` times that of its image under a map whose inverse is
`K`-Lipschitz (the sets are arbitrary). -/
lemma exists_volume_le_of_expanding (K : ℝ) (hK : 0 ≤ K) : ∃ C, 1 ≤ C ∧
    ∀ (B : Set E2) (V : E2 → E2), (∀ ξ ∈ B, ∀ ζ ∈ B, ‖ξ - ζ‖ ≤ K * ‖V ξ - V ζ‖) →
      volume B ≤ ENNReal.ofReal C * volume (V '' B) := by
  refine ⟨K ^ 2 + 1, by nlinarith, fun B V h => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : E2 → E2, ∀ ξ ∈ B, g (V ξ) = ξ := by
    have hinj : InjOn V B := fun ξ hξ ζ hζ e => by
      have := h ξ hξ ζ hζ
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    exact ⟨Function.invFunOn V B, fun ξ hξ => hinj.leftInvOn_invFunOn hξ⟩
  have hL : LipschitzOnWith (Real.toNNReal K) g (V '' B) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨ζ, hζ, rfl⟩
    rw [hg ξ hξ, hg ζ hζ, Real.coe_toNNReal K hK, dist_eq_norm, dist_eq_norm]
    exact h ξ hξ ζ hζ
  have himg : g '' (V '' B) = B := by
    rw [image_image]
    exact (image_congr hg).trans (image_id' B)
  have h1 := hL.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [himg] at h1
  have hfr : ((Module.finrank ℝ E2 : ℕ) : ℝ) = 2 := by simp
  have : (μH[2] : Measure E2).IsAddHaarMeasure := by
    rw [← hfr]; exact isAddHaarMeasure_hausdorffMeasure
  have e := Measure.isAddLeftInvariant_eq_smul (volume : Measure E2) μH[2]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Measure.addHaarScalarFactor (volume : Measure E2) μH[2] := ⟨_, rfl⟩
  rw [← hκ] at e
  rw [e]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h2 : ((Real.toNNReal K : NNReal) : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (K ^ 2 + 1) := by
    rw [show ((Real.toNNReal K : NNReal) : ℝ≥0∞) = ENNReal.ofReal K from rfl,
      ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
  calc κ * μH[2] B ≤ κ * (ENNReal.ofReal (K ^ 2 + 1) * μH[2] (V '' B)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

/-- `∫_B ρ ≤ M |B|` for an arbitrary set `B` on which `ρ ≤ M`. -/
lemma withDensity_le_of_le {D B : Set E2} {ρ : E2 → ℝ} {M : ℝ} (hD : MeasurableSet D)
    (hρ : ContinuousOn ρ D) (hB : B ⊆ D) (hM : ∀ ξ ∈ B, ρ ξ ≤ M) :
    ((volume.restrict D).withDensity fun z => ENNReal.ofReal (ρ z)) B ≤
      ENNReal.ofReal M * volume B := by
  have hE : MeasurableSet (D ∩ ρ ⁻¹' Iic M) := by
    have k := hD.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hρ).measurable
      (measurableSet_Iic (a := M)))
    rwa [show D.domRestrict ρ ⁻¹' Iic M = Subtype.val ⁻¹' (ρ ⁻¹' Iic M) from rfl,
      Subtype.image_preimage_coe] at k
  obtain ⟨B', hB'⟩ : ∃ B', B' = toMeasurable volume B ∩ (D ∩ ρ ⁻¹' Iic M) := ⟨_, rfl⟩
  have hm : MeasurableSet B' := hB' ▸ (measurableSet_toMeasurable _ _).inter hE
  have hs : B ⊆ B' := hB' ▸ fun ξ hξ => ⟨subset_toMeasurable _ _ hξ, hB hξ, hM ξ hξ⟩
  refine (measure_mono hs).trans ?_
  rw [withDensity_apply _ hm]
  calc ∫⁻ z in B', ENNReal.ofReal (ρ z) ∂(volume.restrict D)
      ≤ ∫⁻ _ in B', ENNReal.ofReal M ∂(volume.restrict D) :=
        setLIntegral_mono' hm fun z hz => ENNReal.ofReal_le_ofReal (by rw [hB'] at hz; exact hz.2.2)
    _ = ENNReal.ofReal M * volume.restrict D B' := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal M * volume B := by
        refine mul_le_mul_right ((Measure.restrict_le_self _).trans ?_) _
        rw [← measure_toMeasurable B, hB']
        exact measure_mono inter_subset_left

/-- `∫_A ρ ≥ m |A ∩ D|` for an arbitrary set `A`, if `ρ ≥ m` on `D`. -/
lemma le_withDensity_of_le {D A : Set E2} {ρ : E2 → ℝ} {m : ℝ} (hD : MeasurableSet D)
    (hm : ∀ ξ ∈ D, m ≤ ρ ξ) : ENNReal.ofReal m * volume (A ∩ D) ≤
      ((volume.restrict D).withDensity fun z => ENNReal.ofReal (ρ z)) A := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (volume.restrict D).withDensity fun z => ENNReal.ofReal (ρ z) :=
    ⟨_, rfl⟩
  have hA := measurableSet_toMeasurable μ A
  have e : μ A = ∫⁻ z in toMeasurable μ A ∩ D, ENNReal.ofReal (ρ z) := by
    rw [← measure_toMeasurable A, ← Measure.restrict_restrict hA, ← withDensity_apply _ hA, ← hμ]
  rw [← hμ, e]
  calc ENNReal.ofReal m * volume (A ∩ D) ≤ ENNReal.ofReal m * volume (toMeasurable μ A ∩ D) := by
        gcongr; exact subset_toMeasurable _ _
    _ = ∫⁻ _ in toMeasurable μ A ∩ D, ENNReal.ofReal m := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' (hA.inter hD) fun z hz => ENNReal.ofReal_le_ofReal (hm z hz.2)

/-- **Paper `lem:partner-map`** Two points of `ℓ^♭` with the same partner in `ℓ'^♭` and with gaps of the
momenta at most `η_v` coincide, whatever their distance is. Moreover, let `V` map the points of
`S ⊂ D` to their partners in `ℓ'` (in the charts), with gaps of the momenta at most `η_v` and `S` of
diameter at most `η_v` on `Σ_♭`; then `V` is injective on `S` and
`𝔳_*(μ^♭_ℓ|_S) ≤ C_v (sup ρ / inf ρ') μ^♭_ℓ'`. It is stated in the charts and for arbitrary sets
`A`, so that no measurability of `V` is needed. -/
theorem partner_map (T : Table) (c : TableConst) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ηv C, 0 < ηv ∧ 1 ≤ C ∧ ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c →
      P.a = a → P.b = b → T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
      (∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ ξ' u v,
        T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u →
        T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) ξ' v →
        ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ ηv → ‖ℓ.vel ζ - ℓ'.vel ξ'‖ ≤ ηv → ξ = ζ) ∧
      ∀ (S : Set E2) (V : E2 → E2) (u : E2 → ℝ),
      S ⊆ ℓ.D → (∀ ξ ∈ S, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) (V ξ) (u ξ)) →
      (∀ ξ ∈ S, ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ ηv) →
      (∀ ξ ∈ S, ∀ ζ ∈ S, ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ ηv) →
      InjOn V S ∧ ∀ M m : ℝ,
      (∀ ξ ∈ S, ℓ.ρ ξ ≤ M) → 0 < m → (∀ ξ ∈ ℓ'.D, m ≤ ℓ'.ρ ξ) → ∀ A : Set E2,
      ((volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)) {ξ ∈ S | V ξ ∈ A} ≤
        ENNReal.ofReal (C * (M / m)) *
          ((volume.restrict ℓ'.D).withDensity fun z => ENNReal.ofReal (ℓ'.ρ z)) A := by
  obtain ⟨η, K, hη, hK, hlip⟩ := partner_lipschitz T c ha hb
  obtain ⟨C, hC, hvol⟩ := exists_volume_le_of_expanding K (by linarith)
  obtain ⟨Cf, hCf, hchart⟩ := T.flat_chart c ha hb
  have hCab := StdGraph.two_le_Cab a b
  obtain ⟨R, hR⟩ : ∃ R, R = Cf * (StdGraph.Cab a b * 2) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  refine ⟨η / R, C, by positivity, hC, ?_⟩
  have hηR : η / R ≤ η := div_le_self hη.le hR1
  intro P ℓ ℓ' hc hPa hPb hT h h'
  have huni : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ ξ' u v,
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u →
      T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) ξ' v →
      ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ η / R → ‖ℓ.vel ζ - ℓ'.vel ξ'‖ ≤ η / R → ξ = ζ := by
    intro ξ hξ ζ hζ ξ' u v hu hv gξ gζ
    have k1 : ‖ℓ.vel ζ - ℓ.vel ξ‖ ≤ 2 * (η / R) := by
      have := norm_sub_le_norm_sub_add_norm_sub (ℓ.vel ζ) (ℓ'.vel ξ') (ℓ.vel ξ)
      rw [norm_sub_rev (ℓ'.vel ξ')] at this
      linarith
    have k2 := (h.std.isGen.graph.C2bound (hPa ▸ ha) hζ hξ).1.1
    rw [hPa, hPb, inv_mul_le_iff₀ (by linarith), norm_sub_rev] at k2
    have hd : ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ η := by
      refine (hchart P ℓ hc hPa hPb hT h ξ hξ ζ hζ).2.2.trans ?_
      calc Cf * ‖ξ - ζ‖ ≤ Cf * (StdGraph.Cab a b * (2 * (η / R))) := by
            refine mul_le_mul_of_nonneg_left (k2.trans ?_) (by linarith)
            exact mul_le_mul_of_nonneg_left k1 (by linarith)
        _ = R * (η / R) := by rw [hR]; ring
        _ = η := mul_div_cancel₀ _ (by linarith)
    have k := hlip P ℓ ℓ' hc hPa hPb hT h h' ξ hξ ζ hζ _ _ _ _ hu hv (gξ.trans hηR)
      (gζ.trans hηR) hd
    rw [sub_self, norm_zero, mul_zero] at k
    exact sub_eq_zero.1 (norm_le_zero_iff.1 k)
  refine ⟨huni, fun S V u hS hV hgap hdiam => ⟨fun ξ hξ ζ hζ e => ?_, fun M m hM hm hm' A => ?_⟩⟩
  · exact huni ξ (hS hξ) ζ (hS hζ) (V ξ) _ _ (hV ξ hξ) (e ▸ hV ζ hζ) (hgap ξ hξ) (e ▸ hgap ζ hζ)
  replace hgap := fun ξ hξ => (hgap ξ hξ).trans hηR
  replace hdiam := fun ξ hξ ζ hζ => (hdiam ξ hξ ζ hζ).trans hηR
  obtain ⟨B, hB⟩ : ∃ B, B = {ξ ∈ S | V ξ ∈ A} := ⟨_, rfl⟩
  have hBS : B ⊆ S := hB ▸ fun _ hξ => hξ.1
  have hg := h.std.isGen.toIsGenStdPair
  have h1 := withDensity_le_of_le hg.graph.measurableSet hg.continuousOn_ρ (hBS.trans hS)
    fun ξ hξ => hM ξ (hBS hξ)
  have h2 := hvol B V fun ξ hξ ζ hζ =>
    hlip P ℓ ℓ' hc hPa hPb hT h h' ξ (hS (hBS hξ)) ζ (hS (hBS hζ)) _ _ _ _ (hV ξ (hBS hξ))
      (hV ζ (hBS hζ)) (hgap ξ (hBS hξ)) (hgap ζ (hBS hζ)) (hdiam ξ (hBS hξ) ζ (hBS hζ))
  have h3 : V '' B ⊆ A ∩ ℓ'.D := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨by rw [hB] at hξ; exact hξ.2, (hV ξ (hBS hξ)).mem⟩
  have h4 := le_withDensity_of_le (A := A) h'.std.isGen.graph.measurableSet hm'
  have e : ENNReal.ofReal (C * (M / m)) * ENNReal.ofReal m =
      ENNReal.ofReal M * ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul' hm.le, ← ENNReal.ofReal_mul' (by linarith : 0 ≤ C)]
    congr 1
    field_simp
  rw [← hB]
  calc _ ≤ ENNReal.ofReal M * volume B := h1
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * volume (A ∩ ℓ'.D)) := by
        gcongr; exact h2.trans (by gcongr)
    _ = ENNReal.ofReal (C * (M / m)) * (ENNReal.ofReal m * volume (A ∩ ℓ'.D)) := by
        rw [← mul_assoc, ← mul_assoc, e]
    _ ≤ _ := by gcongr

end Billiard3D
