module

public import Billiard3D.Coupling.FlatPairsCore

/-!
# The points of a pair on the section `Σ_♭` (Paper `eq:B-section`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ : E2}

/-- What `HasPast` gives at the point `ξ`: `𝔾(ξ) = Φ_u(w)` and `π_♭(𝔾(ξ)) = Φ_{s_♭}(w)` are on
the same free flight, with curvatures `𝐔_u(Θ)` and `𝐔_{s_♭}(Θ)`, where `u = T.back`. -/
lemma PastAt.flat {W : StdGraph} {w : E3 × E3} {u : ℝ} {Θ : E3 →ₗ[ℝ] E3} {s : ℝ} (hs : 0 < s)
    (h : T.PastAt (W.phase ξ) (W.B ξ : E3 →ₗ[ℝ] E3) s w u Θ) :
    T.xf s W ξ = flow0 s w ∧ T.Bf s W ξ = Uop s Θ := by
  rw [xf, piFlat, Bf, h.back_eq hs, h.carry hs.le hs.le]
  refine ⟨?_, rfl⟩
  conv_lhs => rw [h.eq]
  rw [flow0_flow0, add_sub_cancel]

/-- `‖𝐔_r(Θ)‖ ≤ r⁻¹` (Paper `eq:bound`). -/
lemma norm_Uop_flat_le {Θ : E3 →ₗ[ℝ] E3} (h0 : ∀ a, 0 ≤ ⟪a, Θ a⟫) {r : ℝ} (hr : 0 < r) (v : E3) :
    ‖Uop r Θ v‖ ≤ r⁻¹ * ‖v‖ := by
  rw [le_inv_mul_iff₀ hr]
  exact (resolvent_le hr.le h0 v).2

/-- The curvature of the leaf of a graph of the class `Γ` is at least `𝔞` on `p^⊥`. -/
lemma _root_.Billiard3D.Params.IsGraph.a_le_B_perp {W : StdGraph} (hW : P.IsGraph P.a W)
    (hξ : ξ ∈ W.D) {w : E3} (hw : ⟪w, W.vel ξ⟫ = 0) : P.a * ‖w‖ ^ 2 ≤ ⟪w, W.B ξ w⟫ := by
  obtain ⟨v, rfl⟩ : ∃ v, W.dpos ξ v = w := ⟨_, StdGraph.dpos_projE hw⟩
  have h1 := (hW.fderiv_mem_infCone hξ v).2
  rw [(StdGraph.hasFDerivAt_phase (hW.contDiffAt_of_mem hξ)).fderiv,
    ContinuousLinearMap.prod_apply, ← W.B_dpos] at h1
  change P.a * ‖W.dpos ξ v‖ ^ 2 + P.b * ‖W.B ξ (W.dpos ξ v)‖ ^ 2 ≤ _ at h1
  have := mul_nonneg P.b_pos.le (sq_nonneg ‖W.B ξ (W.dpos ξ v)‖)
  linarith

/-- The points of a pair: the last collision took place between `s_♭` and `τ_max` ago, `π_♭` maps
the leaf in `Σ_♭`, and the curvature of the leaf is at most the inverse of the time since the last
collision (Paper `eq:bound`). -/
theorem IsPair.flat_point (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    P.sf ≤ T.back (ℓ.phase ξ) ∧ T.back (ℓ.phase ξ) ≤ P.τmax ∧
    T.xf P.sf ℓ.toStdGraph ξ ∈ T.Sigma P.sf ∧
    ∀ v, ‖ℓ.B ξ v‖ ≤ (T.back (ℓ.phase ξ))⁻¹ * ‖v‖ := by
  have hs := P.sf_pos
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have hM := MPos_subset_M hw.mem
  have k := hT.const.flight w (M_subset_Omega hM)
  refine ⟨hw.le, ?_, ?_, fun v => ?_⟩
  · by_contra hlt
    exact hw.free ⟨k.1, by linarith [k.2]⟩
  · rw [(hw.flat hs).1]
    exact hT.const.sep.flow0_mem_sigma P.sf_lt_τmin hM
  · have := norm_Uop_flat_le hw.nonneg (hs.trans_le hw.le) v
    rwa [← hw.curv] at this

/-- The next collision of `π_♭(y)`, `y` in the leaf, is that of `y`. -/
theorem IsPair.flat_next (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) = T.tau1 (ℓ.phase ξ) + (T.back (ℓ.phase ξ) - P.sf) ∧
    (∀ i z, T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ↔
      T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ))) ∧
    3 * P.sf ≤ T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) ∧
    T.F (T.xf P.sf ℓ.toStdGraph ξ) = T.F (ℓ.phase ξ) := by
  have hs := P.sf_pos
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have hM := MPos_subset_M hw.mem
  have hc := (hT.const.flight w (M_subset_Omega hM)).1
  have h1 := hT.const.sep.le_tau1 hM hc
  have hu := hs.le.trans hw.le
  have hn : ¬ T.ColBy w P.sf := fun k => hw.free (k.mono hw.le)
  have e1 := tau1_flow0 hu hw.free hc
  have e2 := fun i z => isCol_tau1_flow0 (i := i) (z := z) hu hw.free hc
  have e3 := post_flow0 hu hw.free hc
  rw [← hw.eq] at e1 e2 e3
  have e4 : T.tau1 (flow0 P.sf w) = T.tau1 w - P.sf := tau1_flow0 hs.le hn hc
  rw [(hw.flat hs).1]
  refine ⟨by rw [e4, e1]; ring, fun i z => ?_, ?_, ?_⟩
  · rw [e2, isCol_tau1_flow0 hs.le hn hc]
  · have : P.τmin = 4 * P.sf := by unfold TableConst.sf; ring
    linarith
  · exact (post_flow0 hs.le hn hc).trans e3.symm

/-- **Paper `eq:B-section`** For `x = (q,p) = π_♭(𝔾(ξ))`, `𝔞 ≤ B_ℓ(x) ≤ s_♭⁻¹` on `p^⊥`; moreover
`B_ℓ(x)` is symmetric, it vanishes on `p`, and the curvature of the leaf at `ξ` is obtained from
`B_ℓ(x)` by a free flight. -/
theorem IsPair.B_section (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    (∀ u v, ⟪T.Bf P.sf ℓ.toStdGraph ξ u, v⟫ = ⟪u, T.Bf P.sf ℓ.toStdGraph ξ v⟫) ∧
    T.Bf P.sf ℓ.toStdGraph ξ (ℓ.vel ξ) = 0 ∧
    (∀ w, ⟪w, ℓ.vel ξ⟫ = 0 → P.a * ‖w‖ ^ 2 ≤ ⟪w, T.Bf P.sf ℓ.toStdGraph ξ w⟫) ∧
    opN (T.Bf P.sf ℓ.toStdGraph ξ) ≤ P.sf⁻¹ ∧
    Uop (T.back (ℓ.phase ξ) - P.sf) (T.Bf P.sf ℓ.toStdGraph ξ) = (ℓ.B ξ : E3 →ₗ[ℝ] E3) := by
  have hs := P.sf_pos
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have hu := hs.le.trans hw.le
  have hunit := hw.isUnit hs.le
  have hsymm := Uop_symm hunit hw.symm
  have h0 := Uop_nonneg hs.le hunit hw.nonneg
  have hB : Uop (T.back (ℓ.phase ξ) - P.sf) (Uop P.sf Θ) = (ℓ.B ξ : E3 →ₗ[ℝ] E3) :=
    (Uop_Uop_sub hunit (hw.isUnit hu)).2.trans hw.curv.symm
  rw [(hw.flat hs).2]
  refine ⟨hsymm, ?_, fun v hv => ?_, ?_, hB⟩
  · rw [show ℓ.vel ξ = w.2 from hw.snd_eq.symm]
    exact Uop_apply_of_eq_zero hw.zero
  · have k := inner_Uop_le_self (sub_nonneg.2 hw.le) hsymm h0 v
    rw [hB] at k
    exact (h.std.isGen.graph.a_le_B_perp hξ hv).trans k
  · exact ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hs).le (norm_Uop_flat_le hw.nonneg hs)

/-- A standard child of a pair is a pair. -/
theorem IsPair.child {t : ℝ} (h : T.IsPair P ℓ) (hc : T.IsChild P ℓ t ℓ')
    (hs : P.IsStdPairOf T ℓ') : T.IsPair P ℓ' := by
  obtain ⟨ℓ₀, s, h₀, hr, hd, hcol⟩ := h.desc
  refine ⟨hs, ℓ₀, s + t, h₀, hr, hd.child hc, fun y hy => ?_⟩
  obtain ⟨i, z, Ds, hst, hD, hsub⟩ := hc.sub
  have ht : 0 ≤ t := by linarith [hst.le_t, P.τmin_pos]
  have hDs : Ds ⊆ ℓ.D := by
    rcases hD with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
    exacts [fun _ k => k.1, fun _ k => k.1, subset_rfl]
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ := hsub hy
  obtain ⟨x, hx, hcb, e⟩ := hcol _ (ℓ.mem_leaf (hDs hξ))
  refine ⟨x, hx, hcb.mono (by linarith), ?_⟩
  -- finitely many collisions in finite time
  obtain ⟨τ, hg⟩ := T.exists_sepBound
  have hgap : T.GapBound τ := ⟨hg.1, fun _ hy _ ht =>
    (hg.le_tau1 (MPos_subset_M hy) ⟨_, ht⟩).trans ((isLeast_tau1 ⟨_, ht⟩).2 ht)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((s + t) / τ)
  have hp : ‖x.2‖ = 1 := by
    obtain ⟨η, -, rfl⟩ := hx
    exact ℓ₀.norm_vel η
  rw [flow_add hd.time_nonneg ht ⟨n, hgap.settled hp ((div_lt_iff₀ hg.1).1 hn)⟩, e]

/-- A step, on the section `Σ_♭`: if no point of the leaf of `ℓ` whose image is in the leaf of the
child collides, then the points of the child and the curvatures of the fronts on `Σ_♭` are those of
`ℓ`; otherwise they are their images under `𝓕_♭`, and the curvature changes according to
`eq:B-evol`. -/
theorem IsPair.flat_child (hT : T.Adm P) (h : T.IsPair P ℓ) {t : ℝ} (hc : T.IsChild P ℓ t ℓ')
    (hs : P.IsGenStdPairOf T ℓ') {ζ : E2} (hζ : ζ ∈ ℓ'.D) (hξ : ξ ∈ ℓ.D)
    (he : ℓ'.phase ζ = T.flow t (ℓ.phase ξ)) :
    (¬ T.ColBy (ℓ.phase ξ) t ∧ T.xf P.sf ℓ'.toStdGraph ζ = T.xf P.sf ℓ.toStdGraph ξ ∧
      T.Bf P.sf ℓ'.toStdGraph ζ = T.Bf P.sf ℓ.toStdGraph ξ) ∨
    (T.ColBy (ℓ.phase ξ) t ∧
      T.xf P.sf ℓ'.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ) ∧
      ∃ i z, ∃ hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)),
        T.Bf P.sf ℓ'.toStdGraph ζ =
          Uop P.sf (thetaOp (T.radius i)⁻¹ (hit hk).normal (ℓ.vel ξ)
            (Uop (hit hk).τ (T.Bf P.sf ℓ.toStdGraph ξ)))) := by
  have hs0 := P.sf_pos
  have hτ := P.τmin_pos
  obtain ⟨i, z, Ds, hst, hsub⟩ := hc.exists_starStep hT
  obtain ⟨ξ₀, hξ₀, he₀⟩ := hsub ζ hζ
  obtain rfl : ξ = ξ₀ := hst.eq_of_flow_eq hξ₀ hξ (he.symm.trans he₀)
  obtain ⟨w, Θ, hw⟩ := (h.hasPast hT).past ξ hξ
  have hu := hs0.le.trans hw.le
  obtain ⟨f1, f2⟩ := hw.flat hs0
  rcases (hst.star.dichotomy hst.const hst.gen hst.small₀ hst.step).2 with hno | hcb
  · left
    have hw' := hw.free_flight hs0.le hst.t_nonneg (hno ξ hξ₀)
    rw [← flow_eq_flow0 (hno ξ hξ₀), ← he, ← hst.child_free hs hsub hζ hξ₀ he hno] at hw'
    obtain ⟨g1, g2⟩ := hw'.flat hs0
    exact ⟨hno ξ hξ₀, g1.trans f1.symm, g2.trans f2.symm⟩
  · right
    have hcb := hcb ξ hξ₀
    obtain ⟨hcp, hw'⟩ := hst.child_col hs hsub hζ hξ₀ he hcb
    obtain ⟨g1, g2⟩ := hw'.flat hs0
    obtain ⟨n1, n2, -, n4⟩ := h.flat_next hT hξ
    have hk := (n2 i z).2 (hst.step.col ξ hξ (hcb.mono (by linarith))).1
    refine ⟨hcb, ?_, i, z, hk, ?_⟩
    · rw [g1, Fb, n4, hT.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M hw'.mem)]
    · have hpt : (hit hk).point = T.qAt ℓ.toStdGraph i z ξ := by
        change (T.xf P.sf ℓ.toStdGraph ξ).1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) •
          (T.xf P.sf ℓ.toStdGraph ξ).2 = ℓ.pos ξ + T.tauAt ℓ.toStdGraph i z ξ • ℓ.vel ξ
        rw [n1, hcp.tau1_eq]
        simp only [xf, piFlat, flow0, StdGraph.phase]
        module
      have hn : (hit hk).normal = T.nAt ℓ.toStdGraph i z ξ := by rw [Hit.normal, hpt]; rfl
      have hX : Uop (hit hk).τ (T.Bf P.sf ℓ.toStdGraph ξ) = T.curvX ℓ.toStdGraph i z ξ := by
        have hr : 0 ≤ T.tauAt ℓ.toStdGraph i z ξ + T.back (ℓ.phase ξ) :=
          add_nonneg hcp.tau_nonneg hu
        have k1 := (Uop_Uop_sub (hw.isUnit hs0.le) (hw.isUnit hr)).2
        have k2 := hw.carry hs0.le hr
        rw [add_sub_cancel_right] at k2
        rw [hit_τ, n1, hcp.tau1_eq, f2, curvX, k2, ← k1, add_sub_assoc]
      rw [g2, hn, hX]
      rfl

/-- The charts `ξ ↦ π_♭(𝔾(ξ))` of `ℓ^♭` are bi-Lipschitz, with constants that depend only on the
table and on the parameters `a, b`. -/
theorem flat_chart (T : Table) (c : TableConst) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ C, 1 ≤ C ∧
    ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c → P.a = a → P.b = b → T.Adm P → T.IsPair P ℓ →
      ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      |T.back (ℓ.phase ξ) - T.back (ℓ.phase ξ')| ≤ C * ‖ξ - ξ'‖ ∧
      C⁻¹ * ‖ξ - ξ'‖ ≤ ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ∧
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ C * ‖ξ - ξ'‖ := by
  have h2 := StdGraph.two_le_Cab a b
  have hCy := (c.Y_nonneg hb).2.2.2
  have hτ := c.τmax_pos
  obtain ⟨K, hK⟩ : ∃ K, K = StdGraph.Cab a b := ⟨_, rfl⟩
  rw [← hK] at h2
  have hK0 : 0 < K := by linarith
  have p1 : 0 ≤ c.τmax * K := by positivity
  have p2 : 0 ≤ c.Cy b * K := by positivity
  refine ⟨K + c.τmax * K + c.Cy b * K, by linarith, ?_⟩
  rintro P ℓ rfl rfl rfl hT h ξ hξ ξ' hξ'
  have hp := h.hasPast hT
  obtain ⟨⟨v1, v2⟩, -, q2⟩ := h.std.isGen.graph.C2bound ha hξ hξ'
  rw [← hK] at v1 v2 q2
  have hl := (hp.lip ξ hξ ξ' hξ').trans (mul_le_mul_of_nonneg_left q2 hCy)
  have hd := norm_nonneg (ξ - ξ')
  obtain ⟨b1, b2, -⟩ := h.flat_point hT hξ
  have hs := P.sf_pos
  have e1 : (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ').1 = (ℓ.pos ξ - ℓ.pos ξ') +
      ((P.sf - T.back (ℓ.phase ξ)) • (ℓ.vel ξ - ℓ.vel ξ') -
        (T.back (ℓ.phase ξ) - T.back (ℓ.phase ξ')) • ℓ.vel ξ') := by
    change (ℓ.pos ξ + (P.sf - T.back (ℓ.phase ξ)) • ℓ.vel ξ) -
      (ℓ.pos ξ' + (P.sf - T.back (ℓ.phase ξ')) • ℓ.vel ξ') = _
    module
  have e2 : (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ').2 = ℓ.vel ξ - ℓ.vel ξ' := rfl
  have k1 : 0 ≤ P.τmax * K * ‖ξ - ξ'‖ := by positivity
  have k2 : 0 ≤ P.Cy P.b * K * ‖ξ - ξ'‖ := by positivity
  have k3 : 0 ≤ K * ‖ξ - ξ'‖ := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (inv_anti₀ hK0 (by linarith)) hd).trans (v1.trans ?_)
    rw [← e2]; exact norm_snd_le _
  · refine (Prod.norm_def _).trans_le (max_le ?_ (by rw [e2]; linarith))
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have n1 := norm_sub_le ((P.sf - T.back (ℓ.phase ξ)) • (ℓ.vel ξ - ℓ.vel ξ'))
      ((T.back (ℓ.phase ξ) - T.back (ℓ.phase ξ')) • ℓ.vel ξ')
    rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at n1
    have n2 : |P.sf - T.back (ℓ.phase ξ)| ≤ P.τmax := abs_le.2 ⟨by linarith, by linarith⟩
    have n3 := mul_le_mul n2 v2 (norm_nonneg _) hτ.le
    linarith

/-- `μ^♭_ℓ` is the image of `ρ dξ` on `D` under the chart of `ℓ^♭`. -/
theorem IsPair.flatMeas_eq (hT : T.Adm P) (h : T.IsPair P ℓ) :
    AEMeasurable (T.piFlat P.sf) ℓ.meas ∧
    AEMeasurable (T.xf P.sf ℓ.toStdGraph)
      ((volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)) ∧
    T.flatMeas P.sf ℓ = Measure.map (T.xf P.sf ℓ.toStdGraph)
      ((volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z)) := by
  obtain ⟨C, hC, hchart⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hW := h.std.isGen.graph
  have hD := hW.measurableSet
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (volume.restrict ℓ.D).withDensity fun z => ENNReal.ofReal (ℓ.ρ z) :=
    ⟨_, rfl⟩
  have hac : μ ≪ volume.restrict ℓ.D := hμ ▸ withDensity_absolutelyContinuous _ _
  have hph : ContinuousOn ℓ.phase ℓ.D := hW.continuousOn_phase.mono subset_closure
  have hxf : ContinuousOn (T.xf P.sf ℓ.toStdGraph) ℓ.D := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal C)
      fun ξ hξ ξ' hξ' => ?_).continuousOn
    rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
    exact (hchart P ℓ rfl rfl rfl hT h ξ hξ ξ' hξ').2.2
  have m1 : AEMeasurable ℓ.phase μ := (hph.aemeasurable hD).mono_ac hac
  have m2 : AEMeasurable (T.xf P.sf ℓ.toStdGraph) μ := (hxf.aemeasurable hD).mono_ac hac
  -- the inverse of the chart
  obtain ⟨κ, hκ⟩ : ∃ κ : E3 × E3 → E2, κ = fun x => projE (ℓ.rot.symm (x.1 - ℓ.center)) :=
    ⟨_, rfl⟩
  have hκc : Continuous κ := by rw [hκ]; fun_prop
  have hκi : ∀ ξ, κ (ℓ.phase ξ) = ξ := fun ξ => by
    rw [hκ]
    change projE (ℓ.rot.symm (ℓ.center + ℓ.rot (inclE ξ + ℓ.G ξ • e3) - ℓ.center)) = ξ
    rw [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply, map_add, map_smul, projE_inclE,
      projE_e3, smul_zero, add_zero]
  have hleaf : MeasurableSet ℓ.leaf := hD.image_of_continuousOn_injOn hph
    fun ξ _ ξ' _ e => by rw [← hκi ξ, e, hκi]
  have hmeas : ℓ.meas = Measure.map ℓ.phase μ := by rw [hμ]; rfl
  have hae : ∀ᵐ x ∂ℓ.meas, x ∈ ℓ.leaf := by
    rw [hmeas]
    refine (ae_map_iff (p := (· ∈ ℓ.leaf)) m1 hleaf).2 (hac.ae_le ?_)
    filter_upwards [ae_restrict_mem hD] with ξ hξ using ℓ.mem_leaf hξ
  have hid : Measure.map κ ℓ.meas = μ := by
    rw [hmeas, AEMeasurable.map_map_of_aemeasurable hκc.aemeasurable m1,
      show κ ∘ ℓ.phase = id from funext hκi, Measure.map_id]
  have m3 : AEMeasurable (T.piFlat P.sf) ℓ.meas := by
    have k : AEMeasurable (T.xf P.sf ℓ.toStdGraph ∘ κ) ℓ.meas :=
      (hid.symm ▸ m2 : AEMeasurable _ (Measure.map κ ℓ.meas)).comp_measurable hκc.measurable
    refine k.congr ?_
    filter_upwards [hae] with x hx
    obtain ⟨ξ, -, rfl⟩ := hx
    change T.xf P.sf ℓ.toStdGraph (κ (ℓ.phase ξ)) = _
    rw [hκi]; rfl
  rw [← hμ]
  refine ⟨m3, m2, ?_⟩
  rw [flatMeas]
  rw [hmeas] at m3 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable m3 m1]
  rfl

end Table

end Billiard3D
