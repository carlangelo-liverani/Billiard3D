module

public import Billiard3D.Persistence.MismatchTube
public import Billiard3D.Persistence.MismatchBounds
public import Billiard3D.Coupling.GrowChain

/-!
# The derivative of the time elapsed since the last collision (for Paper `prop:persistence`)

On the leaf of a pair the derivative of `back` is Hölder, with a constant inversely proportional to
the cosine of the angle at the last collision.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {ξ ζ : E2}

/-- The state just after the last collision of the point `ξ` of a pair. -/
def lastCol (T : Table) (ℓ : StdPair) (ξ : E2) : E3 × E3 :=
  flow0 (-T.back (ℓ.phase ξ)) (ℓ.phase ξ)

lemma lastCol_fst (ξ : E2) : (T.lastCol ℓ ξ).1 = ℓ.tube (ξ, -T.back (ℓ.phase ξ)) := rfl

/-- The cosine of the angle at the last collision is at least `c`. -/
def LastCos (T : Table) (c : ℝ) (ℓ : StdPair) (ξ : E2) : Prop :=
  ∀ i z, ‖(T.lastCol ℓ ξ).1 - T.ctr i z‖ = T.radius i →
    c * T.radius i ≤ ⟪ℓ.vel ξ, (T.lastCol ℓ ξ).1 - T.ctr i z⟫

lemma IsPair.continuousAt_lastCol (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) :
    ContinuousAt (T.lastCol ℓ) ξ := by
  have h1 := h.continuousAt_phase hξ
  have h2 := h.continuousAt_back hT hξ
  change ContinuousAt (fun ζ => ((ℓ.phase ζ).1 + (-T.back (ℓ.phase ζ)) • (ℓ.phase ζ).2,
    (ℓ.phase ζ).2)) ξ
  exact (h1.fst.add (h2.neg.smul h1.snd)).prodMk h1.snd

/-- The last collision points are on the obstacle, hence the derivative of `back`. -/
lemma IsPair.back_deriv (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {m : E2 →L[ℝ] ℝ}
    (hm : HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ) {i : Fin T.k} {z : Fin 3 → ℤ}
    (hi : ‖(T.lastCol ℓ ξ).1 - T.ctr i z‖ = T.radius i) (v : E2) :
    m v * ⟪ℓ.vel ξ, (T.lastCol ℓ ξ).1 - T.ctr i z⟫ =
      ⟪ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, 0), (T.lastCol ℓ ξ).1 - T.ctr i z⟫ := by
  have h1 : HasFDerivAt (fun ζ => (ζ, -T.back (ℓ.phase ζ)))
      ((ContinuousLinearMap.id ℝ E2).prod (-m)) ξ := (hasFDerivAt_id ξ).prodMk hm.neg
  have h2 := HasFDerivAt.comp (g := ℓ.tube) ξ (StdGraph.hasFDerivAt_tube (W := ℓ.toStdGraph)
    (x := (ξ, -T.back (ℓ.phase ξ))) (h.contDiffAt_G hξ)) h1
  have h3 := (h2.sub_const (T.ctr i z)).norm_sq
  have hobs : ∀ᶠ ζ in 𝓝 ξ, ‖(T.lastCol ℓ ζ).1 - T.ctr i z‖ = T.radius i := by
    refine (tendsto_nhdsWithin_iff.2 ⟨h.continuousAt_lastCol hT hξ, ?_⟩).eventually
      (hT.const.sep.eventually_obs hi)
    filter_upwards [h.std.isGen.graph.mem_nhds hξ] with ζ hζ using
      MPos_subset_M (h.base hT hζ).1
  have h4 : HasFDerivAt (fun ζ => ‖(ℓ.tube ∘ fun ζ => (ζ, -T.back (ℓ.phase ζ))) ζ - T.ctr i z‖ ^ 2)
      (0 : E2 →L[ℝ] ℝ) ξ := by
    refine (hasFDerivAt_const (T.radius i ^ 2) ξ).congr_of_eventuallyEq ?_
    filter_upwards [hobs] with ζ hζ
    change ‖(T.lastCol ℓ ζ).1 - T.ctr i z‖ ^ 2 = _
    rw [hζ]
  have h5 := congrArg (fun f : E2 →L[ℝ] ℝ => f v) (h3.unique h4)
  have e1 : ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, -m v) =
      ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, 0) - m v • ℓ.vel ξ := by
    simp only [StdGraph.dtube_apply]; module
  have h6 : 2 * ⟪(T.lastCol ℓ ξ).1 - T.ctr i z, ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, -m v)⟫ = 0 := by
    rw [lastCol_fst, inner_sub_left]
    simpa using h5
  rw [e1, inner_sub_right, real_inner_smul_right, real_inner_comm,
    real_inner_comm (ℓ.vel ξ)] at h6
  linarith

/-- The derivative of `back` is bounded. -/
lemma IsPair.back_deriv_le (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |T.back (ℓ.phase ζ) - T.back (ℓ.phase ζ')| ≤ C * ‖ζ - ζ'‖)
    {m : E2 →L[ℝ] ℝ} (hm : HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ) (v : E2) :
    |m v| ≤ C * ‖v‖ := by
  have hL : LipschitzOnWith ⟨C, hC⟩ (fun ζ => T.back (ℓ.phase ζ)) ℓ.D :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm]; exact hlip a ha b hb
  exact m.le_of_opNorm_le (hm.le_of_lipschitzOn (h.std.isGen.graph.mem_nhds hξ) hL) v

/-- See the docstring of the file. -/
theorem back_grad (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ C r₀, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
    ∀ (P : Params) (ℓ : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
      T.Adm P → T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, ∀ (m m' : E2 →L[ℝ] ℝ) (c₀ r : ℝ),
      HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ →
      HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m' ζ → T.LastCos c₀ ℓ ξ → 0 < r → r ≤ r₀ →
      ‖ξ - ζ‖ ≤ r → ∀ v, c₀ * |m v - m' v| ≤ C * r ^ γ * ‖v‖ := by
  have hτ := c.τmax_pos
  have hτm := c.τmin_pos
  obtain ⟨R, hR⟩ := Finite.exists_le fun i : Fin T.k => (T.radius i)⁻¹
  obtain ⟨C₁, hC₁, hchart⟩ := T.flat_chart c ha hb
  -- the constants
  obtain ⟨N, hN⟩ : ∃ N, N = 2 + 2 * Z * c.τmax := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * b⁻¹ + 2 * Z + c.τmax * (4 * Z * b⁻¹ + 2 * Z) + 2 * b⁻¹ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 2 + c.τmax * (2 * b⁻¹) + C₁ := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = A * (2 * C₁) ^ γ + |R| * N * L + C₁ * (2 * b⁻¹) +
    C₁ * (|R| * L) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min ((2 * C₁)⁻¹) (c.τmin / (2 * L)) := ⟨_, rfl⟩
  have r1 : r₀ ≤ (2 * C₁)⁻¹ := hr₀ ▸ min_le_left _ _
  have r2 : r₀ ≤ c.τmin / (2 * L) := hr₀ ▸ min_le_right _ _
  refine ⟨1 + C₂, r₀, by linarith, by rw [hr₀]; positivity, r1.trans ?_, ?_⟩
  · rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  rintro P ℓ rfl rfl rfl rfl rfl hT h ξ hξ ζ hζ m m' c₀ r hm hm' hcos hr hrr hd v
  have hg := h.std.isGen.graph
  have hs := hg.smallLeaf P.a_pos.le
  have hrC : C₁ * r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (hrr.trans r1) (by linarith : 0 ≤ C₁)
    refine this.trans (le_of_eq ?_); field_simp
  have hrL : L * r ≤ P.τmin / 2 := by
    have := mul_le_mul_of_nonneg_left (hrr.trans r2) hL0.le
    refine this.trans (le_of_eq ?_); field_simp
  have hr1 : r ≤ 1 := by nlinarith
  have hrγ : r ≤ r ^ P.γ := Real.self_le_rpow_of_le_one hr.le hr1 (by linarith [P.γ_lt])
  have hrγ0 : 0 ≤ r ^ P.γ := hr.le.trans hrγ
  have hback := (hchart P ℓ rfl rfl rfl hT h ξ hξ ζ hζ).1
  have hb1 := hback.trans (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ C₁))
  have t1 := (h.hasPast hT).back_le hT hξ
  have t2 := (h.hasPast hT).back_le hT hζ
  have t3 := P.sf_pos.trans_le (h.flat_point hT hξ).1
  have t4 := P.sf_pos.trans_le (h.flat_point hT hζ).1
  -- the last collision points
  have hp1 : ‖ℓ.pos ξ - ℓ.pos ζ‖ ≤ 2 * r := (hs.norm_pos_sub_le hζ hξ).trans (by linarith)
  have hv1 : ‖ℓ.vel ξ - ℓ.vel ζ‖ ≤ 2 * P.b⁻¹ * r := (hs.norm_vel_sub_le hζ hξ).trans
    (mul_le_mul_of_nonneg_left hd (by have := P.b_pos; positivity))
  have hq : ‖(T.lastCol ℓ ξ).1 - (T.lastCol ℓ ζ).1‖ ≤ L * r := by
    have e : (T.lastCol ℓ ξ).1 - (T.lastCol ℓ ζ).1 = (ℓ.pos ξ - ℓ.pos ζ) -
        T.back (ℓ.phase ξ) • (ℓ.vel ξ - ℓ.vel ζ) -
        (T.back (ℓ.phase ξ) - T.back (ℓ.phase ζ)) • ℓ.vel ζ := by
      change (ℓ.pos ξ + (-T.back (ℓ.phase ξ)) • ℓ.vel ξ) -
        (ℓ.pos ζ + (-T.back (ℓ.phase ζ)) • ℓ.vel ζ) = _
      module
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, ℓ.norm_vel, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos t3, hL]
    have := mul_le_mul t1 hv1 (norm_nonneg _) hτ.le
    linarith
  obtain ⟨-, i, z, hi, -⟩ := (h.base hT hξ).1
  obtain ⟨-, j, w, hj, -⟩ := (h.base hT hζ).1
  change ‖(T.lastCol ℓ ξ).1 - T.ctr i z‖ = T.radius i at hi
  change ‖(T.lastCol ℓ ζ).1 - T.ctr j w‖ = T.radius j at hj
  have hne : (i, z) = (j, w) := by
    by_contra hne
    have k1 := hT.const.sep.far hi hne
    have k2 := norm_add_le ((T.lastCol ℓ ξ).1 - (T.lastCol ℓ ζ).1) ((T.lastCol ℓ ζ).1 - T.ctr j w)
    rw [sub_add_sub_cancel, hj] at k2
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
  have hR0 := T.radius_pos i
  have hRi : (T.radius i)⁻¹ ≤ |R| := (hR i).trans (le_abs_self R)
  have hRi' : 1 ≤ |R| * T.radius i := by
    have := mul_le_mul_of_nonneg_right hRi hR0.le
    rwa [inv_mul_cancel₀ hR0.ne'] at this
  have k1 := h.back_deriv hT hξ hm hi v
  have k2 := h.back_deriv hT hζ hm' hj v
  have k3 := hcos i z hi
  obtain ⟨y, hy⟩ : ∃ y, y = (T.lastCol ℓ ξ).1 - T.ctr i z := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = (T.lastCol ℓ ζ).1 - T.ctr i z := ⟨_, rfl⟩
  have hyy : ‖y - y'‖ ≤ L * r := by rw [hy, hy', sub_sub_sub_cancel_right]; exact hq
  rw [← hy] at k1 k3 hi
  rw [← hy'] at k2 hj
  obtain ⟨d, hdd⟩ : ∃ d, d = ℓ.dtube (ξ, -T.back (ℓ.phase ξ)) (v, 0) := ⟨_, rfl⟩
  obtain ⟨d', hdd'⟩ : ∃ d', d' = ℓ.dtube (ζ, -T.back (ℓ.phase ζ)) (v, 0) := ⟨_, rfl⟩
  rw [← hdd] at k1
  rw [← hdd'] at k2
  have hv0 := norm_nonneg v
  have hd' : ‖d'‖ ≤ N * ‖v‖ := by
    rw [hdd', hN]
    exact h.norm_dtube_le hζ (by rw [abs_neg, abs_of_pos t4]; exact t2) v
  have hdd2 : ‖d - d'‖ ≤ A * (2 * C₁) ^ P.γ * r ^ P.γ * ‖v‖ := by
    have k := hg.norm_dtube_sub_le P.a_pos.le (x := (ξ, -T.back (ℓ.phase ξ)))
      (x₀ := (ζ, -T.back (ℓ.phase ζ))) (r := C₁ * r) (U := P.τmax) hξ hζ (by positivity) hrC
      (hd.trans (le_mul_of_one_le_left hr.le hC₁))
      (by rw [neg_sub_neg, abs_sub_comm]; exact hb1)
      (by rw [abs_neg, abs_of_pos t4]; exact t2)
    rw [← hA, ← mul_assoc, Real.mul_rpow (by positivity) hr.le, ← mul_assoc] at k
    rw [hdd, hdd', ← sub_apply]
    refine (ContinuousLinearMap.le_of_opNorm_le _ k _).trans (le_of_eq ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_left hv0]
  have hm1 := h.back_deriv_le hζ (by linarith) (fun x hx y hy =>
    (hchart P ℓ rfl rfl rfl hT h x hx y hy).1) hm' v
  -- the estimate
  have key : (m v - m' v) * ⟪ℓ.vel ξ, y⟫ = ⟪d - d', y⟫ + ⟪d', y - y'⟫ -
      m' v * (⟪ℓ.vel ξ - ℓ.vel ζ, y⟫ + ⟪ℓ.vel ζ, y - y'⟫) := by
    simp only [inner_sub_left, inner_sub_right]
    linear_combination k1 - k2
  have e1 : |⟪d - d', y⟫| ≤ A * (2 * C₁) ^ P.γ * r ^ P.γ * ‖v‖ * T.radius i :=
    (abs_real_inner_le_norm _ _).trans (by rw [hi]; gcongr)
  have e2 : |⟪d', y - y'⟫| ≤ N * ‖v‖ * (L * r) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hd' hyy (norm_nonneg _) (by positivity))
  have e3 : |⟪ℓ.vel ξ - ℓ.vel ζ, y⟫| ≤ 2 * P.b⁻¹ * r * T.radius i :=
    (abs_real_inner_le_norm _ _).trans (by rw [hi]; gcongr)
  have e4 : |⟪ℓ.vel ζ, y - y'⟫| ≤ L * r := (abs_real_inner_le_norm _ _).trans
    (by rw [ℓ.norm_vel, one_mul]; exact hyy)
  have hmul : |m v - m' v| * (c₀ * T.radius i) ≤ C₂ * r ^ P.γ * ‖v‖ * T.radius i := by
    have f1 : |m v - m' v| * (c₀ * T.radius i) ≤ |(m v - m' v) * ⟪ℓ.vel ξ, y⟫| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (k3.trans (le_abs_self _)) (abs_nonneg _)
    refine f1.trans ?_
    rw [key]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul]
    have f2 : |m' v| * |⟪ℓ.vel ξ - ℓ.vel ζ, y⟫ + ⟪ℓ.vel ζ, y - y'⟫| ≤
        C₁ * ‖v‖ * (2 * P.b⁻¹ * r * T.radius i + L * r) :=
      mul_le_mul hm1 ((abs_add_le _ _).trans (add_le_add e3 e4)) (abs_nonneg _) (by positivity)
    have hb' := inv_pos.2 P.b_pos
    have g1 : N * ‖v‖ * (L * r) ≤ |R| * N * L * r ^ P.γ * ‖v‖ * T.radius i := by
      calc _ = 1 * (N * L * ‖v‖ * r) := by ring
        _ ≤ (|R| * T.radius i) * (N * L * ‖v‖ * r ^ P.γ) := by gcongr
        _ = _ := by ring
    have g2 : C₁ * ‖v‖ * (2 * P.b⁻¹ * r * T.radius i) ≤
        C₁ * (2 * P.b⁻¹) * r ^ P.γ * ‖v‖ * T.radius i := by
      calc _ = C₁ * ‖v‖ * (2 * P.b⁻¹) * T.radius i * r := by ring
        _ ≤ C₁ * ‖v‖ * (2 * P.b⁻¹) * T.radius i * r ^ P.γ := by gcongr
        _ = _ := by ring
    have g3 : C₁ * ‖v‖ * (L * r) ≤ C₁ * (|R| * L) * r ^ P.γ * ‖v‖ * T.radius i := by
      calc _ = 1 * (C₁ * L * ‖v‖ * r) := by ring
        _ ≤ (|R| * T.radius i) * (C₁ * L * ‖v‖ * r ^ P.γ) := by gcongr
        _ = _ := by ring
    rw [hC₂]
    linarith
  have h7 : c₀ * |m v - m' v| ≤ C₂ * r ^ P.γ * ‖v‖ := by
    refine le_of_mul_le_mul_right ?_ hR0
    linarith
  refine h7.trans ?_
  have : 0 ≤ r ^ P.γ * ‖v‖ := by positivity
  linarith

end Table

end Billiard3D
