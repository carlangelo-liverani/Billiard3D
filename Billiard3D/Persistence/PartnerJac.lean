module

public import Billiard3D.Persistence.BackGradient
public import Billiard3D.Persistence.MismatchDensity

/-!
# The Jacobian of the partner map is Hölder (for Paper `prop:persistence`)

`partner_jac` is an exact formula for the determinant of the derivative of the partner map;
`partner_jac_holder` the estimate of the variation of its logarithm.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-- The exact form of `log_det_partner`: `A`, `N` are the derivatives of the tube maps, `p = N(0,1)`,
`p' = A(0,1)`, and `N x = p' - p`. -/
lemma det_partner_eq {A N : E2 × ℝ →ₗ[ℝ] E3} {m m'' : E2 →ₗ[ℝ] ℝ} {L : E2 →ₗ[ℝ] E2}
    (hL : ∀ v, A (L v, m'' v) = N (v, 0) + m v • N (0, 1)) {x : E2 × ℝ}
    (hx : N x = A (0, 1) - N (0, 1)) :
    detT A * LinearMap.det L = detT N * (1 + (x.2 - m x.1)) := by
  have key : ∀ (S : E2 × ℝ →ₗ[ℝ] E3), ∀ v t, S (v, t) = S (v, 0) + t • S (0, 1) :=
    fun S v t => by
    have : ((v, t) : E2 × ℝ) = (v, 0) + t • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul]
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = N ∘ₗ shearT m := ⟨_, rfl⟩
  have dF₀ : detT F₀ = detT N := by rw [hF₀, detT_comp_right, det_shearT, mul_one]
  obtain ⟨X, hX⟩ : ∃ X : E2 × ℝ, X = (x.1, x.2 - m x.1) := ⟨_, rfl⟩
  have hX' : F₀ X = A (0, 1) - N (0, 1) := by
    rw [← hx, hF₀, LinearMap.comp_apply, shearT_apply, hX]; simp
  obtain ⟨F, hF⟩ : ∃ F, F = F₀ ∘ₗ LinearMap.transvection (LinearMap.snd ℝ E2 ℝ) X := ⟨_, rfl⟩
  have dF : detT F = detT N * (1 + (x.2 - m x.1)) := by
    rw [hF, detT_comp_right, LinearMap.transvection.det, dF₀, hX]; rfl
  obtain ⟨S, hS⟩ : ∃ S : E2 × ℝ →ₗ[ℝ] E2 × ℝ, ∀ y, S y = (L y.1, m'' y.1 + y.2) :=
    ⟨LinearMap.prodMap L LinearMap.id ∘ₗ shearT m'', fun y => by
      rw [LinearMap.comp_apply, shearT_apply]; rfl⟩
  have eF : F = A ∘ₗ S := by
    refine LinearMap.ext fun y => ?_
    have h1 : A (L y.1, m'' y.1 + y.2) = A (L y.1, m'' y.1) + y.2 • A (0, 1) := by
      rw [key A _ (m'' y.1 + y.2), key A _ (m'' y.1)]; module
    rw [LinearMap.comp_apply, hS, h1, hL, hF, LinearMap.comp_apply, LinearMap.transvection.apply,
      map_add, map_smul, hX', hF₀, LinearMap.comp_apply, shearT_apply, key N y.1,
      LinearMap.snd_apply]
    module
  rw [← dF, eF, detT_comp_right, det_block L m'' hS]

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ w : E2}

/-- The derivative of the partner map and the exact formula for its determinant. -/
lemma IsPair.partner_jac (hT : T.Adm P) (h : T.IsPair P ℓ) (h' : T.IsPair P ℓ') (hξ : ξ ∈ ℓ.D)
    {K : ℝ} (hK : 0 < K) {V : E2 → E2} {u : E2 → ℝ} (hu : |u ξ| < P.sf / 2)
    (hV : ∀ᶠ ζ in 𝓝 ξ, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) (V ζ) (u ζ))
    (huniq : ∀ x ξ₁ ξ₂ u₁ u₂, T.IsPartner P.sf ℓ'.toStdGraph x ξ₁ u₁ →
      T.IsPartner P.sf ℓ'.toStdGraph x ξ₂ u₂ → ξ₁ = ξ₂ ∧ u₁ = u₂)
    (hA : ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ'.dtube (V ξ, P.sf - T.back (ℓ'.phase (V ξ)) + u ξ) x‖)
    {m : E2 →L[ℝ] ℝ} (hm : HasFDerivAt (fun ζ => T.back (ℓ.phase ζ)) m ξ) {x : E2 × ℝ}
    (hx : ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) x = ℓ'.vel (V ξ) - ℓ.vel ξ) :
    ∃ L : E2 →L[ℝ] E2, HasFDerivAt V L ξ ∧
      |detT (ℓ'.dtube (V ξ, P.sf - T.back (ℓ'.phase (V ξ)) + u ξ))| * |L.det| =
        |detT (ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)))| * |1 + (x.2 + m x.1)| := by
  have hp := hV.self_of_nhds
  obtain ⟨w, hw⟩ : ∃ w, w = V ξ := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = u ξ := ⟨_, rfl⟩
  rw [← hw, ← hu₀] at hp hA ⊢
  rw [← hw] at hx
  rw [← hu₀] at hu
  obtain ⟨r, hr⟩ : ∃ r, r = P.sf - T.back (ℓ'.phase w) := ⟨_, rfl⟩
  rw [← hr] at hA ⊢
  have hwD := hp.mem
  -- the position on `Σ_♭`
  have h1 : HasFDerivAt (fun ζ => (ζ, P.sf - T.back (ℓ.phase ζ)))
      ((ContinuousLinearMap.id ℝ E2).prod (-m)) ξ := (hasFDerivAt_id ξ).prodMk (hm.const_sub P.sf)
  have hf := HasFDerivAt.comp (g := ℓ.tube) ξ (StdGraph.hasFDerivAt_tube (W := ℓ.toStdGraph)
    (x := (ξ, P.sf - T.back (ℓ.phase ξ))) (h.contDiffAt_G hξ)) h1
  have hΨ : HasStrictFDerivAt ℓ'.tube (ℓ'.dtube (w, r + u₀)) (w, r + u₀) := by
    have hG := h'.contDiffAt_G hwD
    have h1 : ContDiffAt ℝ 1 ℓ'.tube (w, r + u₀) := by
      have hph : ContDiffAt ℝ 1 (fun x : E2 × ℝ => ℓ'.phase x.1) (w, r + u₀) :=
        ContDiffAt.comp (g := ℓ'.phase) (w, r + u₀) (StdGraph.contDiffAt_phase hG) contDiffAt_fst
      exact hph.fst.add (contDiffAt_snd.smul hph.snd)
    exact h1.hasStrictFDerivAt (StdGraph.hasFDerivAt_tube hG) one_ne_zero
  have etube : ∀ ζ v, ℓ'.tube (ζ, P.sf - T.back (ℓ'.phase ζ) + v) =
      (flow0 v (T.xf P.sf ℓ'.toStdGraph ζ)).1 := fun ζ v => by
    change ℓ'.pos ζ + (P.sf - T.back (ℓ'.phase ζ) + v) • ℓ'.vel ζ =
      (ℓ'.pos ζ + (P.sf - T.back (ℓ'.phase ζ)) • ℓ'.vel ζ) + v • ℓ'.vel ζ
    module
  have h0 : ℓ'.tube (w, r + u₀) = (ℓ.tube ∘ fun ζ => (ζ, P.sf - T.back (ℓ.phase ζ))) ξ := by
    rw [hr, etube, hp.pos]; rfl
  obtain ⟨φ, Φ, φ0, φ1, φ2, φ3⟩ := exists_implicit hΨ (injective_of_le (inv_pos.2 hK) hA) hf h0
  -- the map `V` is the first component of `φ`
  have hpart : ∀ᶠ ζ in 𝓝 ξ, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) (φ ζ).1
      ((φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1))) := by
    have c1 : ContinuousAt (fun ζ => (φ ζ).1) ξ := φ2.continuousAt.fst
    have hD : ∀ᶠ ζ in 𝓝 ξ, (φ ζ).1 ∈ ℓ'.D := by
      refine c1.eventually ?_
      simp only [φ0]; exact h'.std.isGen.graph.mem_nhds hwD
    have c2 : ContinuousAt (fun ζ => |(φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1))|) ξ := by
      have hb : ContinuousAt (fun ζ => T.back (ℓ'.phase ζ)) ((fun ζ => (φ ζ).1) ξ) := by
        simp only [φ0]; exact h'.continuousAt_back hT hwD
      have hb2 : ContinuousAt (fun ζ => T.back (ℓ'.phase (φ ζ).1)) ξ :=
        ContinuousAt.comp (g := fun ζ => T.back (ℓ'.phase ζ)) hb c1
      exact (φ2.continuousAt.snd.sub (continuousAt_const.sub hb2)).abs
    have hu2 : ∀ᶠ ζ in 𝓝 ξ, |(φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1))| < P.sf / 2 := by
      refine c2.eventually_lt continuousAt_const ?_
      simpa only [φ0, ← hr, add_sub_cancel_left] using hu
    filter_upwards [hD, hu2, φ1] with ζ h1 h2 h3
    refine ⟨h1, h2.le, ?_⟩
    rw [← etube, add_sub_cancel]
    exact h3
  have hVφ : V =ᶠ[𝓝 ξ] fun ζ => (φ ζ).1 := by
    filter_upwards [hV, hpart] with ζ h1 h2 using (huniq _ _ _ _ _ h1 h2).1
  have hL : HasFDerivAt V (ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ) ξ :=
    (HasFDerivAt.comp ξ hasFDerivAt_fst φ2).congr_of_eventuallyEq hVφ
  refine ⟨_, hL, ?_⟩
  have hd1 : ∀ (W : StdGraph) (x : E2 × ℝ), W.dtube x (0, 1) = W.vel x.1 := fun W x => by
    simp [StdGraph.dtube_apply]
  have k := det_partner_eq (A := ℓ'.dtube (w, r + u₀))
    (N := ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ))) (m := -(m : E2 →ₗ[ℝ] ℝ))
    (m'' := (ContinuousLinearMap.snd ℝ E2 ℝ ∘L Φ : E2 →L[ℝ] ℝ))
    (L := (ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ : E2 →L[ℝ] E2)) (x := x)
    (fun v => by
      have : ((ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ) v, (ContinuousLinearMap.snd ℝ E2 ℝ ∘L Φ) v) =
        Φ v := rfl
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_coe, this, φ3, hd1, ContinuousLinearMap.comp_apply,
        StdGraph.dtube_apply, StdGraph.dtube_apply]
      simp)
    (by rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hd1, hd1, hx])
  have k2 := congrArg abs k
  rw [abs_mul, abs_mul] at k2
  refine k2.trans ?_
  congr 3
  rw [LinearMap.neg_apply, sub_neg_eq_add]; rfl

/-- The flight times to the partners are Lipschitz. -/
lemma flight_sub_le {a a₂ q q₂ p p₂ : E3} {u u₂ A B : ℝ} (hp : ‖p‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (h : q + u • p = a) (h₂ : q₂ + u₂ • p₂ = a₂) (ha : ‖a - a₂‖ ≤ A) (hq : ‖q - q₂‖ ≤ A)
    (hpp : ‖p - p₂‖ ≤ B) : |u - u₂| ≤ 2 * A + |u₂| * B := by
  have e : u - u₂ = ⟪(a - a₂) - (q - q₂), p⟫ + ⟪u₂ • p₂, p - p₂⟫ := by
    have e1 : (a - a₂) - (q - q₂) = u • p - u₂ • p₂ := by rw [← h, ← h₂]; abel
    rw [e1, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hp₂]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_)
    ((abs_real_inner_le_norm _ _).trans ?_))
  · rw [hp, mul_one]; linarith [norm_sub_le (a - a₂) (q - q₂)]
  · rw [norm_smul, hp₂, mul_one, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hpp (abs_nonneg _)

set_option maxHeartbeats 1000000 in
/-- `partner_jac_holder`, with the uniqueness of the partner as an assumption. -/
theorem partner_jac_holder_aux (T : Table) (c : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ0 : 0 < γ) : ∃ C r₀ e₀, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < e₀ ∧
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
    T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' →
    (∀ x ξ₁ ξ₂ u₁ u₂, T.IsPartner P.sf ℓ'.toStdGraph x ξ₁ u₁ →
      T.IsPartner P.sf ℓ'.toStdGraph x ξ₂ u₂ → ξ₁ = ξ₂ ∧ u₁ = u₂) →
    ∀ (V : E2 → E2) (u : E2 → ℝ) (e r : ℝ), 0 < e → e ≤ e₀ →
    0 < r → r ≤ r₀ → ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |u ξ| ≤ P.sf / 4 → |u ζ| ≤ P.sf / 4 →
    (∀ᶠ x in 𝓝 ξ, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph x) (V x) (u x)) →
    (∀ᶠ x in 𝓝 ζ, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph x) (V x) (u x)) →
    ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ e → ‖ℓ.vel ζ - ℓ'.vel (V ζ)‖ ≤ e → T.LastCos e ℓ ξ →
    ‖ξ - ζ‖ ≤ r → ‖V ξ - V ζ‖ ≤ r → ∃ L L' : E2 →L[ℝ] E2, HasFDerivAt V L ξ ∧ L.det ≠ 0 ∧
      HasFDerivAt V L' ζ ∧ L'.det ≠ 0 ∧ |Real.log (|L.det|) - Real.log (|L'.det|)| ≤ C * r ^ γ := by
  have hs := c.sf_pos
  have hτ := c.τmax_pos
  have hbi := inv_pos.2 hb
  obtain ⟨U, hU⟩ : ∃ U, U = c.τmax + c.sf := ⟨_, rfl⟩
  have hU0 : 0 < U := by rw [hU]; linarith
  obtain ⟨K, r₁, hK, hr₁, -, htube⟩ := T.tube_chart c (U := U) ha hb hZ hγ0 hU0.le
  obtain ⟨C₁, hC₁, hchart⟩ := T.flat_chart c ha hb
  obtain ⟨C₂, r₂, hC₂, hr₂, -, hgrad⟩ := T.back_grad c ha hb hZ hγ0
  have hK0 : 0 < K := by linarith
  -- the constants
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = 4 * b⁻¹ + 2 * Z + U * (4 * Z * b⁻¹ + 2 * Z) + 2 * b⁻¹ := ⟨_, rfl⟩
  have hA₀0 : 0 < A₀ := by rw [hA₀]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = A₀ * (2 * (1 + C₁)) ^ γ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = 1 + 3 * C₁ + c.sf * (2 * b⁻¹) := ⟨_, rfl⟩
  have hC₄1 : 1 + C₁ ≤ C₄ := by
    rw [hC₄]; linarith [(by positivity : 0 ≤ c.sf * (2 * b⁻¹))]
  have hC₄0 : 0 < C₄ := by linarith
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = (1 + C₁) * (K * (4 * b⁻¹ + A * K)) + C₂ * K := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by rw [hCz]; positivity
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min (min r₁ r₂ / C₄) ((2 * C₄)⁻¹) := ⟨_, rfl⟩
  have r1 : r₀ * C₄ ≤ min r₁ r₂ := (le_div_iff₀ hC₄0).1 (hr₀ ▸ min_le_left _ _)
  have r2 : r₀ * (2 * C₄) ≤ 1 := by
    have : r₀ ≤ (2 * C₄)⁻¹ := hr₀ ▸ min_le_right _ _
    rwa [← one_div, le_div_iff₀ (by positivity)] at this
  have r0 : 0 < r₀ := by rw [hr₀]; positivity
  have r3 : r₀ ≤ 1 := by
    have := le_mul_of_one_le_right r0.le (by linarith : 1 ≤ 2 * C₄)
    linarith
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = (2 * ((1 + C₁) * K))⁻¹ := ⟨_, rfl⟩
  have he1 : (1 + C₁) * K * e₀ = 1 / 2 := by rw [he₀]; field_simp
  refine ⟨1 + (2 * (K * C₄ ^ γ) + 2 * Cz), r₀, e₀, ?_, r0, r3, by rw [he₀]; positivity, ?_⟩
  · have : 0 ≤ 2 * (K * C₄ ^ γ) + 2 * Cz := by positivity
    linarith
  rintro P ℓ ℓ' rfl rfl rfl rfl rfl hT h h' hun V u e r he hee hr hrr ξ hξ ζ hζ hu hu₂ hV hV₂ hg hg₂
    hcos hd hd'
  have hr1 := hrr.trans r3
  have hrC : C₄ * r ≤ min r₁ r₂ := (mul_le_mul_of_nonneg_left hrr hC₄0.le).trans (by linarith)
  have hrC1 := hrC.trans (min_le_left _ _)
  have hrC2 := hrC.trans (min_le_right _ _)
  have hrC3 : (1 + C₁) * r ≤ 1 / 2 := by
    have k1 := mul_le_mul_of_nonneg_right hC₄1 hr.le
    have k2 := mul_le_mul_of_nonneg_left hrr hC₄0.le
    linarith
  have hrC4 : r ≤ C₄ * r := le_mul_of_one_le_left hr.le (by linarith)
  have hrγ : r ≤ r ^ P.γ := Real.self_le_rpow_of_le_one hr.le hr1 (by linarith [P.γ_lt])
  have hrγ0 : 0 ≤ r ^ P.γ := hr.le.trans hrγ
  have hp := hV.self_of_nhds
  have hp₂ := hV₂.self_of_nhds
  obtain ⟨t1, -, t2⟩ := htube P ℓ rfl rfl rfl rfl rfl hT h
  obtain ⟨t1', -, t2'⟩ := htube P ℓ' rfl rfl rfl rfl rfl hT h'
  obtain ⟨b1, b2, -⟩ := h.flat_point hT hξ
  obtain ⟨b3, b4, -⟩ := h.flat_point hT hζ
  obtain ⟨b5, b6, -⟩ := h'.flat_point hT hp.mem
  obtain ⟨b7, b8, -⟩ := h'.flat_point hT hp₂.mem
  obtain ⟨l1, -, l3⟩ := hchart P ℓ rfl rfl rfl hT h ξ hξ ζ hζ
  obtain ⟨l1', -, l3'⟩ := hchart P ℓ' rfl rfl rfl hT h' _ hp.mem _ hp₂.mem
  have hC₁r := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ C₁)
  have hC₁r' := mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ C₁)
  replace l1 := l1.trans hC₁r
  replace l3 := l3.trans hC₁r
  replace l1' := l1'.trans hC₁r'
  replace l3' := l3'.trans hC₁r'
  have hgr := h.std.isGen.graph
  have hgr' := h'.std.isGen.graph
  have v1 : ‖ℓ.vel ξ - ℓ.vel ζ‖ ≤ 2 * P.b⁻¹ * r :=
    ((hgr.smallLeaf P.a_pos.le).norm_vel_sub_le hζ hξ).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  have v1' : ‖ℓ'.vel (V ξ) - ℓ'.vel (V ζ)‖ ≤ 2 * P.b⁻¹ * r :=
    ((hgr'.smallLeaf P.a_pos.le).norm_vel_sub_le hp₂.mem hp.mem).trans
      (mul_le_mul_of_nonneg_left hd' (by positivity))
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨u3, u4⟩ := abs_le.1 hu₂
  -- the flight times
  have huu : |u ξ - u ζ| ≤ 2 * (C₁ * r) + |u ζ| * (2 * P.b⁻¹ * r) :=
    flight_sub_le (ℓ'.norm_vel _) (ℓ'.norm_vel _) hp.pos hp₂.pos ((norm_fst_le _).trans l3)
      ((norm_fst_le _).trans l3') v1'
  have huu' : |u ξ - u ζ| ≤ 2 * (C₁ * r) + P.sf * (2 * P.b⁻¹ * r) :=
    huu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  -- the area elements
  have a1 := t2 ξ hξ ζ hζ (P.sf - T.back (ℓ.phase ξ)) (P.sf - T.back (ℓ.phase ζ)) (C₄ * r)
    (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity) hrC1 (hd.trans hrC4)
    (by rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact l1.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le))
  have a2 := t2' _ hp.mem _ hp₂.mem (P.sf - T.back (ℓ'.phase (V ξ)) + u ξ)
    (P.sf - T.back (ℓ'.phase (V ζ)) + u ζ) (C₄ * r)
    (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity) hrC1 (hd'.trans hrC4)
    (by
      have e1 : P.sf - T.back (ℓ'.phase (V ξ)) + u ξ - (P.sf - T.back (ℓ'.phase (V ζ)) + u ζ) =
        (u ξ - u ζ) - (T.back (ℓ'.phase (V ξ)) - T.back (ℓ'.phase (V ζ))) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ((add_le_add huu' l1').trans ?_)
      rw [hC₄]
      linarith)
  -- the solutions `x`, `x₂`
  have n1 := t1 ξ hξ (P.sf - T.back (ℓ.phase ξ)) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have n2 := t1 ζ hζ (P.sf - T.back (ℓ.phase ζ)) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have n1' := t1' _ hp.mem (P.sf - T.back (ℓ'.phase (V ξ)) + u ξ) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have n2' := t1' _ hp₂.mem (P.sf - T.back (ℓ'.phase (V ζ)) + u ζ) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have hsurj : ∀ N : E2 × ℝ →L[ℝ] E3, (∀ x, K⁻¹ * ‖x‖ ≤ ‖N x‖) → ∀ y, ∃ x, N x = y :=
    fun N hN y => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (N : E2 × ℝ →ₗ[ℝ] E3)) (by simp)).1 (injective_of_le (inv_pos.2 hK0) hN) y
  obtain ⟨x, hx⟩ := hsurj _ n1 (ℓ'.vel (V ξ) - ℓ.vel ξ)
  obtain ⟨x₂, hx₂⟩ := hsurj _ n2 (ℓ'.vel (V ζ) - ℓ.vel ζ)
  have x1 : ‖x‖ ≤ K * e := by
    have k := n1 x
    rw [hx, norm_sub_rev, inv_mul_le_iff₀ hK0] at k
    exact k.trans (mul_le_mul_of_nonneg_left hg hK0.le)
  have x2 : ‖x₂‖ ≤ K * e := by
    have k := n2 x₂
    rw [hx₂, norm_sub_rev, inv_mul_le_iff₀ hK0] at k
    exact k.trans (mul_le_mul_of_nonneg_left hg₂ hK0.le)
  obtain ⟨m, hm⟩ := h.hasFDerivAt_back hT hξ
  obtain ⟨m₂, hm₂⟩ := h.hasFDerivAt_back hT hζ
  have hlip := fun x hx y hy => (hchart P ℓ rfl rfl rfl hT h x hx y hy).1
  have hmb := h.back_deriv_le hξ (by linarith) hlip hm
  have hmb₂ := h.back_deriv_le hζ (by linarith) hlip hm₂
  obtain ⟨L, hL, eL⟩ := h.partner_jac hT h' hξ hK0 (by linarith) hV hun n1' hm hx
  obtain ⟨L', hL', eL'⟩ := h.partner_jac hT h' hζ hK0 (by linarith) hV₂ hun n2' hm₂ hx₂
  -- the factors `1 + z`
  have hz : ∀ (m : E2 →L[ℝ] ℝ) (x : E2 × ℝ), (∀ v, |m v| ≤ C₁ * ‖v‖) → ‖x‖ ≤ K * e →
      |x.2 + m x.1| ≤ 1 / 2 := fun m x hm hx => by
    have k1 : |x.2| ≤ ‖x‖ := norm_snd_le x
    have k2 := (hm x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (by linarith))
    have k3 := abs_add_le x.2 (m x.1)
    have k4 := mul_le_mul_of_nonneg_left hee (by positivity : 0 ≤ (1 + C₁) * K)
    have k5 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 + C₁)
    rw [he1] at k4
    calc _ ≤ (1 + C₁) * ‖x‖ := by linarith
      _ ≤ (1 + C₁) * (K * e) := k5
      _ = (1 + C₁) * K * e := by ring
      _ ≤ 1 / 2 := k4
  have z1 := abs_le.1 (hz m x hmb x1)
  have z2 := abs_le.1 (hz m₂ x₂ hmb₂ x2)
  have he₀1 : e ≤ 1 := by
    have k1 : 1 ≤ (1 + C₁) * K := one_le_mul_of_one_le_of_one_le (by linarith) hK
    have k2 := mul_le_mul_of_nonneg_left hee (by positivity : 0 ≤ (1 + C₁) * K)
    have k3 := le_mul_of_one_le_left he.le k1
    linarith
  have hxx : ‖x - x₂‖ ≤ K * (4 * P.b⁻¹ + A * K) * r ^ P.γ := by
    have k := n1 (x - x₂)
    rw [inv_mul_le_iff₀ hK0] at k
    refine k.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    have e1 : ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) (x - x₂) =
        (ℓ'.vel (V ξ) - ℓ'.vel (V ζ)) - (ℓ.vel ξ - ℓ.vel ζ) -
        (ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) - ℓ.dtube (ζ, P.sf - T.back (ℓ.phase ζ))) x₂ := by
      rw [map_sub, hx, sub_apply, hx₂]; abel
    have k2 := hgr.norm_dtube_sub_le P.a_pos.le (x := (ξ, P.sf - T.back (ℓ.phase ξ)))
      (x₀ := (ζ, P.sf - T.back (ℓ.phase ζ))) (r := (1 + C₁) * r) (U := U) hξ hζ (by positivity)
      hrC3 (hd.trans (le_mul_of_one_le_left hr.le (by linarith)))
      (by
        change |P.sf - T.back (ℓ.phase ξ) - (P.sf - T.back (ℓ.phase ζ))| ≤ _
        rw [sub_sub_sub_cancel_left, abs_sub_comm]; linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hA₀, ← mul_assoc, Real.mul_rpow (by positivity) hr.le, ← mul_assoc, ← hA] at k2
    have k3 := ContinuousLinearMap.le_of_opNorm_le_of_le _ k2 x2
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) k3).trans ?_)
    have k4 : A * r ^ P.γ * (K * e) ≤ A * r ^ P.γ * (K * 1) := by gcongr
    have k5 := mul_le_mul_of_nonneg_left hrγ hbi.le
    linarith
  have hzz : |(x.2 + m x.1) - (x₂.2 + m₂ x₂.1)| ≤ Cz * r ^ P.γ := by
    have e1 : (x.2 + m x.1) - (x₂.2 + m₂ x₂.1) = (x - x₂).2 + m (x - x₂).1 + (m x₂.1 - m₂ x₂.1) := by
      rw [Prod.snd_sub, Prod.fst_sub, map_sub]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have k1 : |(x - x₂).2| ≤ ‖x - x₂‖ := norm_snd_le (x - x₂)
    have k2 := (hmb (x - x₂).1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (by linarith))
    have k3 := hgrad P ℓ rfl rfl rfl rfl rfl hT h ξ hξ ζ hζ m m₂ e r hm hm₂ hcos hr
      (hrC4.trans hrC2) hd x₂.1
    have k4 : |m x₂.1 - m₂ x₂.1| ≤ C₂ * K * r ^ P.γ := by
      refine le_of_mul_le_mul_left (k3.trans ?_) he
      calc _ ≤ C₂ * r ^ P.γ * (K * e) := by
            gcongr
            exact (norm_fst_le x₂).trans x2
        _ = _ := by ring
    have k5 := mul_le_mul_of_nonneg_left hxx (by linarith : 0 ≤ 1 + C₁)
    rw [hCz]
    linarith
  have lz := (abs_log_sub_le one_half_pos (x := 1 + (x.2 + m x.1)) (y := 1 + (x₂.2 + m₂ x₂.1))
    (by linarith) (by linarith))
  rw [add_sub_add_left_eq_sub] at lz
  -- the conclusion
  have d1 := abs_pos.2 (detT_ne_zero (injective_of_le (inv_pos.2 hK0) n1))
  have d2 := abs_pos.2 (detT_ne_zero (injective_of_le (inv_pos.2 hK0) n2))
  have d1' := abs_pos.2 (detT_ne_zero (injective_of_le (inv_pos.2 hK0) n1'))
  have d2' := abs_pos.2 (detT_ne_zero (injective_of_le (inv_pos.2 hK0) n2'))
  rw [abs_of_pos (by linarith : 0 < 1 + (x.2 + m x.1))] at eL
  rw [abs_of_pos (by linarith : 0 < 1 + (x₂.2 + m₂ x₂.1))] at eL'
  have p1 : 0 < |L.det| := pos_of_mul_pos_right
    (eL ▸ mul_pos d1 (by linarith : 0 < 1 + (x.2 + m x.1))) d1'.le
  have p2 : 0 < |L'.det| := pos_of_mul_pos_right
    (eL' ▸ mul_pos d2 (by linarith : 0 < 1 + (x₂.2 + m₂ x₂.1))) d2'.le
  refine ⟨L, L', hL, abs_pos.1 p1, hL', abs_pos.1 p2, ?_⟩
  have q1 := congrArg Real.log eL
  have q2 := congrArg Real.log eL'
  rw [Real.log_mul d1'.ne' p1.ne', Real.log_mul d1.ne' (by linarith)] at q1
  rw [Real.log_mul d2'.ne' p2.ne', Real.log_mul d2.ne' (by linarith)] at q2
  rw [Real.mul_rpow hC₄0.le hr.le, ← mul_assoc] at a1 a2
  have lz' := lz.trans (div_le_div_of_nonneg_right hzz one_half_pos.le)
  have a1' := abs_le.1 a1
  have a2' := abs_le.1 a2
  have a3' := abs_le.1 lz'
  have : Cz * r ^ P.γ / (1 / 2) = 2 * Cz * r ^ P.γ := by ring
  rw [this] at a3'
  rw [abs_le]
  constructor <;> linarith [a1'.1, a1'.2, a2'.1, a2'.2, a3'.1, a3'.2]

end Table

end Billiard3D
