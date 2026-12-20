module

public import Billiard3D.Persistence.MismatchDet
public import Billiard3D.Persistence.MismatchLocal

/-!
# The partner maps and their derivatives (for Paper `lem:mismatch`)

`partner_map_flat` and `partner_map_next`: the partner maps near a point, on `Σ_♭` and after one
collision, are given by the inverse function theorem, and their Jacobians are quotients of area
elements of fronts.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-- The solution `φ(ζ)` of `Ψ(φ(ζ)) = f(ζ)` near a point, and its derivative. -/
lemma exists_implicit {Ψ : E2 × ℝ → E3} {A : E2 × ℝ →L[ℝ] E3} {x₀ : E2 × ℝ} {f : E2 → E3}
    {f' : E2 →L[ℝ] E3} {ζ₀ : E2} (hΨ : HasStrictFDerivAt Ψ A x₀) (hA : Function.Injective A)
    (hf : HasFDerivAt f f' ζ₀) (h0 : Ψ x₀ = f ζ₀) : ∃ (φ : E2 → E2 × ℝ) (Φ : E2 →L[ℝ] E2 × ℝ),
      φ ζ₀ = x₀ ∧ (∀ᶠ ζ in 𝓝 ζ₀, Ψ (φ ζ) = f ζ) ∧ HasFDerivAt φ Φ ζ₀ ∧ ∀ v, A (Φ v) = f' v := by
  let e := (LinearEquiv.ofInjectiveOfFinrankEq (A : E2 × ℝ →ₗ[ℝ] E3) hA
    (by simp)).toContinuousLinearEquiv
  have he : (e : E2 × ℝ →L[ℝ] E3) = A := ContinuousLinearMap.ext fun v => rfl
  have hΨ' : HasStrictFDerivAt Ψ (e : E2 × ℝ →L[ℝ] E3) x₀ := he ▸ hΨ
  have hinv := hΨ'.to_localInverse.hasFDerivAt
  rw [h0] at hinv
  refine ⟨hΨ'.localInverse Ψ e x₀ ∘ f, _, ?_, ?_, HasFDerivAt.comp ζ₀ hinv hf, fun v => ?_⟩
  · rw [Function.comp_apply, ← h0]; exact hΨ'.localInverse_apply_image
  · have h1 := hΨ'.eventually_right_inverse
    rw [h0] at h1
    exact hf.continuousAt.tendsto.eventually h1
  · rw [← he]
    exact e.apply_symm_apply (f' v)

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ w : E2}

/-- `ln` of the area element of the front at `π_♭(𝔾(ξ))`, in the chart. -/
def logArea (T : Table) (s : ℝ) (W : StdGraph) (ξ : E2) : ℝ :=
  Real.log (|detT (W.dtube (ξ, s - T.back (W.phase ξ)))|)

lemma injective_of_le {A : E2 × ℝ →L[ℝ] E3} {κ : ℝ} (hκ : 0 < κ) (h : ∀ x, κ * ‖x‖ ≤ ‖A x‖) :
    Function.Injective A := by
  intro x y hxy
  have h1 := h (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith))

/-- **The partner map on `Σ_♭`** near the point `ξ` of `ℓ`, whose partner is the point `w` of `ℓ'`.
-/
lemma partner_map_flat (hT : T.Adm P) (h : T.IsPair P ℓ) (h' : T.IsPair P ℓ') (hξ : ξ ∈ ℓ.D)
    (hw : w ∈ ℓ'.D) {u C K e : ℝ} (hu : |u| < P.sf / 2) (hC : 0 ≤ C) (hK : 0 < K)
    (hpos : (flow0 u (T.xf P.sf ℓ'.toStdGraph w)).1 = (T.xf P.sf ℓ.toStdGraph ξ).1)
    (hlip : ∀ ζ ∈ ℓ.D, ∀ ζ' ∈ ℓ.D, |T.back (ℓ.phase ζ) - T.back (ℓ.phase ζ')| ≤ C * ‖ζ - ζ'‖)
    (hN : ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ.dtube (ξ, P.sf - T.back (ℓ.phase ξ)) x‖)
    (hN' : ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ'.dtube (w, P.sf - T.back (ℓ'.phase w)) x‖)
    (hA : ∀ x, K⁻¹ * ‖x‖ ≤ ‖ℓ'.dtube (w, P.sf - T.back (ℓ'.phase w) + u) x‖)
    (he : ‖ℓ.vel ξ - ℓ'.vel w‖ ≤ e) (hs : (1 + C) * K * e ≤ 1 / 2) :
    ∃ (V : E2 → E2) (u₂ : E2 → ℝ) (L : E2 →L[ℝ] E2), V ξ = w ∧
      (∀ᶠ ζ in 𝓝 ξ, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) (V ζ) (u₂ ζ)) ∧
      HasFDerivAt V L ξ ∧ L.det ≠ 0 ∧
      |Real.log |L.det| - (T.logArea P.sf ℓ.toStdGraph ξ -
        Real.log (|LinearMap.det (1 + u • T.Bf P.sf ℓ'.toStdGraph w)|) -
        T.logArea P.sf ℓ'.toStdGraph w)| ≤ 2 * ((1 + C) * K * e) := by
  obtain ⟨f', m, hf, hm, hf'⟩ := h.hasFDerivAt_xf hT hξ hC hlip
  obtain ⟨r, hr⟩ : ∃ r, r = P.sf - T.back (ℓ'.phase w) := ⟨_, rfl⟩
  rw [← hr] at hN' hA
  have hΨ : HasStrictFDerivAt ℓ'.tube (ℓ'.dtube (w, r + u)) (w, r + u) := by
    have hG := h'.contDiffAt_G hw
    have h1 : ContDiffAt ℝ 1 ℓ'.tube (w, r + u) := by
      have hph : ContDiffAt ℝ 1 (fun x : E2 × ℝ => ℓ'.phase x.1) (w, r + u) :=
        ContDiffAt.comp (g := ℓ'.phase) (w, r + u) (StdGraph.contDiffAt_phase hG) contDiffAt_fst
      exact hph.fst.add (contDiffAt_snd.smul hph.snd)
    exact h1.hasStrictFDerivAt (StdGraph.hasFDerivAt_tube hG) one_ne_zero
  have h0 : ℓ'.tube (w, r + u) = (T.xf P.sf ℓ.toStdGraph ξ).1 := by
    rw [← hpos, hr]
    change ℓ'.pos w + (P.sf - T.back (ℓ'.phase w) + u) • ℓ'.vel w =
      ℓ'.pos w + (P.sf - T.back (ℓ'.phase w)) • ℓ'.vel w + u • ℓ'.vel w
    module
  obtain ⟨φ, Φ, φ0, φ1, φ2, φ3⟩ := exists_implicit hΨ (injective_of_le (inv_pos.2 hK) hA) hf h0
  obtain ⟨-, hBp, -, -, -⟩ := h'.B_section hT hw
  -- the determinant
  have hdt : ∀ (W : StdGraph) (x : E2 × ℝ) (v : E2) (t : ℝ),
      W.dtube x (v, t) = W.dtube x (v, 0) + t • W.vel x.1 := fun W x v t => by
    simp [StdGraph.dtube_apply]
  have hd1 : ∀ (W : StdGraph) (x : E2 × ℝ), W.dtube x (0, 1) = W.vel x.1 := fun W x => by
    simp [StdGraph.dtube_apply]
  have hunit := (h'.curv_unit hT hw hu.le)
  have hfac : ∀ v, ℓ'.dtube (w, r + u) (v, 0) =
      (1 + u • T.Bf P.sf ℓ'.toStdGraph w) (ℓ'.dtube (w, r) (v, 0)) := fun v => by
    have e1 : ℓ'.dtube (w, r) (v, 0) = ℓ'.dpos w v + r • (ℓ'.B w : E3 →ₗ[ℝ] E3) (ℓ'.dpos w v) := by
      rw [ContinuousLinearMap.coe_coe, ℓ'.B_dpos]; simp [StdGraph.dtube_apply]
    have e2 : T.Bf P.sf ℓ'.toStdGraph w (ℓ'.dtube (w, r) (v, 0)) = ℓ'.dvel w v := by
      rw [e1, Bf, ← hr, Uop_apply_add (hr ▸ hunit.1), ContinuousLinearMap.coe_coe, ℓ'.B_dpos]
    change _ = ℓ'.dtube (w, r) (v, 0) + u • T.Bf P.sf ℓ'.toStdGraph w (ℓ'.dtube (w, r) (v, 0))
    rw [e2]
    simp only [StdGraph.dtube_apply, zero_smul, add_zero]
    module
  obtain ⟨d1, d2⟩ := log_det_partner (A := ℓ'.dtube (w, r + u)) (N := ℓ.dtube (ξ, P.sf - T.back _))
    (N' := ℓ'.dtube (w, r)) (M := 1) (M' := 1 + u • T.Bf P.sf ℓ'.toStdGraph w) (m := m) (m' := 0)
    (m'' := (ContinuousLinearMap.snd ℝ E2 ℝ ∘L Φ : E2 →L[ℝ] ℝ)) (p := ℓ.vel ξ) (p' := ℓ'.vel w)
    (L := (ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ : E2 →L[ℝ] E2)) (κ := K⁻¹) (a := C)
    (inv_pos.2 hK) hC
    (fun v t => by
      rw [ContinuousLinearMap.coe_coe, hdt, hfac]
      simp)
    (by
      rw [ContinuousLinearMap.coe_coe, hd1]
      change ℓ'.vel w + u • T.Bf P.sf ℓ'.toStdGraph w (ℓ'.vel w) = _
      rw [hBp, smul_zero, add_zero])
    (by rw [ContinuousLinearMap.coe_coe, hd1]; rfl)
    (fun v => by
      have : ((ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ) v, (ContinuousLinearMap.snd ℝ E2 ℝ ∘L Φ) v) =
        Φ v := rfl
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        this, φ3, hf']
      rfl)
    hN hm (((LinearMap.isUnit_iff_isUnit_det _).1 hunit.2).ne_zero)
    (detT_ne_zero (injective_of_le (inv_pos.2 hK) hN'))
    (by
      rw [inv_inv]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hs)
  refine ⟨fun ζ => (φ ζ).1, fun ζ => (φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1)),
    ContinuousLinearMap.fst ℝ E2 ℝ ∘L Φ, congrArg Prod.fst φ0, ?_, ?_, d1, ?_⟩
  · have c1 : ContinuousAt (fun ζ => (φ ζ).1) ξ := φ2.continuousAt.fst
    have hD : ∀ᶠ ζ in 𝓝 ξ, (φ ζ).1 ∈ ℓ'.D := by
      refine c1.eventually ?_
      simp only [φ0]; exact h'.std.isGen.graph.mem_nhds hw
    have c2 : ContinuousAt (fun ζ => |(φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1))|) ξ := by
      have hb : ContinuousAt (fun ζ => T.back (ℓ'.phase ζ)) ((fun ζ => (φ ζ).1) ξ) := by
        simp only [φ0]; exact h'.continuousAt_back hT hw
      have hb2 : ContinuousAt (fun ζ => T.back (ℓ'.phase (φ ζ).1)) ξ :=
        ContinuousAt.comp (g := fun ζ => T.back (ℓ'.phase ζ)) hb c1
      exact (φ2.continuousAt.snd.sub (continuousAt_const.sub hb2)).abs
    have hu2 : ∀ᶠ ζ in 𝓝 ξ, |(φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1))| < P.sf / 2 := by
      refine c2.eventually_lt continuousAt_const ?_
      simpa only [φ0, ← hr, add_sub_cancel_left] using hu
    filter_upwards [hD, hu2, φ1] with ζ h1 h2 h3
    refine ⟨h1, h2.le, ?_⟩
    rw [← h3]
    change ℓ'.pos (φ ζ).1 + (P.sf - T.back (ℓ'.phase (φ ζ).1)) • ℓ'.vel (φ ζ).1 +
      ((φ ζ).2 - (P.sf - T.back (ℓ'.phase (φ ζ).1))) • ℓ'.vel (φ ζ).1 =
      ℓ'.pos (φ ζ).1 + (φ ζ).2 • ℓ'.vel (φ ζ).1
    module
  · exact HasFDerivAt.comp ξ hasFDerivAt_fst φ2
  · rw [map_one, abs_one, Real.log_one, zero_add, inv_inv] at d2
    refine LE.le.trans ?_ (d2.trans ?_)
    · rw [logArea, logArea, ← hr]
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) zero_le_two

end Table

end Billiard3D
