module

public import Billiard3D.Coupling.Coupling
public import Billiard3D.Coupling.DiscCollision
public import Billiard3D.Coupling.JacGap
public import Billiard3D.Persistence.MismatchBounds
public import Billiard3D.WStep.SideDefs

/-!
# Densities after one collision (Paper `lem:mismatch`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- **Paper `lem:mismatch`** Let the point `ξ` of `ℓ` have a good partner `ξ'` in `ℓ'`. Let `V` be the
partner map from `ℓ` to `ℓ'` and `V₁` the one after the collision, read in `ℓ'`: `𝓕_♭(π_♭(𝔾'(V₁
ζ)))` is the partner of `𝓕_♭(π_♭(𝔾(ζ)))`. Then `V₁ ξ = V ξ̂` with `ξ̂` at distance at most `C d/c`
from `ξ`, both maps are differentiable, and the densities of the images of `ρ dξ` under `V₁` and
`V`, at this point, differ by a factor in `[e^{-𝔡},e^{𝔡}]`, `𝔡 = C(𝔥 + d/c² + (d/c)^γ)`. The gaps at
`𝓕_♭x` are those of `lem:one-collision`. -/
theorem mismatch (T : Table) (P₀ : Params) : ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (ℓ ℓ' : StdPair), T.IsPair P ℓ → T.IsPair P ℓ' →
    ∀ (c d : ℝ) (ξ ξ' : E2) (u : ℝ), 0 < c → c ≤ 1 → 0 < d → T.GoodPartner P C c d ℓ ℓ' ξ ξ' u →
    ∃ (V₁ V : E2 → E2) (u₁ u₂ : E2 → ℝ) (L₁ L₂ : E2 →L[ℝ] E2) (ξh : E2), ξh ∈ ℓ.D ∧
      ‖ξh - ξ‖ ≤ C₀ * (d / c) ∧ V₁ ξ = V ξh ∧
      (∀ᶠ ζ in 𝓝 ξ, T.IsPartner₁ P.sf ℓ'.toStdGraph (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ζ))
        (V₁ ζ) (u₁ ζ)) ∧
      (∀ᶠ ζ in 𝓝 ξh, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) (V ζ) (u₂ ζ)) ∧
      ‖ℓ.vel ξh - ℓ'.vel (V ξh)‖ ≤ C₀ * (d / c) ∧ |u₁ ξ| ≤ C₀ * (d / c) ∧
      HasFDerivAt V₁ L₁ ξ ∧ L₁.det ≠ 0 ∧ HasFDerivAt V L₂ ξh ∧ L₂.det ≠ 0 ∧
      |Real.log (ℓ.ρ ξ / |L₁.det|) - Real.log (ℓ.ρ ξh / |L₂.det|)| ≤
        C₀ * (T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ ξ' u + d / c ^ 2 + (d / c) ^ P.γ) := by
  obtain ⟨K, hK, H1⟩ := T.exists_hatData P₀.toTableConst P₀.a_pos P₀.b_pos P₀.Z_pos P₀.γ_pos
  obtain ⟨G₁, hG₁, H2⟩ := T.jac_hat P₀.toTableConst
  obtain ⟨G₂, r₀, hG₂, hr₀, H3⟩ := T.maps_hat P₀.toTableConst P₀.a_pos P₀.b_pos P₀.Z_pos P₀.γ_pos
  obtain ⟨G₃, r₁, hG₃, hr₁, -, H4⟩ := T.curv_shift P₀.toTableConst P₀.a_pos P₀.b_pos P₀.Z_pos
    P₀.γ_pos (by linarith [P₀.γ_lt])
  have hs := P₀.sf_pos
  have hQ := StdGraph.two_le_Cab P₀.a P₀.b
  obtain ⟨W, hW⟩ : ∃ W, W = P₀.c * StdGraph.Cab P₀.a P₀.b := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg P₀.c_pos.le (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((H1.and (eventually_ge_atTop (K / (P₀.sf / 4)))).and
    (eventually_ge_atTop (G₂ * K / (1 / 2)))).and ((eventually_ge_atTop (G₂ * K / r₀)).and
      (eventually_ge_atTop (K / r₁))))
  have p1 : 0 ≤ (2 * G₁ + G₂) * K := by positivity
  have p2 : 0 ≤ (W + G₂ + G₁ * G₃) * K := by positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = |N| + K + G₁ + (2 * G₁ + G₂) * K + (W + G₂ + G₁ * G₃) * K :=
    ⟨_, rfl⟩
  have hN0 := abs_nonneg N
  refine ⟨C₀, by linarith, fun C hC => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨⟨⟨H1, n1⟩, n2⟩, n3, n4⟩ := hN C (by linarith [le_abs_self N])
  rintro P ⟨e1, e2, e3, e4, e5, e6⟩ - hT ℓ ℓ' h h' c d ξ ξ' u hc hc1 hd hg
  obtain ⟨hε, -, -, hsm⟩ := Table.small_of_large hc hc1 hd hg.small
  obtain ⟨w, ξh, i, v, u₁, uh, hk, hw, D⟩ :=
    H1 P ℓ ℓ' e1 e2 e3 e4 e5 hT h h' c d ξ ξ' u hc hc1 hd hg
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = K * (d / c) := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  have hdc : h₀ / c = K * (d / c ^ 2) := by rw [hh₀, sq, ← div_div, mul_div_assoc]
  have hsf : P.sf = P₀.sf := by rw [show P.sf = P.toTableConst.sf from rfl, e1]
  have m1 : h₀ ≤ P.sf / 4 := by rw [hh₀, hsf]; exact (hsm (by linarith) n1).2
  have m2 : G₂ * (h₀ / c) ≤ 1 / 2 := by
    have k := (hsm (by norm_num) n2).1
    rw [← mul_div_assoc, div_le_iff₀ hc, hh₀]
    have : c ^ 2 ≤ c := pow_le_of_le_one hc.le hc1 two_ne_zero
    linarith
  have m3 : G₂ * h₀ ≤ r₀ := by
    rw [hh₀, ← mul_assoc]; exact (hsm hr₀ n3).2
  have m4 : h₀ ≤ r₁ := by rw [hh₀]; exact (hsm hr₁ n4).2
  rw [← hh₀] at D
  obtain ⟨V₁, V, f₁, f₂, L₁, L₂, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ :=
    H3 P ℓ ℓ' e1 e2 e3 e4 e5 hT h h' ξ ξ' w ξh i v u u₁ uh c h₀ hk hw hc hc1 m1 m2 hh m3 hg.mem D
  have j1 := H2 P ℓ ℓ' e1 hT h h' ξ ξ' w ξh i v u u₁ uh c h₀ hk hw hc m1 hg.mem D
  have j2 := H4 P ℓ' e1 e2 e3 e4 e5 hT h' ξ' hg.partner.mem w D.mem_w u uh h₀ hg.partner.abs_le
    (D.uh_le.trans (by linarith [P.sf_pos])) hh m4 (by rw [norm_sub_rev]; exact D.w_sub)
    (by rw [abs_sub_comm]; exact D.uh_sub)
  have j3 := h.log_ρ_sub_le (h₀ := h₀) hg.mem D.mem_h (by rw [norm_sub_rev]; exact D.ξh_sub)
  have j4 : opN (T.Bf P.sf ℓ.toStdGraph ξ - Uop uh (T.Bf P.sf ℓ'.toStdGraph w)) ≤
      T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ ξ' u + G₃ * h₀ ^ P.γ := by
    refine le_trans ?_ (add_le_add le_rfl (e5 ▸ j2))
    refine opN_le (add_nonneg (opN_nonneg _) (opN_nonneg _)) fun x => ?_
    rw [add_mul]
    refine le_trans ?_ (add_le_add (norm_apply_le_opN _ x) (norm_apply_le_opN _ x))
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    simp only [LinearMap.sub_apply]
    congr 1; abel
  rw [e2, e3, e6, ← hW] at j3
  have hKC : h₀ ≤ C₀ * (d / c) := by
    rw [hh₀]; exact mul_le_mul_of_nonneg_right (by linarith) hε.le
  refine ⟨V₁, V, f₁, f₂, L₁, L₂, ξh, D.mem_h, D.ξh_sub.trans hKC, v1.trans v2.symm, v4, v5, ?_, ?_,
    v6, v7, v8, v9, ?_⟩
  · rw [v2]; exact D.vel_hat.trans hKC
  · rw [v3]; exact D.u₁_le.trans hKC
  have hpow : h₀ ^ P.γ ≤ K * (d / c) ^ P.γ := by
    rw [hh₀]; exact mul_rpow_le hK hε.le (by linarith [P.γ_lt])
  have hg0 : 0 ≤ T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ ξ' u := opN_nonneg _
  have hp0 : 0 ≤ (d / c) ^ P.γ := Real.rpow_nonneg hε.le _
  have hd2 : 0 ≤ d / c ^ 2 := by positivity
  have hρ := h.std.toIsGenStdPair.ρ_pos
  rw [Real.log_div (hρ ξ hg.mem).ne' (abs_pos.2 v7).ne',
    Real.log_div (hρ ξh D.mem_h).ne' (abs_pos.2 v9).ne']
  have k1 := mul_le_mul_of_nonneg_left j4 (by linarith : 0 ≤ G₁)
  have k2 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ W + G₂ + G₁ * G₃)
  have k3 := mul_le_mul_of_nonneg_right (by linarith : G₁ ≤ C₀) hg0
  have k4 := mul_le_mul_of_nonneg_right (by linarith : (2 * G₁ + G₂) * K ≤ C₀) hd2
  have k5 := mul_le_mul_of_nonneg_right (by linarith : (W + G₂ + G₁ * G₃) * K ≤ C₀) hp0
  have hdc2 : h₀ / (c / 2) = 2 * (K * (d / c ^ 2)) := by
    rw [← hdc]; field_simp
  rw [hdc2] at j1
  rw [hdc] at v10
  rw [abs_le] at j1 j3 v10 ⊢
  obtain ⟨j1, j1'⟩ := j1
  obtain ⟨j3, j3'⟩ := j3
  obtain ⟨v10, v10'⟩ := v10
  constructor <;> linarith

end Billiard3D
