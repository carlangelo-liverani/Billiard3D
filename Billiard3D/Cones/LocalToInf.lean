module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Billiard3D.Cones.LocalCones

/-!
# From the local cone condition to the infinitesimal cone (Paper, §3.3: `lem:local-to-inf`)

A tangent vector of `W` at `x` is the derivative at `h = 0` of a curve `h ↦ γ h ∈ W` with
`γ 0 = x`. No manifold structure is used: the statement is about one such curve, on an abstract
real inner product space `E` (the paper uses `E = ℝ³`).

The proof follows the paper, with the `o(h)` expansions replaced by limits of the difference
quotients `u h = (q_h - q)/h → δq`, `v h = (p_h - p)/h → δp` as `h → 0`, `h ≠ 0`:
* `𝔪(x,x_h) = h² ⟪u h, v h⟫`, `𝔩(x,x_h) = h ⟪u h, p_h + p⟫`;
* monotonicity gives `|⟪u h, p_h + p⟫| ≤ |h| ⟪u h, v h⟫`, hence `⟪δq, p⟫ = 0`;
* `‖p_h‖ = ‖p‖ = 1` gives `⟪v h, p_h + p⟫ = 0`, hence `⟪δp, p⟫ = 0`;
* `eq:SC` divided by `h²` gives `a ‖u h‖² + b ‖v h‖² ≤ ⟪u h, v h⟫`, hence `eq:cone_def`.
-/

@[expose] public section

open RealInnerProductSpace Filter Topology

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space `V(q,p) = {(δq,δp) : ⟪δq,p⟫ = ⟪δp,p⟫ = 0}` (defined after Paper `eq:contact`). -/
def VSpace (x : E × E) : Set (E × E) := {δ | ⟪δ.1, x.2⟫ = 0 ∧ ⟪δ.2, x.2⟫ = 0}

/-- **Paper `eq:cone_def`** The cone `𝒞_{a,b}(q,p)`: vectors of `V(q,p)` with
`⟪δq,δp⟫ ≥ a‖δq‖² + b‖δp‖²`. -/
def InfCone (a b : ℝ) (x : E × E) : Set (E × E) :=
  {δ | δ ∈ VSpace x ∧ a * ‖δ.1‖ ^ 2 + b * ‖δ.2‖ ^ 2 ≤ ⟪δ.1, δ.2⟫}

section curve

variable {γ : ℝ → E × E} {δ : E × E}

/-- `x_h - x = h • (slope at h)`. -/
private lemma localToInf_sub (γ : ℝ → E × E) (h : ℝ) : γ h - γ 0 = h • slope γ 0 h := by
  have := sub_smul_slope γ 0 h
  simpa using this.symm

private lemma localToInf_tendsto_fst (hγ : HasDerivAt γ δ 0) :
    Tendsto (fun h => (slope γ 0 h).1) (𝓝[≠] 0) (𝓝 δ.1) :=
  (continuous_fst.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 hγ)

private lemma localToInf_tendsto_snd (hγ : HasDerivAt γ δ 0) :
    Tendsto (fun h => (slope γ 0 h).2) (𝓝[≠] 0) (𝓝 δ.2) :=
  (continuous_snd.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 hγ)

/-- `p_h + p → 2p`. -/
private lemma localToInf_tendsto_sum (hγ : HasDerivAt γ δ 0) :
    Tendsto (fun h => (γ h).2 + (γ 0).2) (𝓝[≠] 0) (𝓝 ((γ 0).2 + (γ 0).2)) :=
  (((continuous_snd.tendsto _).comp hγ.continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds).add tendsto_const_nhds

/-- First step of `lem:local-to-inf`: on a monotone set, `⟪δq, p⟫ = 0` for the derivative
`(δq, δp)` at `x = (q,p)` of a curve in the set. -/
theorem inner_fst_eq_zero_of_monotone {W : Set (E × E)} (hW : IsMonotoneSet W)
    (hγ : HasDerivAt γ δ 0) (hmem : ∀ᶠ h in 𝓝 0, γ h ∈ W) : ⟪δ.1, (γ 0).2⟫ = 0 := by
  have h0 : γ 0 ∈ W := hmem.self_of_nhds
  -- `|⟪u h, p_h + p⟫| ≤ |h| ⟪u h, v h⟫`
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |⟪(slope γ 0 h).1, (γ h).2 + (γ 0).2⟫| ≤
      |h| * ⟪(slope γ 0 h).1, (slope γ 0 h).2⟫ := by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hne
    have hpos : 0 < |h| := abs_pos.2 hne
    have hm := hW _ h0 _ hh
    unfold fl fm at hm
    have e := localToInf_sub γ h
    rw [show (γ h).1 - (γ 0).1 = h • (slope γ 0 h).1 from congrArg Prod.fst e,
      show (γ h).2 - (γ 0).2 = h • (slope γ 0 h).2 from congrArg Prod.snd e,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, abs_mul] at hm
    have h2 : h * (h * ⟪(slope γ 0 h).1, (slope γ 0 h).2⟫) =
        |h| * (|h| * ⟪(slope γ 0 h).1, (slope γ 0 h).2⟫) := by
      rw [← mul_assoc, ← mul_assoc, abs_mul_abs_self]
    rw [h2] at hm
    exact le_of_mul_le_mul_left hm hpos
  have hl := (Filter.Tendsto.inner (𝕜 := ℝ) (localToInf_tendsto_fst hγ)
    (localToInf_tendsto_sum hγ)).abs
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have hr := habs.mul (Filter.Tendsto.inner (𝕜 := ℝ) (localToInf_tendsto_fst hγ)
    (localToInf_tendsto_snd hγ))
  have hle := le_of_tendsto_of_tendsto hl hr hev
  rw [zero_mul, inner_add_right] at hle
  have := abs_nonpos_iff.1 hle
  linarith

/-- Second step of `lem:local-to-inf`: if `‖p_h‖ = 1` along the curve, then `⟪δp, p⟫ = 0`. -/
theorem inner_snd_eq_zero_of_norm (hγ : HasDerivAt γ δ 0)
    (hnorm : ∀ᶠ h in 𝓝 0, ‖(γ h).2‖ = 1) : ⟪δ.2, (γ 0).2⟫ = 0 := by
  have h0 : ‖(γ 0).2‖ = 1 := hnorm.self_of_nhds
  -- `⟪v h, p_h + p⟫ = 0`
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ⟪(slope γ 0 h).2, (γ h).2 + (γ 0).2⟫ = 0 := by
    filter_upwards [hnorm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hne
    have e : (γ h).2 - (γ 0).2 = h • (slope γ 0 h).2 := congrArg Prod.snd (localToInf_sub γ h)
    have e2 : ⟪(γ h).2 - (γ 0).2, (γ h).2 + (γ 0).2⟫ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hh, h0, real_inner_comm (γ h).2]
      ring
    rw [e, real_inner_smul_left] at e2
    exact (mul_eq_zero.1 e2).resolve_left hne
  have hl := Filter.Tendsto.inner (𝕜 := ℝ) (localToInf_tendsto_snd hγ)
    (localToInf_tendsto_sum hγ)
  have := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  rw [inner_add_right] at this
  linarith

/-- Last step of `lem:local-to-inf`: `eq:SC` along the curve, divided by `h²`, gives the
inequality of `eq:cone_def`. -/
theorem cone_ineq_of_localCone {W : Set (E × E)} {a b : ℝ} (hW : LocalCone a b W)
    (hγ : HasDerivAt γ δ 0) (hmem : ∀ᶠ h in 𝓝 0, γ h ∈ W) :
    a * ‖δ.1‖ ^ 2 + b * ‖δ.2‖ ^ 2 ≤ ⟪δ.1, δ.2⟫ := by
  have h0 : γ 0 ∈ W := hmem.self_of_nhds
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), a * ‖(slope γ 0 h).1‖ ^ 2 + b * ‖(slope γ 0 h).2‖ ^ 2 ≤
      ⟪(slope γ 0 h).1, (slope γ 0 h).2⟫ := by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hne
    have hpos : 0 < h ^ 2 := lt_of_le_of_ne (sq_nonneg h) (Ne.symm (pow_ne_zero 2 hne))
    have hm := hW.2 _ h0 _ hh
    unfold fm at hm
    have e := localToInf_sub γ h
    rw [show (γ h).1 - (γ 0).1 = h • (slope γ 0 h).1 from congrArg Prod.fst e,
      show (γ h).2 - (γ 0).2 = h • (slope γ 0 h).2 from congrArg Prod.snd e,
      real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs] at hm
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  have h1 := localToInf_tendsto_fst hγ
  have h2 := localToInf_tendsto_snd hγ
  exact le_of_tendsto_of_tendsto
    (((h1.norm.pow 2).const_mul a).add ((h2.norm.pow 2).const_mul b)) (Filter.Tendsto.inner (𝕜 := ℝ) h1 h2) hev

/-- **Paper `lem:local-to-inf`** Let `W` satisfy the local cone condition with parameters `(a,b)`
(which includes monotonicity), and let `h ↦ γ h = (q_h, p_h)` be a curve with `γ h ∈ W` and
`‖p_h‖ = 1` for `h` near `0`, differentiable at `0` with derivative `δ = (δq, δp)`. Then
`δ ∈ 𝒞_{a,b}(γ 0)`: `⟪δq,p⟫ = 0`, `⟪δp,p⟫ = 0` and `⟪δq,δp⟫ ≥ a‖δq‖² + b‖δp‖²`. -/
theorem local_to_inf {W : Set (E × E)} {a b : ℝ} (hW : LocalCone a b W)
    (hγ : HasDerivAt γ δ 0) (hmem : ∀ᶠ h in 𝓝 0, γ h ∈ W)
    (hnorm : ∀ᶠ h in 𝓝 0, ‖(γ h).2‖ = 1) : δ ∈ InfCone a b (γ 0) :=
  ⟨⟨inner_fst_eq_zero_of_monotone hW.1 hγ hmem, inner_snd_eq_zero_of_norm hγ hnorm⟩,
    cone_ineq_of_localCone hW hγ hmem⟩

end curve

end Billiard3D

end
