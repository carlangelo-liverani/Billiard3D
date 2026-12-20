module

public import Billiard3D.Coupling.DiscCollision
public import Billiard3D.Coupling.PairGaps
public import Billiard3D.Persistence.MismatchGeom

/-!
# The partner of `𝓕_♭x` and its preimage (for Paper `lem:mismatch`)

For a good partner, with `ε = 𝔢/c`, `exists_back` gives the point `x̂' = π_♭(𝔾'(w))` of `ℓ'^♭` whose
image under `𝓕_♭` is the partner of `𝓕_♭x`. The constants `C` of `def:good-partner` are large: `∀ᶠ C
in atTop`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

/-- A disc contained in a disc has a smaller radius. -/
lemma radius_le_of_ball_subset {ξ : E2} {r δ : ℝ} (hδ : 0 ≤ δ)
    (h : Metric.ball ξ r ⊆ Metric.ball 0 δ) : r ≤ δ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he, hi⟩ : ∃ e : E2, ‖e‖ = 1 ∧ 0 ≤ ⟪ξ, e⟫ := by
    obtain ⟨e, he⟩ : ∃ e : E2, ‖e‖ = 1 := exists_norm_eq E2 zero_le_one
    rcases le_total 0 ⟪ξ, e⟫ with hi | hi
    · exact ⟨e, he, hi⟩
    · exact ⟨-e, by rw [norm_neg, he], by rw [inner_neg_right]; linarith⟩
  have h1 : ξ + δ • e ∈ Metric.ball ξ r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hδ]
    exact hlt
  have h2 := mem_ball_zero_iff.1 (h h1)
  have h3 : ‖ξ + δ • e‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * (δ * ⟪ξ, e⟫) + δ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he, mul_one, Real.norm_of_nonneg hδ]
  nlinarith [mul_nonneg hδ hi, norm_nonneg (ξ + δ • e), sq_nonneg ‖ξ‖]

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {ξ ξ' : E2}

/-- `reg_gap` with a constant uniform in the obstacle, that also bounds the radii and the
curvatures. -/
lemma exists_reg_gap (T : Table) (c₀ : TableConst) : ∃ S, 1 ≤ S ∧ ∀ i : Fin T.k,
    T.radius i ≤ S ∧ (T.radius i)⁻¹ ≤ S ∧
    ∀ (o : E3) (x z : E3 × E3) (h : Hit o (T.radius i) x) (h' : Hit o (T.radius i) z) (c d : ℝ),
      ‖x.2‖ = 1 → ‖z.2‖ = 1 → h.τ ≤ c₀.τmax + c₀.sf → h'.τ ≤ c₀.τmax + c₀.sf → 0 < c →
      c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ → ‖x.1 - z.1‖ ≤ d → ‖x.2 - z.2‖ ≤ d →
      |h.τ - h'.τ| ≤ S * (d / c) ∧ |(-⟪x.2, h.normal⟫) - (-⟪z.2, h'.normal⟫)| ≤ S * (d / c) ∧
      ‖h.normal - h'.normal‖ ≤ S * (d / c) ∧
      ‖reflOp h.normal x.2 - reflOp h'.normal z.2‖ ≤ S * (d / c) := by
  have hT0 : 0 ≤ c₀.τmax + c₀.sf := (add_pos c₀.τmax_pos c₀.sf_pos).le
  obtain ⟨S, hS, H⟩ := exists_uniform (T := T) (F := fun i G => T.radius i ≤ G ∧
    (T.radius i)⁻¹ ≤ G ∧
    ∀ (o : E3) (x z : E3 × E3) (h : Hit o (T.radius i) x) (h' : Hit o (T.radius i) z) (c d : ℝ),
      ‖x.2‖ = 1 → ‖z.2‖ = 1 → h.τ ≤ c₀.τmax + c₀.sf → h'.τ ≤ c₀.τmax + c₀.sf → 0 < c →
      c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ → ‖x.1 - z.1‖ ≤ d → ‖x.2 - z.2‖ ≤ d →
      |h.τ - h'.τ| ≤ G * (d / c) ∧ |(-⟪x.2, h.normal⟫) - (-⟪z.2, h'.normal⟫)| ≤ G * (d / c) ∧
      ‖h.normal - h'.normal‖ ≤ G * (d / c) ∧
      ‖reflOp h.normal x.2 - reflOp h'.normal z.2‖ ≤ G * (d / c)) fun i => by
    have hr := T.radius_pos i
    have hri := inv_pos.2 hr
    obtain ⟨G, hG, k⟩ := reg_gap (E := E3) hr hT0
    refine ⟨1 + G + T.radius i + (T.radius i)⁻¹, by linarith, by linarith, by linarith, ?_⟩
    intro o x z h h' c d h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨k1, k2, k3, k4, -⟩ := k o x z h h' c d h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hdc : 0 ≤ d / c := div_nonneg ((norm_nonneg _).trans h8) h5.le
    have hm := mul_le_mul_of_nonneg_right
      (by linarith : G ≤ 1 + G + T.radius i + (T.radius i)⁻¹) hdc
    exact ⟨k1.trans hm, k2.trans hm, k3.trans hm, k4.trans hm⟩
  refine ⟨S, hS, fun i => ?_⟩
  obtain ⟨G, -, hGS, g1, g2, g3⟩ := H i
  refine ⟨g1.trans hGS, g2.trans hGS, ?_⟩
  intro o x z h h' c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨k1, k2, k3, k4⟩ := g3 o x z h h' c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hm := mul_le_mul_of_nonneg_right hGS (div_nonneg ((norm_nonneg _).trans h8) h5.le)
  exact ⟨k1.trans hm, k2.trans hm, k3.trans hm, k4.trans hm⟩

/-- The gaps `𝔢/c` are small if `C` is large. -/
lemma small_of_large {C c d : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 < d) (hC : C * d ≤ c ^ 3) :
    0 < d / c ∧ d ≤ d / c ∧ d / c ≤ d / c ^ 2 ∧
      ∀ {A θ : ℝ}, 0 < θ → A / θ ≤ C → A * (d / c) ≤ θ * c ^ 2 ∧ A * (d / c) ≤ θ := by
  have h1 : d / c ^ 2 = d / c / c := by rw [div_div, sq]
  have h0 : 0 < d / c := div_pos hd hc
  have h3 : ∀ {A θ : ℝ}, 0 < θ → A / θ ≤ C → A * (d / c) ≤ θ * c ^ 2 := fun {A θ} hθ hA => by
    rw [div_le_iff₀ hθ] at hA
    rw [← mul_div_assoc, div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_right hA hd.le
    have := mul_le_mul_of_nonneg_left hC hθ.le
    linarith
  refine ⟨h0, le_div_self hd.le hc hc1, h1 ▸ le_div_self h0.le hc hc1, fun hθ hA => ⟨h3 hθ hA, ?_⟩⟩
  exact (h3 hθ hA).trans (mul_le_of_le_one_right hθ.le (pow_le_one₀ hc.le hc1))

/-- The partner of `𝓕_♭x` is `𝓕_♭x̂'`, `x̂' = π_♭(𝔾'(w))`, and `w` is close to `ξ'`. Here `h` is the
disc condition of `def:good-partner`, and `ε = 𝔢/c`. -/
lemma exists_back (T : Table) (c₀ : TableConst) {a b Z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZ : 0 < Z) (hγ : 0 < γ) : ∃ K, 1 ≤ K ∧ ∀ᶠ C : ℝ in atTop,
    ∀ (P : Params) (ℓ ℓ' : StdPair), P.toTableConst = c₀ → P.a = a → P.b = b → P.Z = Z → P.γ = γ →
    T.Adm P → T.IsPair P ℓ → T.IsPair P ℓ' → ∀ (c d : ℝ) (ξ ξ' : E2) (u : ℝ) (i : Fin T.k)
    (v : Fin 3 → ℤ)
    (hk : T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i v (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)))
    (hz : T.IsCol (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')) i v
        (T.tau1 (flow0 u (T.xf P.sf ℓ'.toStdGraph ξ')))),
    0 < c → c ≤ 1 → 0 < d → C * d ≤ c ^ 3 → ξ ∈ ℓ.D →
    T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) ξ' u →
    ‖ℓ.vel ξ - ℓ'.vel ξ'‖ ≤ d → Metric.ball ξ' (C ^ 2 * (d / c)) ⊆ ℓ'.D →
    c ≤ -⟪ℓ.vel ξ, (hit hk).normal⟫ → c ≤ -⟪ℓ'.vel ξ', (hit hz).normal⟫ →
    (∀ ζ ∈ Metric.ball ξ' (C ^ 2 * (d / c)), T.NoTang (T.xf P.sf ℓ'.toStdGraph ζ) ∧
        T.IsCol (T.xf P.sf ℓ'.toStdGraph ζ) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph ζ))) →
    ∃ (w : E2) (u₁ : ℝ) (hy : T.IsCol (T.xf P.sf ℓ'.toStdGraph ξ') i v
        (T.tau1 (T.xf P.sf ℓ'.toStdGraph ξ')))
      (hw : T.IsCol (T.xf P.sf ℓ'.toStdGraph w) i v (T.tau1 (T.xf P.sf ℓ'.toStdGraph w))),
      w ∈ ℓ'.D ∧ T.NoTang (T.xf P.sf ℓ'.toStdGraph w) ∧ |u₁| ≤ K * (d / c) ∧
      (flow0 u₁ (T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph w))).1 =
        (T.Fb P.sf (T.xf P.sf ℓ.toStdGraph ξ)).1 ∧ ‖w - ξ'‖ ≤ K * (d / c) ∧
      ‖(hit hw).point - (hit hy).point‖ ≤ K * (d / c) ∧
      ‖(hit hw).normal - (hit hy).normal‖ ≤ K * (d / c) ∧
      ‖reflOp (hit hw).normal (ℓ'.vel w) - reflOp (hit hy).normal (ℓ'.vel ξ')‖ ≤ K * (d / c) ∧
      ‖ℓ'.vel w - ℓ'.vel ξ'‖ ≤ K * (d / c) := by
  obtain ⟨S, hS, HS⟩ := T.exists_reg_gap c₀
  obtain ⟨C₁, R₀, hC₁, hR₀, H1⟩ := one_collision_pairs T c₀ ha hb hZ hγ
  have hQ := StdGraph.two_le_Cab a b
  have hs := c₀.sf_pos
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = StdGraph.Cab a b := ⟨_, rfl⟩
  rw [← hQe] at hQ
  obtain ⟨s, hse⟩ : ∃ s, s = c₀.sf := ⟨_, rfl⟩
  rw [← hse] at hs
  have hS0 : 0 < S := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hQ0 : 0 < Q := by linarith
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + 4 * (S * (1 + s))) * C₁ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hp1 : 0 < Q * A := by positivity
  have hp2 : 0 < (1 + s) * C₁ := by positivity
  have hp3 : 0 < S * ((1 + s) * C₁) := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ + A + Q * A + (1 + s) * C₁ + S * ((1 + s) * C₁) := ⟨_, rfl⟩
  refine ⟨K, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop (8 * C₁), eventually_ge_atTop 1,
    eventually_ge_atTop (2 * C₁ / R₀), eventually_ge_atTop ((1 + s) * C₁ / (c₀.τmin / 2)),
    eventually_ge_atTop (K + 1)] with C g1 g2 g3 g4 g5 g6
  rintro P ℓ ℓ' rfl rfl rfl rfl rfl hT h h' c d ξ ξ' u i v hk hz hc hc1 hd hCd hξ hpart hgap hfar
    hcx hcz hdisc
  subst hse
  obtain ⟨hε, hdε, -, hsm⟩ := small_of_large hc hc1 hd hCd
  obtain ⟨ε, he⟩ : ∃ ε, ε = d / c := ⟨_, rfl⟩
  simp only [← he] at hε hdε hsm hfar hdisc ⊢
  have hCC : C ≤ C ^ 2 := le_self_pow₀ (by assumption) two_ne_zero
  have hξ'D := hpart.mem
  have hR : 2 * C₁ * ε ≤ C ^ 2 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  have hCε : 0 < C₁ * ε := by positivity
  have hsub := Metric.ball_subset_ball (x := ξ') hR
  have hrad : C ^ 2 * ε ≤ P.δ := radius_le_of_ball_subset P.δ_pos.le fun ζ hζ =>
    mem_ball_zero_iff.2 (h'.std.isGen.graph.norm_lt (hfar hζ))
  have hRδ : 8 * C₁ * ε ≤ C ^ 2 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  obtain ⟨b1, b2, b3, b4, -⟩ := h.B_section hT hξ
  obtain ⟨hx, -, -⟩ := h.point_data hT hξ
  obtain ⟨hyS, -, -⟩ := h'.point_data hT hξ'D
  have hec : C₁ * (‖(T.xf P.sf ℓ.toStdGraph ξ).2 - ℓ'.vel ξ'‖ / c) ≤ C₁ * ε := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgap hc.le) hC₁0.le
  obtain ⟨ℓ'', ζ, u₁, -, ⟨s₁, -, hanc⟩, -, hpart₁, hu₁, hdist, -, -⟩ := H1 P ℓ' rfl rfl rfl rfl
    rfl hT h' _ _ ξ' u c (2 * C₁ * ε) i v hk hz hx b1 b2 b3 b4 hpart hc hcx hcz
    (((mul_le_mul_of_nonneg_left hgap hC₁0.le).trans
      (mul_le_mul_of_nonneg_right g1 hd.le)).trans hCd)
    (hec.trans_lt (by linarith)) (hsm hR₀ g4).2 (by linarith) (hsub.trans hfar)
    fun ζ hζ => hdisc ζ (hsub hζ)
  obtain ⟨w, hw, -, hwx⟩ := hanc ζ hpart₁.mem
  change _ = T.Fb P.sf (T.xf P.sf ℓ'.toStdGraph w) at hwx
  rw [hwx] at hdist
  have hy := (hdisc ξ' (Metric.mem_ball_self (by positivity))).2
  obtain ⟨hwS, -, -⟩ := h'.point_data hT hw
  obtain ⟨hcw, -⟩ := hT.const.sigma_shift (u := 0) hwS (by rw [abs_zero]; linarith)
  have hsm1 := (hsm (half_pos P.τmin_pos) g5).2
  obtain ⟨hkw, k1, k2, k3, k4⟩ := col_back hT.const
    (x := T.xf P.sf ℓ'.toStdGraph ξ') (y := T.xf P.sf ℓ'.toStdGraph w)
    (ℓ'.norm_vel ξ') (ℓ'.norm_vel w) hy hcw
    (g := C₁ * ε) (hdist.trans hec) (by
      have := P.τmin_pos
      linarith)
  obtain ⟨-, hSi, -⟩ := HS i
  have hmono : ∀ {X : ℝ}, X ≤ K → X * ε ≤ K * ε := fun hX => mul_le_mul_of_nonneg_right hX hε.le
  have k4' : ‖ℓ'.vel w - ℓ'.vel ξ'‖ ≤ A * ε := by
    refine (k4 : ‖ℓ'.vel w - ℓ'.vel ξ'‖ ≤ _).trans ?_
    rw [hA, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hCε.le
    have := mul_le_mul_of_nonneg_right hSi (by linarith : 0 ≤ 1 + P.sf)
    linarith
  have hwξ : ‖w - ξ'‖ ≤ Q * A * ε := by
    have k := (h'.std.isGen.graph.C2bound P.a_pos hw hξ'D).1.1
    rw [← hQe, inv_mul_le_iff₀ hQ0] at k
    rw [mul_assoc]
    exact k.trans (mul_le_mul_of_nonneg_left k4' hQ0.le)
  have hwball : w ∈ Metric.ball ξ' (C ^ 2 * ε) := by
    rw [mem_ball_iff_norm]
    exact hwξ.trans_lt (mul_lt_mul_of_pos_right (by linarith) hε)
  refine ⟨w, u₁, hy, hkw, hw, (hdisc w hwball).1, (hu₁.trans hec).trans (hmono (by linarith)), ?_,
    hwξ.trans (hmono (by linarith)), ?_, ?_, ?_, k4'.trans (hmono (by linarith))⟩
  · rw [← hwx]; exact hpart₁.pos
  · refine (k1 : _ ≤ _).trans ?_
    rw [← mul_assoc]; exact hmono (by linarith)
  · refine k2.trans ?_
    refine le_trans ?_ (hmono (X := S * ((1 + P.sf) * C₁)) (by linarith))
    have := mul_le_mul_of_nonneg_right hSi (by positivity : 0 ≤ (1 + P.sf) * (C₁ * ε))
    linarith
  · exact (k3 : _ ≤ _).trans (hmono (by linarith))

end Table

end Billiard3D
