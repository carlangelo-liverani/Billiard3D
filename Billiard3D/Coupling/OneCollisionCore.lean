module

public import Billiard3D.Coupling.Fronts

/-!
# One collision of two partners: the expansions (Paper `lem:one-collision`)

* `taylor_state`: the states after one collision of two points with the same position, to first
  order in the difference of the momenta, with an error `O(𝔢²/c³)`.
* `IsFront.taylor`: the momenta of a front, to first order in the positions.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `dPhiOne` on `(0,v)`, `v ⊥ p`, written with the variations `τ y / k` of `τ` and
`-(τ + rk) y / (rk)` of `cos φ`, where `k = cos φ`, `y = ⟪v,n⟫`. -/
lemma dPhiOne_zero_explicit {n p v : E} {r τ s k y : ℝ} (hr : 0 < r) (hn : ‖n‖ = 1)
    (hk : k = -⟪p, n⟫) (hk0 : 0 < k) (hy : y = ⟪v, n⟫) (hv : ⟪v, p⟫ = 0) (hp : ‖p‖ = 1) :
    (dPhiOne r⁻¹ n p τ (τ + s) (0, v)).2 =
      v + (2 * (-(τ + r * k) * y / (r * k))) • n + (2 * k) • r⁻¹ • (τ • v + (τ * y / k) • p) ∧
    (dPhiOne r⁻¹ n p τ (τ + s) (0, v)).1 = τ • v + (τ * y / k) • p +
      s • (dPhiOne r⁻¹ n p τ (τ + s) (0, v)).2 - (τ * y / k) • reflOp n p := by
  have hpn : ⟪p, n⟫ = -k := by linarith
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hnp : ⟪n, p⟫ = -k := by rw [real_inner_comm, hpn]
  have hnv : ⟪n, v⟫ = y := by rw [real_inner_comm, hy]
  have hk' := hk0.ne'
  have hr' := hr.ne'
  constructor
  · simp only [dPhiOne, dpOne, reflOp_apply, projAdjOp_apply, curvOp_apply, projOp_apply, zero_add,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hpn, hnn, hpp,
      hnp, hnv, hv, ← hy]
    match_scalars <;> field_simp
    ring
  · simp only [dPhiOne, reflOp_apply, zero_add, add_sub_cancel_left, real_inner_smul_left, hpn,
      ← hy]
    match_scalars <;> field_simp
    ring

/-- The projection of `p - p'` on `p^⊥`, for unit vectors: it removes the term `(𝔢²/2) p`. -/
lemma exists_proj {p p' : E} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) :
    ∃ v, v = (p - p') - (‖p - p'‖ ^ 2 / 2) • p ∧ ⟪v, p⟫ = 0 ∧ ‖v‖ ≤ ‖p - p'‖ := by
  obtain ⟨e, he⟩ : ∃ e, e = ‖p - p'‖ := ⟨_, rfl⟩
  rw [← he]
  have he0 : 0 ≤ e := he ▸ norm_nonneg _
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have e2 : e ^ 2 = 2 - 2 * ⟪p, p'⟫ := by
    rw [he, @norm_sub_sq_real, hp, hp']; ring
  obtain ⟨v, hv⟩ : ∃ v, v = (p - p') - (e ^ 2 / 2) • p := ⟨_, rfl⟩
  have hvp : ⟪v, p⟫ = 0 := by
    rw [hv, inner_sub_left, inner_sub_left, real_inner_smul_left, hpp, real_inner_comm p p', e2]
    ring
  have hDp : p - p' = v + (e ^ 2 / 2) • p := by rw [hv]; abel
  refine ⟨v, hv, hvp, ?_⟩
  have h1 : e ^ 2 = ‖v‖ ^ 2 + (e ^ 2 / 2) ^ 2 := by
    conv_lhs => rw [he, hDp, @norm_add_sq_real, real_inner_smul_right, hvp, norm_smul, hp]
    rw [Real.norm_eq_abs, mul_one, sq_abs]; ring
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (e ^ 2 / 2)]) he0).2

/-- The relations between `τ`, `k = cos φ` and `S = ⟪q,p⟫` at two collisions with the same sphere,
for the same position `u = q - o`. -/
lemma hit_relations {u n n' p p' v : E} {r τ τ' k k' y ε : ℝ} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (eq1 : u = r • n - τ • p) (eq2 : u = r • n' - τ' • p')
    (hkd : k = -⟪p, n⟫) (hkd' : k' = -⟪p', n'⟫) (hv : v = (p - p') - ε • p) (hvp : ⟪v, p⟫ = 0)
    (hy : y = ⟪v, n⟫) : ∃ σ S : ℝ, S = -(τ + r * k) ∧ S - σ = -(τ' + r * k') ∧
      σ = r * y + ε * S ∧ S ^ 2 - (r * k) ^ 2 = (S - σ) ^ 2 - (r * k') ^ 2 ∧
      |σ| ≤ (|r| + |τ|) * ‖p - p'‖ := by
  have hDp : p - p' = v + ε • p := by rw [hv]; abel
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hpp' : ⟪p', p'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp']; norm_num
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⟪u, p - p'⟫ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ⟪u, p⟫ := ⟨_, rfl⟩
  have hS1 : S = -(τ + r * k) := by
    rw [hS, eq1, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hpp, hkd,
      real_inner_comm]
    ring
  have hS2 : S - σ = -(τ' + r * k') := by
    have : S - σ = ⟪u, p'⟫ := by rw [hS, hσ, ← inner_sub_right]; congr 1; abel
    rw [this, eq2, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hpp', hkd',
      real_inner_comm]
    ring
  have hN : ‖u‖ ^ 2 = r ^ 2 + S ^ 2 - (r * k) ^ 2 := by
    rw [hS1, eq1, @norm_sub_sq_real, norm_smul, norm_smul, hn, hp, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm p n, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
      mul_one, sq_abs, sq_abs, show ⟪p, n⟫ = -k by linarith]
    ring
  have hN' : ‖u‖ ^ 2 = r ^ 2 + (S - σ) ^ 2 - (r * k') ^ 2 := by
    rw [hS2, eq2, @norm_sub_sq_real, norm_smul, norm_smul, hn', hp', real_inner_smul_left,
      real_inner_smul_right, real_inner_comm p' n', Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
      mul_one, sq_abs, sq_abs, show ⟪p', n'⟫ = -k' by linarith]
    ring
  refine ⟨σ, S, hS1, hS2, ?_, by linarith, ?_⟩
  · rw [hσ, hDp, inner_add_right, real_inner_smul_right, ← hS]
    congr 1
    rw [eq1, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm v p, hvp,
      hy, real_inner_comm]
    ring
  · rw [hσ]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [eq1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hn, hp, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

/-- The expansions of `k = cos φ` and `τ`, with error `𝔢²/c³`: from
`2a(a - a') = a² - a'² + (a - a')²`, `a = rk`, instead of the second derivative of `√(-h)`.
Here `a = 𝔢/c` and `w = 𝔢²/c³`. -/
lemma gap_expansion {r τ τ' k k' y c e a w σ S M G ρk ρτ : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hk : c ≤ k) (he0 : 0 ≤ e) (hw0 : 0 ≤ w) (hea : e ≤ a)
    (ew : a ^ 2 = w * c) (hew : e ^ 2 ≤ w) (hS1 : S = -(τ + r * k)) (hS2 : S - σ = -(τ' + r * k'))
    (hσ1 : σ = r * y + e ^ 2 / 2 * S) (hN : S ^ 2 - (r * k) ^ 2 = (S - σ) ^ 2 - (r * k') ^ 2)
    (hSM : |S| ≤ M) (hσM : |σ| ≤ M * e) (hM0 : 0 < M) (g2 : |k - k'| ≤ G * a)
    (hρk : ρk = k - k' - -(τ + r * k) * y / (r * k)) (hρτ : ρτ = τ - τ' - τ * y / k) :
    |ρk| ≤ (r * r)⁻¹ * (M ^ 2 + (r * G) ^ 2) * w ∧
      |ρτ| ≤ (M + r * ((r * r)⁻¹ * (M ^ 2 + (r * G) ^ 2))) * w := by
  have hk0 : 0 < k := hc.trans_le hk
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = (r * r)⁻¹ * (M ^ 2 + (r * G) ^ 2) := ⟨_, rfl⟩
  rw [← hK₁]
  have b1 : |ρk| ≤ K₁ * w := by
    have h0 : ρk * (r * r * k) = e ^ 2 / 2 * S ^ 2 + ((r * (k - k')) ^ 2 - σ ^ 2) / 2 := by
      have h1 : ρk * (r * r * k) = r * k * (r * (k - k')) - S * (r * y) := by
        rw [hρk, hS1]; field_simp
      rw [h1, show r * y = σ - e ^ 2 / 2 * S by linarith]
      linarith
    have h1 : |e ^ 2 / 2 * S ^ 2 + ((r * (k - k')) ^ 2 - σ ^ 2) / 2| ≤
        (M ^ 2 + (r * G) ^ 2) * a ^ 2 := by
      have i1 : S ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hSM).1]) (abs_le.1 hSM).2
      have i2 : σ ^ 2 ≤ (M * e) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hσM).1]) (abs_le.1 hσM).2
      have i3 : (k - k') ^ 2 ≤ (G * a) ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.1 g2).1]) (abs_le.1 g2).2
      have i4 : e ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ he0 hea 2
      have i5 := mul_le_mul_of_nonneg_left i1 (sq_nonneg e)
      have i6 := mul_le_mul_of_nonneg_left i3 (sq_nonneg r)
      have i7 := mul_le_mul_of_nonneg_left i4 (sq_nonneg M)
      have i8 := sq_nonneg (r * (k - k'))
      have i9 := sq_nonneg σ
      have i10 := sq_nonneg (e * S)
      have i11 := sq_nonneg (r * G * a)
      have i12 := sq_nonneg (M * a)
      rw [abs_le]
      constructor <;> linarith
    have h2 : |ρk| * (r * r * c) ≤ (M ^ 2 + (r * G) ^ 2) * (w * c) := by
      rw [← ew]
      refine le_trans ?_ h1
      rw [← h0, abs_mul, abs_of_pos (by positivity : 0 < r * r * k)]
      gcongr
    have h3 : |ρk| * (r * r) ≤ (M ^ 2 + (r * G) ^ 2) * w :=
      le_of_mul_le_mul_right (by linarith) hc
    rw [hK₁, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h3
  have b2 : |ρτ| ≤ (M + r * K₁) * w := by
    have h0 : ρτ = -(e ^ 2 / 2 * S) - r * ρk := by
      have h1 : r * ρk = r * (k - k') + τ * y / k + r * y := by rw [hρk]; field_simp; ring
      rw [h1, hρτ]
      linarith
    rw [h0]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 / 2)]
    have j1 := mul_le_mul_of_nonneg_left b1 hr.le
    have j2 := mul_le_mul hew hSM (abs_nonneg _) hw0
    have j3 := mul_nonneg hw0 hM0.le
    linarith
  exact ⟨b1, b2⟩

/-- The expansion in the proof of **Paper `lem:one-collision`** (the old partner): if `x = (q,p)` and
`z = (q,p')` hit the same sphere with `cos φ ≥ c`, then, at the time `t = τ + s`,
`Φ_t x - Φ_t z = dΦ_t(0,v) + O(𝔢²/c³)`, where `v` is the projection of `p - p'` on `p^⊥`. -/
theorem taylor_state {r s T : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hT : 0 ≤ T) : ∃ C, 0 ≤ C ∧
    ∀ (o : E) (x z : E × E) (h : Hit o r x) (h' : Hit o r z) (c : ℝ), ‖x.2‖ = 1 → ‖z.2‖ = 1 →
      x.1 = z.1 → h.τ ≤ T → h'.τ ≤ T → 0 < c → c ≤ -⟪x.2, h.normal⟫ → c ≤ -⟪z.2, h'.normal⟫ →
      ‖(h.state (h.τ + s)).1 - (h'.state (h.τ + s)).1‖ ≤ C * (‖x.2 - z.2‖ / c) ∧
      ∃ v, ⟪v, x.2⟫ = 0 ∧ ‖v‖ ≤ ‖x.2 - z.2‖ ∧
        ‖(h.state (h.τ + s)).1 - (h'.state (h.τ + s)).1 -
          (dPhiOne r⁻¹ h.normal x.2 h.τ (h.τ + s) (0, v)).1‖ ≤ C * (‖x.2 - z.2‖ ^ 2 / c ^ 3) ∧
        ‖(h.state (h.τ + s)).2 - (h'.state (h.τ + s)).2 -
          (dPhiOne r⁻¹ h.normal x.2 h.τ (h.τ + s) (0, v)).2‖ ≤
            C * (‖x.2 - z.2‖ ^ 2 / c ^ 3) := by
  obtain ⟨G, hG, hgap⟩ := reg_gap (E := E) hr hT
  obtain ⟨M, hM⟩ : ∃ M, M = T + r := ⟨_, rfl⟩
  have hM0 : 0 < M := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = (r * r)⁻¹ * (M ^ 2 + (r * G) ^ 2) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = M + r * K₁ := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K, K = T + K₂ + G := ⟨_, rfl⟩
  obtain ⟨K₄, hK₄⟩ : ∃ K, K = 1 + 2 * K₁ + 2 * (r⁻¹ * K₃) + 2 * (G * G) := ⟨_, rfl⟩
  have p1 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have p2 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have p3 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have p4 : 0 ≤ K₄ := by rw [hK₄]; positivity
  refine ⟨(r * G + s * G + G) + (K₃ + s * K₄ + K₂ + G * G) + K₄, by positivity, ?_⟩
  rintro o ⟨q, p⟩ ⟨q', p'⟩ h h' c hp hp' hq hτ hτ' hc hk hk'
  obtain rfl : q = q' := hq
  obtain ⟨g1, g2, g3, g4, -⟩ := hgap o _ _ h h' c ‖p - p'‖ hp hp' hτ hτ' hc hk hk' (by simp) le_rfl
  simp only at hp hp' hk hk' g1 g2 g3 g4 ⊢
  have hn := h.norm_normal hr
  have hn' := h'.norm_normal hr
  have hk1 : -⟪p, h.normal⟫ ≤ 1 := by linarith [(abs_le.1 (abs_cos_le hn hp)).1]
  have hc1 : c ≤ 1 := hk.trans hk1
  have hP' : ‖reflOp h'.normal p'‖ = 1 := by rw [norm_reflOp hn', hp']
  have hP : ‖reflOp h.normal p‖ = 1 := by rw [norm_reflOp hn, hp]
  have st : h.state (h.τ + s) = (h.point + s • reflOp h.normal p, reflOp h.normal p) := by
    simp only [Hit.state, Hit.pout, reflOp_apply, add_sub_cancel_left]
  have st' : h'.state (h.τ + s) =
      (h'.point + (h.τ + s - h'.τ) • reflOp h'.normal p', reflOp h'.normal p') := by
    simp only [Hit.state, Hit.pout, reflOp_apply]
  have hτ0 := h.τ_nonneg
  have eP : h.point = o + r • h.normal := by
    rw [Hit.normal, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  have eP' : h'.point = o + r • h'.normal := by
    rw [Hit.normal, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  have eq1 : q - o = r • h.normal - h.τ • p := by
    have : q + h.τ • p = o + r • h.normal := eP
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, this, add_sub_cancel_left]
  have eq2 : q - o = r • h'.normal - h'.τ • p' := by
    have : q + h'.τ • p' = o + r • h'.normal := eP'
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, this, add_sub_cancel_left]
  rw [st, st']
  simp only
  rw [eP, eP']
  clear st st' eP eP' hgap
  generalize h.normal = n at *
  generalize h'.normal = n' at *
  generalize h.τ = τ at *
  generalize h'.τ = τ' at *
  obtain ⟨k, hkd⟩ : ∃ k, k = -⟪p, n⟫ := ⟨_, rfl⟩
  obtain ⟨k', hkd'⟩ : ∃ k, k = -⟪p', n'⟫ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ‖p - p'‖ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = e / c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = e ^ 2 / c ^ 3 := ⟨_, rfl⟩
  rw [← hkd] at hk hk1 g2
  rw [← hkd'] at hk' g2
  rw [← he, ← ha] at g1 g2 g3 g4
  rw [← he, ← ha, ← hw]
  have he0 : 0 ≤ e := he ▸ norm_nonneg _
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hk0 : 0 < k := hc.trans_le hk
  have ea : e = a * c := by rw [ha]; field_simp
  have ew : a ^ 2 = w * c := by rw [ha, hw]; field_simp
  have hea : e ≤ a := by rw [ea]; exact mul_le_of_le_one_right ha0 hc1
  have haw : a ^ 2 ≤ w := by rw [ew]; exact mul_le_of_le_one_right hw0 hc1
  have hew : e ^ 2 ≤ w := (pow_le_pow_left₀ he0 hea 2).trans haw
  obtain ⟨v, hv, hvp, hvn⟩ := exists_proj hp hp'
  rw [← he] at hv hvn
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪v, n⟫ := ⟨_, rfl⟩
  obtain ⟨ρk, hρk⟩ : ∃ ρ, ρ = k - k' - -(τ + r * k) * y / (r * k) := ⟨_, rfl⟩
  obtain ⟨ρτ, hρτ⟩ : ∃ ρ, ρ = τ - τ' - τ * y / k := ⟨_, rfl⟩
  obtain ⟨b1, b2⟩ : |ρk| ≤ K₁ * w ∧ |ρτ| ≤ K₂ * w := by
    obtain ⟨σ, S, hS1, hS2, hσ1, hN, hσM⟩ := hit_relations hn hn' hp hp' eq1 eq2 hkd hkd' hv hvp hy
    rw [← he] at hσM
    have hrk : r * k ≤ r := mul_le_of_le_one_right hr.le hk1
    rw [abs_of_pos hr, abs_of_nonneg hτ0] at hσM
    rw [hK₂, hK₁]
    exact gap_expansion hr hc hk he0 hw0 hea ew hew hS1 hS2 hσ1 hN
      (by rw [hS1, abs_neg, abs_of_nonneg (by positivity)]; linarith)
      (hσM.trans (mul_le_mul_of_nonneg_right (by linarith) he0)) hM0 g2 hρk hρτ
  obtain ⟨Rn, hRn⟩ : ∃ R, R = r • n - r • n' - (τ • v + (τ * y / k) • p) := ⟨_, rfl⟩
  have b3 : ‖Rn‖ ≤ K₃ * w := by
    have h0 : Rn = (τ * (e ^ 2 / 2) + ρτ) • p - (τ - τ') • (p - p') := by
      have h1 : r • n - r • n' = τ • p - τ' • p' := by
        rw [eq1] at eq2
        rw [← sub_eq_zero] at eq2 ⊢
        rw [← eq2]; abel
      have h2 : τ • v = τ • (p - p') - (τ * (e ^ 2 / 2)) • p := by rw [hv]; module
      rw [hRn, h1, h2, hρτ]
      module
    rw [h0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hp, ← he, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    have h1 : |τ * (e ^ 2 / 2) + ρτ| ≤ T * w + K₂ * w := by
      refine (abs_add_le _ _).trans (add_le_add ?_ b2)
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul hτ (by linarith [sq_nonneg e]) (by positivity) hT
    have h2 : |τ - τ'| * e ≤ G * w := by
      refine (mul_le_mul g1 hea he0 (by positivity)).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left haw hG
    rw [hK₃]; linarith
  obtain ⟨Rp, hRp⟩ : ∃ R, R = reflOp n p - reflOp n' p' -
      (dPhiOne r⁻¹ n p τ (τ + s) (0, v)).2 := ⟨_, rfl⟩
  obtain ⟨d2, d1⟩ := dPhiOne_zero_explicit (τ := τ) (s := s) hr hn hkd hk0 hy hvp hp
  have hGa : G * a * (G * a) ≤ G * G * w := by
    rw [show G * a * (G * a) = G * G * a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left haw (by positivity)
  have b4 : ‖Rp‖ ≤ K₄ * w := by
    have h0 : Rp = (e ^ 2 / 2) • p + (2 * ρk) • n + (2 * k) • r⁻¹ • Rn -
        (2 * (k - k')) • (n - n') := by
      have h1 : reflOp n p = p + (2 * k) • n := by rw [reflOp_apply, hkd]; module
      have h2 : reflOp n' p' = p' + (2 * k') • n' := by rw [reflOp_apply, hkd']; module
      have h3 : p' = p - v - (e ^ 2 / 2) • p := by rw [hv]; abel
      have h4 : r⁻¹ • Rn = n - n' - r⁻¹ • (τ • v + (τ * y / k) • p) := by
        rw [hRn, smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
          one_smul]
      rw [hRp, d2, h4, h1, h2, h3, hρk]
      module
    rw [h0]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(2 * (k - k')) • (n - n')‖ ≤ 2 * (G * G * w) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul g2 g3 (norm_nonneg _) (by positivity)).trans hGa) (by norm_num)
    have h2 : ‖(2 * k) • r⁻¹ • Rn‖ ≤ 2 * (r⁻¹ * (K₃ * w)) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * k), abs_of_pos (inv_pos.2 hr)]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left b3 (inv_pos.2 hr).le)
        (by positivity) (by norm_num)
    have h3 : ‖(e ^ 2 / 2) • p + (2 * ρk) • n‖ ≤ w + 2 * (K₁ * w) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hp, hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two,
        abs_of_nonneg (by positivity : 0 ≤ e ^ 2 / 2)]
      linarith [sq_nonneg e]
    have h4 := norm_add_le ((e ^ 2 / 2) • p + (2 * ρk) • n) ((2 * k) • r⁻¹ • Rn)
    rw [hK₄]
    linarith
  refine ⟨?_, v, hvp, hvn, ?_, ?_⟩
  · have h0 : o + r • n + s • reflOp n p - (o + r • n' + (τ + s - τ') • reflOp n' p') =
        r • (n - n') + s • (reflOp n p - reflOp n' p') - (τ - τ') • reflOp n' p' := by module
    rw [h0]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, hP', Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_nonneg hs]
    have i1 := mul_le_mul_of_nonneg_left g3 hr.le
    have i2 := mul_le_mul_of_nonneg_left g4 hs
    have i3 : 0 ≤ ((K₃ + s * K₄ + K₂ + G * G) + K₄) * a := by positivity
    linarith
  · have h0 : o + r • n + s • reflOp n p - (o + r • n' + (τ + s - τ') • reflOp n' p') -
        (dPhiOne r⁻¹ n p τ (τ + s) (0, v)).1 =
        Rn + s • Rp - ρτ • reflOp n p + (τ - τ') • (reflOp n p - reflOp n' p') := by
      rw [d1, hRn, hRp, hρτ]; module
    rw [h0]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, hP, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hs]
    have i1 := mul_le_mul_of_nonneg_left b4 hs
    have i2 := (mul_le_mul g1 g4 (norm_nonneg _) (by positivity)).trans hGa
    have i3 : 0 ≤ ((r * G + s * G + G) + K₄) * w := by positivity
    linarith
  · rw [← hRp]
    have i3 : 0 ≤ ((r * G + s * G + G) + (K₃ + s * K₄ + K₂ + G * G)) * w := by positivity
    linarith

/-- A map which is Hölder on a ball with an exponent larger than `1` is constant. -/
lemma const_of_holder {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : F → G} {q₀ : F} {R H γ : ℝ} (hγ : 1 < γ)
    (h : ∀ q ∈ Metric.ball q₀ R, ∀ q' ∈ Metric.ball q₀ R, ‖f q - f q'‖ ≤ H * ‖q - q'‖ ^ γ)
    {q q' : F} (hq : q ∈ Metric.ball q₀ R) (hq' : q' ∈ Metric.ball q₀ R) : f q = f q' := by
  have hd : ∀ x ∈ Metric.ball q₀ R, HasFDerivAt f (0 : F →L[ℝ] G) x := by
    intro x hx
    refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
    have hc : Tendsto (fun y => H * ‖y - x‖ ^ (γ - 1)) (𝓝 x) (𝓝 0) := by
      have h1 : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
        simpa using
          ((continuous_id.sub continuous_const).norm.tendsto (x := x) (f := fun y => ‖y - x‖))
      have h2 := (h1.rpow_const (p := γ - 1) (Or.inr (by linarith))).const_mul H
      rwa [Real.zero_rpow (by linarith), mul_zero] at h2
    filter_upwards [Metric.isOpen_ball.mem_nhds hx, hc.eventually (ge_mem_nhds hε)] with y hy hy2
    rw [zero_apply, sub_zero]
    refine (h y hy x hx).trans ?_
    have e : ‖y - x‖ ^ γ = ‖y - x‖ ^ (γ - 1) * ‖y - x‖ := by
      conv_lhs => rw [show γ = γ - 1 + 1 by ring]
      rw [Real.rpow_add_one' (norm_nonneg _) (by linarith)]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy2 (norm_nonneg _)
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball q₀ R).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).fderiv)
    hq hq'

/-- **The new partner, in the proof of Paper `lem:one-collision`**: along a front the momentum
changes by the curvature times the displacement, up to `H ε^{1+γ}`, if the displacement is
at most `D ε`. The exponent `γ` is not assumed to be at most `1`: for `γ > 1` the curvature
is constant. -/
lemma IsFront.taylor {Q : E3 → E3} {q₀ q : E3} {R m H γ D ε : ℝ} (h : IsFront Q q₀ R m H γ)
    (hγ : 0 < γ) (hH : 0 ≤ H) (hD : 1 ≤ D) (hε : 0 ≤ ε) (hq : ‖q - q₀‖ ≤ D * ε) (hR : D * ε < R) :
    ‖fderiv ℝ Q q - fderiv ℝ Q q₀‖ ≤ D * (H * ε ^ γ) ∧
      ‖Q q - Q q₀ - fderiv ℝ Q q₀ (q - q₀)‖ ≤ D * D * (H * ε ^ (1 + γ)) := by
  have hD0 : 0 ≤ D := by linarith
  have hDε : 0 ≤ D * ε := by positivity
  have hsub : Metric.closedBall q₀ (D * ε) ⊆ Metric.ball q₀ R := Metric.closedBall_subset_ball hR
  have h0 : q₀ ∈ Metric.closedBall q₀ (D * ε) := Metric.mem_closedBall_self hDε
  have hq1 : q ∈ Metric.closedBall q₀ (D * ε) := by rwa [mem_closedBall_iff_norm]
  have key : ∀ y ∈ Metric.closedBall q₀ (D * ε),
      ‖fderiv ℝ Q y - fderiv ℝ Q q₀‖ ≤ D * (H * ε ^ γ) := by
    intro y hy
    rcases le_or_gt γ 1 with h1 | h1
    · refine (h.holder y (hsub hy) q₀ (hsub h0)).trans ?_
      have e1 : ‖y - q₀‖ ^ γ ≤ D * ε ^ γ := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.1 hy) hγ.le).trans ?_
        rw [Real.mul_rpow hD0 hε]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hD h1) (by positivity)
      linarith [mul_le_mul_of_nonneg_left e1 hH]
    · rw [const_of_holder h1 h.holder (hsub hy) (hsub h0), sub_self, norm_zero]
      positivity
  refine ⟨key q hq1, ?_⟩
  have h2 := (convex_closedBall q₀ (D * ε)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := Q) (f' := fun y => fderiv ℝ Q y) (φ := fderiv ℝ Q q₀)
    (fun y hy => (h.diff y (hsub hy)).hasFDerivAt.hasFDerivWithinAt) key h0 hq1
  refine h2.trans ?_
  rw [Real.rpow_one_add' hε (by linarith)]
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ D * (H * ε ^ γ))
  linarith

/-- `‖𝐔_σ(Θ)‖ ≤ σ⁻¹` for `Θ ≥ 0`, with no bound on `Θ`. -/
lemma norm_Uop_le_inv [FiniteDimensional ℝ E] {σ : ℝ} (hσ : 0 < σ) {Θ : E →ₗ[ℝ] E}
    (hΘ : ∀ w, 0 ≤ ⟪w, Θ w⟫) (u : E) : ‖Uop σ Θ u‖ ≤ σ⁻¹ * ‖u‖ := by
  have h := isUnit_one_add_smul hσ.le hΘ
  obtain ⟨w, rfl⟩ := exists_resolvent h u
  rw [Uop_apply_add h, ← div_eq_inv_mul, le_div_iff₀ hσ]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  nlinarith [mul_nonneg hσ.le (hΘ w), sq_nonneg ‖w‖]

end Billiard3D
