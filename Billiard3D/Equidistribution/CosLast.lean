import Billiard3D.Setting.NearTangency
import Billiard3D.Coupling.CurvatureGap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cosines of the last and of the next collision on `Σ_♭`

`Σ_♭ = Table.Sigma s`, `𝓕_♭ = Table.Fb s`, `0 < s < τmin` (Paper: `s = s_♭ = τmin/4`).

* `Table.cm`, `Table.cp`: `c_-` and `c_+ = c_- ∘ 𝓕_♭`. `c_-(z)` is `⟪p, n(q̄)⟫`, where `q̄ = q - s p` is the
  last contact point of `z = (q,p)` (the position of `Φ_{-s} z`, as in `Table.LastObs`).
  `Table.cm_lipschitz`: `c_-` is Lipschitz on `Σ_♭`.
* `Table.SingS`: `𝔖_s = 𝔖_{-1} ∪ {c_- = 0}`; `Table.singS_closed`, `Table.singS_compact`.

**Distances.** `ℝ³ × ℝ³` carries the distance `max(‖q-q'‖, ‖p-p'‖)` of Mathlib. Distances from `𝔖_s`
are taken in the lift; since `𝔖_s` is invariant under `ℤ³`, they are the distances in `𝕋³ × ℝ³`.
-/

open Metric RealInnerProductSpace Filter Topology MeasureTheory
open scoped Classical

noncomputable section

namespace Billiard3D

namespace Table

variable (T : Table)

/-! ## Definitions -/

/-- (Before Paper `lem:CLT-equi`.) `c_-(z)`, the cosine of the angle of the last collision of `z ∈ Σ_♭`:
`⟪p, n(q̄)⟫`, with `q̄ = q - s p` the last contact point (`Φ_{-s} z ∈ 𝓜`). -/
def cm (s : ℝ) (z : E3 × E3) : ℝ := ⟪z.2, T.nrm (flow0 (-s) z).1⟫

/-- (Before Paper `lem:CLT-equi`.) `c_+ = c_- ∘ 𝓕_♭`, the cosine of the next collision. -/
def cp (s : ℝ) (z : E3 × E3) : ℝ := T.cm s (T.Fb s z)

/-- (Before Paper `lem:CLT-equi`.) `𝔖_s = 𝔖_{-1} ∪ {x ∈ Σ_♭ : c_-(x) = 0}`. -/
def SingS (s : ℝ) : Set (E3 × E3) :=
  T.Sing s (-1) ∪ {x ∈ T.Sigma s | T.cm s x = 0}

variable {T}

/-! ## `c_-` -/

section Basic

variable (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)

omit h0 in
include hg hs in
lemma mem_sigma_lastObs {z : E3 × E3} (hz : z ∈ T.Sigma s) :
    ‖z.2‖ = 1 ∧ ∃ i w, T.LastObs s z i w ∧ 0 ≤ ⟪z.2, (flow0 (-s) z).1 - T.ctr i w⟫ := by
  obtain ⟨hp, i, w, h1, h2⟩ := (hg.mem_sigma_iff hs).1 hz
  exact ⟨hp, i, w, h1, h2⟩

lemma cm_eq {z : E3 × E3} {i : Fin T.k} {w : Fin 3 → ℤ} (h : T.LastObs s z i w) :
    T.cm s z = (T.radius i)⁻¹ * ⟪z.2, (flow0 (-s) z).1 - T.ctr i w⟫ := by
  rw [cm, nrm_eq h, real_inner_smul_right]

lemma flow0_neg_fst (z : E3 × E3) : (flow0 (-s) z).1 = z.1 - s • z.2 := by
  simp only [flow0, neg_smul, sub_eq_add_neg]

omit h0 in
include hg hs in
lemma cm_nonneg {z : E3 × E3} (hz : z ∈ T.Sigma s) : 0 ≤ T.cm s z := by
  obtain ⟨-, i, w, h, h'⟩ := mem_sigma_lastObs hg hs hz
  rw [cm_eq h]
  exact mul_nonneg (inv_nonneg.2 (T.radius_pos i).le) h'

omit h0 in
include hg hs in
lemma cm_le_one {z : E3 × E3} (hz : z ∈ T.Sigma s) : T.cm s z ≤ 1 := by
  obtain ⟨hp, i, w, h, -⟩ := mem_sigma_lastObs hg hs hz
  have hn := norm_nrm (T := T) h
  have := real_inner_le_norm z.2 (T.nrm (flow0 (-s) z).1)
  rw [hp, hn, one_mul] at this
  exact this

include h0 in
/-- The last contact points of two points are within `(1 + s) dist`. -/
lemma norm_base_sub_le (z z' : E3 × E3) :
    ‖(flow0 (-s) z).1 - (flow0 (-s) z').1‖ ≤ (1 + s) * dist z z' := by
  have e : (flow0 (-s) z).1 - (flow0 (-s) z').1 = (z.1 - z'.1) - s • (z.2 - z'.2) := by
    rw [flow0_neg_fst, flow0_neg_fst]; module
  have h1 : ‖z.1 - z'.1‖ ≤ dist z z' := by
    rw [dist_eq_norm]; exact norm_fst_le (z - z')
  have h2 : ‖z.2 - z'.2‖ ≤ dist z z' := by
    rw [dist_eq_norm]; exact norm_snd_le (z - z')
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  nlinarith

include hg h0 in
/-- Points of `Σ_♭` with different last obstacles are at distance at least `τmin / (1 + s)`. -/
lemma lastObs_eq_of_dist {z z' : E3 × E3} {i j : Fin T.k} {w v : Fin 3 → ℤ}
    (h : T.LastObs s z i w) (h' : T.LastObs s z' j v) (hd : dist z z' < τmin / (1 + s)) :
    (i, w) = (j, v) := by
  by_contra hne
  have h1 := hg.far h hne
  have h2 : ‖(flow0 (-s) z).1 - T.ctr j v‖ ≤
      ‖(flow0 (-s) z).1 - (flow0 (-s) z').1‖ + ‖(flow0 (-s) z').1 - T.ctr j v‖ := by
    have : (flow0 (-s) z).1 - T.ctr j v =
        ((flow0 (-s) z).1 - (flow0 (-s) z').1) + ((flow0 (-s) z').1 - T.ctr j v) := by abel
    rw [this]; exact norm_add_le _ _
  have h3 := norm_base_sub_le h0 z z'
  rw [LastObs] at h'
  rw [lt_div_iff₀ (by linarith)] at hd
  nlinarith

include h0 in
/-- `c_-` is Lipschitz on each obstacle. -/
lemma abs_cm_sub_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ∀ i, ρ ≤ T.radius i) {z z' : E3 × E3}
    (hp' : ‖z'.2‖ = 1) {i : Fin T.k} {w : Fin 3 → ℤ}
    (h : T.LastObs s z i w) (h' : T.LastObs s z' i w) :
    |T.cm s z - T.cm s z'| ≤ (1 + (1 + s) / ρ) * dist z z' := by
  have hr := T.radius_pos i
  rw [cm_eq h, cm_eq h']
  obtain ⟨u, hud⟩ : ∃ u, u = (flow0 (-s) z).1 - T.ctr i w := ⟨_, rfl⟩
  obtain ⟨u', hud'⟩ : ∃ u', u' = (flow0 (-s) z').1 - T.ctr i w := ⟨_, rfl⟩
  rw [← hud, ← hud']
  have hu : ‖u‖ = T.radius i := by rw [hud]; exact h
  have e : (T.radius i)⁻¹ * ⟪z.2, u⟫ - (T.radius i)⁻¹ * ⟪z'.2, u'⟫ =
      (T.radius i)⁻¹ * (⟪z.2 - z'.2, u⟫ + ⟪z'.2, u - u'⟫) := by
    rw [inner_sub_left, inner_sub_right]; ring
  have huu : u - u' = (flow0 (-s) z).1 - (flow0 (-s) z').1 := by rw [hud, hud']; abel
  have h1 : |⟪z.2 - z'.2, u⟫| ≤ dist z z' * T.radius i := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    rw [dist_eq_norm]; exact norm_snd_le (z - z')
  have h2 : |⟪z'.2, u - u'⟫| ≤ (1 + s) * dist z z' := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hp', one_mul, huu]
    exact norm_base_sub_le h0 z z'
  rw [e, abs_mul, abs_inv, abs_of_pos hr]
  have h3 : |⟪z.2 - z'.2, u⟫ + ⟪z'.2, u - u'⟫| ≤ dist z z' * T.radius i + (1 + s) * dist z z' :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  have hd : 0 ≤ dist z z' := dist_nonneg
  have h4 : (T.radius i)⁻¹ * ((1 + s) * dist z z') ≤ (1 + s) / ρ * dist z z' := by
    have k : (T.radius i)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ0 (hρ i)
    calc (T.radius i)⁻¹ * ((1 + s) * dist z z') ≤ ρ⁻¹ * ((1 + s) * dist z z') :=
          mul_le_mul_of_nonneg_right k (by positivity)
      _ = (1 + s) / ρ * dist z z' := by ring
  calc (T.radius i)⁻¹ * |⟪z.2 - z'.2, u⟫ + ⟪z'.2, u - u'⟫|
      ≤ (T.radius i)⁻¹ * (dist z z' * T.radius i + (1 + s) * dist z z') :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hr.le)
    _ = dist z z' + (T.radius i)⁻¹ * ((1 + s) * dist z z') := by field_simp
    _ ≤ (1 + (1 + s) / ρ) * dist z z' := by linarith

include hg h0 hs in
/-- `c_-` is a Lipschitz function on `Σ_♭`. -/
theorem cm_lipschitz : ∃ L, 0 < L ∧ ∀ z ∈ T.Sigma s, ∀ z' ∈ T.Sigma s,
    |T.cm s z - T.cm s z'| ≤ L * dist z z' := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hτ := h0.trans hs
  refine ⟨(1 + (1 + s) / ρ) + (1 + s) / τmin, by positivity, fun z hz z' hz' => ?_⟩
  obtain ⟨-, i, w, h, -⟩ := mem_sigma_lastObs hg hs hz
  obtain ⟨hp', j, v, h', -⟩ := mem_sigma_lastObs hg hs hz'
  have hd : 0 ≤ dist z z' := dist_nonneg
  have k1 : 0 ≤ (1 + s) / τmin * dist z z' := by positivity
  have k2 : 0 ≤ (1 + (1 + s) / ρ) * dist z z' := by positivity
  by_cases hlt : dist z z' < τmin / (1 + s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (lastObs_eq_of_dist hg h0 h h' hlt)
    have := abs_cm_sub_le h0 hρ0 (fun i => hρ i (Finset.mem_univ i)) hp' h h'
    linarith
  · push Not at hlt
    have k3 : 1 ≤ (1 + s) / τmin * dist z z' := by
      rw [div_le_iff₀ (by linarith)] at hlt
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]; linarith
    have k4 : |T.cm s z - T.cm s z'| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [cm_nonneg hg hs hz, cm_nonneg hg hs hz', cm_le_one hg hs hz,
        cm_le_one hg hs hz']
    linarith

include hg hs in
omit h0 in
lemma lastObs_inner_nonneg {z : E3 × E3} (hz : z ∈ T.Sigma s) {i : Fin T.k} {w : Fin 3 → ℤ}
    (h : T.LastObs s z i w) : 0 ≤ ⟪z.2, (flow0 (-s) z).1 - T.ctr i w⟫ := by
  obtain ⟨-, j, v, h', h''⟩ := mem_sigma_lastObs hg hs hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique h h')
  exact h''

lemma flow0_neg_flow0 (x : E3 × E3) : flow0 (-s) (flow0 s x) = x := by
  rw [flow0_flow0, add_neg_cancel, flow0_zero']

lemma flow0_flow0_neg (x : E3 × E3) : flow0 s (flow0 (-s) x) = x := by
  rw [flow0_flow0, neg_add_cancel, flow0_zero']

lemma dist_le_add_norm (z z' : E3 × E3) : dist z z' ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_le (by linarith [norm_nonneg (z.2 - z'.2)]) (by linarith [norm_nonneg (z.1 - z'.1)])

/-! ## `𝔖_s` is closed and compact -/

include hg h0 hs in
lemma continuousOn_cm : ContinuousOn (T.cm s) (T.Sigma s) := by
  obtain ⟨L, hL, h⟩ := cm_lipschitz hg h0 hs
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / L, by positivity, fun {z'} hz' hd => ?_⟩
  rw [Real.dist_eq]
  calc |T.cm s z' - T.cm s z| ≤ L * dist z' z := h z' hz' z hz
    _ < L * (ε / L) := by gcongr
    _ = ε := by field_simp

include hT hg h0 hs in
/-- `𝔖_s` is closed. -/
theorem singS_closed : IsClosed (T.SingS s) :=
  (sing_closed hT hg h0 hs (-1)).union
    ((continuousOn_cm hg h0 hs).preimage_isClosed_of_isClosed (hg.isClosed_sigma hs)
      isClosed_singleton)

omit h0 in
include hg hs in
lemma cm_tshift {z : E3 × E3} (hz : z ∈ T.Sigma s) (v : Fin 3 → ℤ) :
    T.cm s (tshift v z) = T.cm s z := by
  obtain ⟨-, i, w, h, -⟩ := mem_sigma_lastObs hg hs hz
  rw [cm, cm, flow0_tshift]
  simp only [tshift]
  rw [nrm_add_lattice h]

include hT hg h0 hs in
/-- `𝔖_s` is compact (it is closed and invariant under `ℤ³`, and its image in
`𝕋³ × ℝ³` is compact). -/
theorem singS_compact :
    IsClosed (T.SingS s) ∧ (∀ v, ∀ z ∈ T.SingS s, tshift v z ∈ T.SingS s) ∧
      IsCompact (torusProj '' T.SingS s) := by
  have hinv : ∀ v, ∀ z ∈ T.SingS s, tshift v z ∈ T.SingS s := by
    rintro v z (hz | ⟨hz, hl⟩)
    · exact Or.inl (sing_tshift hT hg h0 hs _ v z hz)
    · exact Or.inr ⟨hg.sigma_tshift hs hz, by rw [cm_tshift hg hs hz]; exact hl⟩
  refine ⟨singS_closed hT hg h0 hs, hinv, (compact_mod_lattice (singS_closed hT hg h0 hs)
    (fun z hz => ?_) hinv).2⟩
  rcases hz with hz | hz
  · exact (sigma_subset_Omega h0.le hz.1).2.1
  · exact (sigma_subset_Omega h0.le hz.1).2.1

/-! ## Points of `𝔖_s` near a point -/

include hT hg h0 hs in
lemma infDist_singS_le_four {x : E3 × E3} (hx : x ∈ T.Sigma s) :
    infDist x (T.SingS s) ≤ 4 := by
  obtain ⟨w, hw, hd⟩ := exists_sing_near hT hg h0 hs hx
  exact (infDist_le_dist_of_mem (Or.inl hw)).trans ((dist_le_add_norm x w).trans hd)

include hg h0 hs in
/-- Turning `p` towards the tangent plane, with the last contact point fixed, `c_-` vanishes after a
displacement at most `2 (1 + s) c_-`. -/
lemma exists_cm_zero_near {z : E3 × E3} (hz : z ∈ T.Sigma s) (hc : T.cm s z < 1 / 2) :
    ∃ z' ∈ T.Sigma s, T.cm s z' = 0 ∧ dist z z' ≤ 2 * (1 + s) * T.cm s z := by
  obtain ⟨hp, i, w, h, -⟩ := mem_sigma_lastObs hg hs hz
  obtain ⟨b, hb⟩ : ∃ b, b = (flow0 (-s) z).1 := ⟨_, rfl⟩
  obtain ⟨n, hnd⟩ : ∃ n, n = T.nrm b := ⟨_, rfl⟩
  have hb' : ‖b - T.ctr i w‖ = T.radius i := by rw [hb]; exact h
  have hn : ‖n‖ = 1 := by rw [hnd]; exact norm_nrm hb'
  obtain ⟨c, hcd⟩ : ∃ c, c = T.cm s z := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcd ▸ cm_nonneg hg hs hz
  have hcn : c = ⟪z.2, n⟫ := by rw [hcd, hnd, hb]; rfl
  rw [← hcd] at hc ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = z.2 - c • n := ⟨_, rfl⟩
  have hu0 : 0 < ‖u‖ := by
    refine norm_pos_iff.2 fun h0' => ?_
    have e : z.2 = c • n := by rw [hu] at h0'; exact (sub_eq_zero.1 h0')
    rw [e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hc0] at hp
    linarith
  obtain ⟨p', hp'd⟩ : ∃ p', p' = (1 / ‖u‖) • u := ⟨_, rfl⟩
  have hp' : ‖p'‖ = 1 := by rw [hp'd]; exact norm_normalize zero_le_one hu0
  have hpn : ⟪p', n⟫ = 0 := by
    rw [hp'd, real_inner_smul_left, hu, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, ← hcn]
    ring
  have hpp : ‖p' - z.2‖ ≤ 2 * c := by
    rw [hp'd]
    refine (norm_normalize_sub_le hp hu0).trans ?_
    rw [hu, sub_sub_cancel_left, norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hc0]
  have hM : (b, p') ∈ T.M := ⟨hp', i, w, hb', by
    show 0 ≤ ⟪p', b - T.ctr i w⟫
    rw [inner_eq_nrm hb', ← hnd, hpn, mul_zero]⟩
  refine ⟨flow0 s (b, p'), hg.flow0_mem_sigma hs hM, ?_, ?_⟩
  · rw [cm, flow0_neg_flow0]
    show ⟪p', T.nrm b⟫ = 0
    rw [← hnd, hpn]
  · have ez : z = flow0 s (b, z.2) := by
      conv_lhs => rw [← flow0_flow0_neg (s := s) z]
      rw [hb]; rfl
    have e1 : z.1 - (flow0 s (b, p')).1 = s • (z.2 - p') := by
      rw [ez]; simp only [flow0]; module
    have e2 : z.2 - (flow0 s (b, p')).2 = z.2 - p' := rfl
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, Real.norm_eq_abs,
      abs_of_pos h0, norm_sub_rev]
    refine max_le ?_ ?_ <;> nlinarith [norm_nonneg (p' - z.2)]

include hT hg h0 hs in
/-- `c_- ≥ dist(·,𝔖_s) / Const`. -/
lemma cm_ge_infDist {x : E3 × E3} (hx : x ∈ T.Sigma s) :
    infDist x (T.SingS s) / (8 * (1 + s)) ≤ T.cm s x := by
  rw [div_le_iff₀ (by positivity)]
  by_cases hc : T.cm s x < 1 / 2
  · obtain ⟨z', hz', hz0, hd⟩ := exists_cm_zero_near hg h0 hs hx hc
    have h1 : infDist x (T.SingS s) ≤ dist x z' :=
      infDist_le_dist_of_mem (Or.inr ⟨hz', hz0⟩)
    nlinarith [cm_nonneg hg hs hx]
  · have := infDist_singS_le_four hT hg h0 hs hx
    push Not at hc
    nlinarith

/-! ## The next collision -/

include hT hg h0 hs in
lemma Fb_eq_hit {y : E3 × E3} (hy : y ∈ T.Sigma s) {i : Fin T.k} {v : Fin 3 → ℤ}
    (hc : T.IsCol y i v (T.tau1 y)) :
    T.Fb s y = ((hit hc).point + s • (hit hc).pout, (hit hc).pout) := by
  rw [Fb_eqOn hT hg h0 hs hy, F, post_eq hc]
  simp only [Hit.state, hit_τ, sub_self, zero_smul, add_zero, flow0]

include hT hg h0 hs in
/-- `c_+(y)` is the cosine `-⟪p, n⟫` of the next collision of `y`. -/
lemma cp_eq_hit {y : E3 × E3} (hy : y ∈ T.Sigma s) {i : Fin T.k} {v : Fin 3 → ℤ}
    (hc : T.IsCol y i v (T.tau1 y)) : T.cp s y = -⟪y.2, (hit hc).normal⟫ := by
  rw [cp, Fb_eq_hit hT hg h0 hs hy hc]
  have hon : ‖(hit hc).point - T.ctr i v‖ = T.radius i := (hit hc).on_sphere
  have e : (flow0 (-s) ((hit hc).point + s • (hit hc).pout, (hit hc).pout)).1 = (hit hc).point := by
    simp only [flow0, neg_smul, add_neg_cancel_right]
  rw [cm, e, nrm_eq hon]
  show ⟪reflOp (hit hc).normal y.2, (hit hc).normal⟫ = _
  rw [inner_reflOp_normal ((hit hc).norm_normal (T.radius_pos i))]

/-- The map `(q,p) ↦ (q₊ + s p₊, p₊)` (one collision with the sphere `S(o,r)`, then a free flight of
duration `s`) is `C¹` where the discriminant is positive and `p ≠ 0`. -/
lemma contDiffAt_flatOne {o : E3} {r : ℝ} (s : ℝ) {z : E3 × E3} (hD : 0 < colDisc o r z)
    (hp : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun z => (colPoint o r z + s • colVel o r z, colVel o r z)) z := by
  have hA : ContDiff ℝ 1 (fun y : E3 × E3 => y.1 - o) := contDiff_fst.sub contDiff_const
  have hB : ContDiff ℝ 1 (fun y : E3 × E3 => y.2) := contDiff_snd
  have hDisc : ContDiff ℝ 1 (colDisc o r) := by
    show ContDiff ℝ 1 (fun y : E3 × E3 => ⟪y.1 - o, y.2⟫ ^ 2 - ‖y.2‖ ^ 2 * (‖y.1 - o‖ ^ 2 - r ^ 2))
    exact ((hA.inner ℝ hB).pow 2).sub ((hB.norm_sq ℝ).mul ((hA.norm_sq ℝ).sub contDiff_const))
  have hTime : ContDiffAt ℝ 1 (colTime o r) z := by
    show ContDiffAt ℝ 1 (fun y : E3 × E3 => (-⟪y.1 - o, y.2⟫ - √(colDisc o r y)) / ‖y.2‖ ^ 2) z
    refine (((hA.inner ℝ hB).neg.contDiffAt).sub (hDisc.contDiffAt.sqrt hD.ne')).div
      (hB.norm_sq ℝ).contDiffAt ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  have hPoint : ContDiffAt ℝ 1 (colPoint o r) z := by
    show ContDiffAt ℝ 1 (fun y : E3 × E3 => y.1 + colTime o r y • y.2) z
    exact contDiff_fst.contDiffAt.add (hTime.smul contDiff_snd.contDiffAt)
  have hNormal : ContDiffAt ℝ 1 (colNormal o r) z := by
    show ContDiffAt ℝ 1 (fun y : E3 × E3 => r⁻¹ • (colPoint o r y - o)) z
    exact (hPoint.sub contDiffAt_const).const_smul r⁻¹
  have hVel : ContDiffAt ℝ 1 (colVel o r) z := by
    show ContDiffAt ℝ 1 (fun y : E3 × E3 =>
      y.2 - (2 * ⟪y.2, colNormal o r y⟫) • colNormal o r y) z
    exact contDiff_snd.contDiffAt.sub
      ((contDiffAt_const.mul (contDiff_snd.contDiffAt.inner ℝ hNormal)).smul hNormal)
  exact (hPoint.add (hVel.const_smul s)).prodMk hVel

end Basic

end Table

end Billiard3D

end
