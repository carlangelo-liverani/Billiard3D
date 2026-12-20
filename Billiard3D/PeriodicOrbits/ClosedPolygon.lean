module

public import Billiard3D.PeriodicOrbits.PolygonCore
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Paper, App. `app:periodic`: the closed polygon of minimal length and its distance from an almost closed orbit

* `exists_polygon`: existence, with the first variation at every vertex;
* `closing_polygon` (Paper `lem:per-closing`): the bounds at the ends;
* `shadow_exp` (Paper `lem:per-shadow`): the polygon is exponentially close to an almost closed orbit
  that visits the same balls; `shadow` is the form that we use.
-/

@[expose] public section

open RealInnerProductSpace Metric

namespace Billiard3D

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Paper `txt:C.1` (part 1 of 2: the obstacles)** The balls `closedBall (c i) (r i)`, `i ≤ k`: the last one is the first one translated by `w`, and
two consecutive balls are at distance at least `τ`. -/
structure Balls (k : ℕ) (c : ℕ → E) (r : ℕ → ℝ) (w : E) (τ : ℝ) : Prop where
  two_le : 2 ≤ k
  τ_pos : 0 < τ
  r_pos : ∀ i, 0 < r i
  c_last : c k = c 0 + w
  r_last : r k = r 0
  sep : ∀ i < k, ∀ a ∈ closedBall (c i) (r i), ∀ b ∈ closedBall (c (i + 1)) (r (i + 1)),
    τ ≤ ‖b - a‖

/-- Two sums over `range k` that differ in two terms. -/
lemma two_terms {k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) {h h' : ℕ → ℝ}
    (hle : ∑ l ∈ Finset.range k, h l ≤ ∑ l ∈ Finset.range k, h' l)
    (heq : ∀ l < k, l ≠ i → l ≠ j → h' l = h l) : h i + h j ≤ h' i + h' j := by
  have h1 : ∑ l ∈ ({i, j} : Finset ℕ), (h' l - h l) = ∑ l ∈ Finset.range k, (h' l - h l) := by
    refine Finset.sum_subset ?_ ?_
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Finset.mem_range.2 hi
      · rw [Finset.mem_singleton.1 hl]; exact Finset.mem_range.2 hj
    · intro l hl hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [heq l (Finset.mem_range.1 hl) hn.1 hn.2, sub_self]
  rw [Finset.sum_pair hij, Finset.sum_sub_distrib] at h1
  linarith

omit [InnerProductSpace ℝ E] in
/-- Existence of the minimal closed polygon: each vertex minimises the sum of the lengths of its two
sides. -/
theorem exists_min_polygon [ProperSpace E] {k : ℕ} {c : ℕ → E} {r : ℕ → ℝ} {w : E} {τ : ℝ}
    (hB : Balls k c r w τ) : ∃ z : ℕ → E, (∀ i ≤ k, z i ∈ closedBall (c i) (r i)) ∧
      z k = z 0 + w ∧
      (∀ i, i + 1 < k → ∀ x ∈ closedBall (c (i + 1)) (r (i + 1)),
        ‖z (i + 1) - z i‖ + ‖z (i + 2) - z (i + 1)‖ ≤ ‖x - z i‖ + ‖z (i + 2) - x‖) ∧
      ∀ x ∈ closedBall (c k) (r k),
        ‖z k - z (k - 1)‖ + ‖z 1 + w - z k‖ ≤ ‖x - z (k - 1)‖ + ‖z 1 + w - x‖ := by
  have hk := hB.two_le
  obtain ⟨ext, hext⟩ : ∃ ext : (ℕ → E) → ℕ → E, ext = fun f i => if i = k then f 0 + w else f i :=
    ⟨_, rfl⟩
  have e1 : ∀ f, ext f k = f 0 + w := fun f => by simp [hext]
  have e2 : ∀ f i, i ≠ k → ext f i = f i := fun f i hi => by simp [hext, hi]
  obtain ⟨L, hL⟩ : ∃ L : (ℕ → E) → ℝ, L = fun f =>
    ∑ i ∈ Finset.range k, ‖ext f (i + 1) - ext f i‖ := ⟨_, rfl⟩
  have hcont : Continuous L := by
    rw [hL]
    refine continuous_finsetSum _ fun i _ => ?_
    have : ∀ i, Continuous fun f => ext f i := fun i => by
      by_cases h : i = k
      · subst h; simp only [e1]; fun_prop
      · simp only [e2 _ i h]; fun_prop
    exact ((this _).sub (this _)).norm
  have hK : IsCompact (Set.univ.pi fun i => closedBall (c i) (r i)) :=
    isCompact_univ_pi fun i => isCompact_closedBall _ _
  obtain ⟨f, hf, hmin⟩ := hK.exists_isMinOn
    ⟨c, fun i _ => mem_closedBall_self (hB.r_pos i).le⟩ hcont.continuousOn
  have hf' : ∀ i, f i ∈ closedBall (c i) (r i) := fun i => hf i (Set.mem_univ i)
  have hupd : ∀ i, ∀ x ∈ closedBall (c i) (r i), L f ≤ L (Function.update f i x) := by
    intro i x hx
    refine hmin ?_
    intro j _
    by_cases h : j = i
    · subst h; simpa using hx
    · simpa [Function.update_of_ne h] using hf' j
  refine ⟨ext f, fun i hi => ?_, ?_, ?_, ?_⟩
  · by_cases h : i = k
    · subst h
      rw [e1, hB.c_last, hB.r_last]
      have := hf' 0
      rw [mem_closedBall, dist_eq_norm] at this ⊢
      rwa [add_sub_add_right_eq_sub]
    · rw [e2 _ _ h]; exact hf' i
  · rw [e1, e2 _ 0 (by omega)]
  · intro i hi x hx
    have h := hupd (i + 1) x hx
    have hne : ∀ j, j ≠ i + 1 → ext (Function.update f (i + 1) x) j = ext f j := by
      intro j hj
      by_cases h' : j = k
      · subst h'; rw [e1, e1, Function.update_of_ne (by omega)]
      · rw [e2 _ _ h', e2 _ _ h', Function.update_of_ne hj]
    have heq : ext (Function.update f (i + 1) x) (i + 1) = x := by
      rw [e2 _ _ (by omega), Function.update_self]
    rw [hL] at h
    have := two_terms (i := i) (j := i + 1) (by omega) hi (by omega) h fun l _ h1 h2 => by
      rw [hne l h2, hne (l + 1) (by omega)]
    rwa [heq, hne i (by omega), hne (i + 1 + 1) (by omega)] at this
  · intro x hx
    have hx0 : x - w ∈ closedBall (c 0) (r 0) := by
      rw [hB.c_last, hB.r_last, mem_closedBall, dist_eq_norm] at hx
      rw [mem_closedBall, dist_eq_norm]
      rwa [show x - w - c 0 = x - (c 0 + w) by abel]
    have h := hupd 0 (x - w) hx0
    have hne : ∀ j, j ≠ 0 → j ≠ k → ext (Function.update f 0 (x - w)) j = ext f j := by
      intro j hj h'
      rw [e2 _ _ h', e2 _ _ h', Function.update_of_ne hj]
    have h0 : ext (Function.update f 0 (x - w)) 0 = x - w := by
      rw [e2 _ _ (by omega), Function.update_self]
    have h1 : ext (Function.update f 0 (x - w)) k = x := by
      rw [e1, Function.update_self, sub_add_cancel]
    rw [hL] at h
    have := two_terms (i := k - 1) (j := 0) (by omega) (by omega) (by omega) h
      fun l hl h1 h2 => by
        rw [hne l h2 (by omega), hne (l + 1) (by omega) (by omega)]
    rw [show k - 1 + 1 = k by omega, h1, h0, hne (k - 1) (by omega) (by omega), zero_add,
      hne 1 (by omega) (by omega)] at this
    have e3 : ext f 1 + w - ext f k = ext f 1 - ext f 0 := by
      rw [e1, e2 _ 0 (by omega)]; abel
    have e4 : ext f 1 + w - x = ext f 1 - (x - w) := by abel
    rwa [e3, e4]

/-- **Paper `lem:per-var`** The minimal closed polygon `z`, with the directions `u` and the lengths `l` of its sides. The
last conjunct is the weak reflection law: the change of direction is in the normal cone. -/
theorem exists_polygon [ProperSpace E] {k : ℕ} {c : ℕ → E} {r : ℕ → ℝ} {w : E} {τ : ℝ}
    (hB : Balls k c r w τ) : ∃ (z u : ℕ → E) (l : ℕ → ℝ),
      (∀ i ≤ k, z i ∈ closedBall (c i) (r i)) ∧ z k = z 0 + w ∧ u k = u 0 ∧
      (∀ i ≤ k, ‖u i‖ = 1) ∧ (∀ i < k, τ ≤ l i ∧ z (i + 1) = z i + l i • u i) ∧
      ∀ i < k, NCone (closedBall (c (i + 1)) (r (i + 1))) (z (i + 1)) (u (i + 1) - u i) := by
  have hk := hB.two_le
  obtain ⟨z, hz, hzk, hv, hv'⟩ := exists_min_polygon hB
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℝ, l = fun i => ‖z (i + 1) - z i‖ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → E, d = fun i => (l i)⁻¹ • (z (i + 1) - z i) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → E, u = fun i => if i = k then d 0 else d i := ⟨_, rfl⟩
  have hlτ : ∀ i < k, τ ≤ l i := fun i hi => by
    rw [hl]; exact hB.sep i hi _ (hz i hi.le) _ (hz (i + 1) hi)
  have hl0 : ∀ i < k, 0 < l i := fun i hi => hB.τ_pos.trans_le (hlτ i hi)
  have huk : u k = d 0 := by simp [hu]
  have hui : ∀ i < k, u i = d i := fun i hi => by simp [hu, hi.ne]
  have hd1 : ∀ i < k, ‖d i‖ = 1 := fun i hi => by
    have := hl0 i hi
    rw [hd]
    simp only
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos this,
      show ‖z (i + 1) - z i‖ = l i by rw [hl], inv_mul_cancel₀ this.ne']
  refine ⟨z, u, l, hz, hzk, by rw [huk, hui 0 (by omega)], fun i hi => ?_, fun i hi =>
    ⟨hlτ i hi, ?_⟩, fun i hi => ?_⟩
  · rcases hi.eq_or_lt with rfl | hi
    · rw [huk]; exact hd1 0 (by omega)
    · rw [hui i hi]; exact hd1 i hi
  · rw [hui i hi, hd]
    simp only
    rw [smul_smul, mul_inv_cancel₀ (hl0 i hi).ne', one_smul, add_sub_cancel]
  · have hne : z (i + 1) ≠ z i := fun h => by
      have := hl0 i hi
      rw [hl] at this
      simp [h] at this
    rw [hui i hi]
    by_cases h : i + 1 < k
    · have hne' : z (i + 1) ≠ z (i + 2) := fun h' => by
        have := hl0 (i + 1) h
        rw [hl] at this
        simp [← h'] at this
      rw [hui _ h, hd]
      simp only [hl]
      exact ncone_of_min (convex_closedBall _ _) (hz _ hi) hne hne' (hv i h)
    · obtain rfl : i + 1 = k := by omega
      have e : z 1 + w - z (i + 1) = z 1 - z 0 := by rw [hzk]; abel
      have hne' : z (i + 1) ≠ z 1 + w := fun h' => by
        have := hl0 0 (by omega)
        rw [hl] at this
        simp only [zero_add] at this
        rw [← e, ← h', sub_self, norm_zero] at this
        exact lt_irrefl _ this
      have := ncone_of_min (convex_closedBall _ _) (hz _ le_rfl) hne hne'
        (by simpa using hv')
      rw [e] at this
      rw [huk, hd]
      simp only [hl, zero_add]
      exact this

/-- **Paper `txt:C.1` (part 2 of 2: the orbit)** An orbit `(x i, p i)`, `i ≤ k`, that visits the balls: `n i` is the normal at `x i` and `κ i` the
cosine of the collision angle. -/
structure Orbit (k : ℕ) (c : ℕ → E) (r : ℕ → ℝ) (τ : ℝ) (x p n : ℕ → E) (κ t : ℕ → ℝ) : Prop where
  p_unit : ∀ i ≤ k, ‖p i‖ = 1
  flight : ∀ i < k, τ ≤ t i ∧ x (i + 1) = x i + t i • p i
  n_unit : ∀ i < k, ‖n (i + 1)‖ = 1
  point : ∀ i < k, x (i + 1) = c (i + 1) + r (i + 1) • n (i + 1)
  κ_nonneg : ∀ i < k, 0 ≤ κ (i + 1)
  refl : ∀ i < k, p (i + 1) - p i = (2 * κ (i + 1)) • n (i + 1)

/-- Polynomials against exponentials. -/
lemma pow_le_geom {ρ : ℝ} (hρ : 1 < ρ) (W : ℕ) (hW : 0 < W) : ∃ C > 0, ∀ l : ℕ,
    ((1 : ℝ) + l) ^ 6 ≤ C * ρ ^ (l / W) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 6 hρ
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hC' : ∀ n : ℕ, (n : ℝ) ^ 6 ≤ C * ρ ^ n := fun n => by
    have := hC ⟨n, rfl⟩
    rwa [div_le_iff₀ (by positivity)] at this
  have hC0 : 0 < C := by
    have := hC' 1
    have h2 : 0 < C * ρ ^ 1 := by
      refine lt_of_lt_of_le ?_ this
      norm_num
    exact pos_of_mul_pos_left h2 (by positivity)
  refine ⟨(W : ℝ) ^ 6 * (C * ρ), by positivity, fun l => ?_⟩
  have h1 : 1 + l ≤ W * (l / W + 1) := by
    have := Nat.lt_div_mul_add (a := l) hW
    nlinarith
  have h2 : (1 : ℝ) + l ≤ W * ((l / W + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  calc ((1 : ℝ) + l) ^ 6 ≤ (W * ((l / W + 1 : ℕ) : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) h2 6
    _ = (W : ℝ) ^ 6 * ((l / W + 1 : ℕ) : ℝ) ^ 6 := by ring
    _ ≤ (W : ℝ) ^ 6 * (C * ρ ^ (l / W + 1)) :=
      mul_le_mul_of_nonneg_left (hC' _) (by positivity)
    _ = _ := by ring

/-- One flight and one collision, along the orbit and the polygon. -/
lemma polygon_step {τ : ℝ} {k : ℕ} {c : ℕ → E} {r : ℕ → ℝ} {w : E} {x p n : ℕ → E} {κ t : ℕ → ℝ} {z u : ℕ → E}
    {l : ℕ → ℝ} (hB : Balls k c r w τ) (hO : Orbit k c r τ x p n κ t)
    (hz : ∀ i ≤ k, z i ∈ closedBall (c i) (r i))
    (hu1 : ∀ i ≤ k, ‖u i‖ = 1) (hside : ∀ i < k, τ ≤ l i ∧ z (i + 1) = z i + l i • u i)
    (hcone : ∀ i < k, NCone (closedBall (c (i + 1)) (r (i + 1))) (z (i + 1)) (u (i + 1) - u i)) :
    ∀ i < k, τ * ‖u i - p i‖ ^ 2 + κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2 ≤
      ⟪z (i + 1) - x (i + 1), u (i + 1) - p (i + 1)⟫ - ⟪z i - x i, u i - p i⟫ := by
  intro i hi
  refine step (hB.r_pos _) (hO.κ_nonneg i hi) (hO.n_unit i hi) (hu1 i hi.le) (hO.p_unit i hi.le)
    (hside i hi).1 (hO.flight i hi).1 ?_ ?_ (hz _ hi) (hcone i hi) (hO.refl i hi)
  · rw [(hside i hi).2, (hO.flight i hi).2]; abel
  · rw [← hO.point i hi]

/-- **Paper `lem:per-closing`** The bounds at the two ends, when the orbit almost closes with an error
`δ`. Here `m` bounds `τ` and the coercivity `cos φ / r` at the last collision. -/
theorem closing_polygon {τ m δ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hmτ : m ≤ τ)
    {k : ℕ} {c : ℕ → E} {r : ℕ → ℝ} {w : E} {x p n : ℕ → E} {κ t : ℕ → ℝ} {z u : ℕ → E}
    {l : ℕ → ℝ} (hB : Balls k c r w τ) (hO : Orbit k c r τ x p n κ t)
    (hz : ∀ i ≤ k, z i ∈ closedBall (c i) (r i)) (hzk : z k = z 0 + w) (huk : u k = u 0)
    (hu1 : ∀ i ≤ k, ‖u i‖ = 1) (hside : ∀ i < k, τ ≤ l i ∧ z (i + 1) = z i + l i • u i)
    (hcone : ∀ i < k, NCone (closedBall (c (i + 1)) (r (i + 1))) (z (i + 1)) (u (i + 1) - u i))
    (he : ‖x k - x 0 - w‖ ≤ δ) (hf : ‖p k - p 0‖ ≤ δ) (hmk : m ≤ κ k / r k) :
    ∑ i ∈ Finset.range k, ‖u i - p i‖ ^ 2 + ‖z k - x k‖ ^ 2 ≤ 2 * δ ^ 2 / m ^ 2 ∧
      |⟪z 0 - x 0, u 0 - p 0⟫| ≤ 4 * δ ^ 2 / m ^ 2 ∧
      |⟪z k - x k, u k - p k⟫| ≤ 4 * δ ^ 2 / m ^ 2 := by
  have hk := hB.two_le
  have hδ : 0 ≤ δ := (norm_nonneg _).trans he
  have hτ := hB.τ_pos
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ → ℝ, q₀ = fun i => ⟪z i - x i, u i - p i⟫ := ⟨_, rfl⟩
  have hstep : ∀ i < k, τ * ‖u i - p i‖ ^ 2 + κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2 ≤
      q₀ (i + 1) - q₀ i := by
    rw [hq₀]; exact polygon_step hB hO hz hu1 hside hcone
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range k, ‖u i - p i‖ ^ 2 := ⟨_, rfl⟩
  have hPS : ‖u 0 - p 0‖ ^ 2 ≤ S := hS ▸ Finset.single_le_sum
    (f := fun i => ‖u i - p i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
  have hsum : m * (S + ‖z k - x k‖ ^ 2) ≤ q₀ k - q₀ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : ∀ i ∈ Finset.range k, m * ‖u i - p i‖ ^ 2 +
        (if i = j then m * ‖z k - x k‖ ^ 2 else 0) ≤ q₀ (i + 1) - q₀ i := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have h7 : m * ‖u i - p i‖ ^ 2 ≤ τ * ‖u i - p i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmτ (sq_nonneg _)
      refine le_trans (add_le_add h7 ?_) (hstep i hi)
      split_ifs with h
      · rw [h, ← hj]; exact mul_le_mul_of_nonneg_right hmk (sq_nonneg _)
      · exact mul_nonneg (div_nonneg (hO.κ_nonneg i hi) (hB.r_pos _).le) (sq_nonneg _)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_range_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS,
      Finset.sum_ite_eq' (Finset.range k) j, ite_eq_left (Finset.mem_range.2 (by omega))] at h2
    linarith
  have hclose : S + ‖z k - x k‖ ^ 2 ≤ 2 * δ ^ 2 / m ^ 2 := by
    have e1 : z 0 - x 0 - (x k - x 0 - w) = z k - x k := by rw [hzk]; abel
    have e2 : u 0 - p 0 - (p k - p 0) = u k - p k := by rw [huk]; abel
    have := closing (D := z 0 - x 0) (P := u 0 - p 0) (e := x k - x 0 - w) (f := p k - p 0)
      (S := S) hm he hf hPS ?_
    · rwa [e1] at this
    · rw [e1, e2]; rw [hq₀] at hsum; exact hsum
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * δ ^ 2 / m ^ 2 := ⟨_, rfl⟩
  have hA4 : 4 * δ ^ 2 / m ^ 2 = 2 * A := by rw [hA]; ring
  rw [hA4, ← hS]
  rw [← hA] at hclose ⊢
  have hδA : δ ^ 2 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    have : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1
    nlinarith [sq_nonneg δ]
  have hP2 : ‖u 0 - p 0‖ ^ 2 ≤ A := by linarith [sq_nonneg ‖z k - x k‖]
  have hD2 : ‖z k - x k‖ ^ 2 ≤ A := by linarith [sq_nonneg ‖u 0 - p 0‖]
  refine ⟨hclose, ?_, ?_⟩
  · have h1 := abs_real_inner_le_norm (z 0 - x 0) (u 0 - p 0)
    have h2 : ‖z 0 - x 0‖ ≤ ‖z k - x k‖ + δ := by
      rw [show z 0 - x 0 = (z k - x k) + (x k - x 0 - w) by rw [hzk]; abel]
      exact (norm_add_le _ _).trans (by linarith)
    have h3 : ‖z 0 - x 0‖ * ‖u 0 - p 0‖ ≤ (‖z k - x k‖ + δ) * ‖u 0 - p 0‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    nlinarith [sq_nonneg (‖z k - x k‖ - ‖u 0 - p 0‖), sq_nonneg (‖u 0 - p 0‖ - δ)]
  · have h1 := abs_real_inner_le_norm (z k - x k) (u k - p k)
    have h2 : ‖u k - p k‖ ≤ ‖u 0 - p 0‖ + δ := by
      rw [huk, show u 0 - p k = (u 0 - p 0) - (p k - p 0) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have h3 : ‖z k - x k‖ * ‖u k - p k‖ ≤ ‖z k - x k‖ * (‖u 0 - p 0‖ + δ) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    nlinarith [sq_nonneg (‖z k - x k‖ - ‖u 0 - p 0‖), sq_nonneg (‖z k - x k‖ - δ)]

/-- **Paper `lem:per-shadow`** An orbit that visits the balls and almost closes (with an error `δ`) is
exponentially close, away from its ends, to the closed polygon. Here `m₀` bounds `τ` and the
coercivity `cos φ / r` at a good collision, and in every window of `W` consecutive indices there is
a good collision. -/
theorem shadow_exp {τ m m₀ δ : ℝ} {W : ℕ} (hm : 0 < m) (hm1 : m ≤ 1) (hmτ : m ≤ τ) (hm₀ : 0 < m₀)
    (hm₀τ : m₀ ≤ τ)
    {k : ℕ} {c : ℕ → E} {r : ℕ → ℝ} {w : E} {x p n : ℕ → E} {κ t : ℕ → ℝ} {z u : ℕ → E}
    {l : ℕ → ℝ} (hB : Balls k c r w τ) (hO : Orbit k c r τ x p n κ t)
    (hz : ∀ i ≤ k, z i ∈ closedBall (c i) (r i)) (hzk : z k = z 0 + w) (huk : u k = u 0)
    (hu1 : ∀ i ≤ k, ‖u i‖ = 1) (hside : ∀ i < k, τ ≤ l i ∧ z (i + 1) = z i + l i • u i)
    (hcone : ∀ i < k, NCone (closedBall (c (i + 1)) (r (i + 1))) (z (i + 1)) (u (i + 1) - u i))
    (he : ‖x k - x 0 - w‖ ≤ δ) (hf : ‖p k - p 0‖ ≤ δ) (hmk : m ≤ κ k / r k)
    (hgood : ∀ a, a + W ≤ k → ∃ i, a ≤ i ∧ i + 2 ≤ a + W ∧ m₀ ≤ κ (i + 1) / r (i + 1)) :
    ∀ i < k, (1 + 2 * m₀) ^ (min i (k - 1 - i) / W) * (τ * ‖u i - p i‖ ^ 2 +
      κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2) ≤ 8 * δ ^ 2 / m ^ 2 := by
  have hk := hB.two_le
  have hKpos : 0 < (2 * m₀)⁻¹ := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 + ((2 * m₀)⁻¹)⁻¹ := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := by rw [hρ]; linarith [inv_pos.2 hKpos]
  rw [show 1 + 2 * m₀ = ρ by rw [hρ, inv_inv]]
  obtain ⟨-, hc0, hck⟩ := closing_polygon hm hm1 hmτ hB hO hz hzk huk hu1 hside hcone he hf hmk
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ → ℝ, q₀ = fun i => ⟪z i - x i, u i - p i⟫ := ⟨_, rfl⟩
  have hstep : ∀ i < k, τ * ‖u i - p i‖ ^ 2 + κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2 ≤
      q₀ (i + 1) - q₀ i := by
    rw [hq₀]; exact polygon_step hB hO hz hu1 hside hcone
  have hτ := hB.τ_pos
  have hκr : ∀ i < k, 0 ≤ κ (i + 1) / r (i + 1) := fun i hi =>
    div_nonneg (hO.κ_nonneg i hi) (hB.r_pos _).le
  -- the monotone sequence, constant after `k`
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun i => q₀ (min i k) := ⟨_, rfl⟩
  have hqi : ∀ i ≤ k, q i = q₀ i := fun i hi => by rw [hq]; simp only [min_eq_left hi]
  have hmono : Monotone q := by
    refine monotone_nat_of_le_succ fun i => ?_
    by_cases hi : i < k
    · rw [hqi i hi.le, hqi (i + 1) hi]
      have h1 := hstep i hi
      have h2 := hκr i hi
      have : 0 ≤ τ * ‖u i - p i‖ ^ 2 := by positivity
      have : 0 ≤ κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2 := by positivity
      linarith
    · rw [hq]; simp only [min_eq_right (not_lt.1 hi), min_eq_right (by omega : k ≤ i + 1)]; exact le_rfl
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * δ ^ 2 / m ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA4 : 4 * δ ^ 2 / m ^ 2 = 2 * A := by rw [hA]; ring
  rw [hA4] at hc0 hck
  have hqk : |q k| ≤ 2 * A := by rw [hqi k le_rfl, hq₀]; exact hck
  have hq0 : |q 0| ≤ 2 * A := by rw [hqi 0 (by omega), hq₀]; exact hc0
  -- the windows
  have hwin : ∀ a, a + W ≤ k → ∃ i, a ≤ i ∧ i + 2 ≤ a + W ∧
      |q (i + 1)| ≤ (2 * m₀)⁻¹ * (q (i + 2) - q i) := by
    intro a ha
    obtain ⟨i, h1, h2, h3⟩ := hgood a ha
    refine ⟨i, h1, h2, ?_⟩
    rw [hqi _ (by omega), hqi _ (by omega), hqi _ (by omega)]
    have s1 := hstep i (by omega)
    have s2 := hstep (i + 1) (by omega)
    have a1 : 0 ≤ τ * ‖u i - p i‖ ^ 2 := by positivity
    have a2 := hκr (i + 1) (by omega)
    have a3 : 0 ≤ κ (i + 1 + 1) / r (i + 1 + 1) * ‖z (i + 1 + 1) - x (i + 1 + 1)‖ ^ 2 := by
      positivity
    have a4 : m₀ * ‖z (i + 1) - x (i + 1)‖ ^ 2 ≤
        κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have a5 : m₀ * ‖u (i + 1) - p (i + 1)‖ ^ 2 ≤ τ * ‖u (i + 1) - p (i + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm₀τ (sq_nonneg _)
    have e : q₀ (i + 1) = ⟪z (i + 1) - x (i + 1), u (i + 1) - p (i + 1)⟫ := by rw [hq₀]
    rw [e]
    rw [e] at s1 s2
    exact good hm₀ (by linarith) (by linarith)
  intro i hi
  obtain ⟨N, hN⟩ : ∃ N, N = min i (k - 1 - i) := ⟨_, rfl⟩
  rw [← hN]
  have hρ0 : 0 < ρ ^ (N / W) := by positivity
  have hNW := Nat.div_mul_le_self N W
  have hN1 : N ≤ i := by rw [hN]; exact min_le_left _ _
  have hN2 : N ≤ k - 1 - i := by rw [hN]; exact min_le_right _ _
  have b1 := decay_pos hmono hKpos hwin (N / W) (i + 1) (by omega)
  have b2 := decay_neg hmono hKpos hwin (N / W) i (by omega) hi.le
  rw [← hρ] at b1 b2
  have c1 : max (q k) 0 ≤ 2 * A := max_le ((le_abs_self _).trans hqk) (by linarith)
  have c2 : max (-q 0) 0 ≤ 2 * A := max_le ((neg_le_abs _).trans hq0) (by linarith)
  have c3 : ρ ^ (N / W) * (q (i + 1) - q i) ≤ 4 * A := by
    have : q (i + 1) - q i ≤ max (q (i + 1)) 0 + max (-q i) 0 := by
      linarith [le_max_left (q (i + 1)) 0, le_max_left (-q i) 0]
    have := mul_le_mul_of_nonneg_left this hρ0.le
    linarith
  have c4 := hstep i hi
  rw [← hqi _ hi, ← hqi i hi.le] at c4
  have c5 : 0 ≤ q (i + 1) - q i := sub_nonneg.2 (hmono (Nat.le_succ i))
  calc ρ ^ (N / W) * _ ≤ ρ ^ (N / W) * (q (i + 1) - q i) := mul_le_mul_of_nonneg_left c4 hρ0.le
    _ ≤ 4 * A := c3
    _ = _ := by rw [hA]; ring

/-- The form of `shadow_exp` that we use: the sixth power of the distance from the ends in place of
the exponential, and a constant that does not depend on the number `k` of collisions, nor on the
orbit. -/
theorem shadow {τ m m₀ : ℝ} {W : ℕ} (hm : 0 < m) (hm1 : m ≤ 1) (hm₀ : 0 < m₀) (hW : 0 < W)
    (hmτ : m ≤ τ) (hm₀τ : m₀ ≤ τ) : ∃ C > 0, ∀ (k : ℕ) (c : ℕ → E) (r : ℕ → ℝ) (w : E)
      (x p n : ℕ → E) (κ t : ℕ → ℝ) (z u : ℕ → E) (l : ℕ → ℝ) (δ : ℝ),
      Balls k c r w τ → Orbit k c r τ x p n κ t →
      (∀ i ≤ k, z i ∈ closedBall (c i) (r i)) → z k = z 0 + w → u k = u 0 →
      (∀ i ≤ k, ‖u i‖ = 1) → (∀ i < k, τ ≤ l i ∧ z (i + 1) = z i + l i • u i) →
      (∀ i < k, NCone (closedBall (c (i + 1)) (r (i + 1))) (z (i + 1)) (u (i + 1) - u i)) →
      ‖x k - x 0 - w‖ ≤ δ → ‖p k - p 0‖ ≤ δ → m ≤ κ k / r k →
      (∀ a, a + W ≤ k → ∃ i, a ≤ i ∧ i + 2 ≤ a + W ∧ m₀ ≤ κ (i + 1) / r (i + 1)) →
      (∀ i < k, (1 + ((min i (k - 1 - i) : ℕ) : ℝ)) ^ 6 * (τ * ‖u i - p i‖ ^ 2 +
        κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2) ≤ C * δ ^ 2) ∧
      ‖u 0 - p 0‖ ^ 2 ≤ C * δ ^ 2 ∧ ‖z k - x k‖ ^ 2 ≤ C * δ ^ 2 := by
  obtain ⟨C₁, hC₁, hgeom⟩ := pow_le_geom (show 1 < 1 + 2 * m₀ by linarith) W hW
  refine ⟨C₁ * (8 / m ^ 2) + 2 / m ^ 2, by positivity, ?_⟩
  intro k c r w x p n κ t z u l δ hB hO hz hzk huk hu1 hside hcone he hf hmk hgood
  have hk := hB.two_le
  have hτ := hB.τ_pos
  obtain ⟨hcl, -, -⟩ := closing_polygon hm hm1 hmτ hB hO hz hzk huk hu1 hside hcone he hf hmk
  have hP0 : ‖u 0 - p 0‖ ^ 2 ≤ ∑ i ∈ Finset.range k, ‖u i - p i‖ ^ 2 := Finset.single_le_sum
    (f := fun i => ‖u i - p i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
  have hC2 : 2 * δ ^ 2 / m ^ 2 ≤ (C₁ * (8 / m ^ 2) + 2 / m ^ 2) * δ ^ 2 := by
    have : 0 ≤ C₁ * (8 / m ^ 2) * δ ^ 2 := by positivity
    have e : 2 * δ ^ 2 / m ^ 2 = 2 / m ^ 2 * δ ^ 2 := by ring
    rw [e]; nlinarith
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have h1 := shadow_exp hm hm1 hmτ hm₀ hm₀τ hB hO hz hzk huk hu1 hside hcone he hf hmk hgood i hi
    obtain ⟨X, hX⟩ : ∃ X, X = τ * ‖u i - p i‖ ^ 2 +
      κ (i + 1) / r (i + 1) * ‖z (i + 1) - x (i + 1)‖ ^ 2 := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      have := div_nonneg (hO.κ_nonneg i hi) (hB.r_pos (i + 1)).le
      rw [hX]; positivity
    rw [← hX] at h1 ⊢
    calc _ ≤ C₁ * (1 + 2 * m₀) ^ (min i (k - 1 - i) / W) * X :=
          mul_le_mul_of_nonneg_right (hgeom _) hX0
      _ = C₁ * ((1 + 2 * m₀) ^ (min i (k - 1 - i) / W) * X) := by ring
      _ ≤ C₁ * (8 * δ ^ 2 / m ^ 2) := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = C₁ * (8 / m ^ 2) * δ ^ 2 := by ring
      _ ≤ _ := by
        have : 0 ≤ 2 / m ^ 2 * δ ^ 2 := by positivity
        linarith
  · linarith [sq_nonneg ‖z k - x k‖]
  · linarith [sq_nonneg ‖u 0 - p 0‖]

end Polygon

end Billiard3D
