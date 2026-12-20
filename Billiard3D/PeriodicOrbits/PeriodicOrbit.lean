module

public import Billiard3D.PeriodicOrbits.PolygonCore
public import Billiard3D.PeriodicOrbits.ClosedPolygon
public import Billiard3D.PeriodicOrbits.GoodPoints
public import Billiard3D.PeriodicOrbits.Recurrence
public import Billiard3D.CLT.PositiveVariance

/-!
# Paper, App. `app:periodic`. Periodic orbits, and positivity of the diffusion matrix

* `Table.closing_lemma`: an orbit that goes from a good point to a good point, and almost closes, is
  close to a periodic orbit with the same obstacles;
* `Table.exists_periodic`: if the billiard map of the doubled table is mixing, for every `ν ∈ ℤ³`
  there is a periodic orbit, without tangencies, with displacement in `ν + 2ℤ³`;
* `Table.diffusion_posDef_of_mixingTwo`: hence the diffusion matrix is positive definite.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

open _root_.Billiard3D.Polygon

/-- From the sixth power of `Polygon.shadow` to a bound proportional to the margins. -/
lemma small_of_shadow {C τ μ δ : ℝ} (hC : 0 < C) (hτ : 0 < τ) (hμ : 0 < μ) (hδ : 0 ≤ δ) {k : ℕ}
    (hk : 0 < k) {D P q : ℕ → ℝ} (hD : ∀ i, 0 ≤ D i) (hP : ∀ i, 0 ≤ P i)
    (hq : ∀ i ≤ k, μ / (1 + ((min i (k - i) : ℕ) : ℝ)) ^ 2 ≤ q i)
    (main : ∀ i < k, (1 + ((min i (k - 1 - i) : ℕ) : ℝ)) ^ 6 *
      (τ * P i ^ 2 + q (i + 1) * D (i + 1) ^ 2) ≤ C * δ ^ 2)
    (hD0 : D 0 ≤ D k + δ) (hPk : P k ≤ P 0 + δ) : ∀ i ≤ k,
      D i ≤ (√(64 * C / μ) + √(64 * C / τ) + 1) * δ / (1 + ((min i (k - i) : ℕ) : ℝ)) ^ 2 ∧
      P i ≤ (√(64 * C / μ) + √(64 * C / τ) + 1) * δ / (1 + ((min i (k - i) : ℕ) : ℝ)) ^ 2 := by
  -- the elementary step
  have key : ∀ {L l A X : ℝ}, 1 ≤ L → L ≤ 2 * l → 0 < A → 0 ≤ X →
      l ^ 6 * (A / L ^ 2 * X ^ 2) ≤ C * δ ^ 2 → X ≤ √(64 * C / A) * δ / L ^ 2 := by
    intro L l A X hL hl hA hX h
    have hL0 : 0 < L := by linarith
    rw [le_div_iff₀ (by positivity)]
    have h1 : L ^ 6 ≤ 64 * l ^ 6 := by
      have := pow_le_pow_left₀ hL0.le hl 6
      calc L ^ 6 ≤ (2 * l) ^ 6 := this
        _ = _ := by ring
    have h2 : L ^ 6 * (A / L ^ 2 * X ^ 2) ≤ 64 * (C * δ ^ 2) := by
      calc L ^ 6 * (A / L ^ 2 * X ^ 2) ≤ 64 * l ^ 6 * (A / L ^ 2 * X ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 64 * (l ^ 6 * (A / L ^ 2 * X ^ 2)) := by ring
        _ ≤ _ := by linarith
    have h3 : L ^ 6 * (A / L ^ 2 * X ^ 2) = A * (X * L ^ 2) ^ 2 := by field_simp
    rw [h3] at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow (√(64 * C / A)), Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hA]
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = √(64 * C / μ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(64 * C / τ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have hDi : ∀ i < k, D (i + 1) ≤ a * δ / (1 + ((min (i + 1) (k - (i + 1)) : ℕ) : ℝ)) ^ 2 := by
    intro i hi
    rw [ha]
    have hn : (0 : ℝ) ≤ ((min (i + 1) (k - (i + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
    refine key (l := 1 + ((min i (k - 1 - i) : ℕ) : ℝ)) (by linarith) ?_ hμ (hD _) ?_
    · have : 1 + min (i + 1) (k - (i + 1)) ≤ 2 * (1 + min i (k - 1 - i)) := by omega
      exact_mod_cast this
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (main i hi)
      have := mul_le_mul_of_nonneg_right (hq (i + 1) hi) (sq_nonneg (D (i + 1)))
      have h2 : 0 ≤ τ * P i ^ 2 := by positivity
      linarith
  have hPi : ∀ i < k, P i ≤ b * δ / (1 + ((min i (k - i) : ℕ) : ℝ)) ^ 2 := by
    intro i hi
    rw [hb]
    have hn : (0 : ℝ) ≤ ((min i (k - i) : ℕ) : ℝ) := Nat.cast_nonneg _
    refine key (l := 1 + ((min i (k - 1 - i) : ℕ) : ℝ)) (by linarith) ?_ hτ (hP _) ?_
    · have : 1 + min i (k - i) ≤ 2 * (1 + min i (k - 1 - i)) := by omega
      exact_mod_cast this
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (main i hi)
      have h1 : 0 ≤ q (i + 1) * D (i + 1) ^ 2 :=
        mul_nonneg (le_trans (by positivity) (hq (i + 1) hi)) (sq_nonneg _)
      have h2 : τ / (1 + ((min i (k - i) : ℕ) : ℝ)) ^ 2 ≤ τ :=
        div_le_self hτ.le (one_le_pow₀ (by linarith))
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (P i))
      linarith
  have hDk : D k ≤ a * δ := by
    have := hDi (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at this
    simpa using this
  have hP0 : P 0 ≤ b * δ := by simpa using hPi 0 hk
  have haδ : 0 ≤ a * δ := mul_nonneg ha0 hδ
  have hbδ : 0 ≤ b * δ := mul_nonneg hb0 hδ
  rw [← ha, ← hb]
  intro i hi
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp only [Nat.zero_min, Nat.cast_zero, add_zero, one_pow, div_one]
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine (hDi j hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith
  · rcases hi.lt_or_eq with h | rfl
    · refine (hPi i h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith
    · simp only [Nat.sub_self, Nat.min_zero, Nat.cast_zero, add_zero, one_pow, div_one]
      linarith

variable {T : Table} {τmin s : ℝ}

/-- An orbit that almost closes, as a sequence of points on the spheres, in the notation of
`ClosedPolygon.lean`. -/
lemma balls_orbit (hT : T.FiniteHorizon) (hg : T.SepBound τmin) {a b : E3 × E3} (ha : a ∈ T.M)
    (hb : b ∈ T.M) {k : ℕ} (hk2 : 2 ≤ k) {w : Fin 3 → ℤ} (hk : T.F^[k] a = tshift w b)
    (hab : dist a b < τmin) : ∃ o : ℕ → Fin T.k × (Fin 3 → ℤ),
      (∀ i, ‖(T.F^[i] a).1 - T.ctr (o i).1 (o i).2‖ = T.radius (o i).1) ∧
      (∀ i, T.IsCol (T.F^[i] a) (o (i + 1)).1 (o (i + 1)).2 (T.tau1 (T.F^[i] a))) ∧
      Balls k (fun i => T.ctr (o i).1 (o i).2) (fun i => T.radius (o i).1) (lattice w) τmin ∧
      Orbit k (fun i => T.ctr (o i).1 (o i).2) (fun i => T.radius (o i).1) τmin
        (fun i => (T.F^[i] a).1) (fun i => (T.F^[i] a).2) (fun i => T.nrm (T.F^[i] a).1)
        (fun i => ⟪(T.F^[i] a).2, T.nrm (T.F^[i] a).1⟫) (fun i => T.tau1 (T.F^[i] a)) := by
  have hM : ∀ i, T.F^[i] a ∈ T.M := fun i => iterate_mem_M ha i
  have hcol : ∀ i, T.HasCol (T.F^[i] a) := fun i => hasCol_M hT (hM i)
  have hex : ∀ i, ∃ o : Fin T.k × (Fin 3 → ℤ),
      ‖(T.F^[i] a).1 - T.ctr o.1 o.2‖ = T.radius o.1 ∧
        0 ≤ ⟪(T.F^[i] a).2, (T.F^[i] a).1 - T.ctr o.1 o.2⟫ := fun i => by
    obtain ⟨-, j, v, h1, h2⟩ := hM i
    exact ⟨(j, v), h1, h2⟩
  choose o ho ho' using hex
  have hfst : ∀ i, (T.F^[i + 1] a).1 = (T.F^[i] a).1 + T.tau1 (T.F^[i] a) • (T.F^[i] a).2 :=
    fun i => by rw [Function.iterate_succ_apply']; exact post_fst (hcol i)
  have hIs : ∀ i, T.IsCol (T.F^[i] a) (o (i + 1)).1 (o (i + 1)).2 (T.tau1 (T.F^[i] a)) := by
    intro i
    obtain ⟨j, v, h⟩ := isCol_tau1 (hcol i)
    have h1 := ho (i + 1)
    rw [hfst] at h1
    have e : (j, v) = o (i + 1) := obstacle_unique h.2.1 h1
    rw [← e]; exact h
  have hok : o k = ((o 0).1, (o 0).2 + w) := by
    have h0 : ‖a.1 - T.ctr (o 0).1 (o 0).2‖ = T.radius (o 0).1 := ho 0
    obtain ⟨-, j, v, hj, -⟩ := hb
    have e : (j, v) = ((o 0).1, (o 0).2) := by
      by_contra hne
      have h1 := hg.far hj hne
      have h2 : ‖b.1 - a.1‖ ≤ dist a b := by
        rw [dist_comm, ← dist_eq_norm]; exact le_max_left _ _
      have h3 : ‖b.1 - T.ctr (o 0).1 (o 0).2‖ ≤ ‖b.1 - a.1‖ + ‖a.1 - T.ctr (o 0).1 (o 0).2‖ := by
        have : b.1 - T.ctr (o 0).1 (o 0).2 = (b.1 - a.1) + (a.1 - T.ctr (o 0).1 (o 0).2) := by abel
        rw [this]; exact norm_add_le _ _
      linarith
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have h1 := ho k
    rw [hk] at h1
    refine obstacle_unique (y := (tshift w b).1) h1 ?_
    show ‖b.1 + lattice w - _‖ = _
    rw [tshift_sub_ctr]; exact hj
  have hne : ∀ i, o i ≠ o (i + 1) := fun i e => by
    obtain ⟨h1, -, h3⟩ := hIs i
    rw [← e, show (T.F^[i] a).1 + T.tau1 (T.F^[i] a) • (T.F^[i] a).2 - T.ctr (o i).1 (o i).2 =
      ((T.F^[i] a).1 - T.ctr (o i).1 (o i).2) + T.tau1 (T.F^[i] a) • (T.F^[i] a).2 by abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, (hM i).1] at h3
    have := ho' i
    nlinarith
  refine ⟨o, ho, hIs, ⟨hk2, hg.1, fun i => T.radius_pos _, ?_, ?_, ?_⟩, ?_⟩
  · simp only [hok]; exact ctr_add_lattice _ _ _
  · simp only [hok]
  · intro i _ x hx y hy
    have h1 := hg.2 (o i).1 (o (i + 1)).1 (o i).2 (o (i + 1)).2 (hne i)
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have h2 : ‖T.ctr (o i).1 (o i).2 - T.ctr (o (i + 1)).1 (o (i + 1)).2‖ ≤
        ‖x - T.ctr (o i).1 (o i).2‖ + ‖y - x‖ + ‖y - T.ctr (o (i + 1)).1 (o (i + 1)).2‖ := by
      have : T.ctr (o i).1 (o i).2 - T.ctr (o (i + 1)).1 (o (i + 1)).2 =
          (y - T.ctr (o (i + 1)).1 (o (i + 1)).2) - ((x - T.ctr (o i).1 (o i).2) + (y - x)) := by
        abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (x - T.ctr (o i).1 (o i).2) (y - x)
      linarith
    linarith
  · refine ⟨fun i _ => (hM i).1, fun i _ => ⟨hg.le_tau1 (hM i) (hcol i), hfst i⟩,
      fun i _ => norm_nrm (ho (i + 1)), fun i _ => ?_, fun i _ => (mem_M_iff.1 (hM (i + 1))).2.2,
      fun i _ => ?_⟩
    · show (T.F^[i + 1] a).1 = T.ctr (o (i + 1)).1 (o (i + 1)).2 +
        T.radius (o (i + 1)).1 • T.nrm (T.F^[i + 1] a).1
      rw [nrm_eq (ho (i + 1)), smul_inv_smul₀ (T.radius_pos _).ne']; abel
    · show (T.F^[i + 1] a).2 - (T.F^[i] a).2 =
        (2 * ⟪(T.F^[i + 1] a).2, T.nrm (T.F^[i + 1] a).1⟫) • T.nrm (T.F^[i + 1] a).1
      have hn := norm_nrm (ho (i + 1))
      have h2 : (T.F^[i + 1] a).2 = (T.F^[i] a).2 -
          (2 * ⟪(T.F^[i] a).2, T.nrm (T.F^[i + 1] a).1⟫) • T.nrm (T.F^[i + 1] a).1 := by
        have h3 := congrArg Prod.snd (F_eq (hcol i))
        rw [← Function.iterate_succ_apply' T.F i a, ← hfst i] at h3
        exact h3
      obtain ⟨n, hn'⟩ : ∃ n, n = T.nrm (T.F^[i + 1] a).1 := ⟨_, rfl⟩
      rw [← hn'] at hn h2 ⊢
      have h4 : ⟪(T.F^[i + 1] a).2, n⟫ = -⟪(T.F^[i] a).2, n⟫ := by
        rw [h2, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
      rw [h4, h2, mul_neg, neg_smul]; abel

set_option maxHeartbeats 1600000 in
/-- **Paper `txt:C.2` (part 3 of 3: Steps 3 and 4)** The closing lemma. An orbit that goes from a good point to a good point, and closes up to an
error `δ` and a translation, follows a periodic orbit that meets the same obstacles. -/
theorem closing_lemma (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
    (hs1 : s ≤ 1 / 2) {β : ℝ} (hβ : 0 < β) : ∃ δ > 0, ∀ (a b : E3 × E3) (k : ℕ) (w : Fin 3 → ℤ),
      flow0 s a ∈ T.Good s β → flow0 s b ∈ T.Good s β → 2 ≤ k → dist a b ≤ δ →
      T.F^[k] a = tshift w b →
      ∃ Z ∈ T.MPos, T.F^[k] Z = tshift w Z ∧ T.Fwd k Z := by
  have hτ0 : 0 < τmin := hg.1
  -- the constants
  obtain ⟨cr, hcr0, hcr1, hreg⟩ := reg_balls hT hg h0 hs
  obtain ⟨c₀, hc₀, -, N, hmild⟩ := mild_tangency hT
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ i, T.radius i ≤ R := by
    refine ⟨1 + ∑ i, T.radius i, ?_, fun i => ?_⟩
    · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (T.radius_pos i).le
      linarith
    · have := Finset.single_le_sum (fun i _ => (T.radius_pos i).le) (Finset.mem_univ i)
      linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = β / (12 * R) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = min (min 1 τmin) μ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min (lt_min one_pos hτ0) hμ0
  have hm1 : m ≤ 1 := hm ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hmτ : m ≤ τmin := hm ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hmμ : m ≤ μ := hm ▸ min_le_right _ _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = min τmin (c₀ / R) := ⟨_, rfl⟩
  have hm₀0 : 0 < m₀ := hm₀ ▸ lt_min hτ0 (by positivity)
  obtain ⟨C, hC, hsh⟩ := Polygon.shadow (E := E3) (W := N + 2) hm0 hm1 hm₀0 (by omega) hmτ
    (hm₀ ▸ min_le_left _ _ : m₀ ≤ τmin)
  obtain ⟨K, hK⟩ : ∃ K, K = √(64 * C / μ) + √(64 * C / τmin) + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (τmin / 2) (cr * β / (40 * K)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min (by linarith) (by positivity)
  have hδτ : δ < τmin := lt_of_le_of_lt (hδ ▸ min_le_left _ _) (by linarith)
  have hKδ : 40 * (K * δ) ≤ cr * β := by
    have : δ ≤ cr * β / (40 * K) := hδ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ, hδ0, fun a b k w hga hgb hk2 hab hk => ?_⟩
  -- the given orbit
  obtain ⟨haM, hbM, hmar⟩ := good_margin hT hg h0 hs hβ hga hgb hk
  have hM : ∀ i, T.F^[i] a ∈ T.M := fun i => iterate_mem_M haM i
  have hcol : ∀ i, T.HasCol (T.F^[i] a) := fun i => hasCol_M hT (hM i)
  have hS : ∀ i, flow0 s (T.F^[i] a) ∈ T.Sigma s := fun i => hg.flow0_mem_sigma hs (hM i)
  obtain ⟨o, ho, hIs, hB, hO⟩ := balls_orbit hT hg haM hbM hk2 hk (hab.trans_lt hδτ)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ, lam = fun i => 1 + ((min i (k - i) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hlam1 : ∀ i, 1 ≤ lam i := fun i => by
    rw [hlam]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hlam0 : ∀ i, 0 < lam i := fun i => one_pos.trans_le (hlam1 i)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun i => infDist (flow0 s (T.F^[i] a)) (T.SingS s) := ⟨_, rfl⟩
  have hdβ : ∀ i ≤ k, β / lam i ^ 2 ≤ d i := fun i hi => by
    rw [hlam, hd]
    rcases min_choice i (k - i) with h | h
    · simp only [h]; exact (hmar i hi).1
    · simp only [h]; exact (hmar i hi).2
  have hd0 : ∀ i ≤ k, 0 < d i := fun i hi =>
    lt_of_lt_of_le (div_pos hβ (pow_pos (hlam0 i) 2)) (hdβ i hi)
  -- the cosines
  have hκ : ∀ i, d i / 12 ≤ ⟪(T.F^[i] a).2, T.nrm (T.F^[i] a).1⟫ := fun i => by
    have h1 := cm_ge_infDist hT hg h0 hs (hS i)
    rw [cm, flow0_neg_flow0] at h1
    refine le_trans ?_ h1
    have h2 : 0 ≤ d i := by rw [hd]; exact infDist_nonneg
    rw [hd] at h2 ⊢
    exact div_le_div_of_nonneg_left h2 (by linarith) (by linarith)
  have hκr : ∀ i ≤ k, μ / lam i ^ 2 ≤
      ⟪(T.F^[i] a).2, T.nrm (T.F^[i] a).1⟫ / T.radius (o i).1 := fun i hi => by
    have hr := T.radius_pos (o i).1
    have h1 := (div_le_div_of_nonneg_right (hdβ i hi) (by norm_num : (0 : ℝ) ≤ 12)).trans (hκ i)
    have h2 : μ / lam i ^ 2 = β / lam i ^ 2 / 12 / R := by rw [hμ]; field_simp
    rw [h2]
    exact div_le_div₀ (le_trans (by have := hlam0 i; positivity) h1) h1 hr (hR _)
  -- the closed polygon
  obtain ⟨z, u, l, hz, hzk, huk, hu1, hside, hcone⟩ := exists_polygon hB
  have he : ‖(T.F^[k] a).1 - a.1 - lattice w‖ ≤ δ := by
    rw [hk]
    show ‖b.1 + lattice w - a.1 - lattice w‖ ≤ δ
    rw [show b.1 + lattice w - a.1 - lattice w = b.1 - a.1 by abel, ← dist_eq_norm, dist_comm]
    exact (le_max_left _ _).trans hab
  have hf : ‖(T.F^[k] a).2 - a.2‖ ≤ δ := by
    rw [hk, ← dist_eq_norm, dist_comm]
    exact (le_max_right _ _).trans hab
  have hlamk : lam k = 1 := by rw [hlam]; simp
  have hwin : ∀ i, i + (N + 2) ≤ k → ∃ j, i ≤ j ∧ j + 2 ≤ i + (N + 2) ∧ m₀ ≤
      ⟪(T.F^[j + 1] a).2, T.nrm (T.F^[j + 1] a).1⟫ / T.radius (o (j + 1)).1 := by
    intro i _
    obtain ⟨j, hj1, hj2, j', v, h1, h2⟩ := hmild a (M_subset_Omega haM) i
    obtain ⟨j, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    refine ⟨j, by omega, by omega, ?_⟩
    rw [← nrm_eq h1] at h2
    exact (hm₀ ▸ min_le_right _ _ : m₀ ≤ c₀ / R).trans
      (div_le_div₀ (hc₀.le.trans h2) h2 (T.radius_pos _) (hR _))
  obtain ⟨hmain, -, -⟩ := hsh k _ _ (lattice w) _ _ _ _ _ z u l δ hB hO hz hzk huk hu1 hside hcone
    he hf (hmμ.trans (by have := hκr k le_rfl; rwa [hlamk, one_pow, div_one] at this)) hwin
  have hsmall := small_of_shadow hC hτ0 hμ0 hδ0.le (k := k) (by omega)
    (D := fun i => ‖z i - (T.F^[i] a).1‖) (P := fun i => ‖u i - (T.F^[i] a).2‖)
    (q := fun i => ⟪(T.F^[i] a).2, T.nrm (T.F^[i] a).1⟫ / T.radius (o i).1)
    (fun i => norm_nonneg _) (fun i => norm_nonneg _)
    (fun i hi => by have := hκr i hi; rwa [hlam] at this) hmain
    (by
      show ‖z 0 - a.1‖ ≤ ‖z k - (T.F^[k] a).1‖ + δ
      have : z 0 - a.1 = (z k - (T.F^[k] a).1) + ((T.F^[k] a).1 - a.1 - lattice w) := by
        rw [hzk]; abel
      rw [this]
      exact (norm_add_le _ _).trans (by linarith))
    (by
      show ‖u k - (T.F^[k] a).2‖ ≤ ‖u 0 - a.2‖ + δ
      have : u k - (T.F^[k] a).2 = (u 0 - a.2) - ((T.F^[k] a).2 - a.2) := by rw [huk]; abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith))
  have hKd : ∀ i ≤ k, 40 * (K * δ / lam i ^ 2) ≤ cr * d i := fun i hi => by
    have h1 := hlam0 i
    calc 40 * (K * δ / lam i ^ 2) = 40 * (K * δ) / lam i ^ 2 := by ring
      _ ≤ cr * β / lam i ^ 2 := div_le_div_of_nonneg_right hKδ (by positivity)
      _ = cr * (β / lam i ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdβ i hi) hcr0.le
  have hDs : ∀ i ≤ k, ‖z i - (T.F^[i] a).1‖ ≤ K * δ / lam i ^ 2 := fun i hi => by
    have := (hsmall i hi).1; rw [← hK] at this; rw [hlam]; exact this
  have hPs : ∀ i ≤ k, ‖u i - (T.F^[i] a).2‖ ≤ K * δ / lam i ^ 2 := fun i hi => by
    have := (hsmall i hi).2; rw [← hK] at this; rw [hlam]; exact this
  -- the polygon is reflected at the collisions
  have hne : ∀ i < k, u (i + 1) ≠ u i := fun i hi e => by
    have h1 := hO.refl i hi
    have h2 : ‖(T.F^[i + 1] a).2 - (T.F^[i] a).2‖ =
        2 * ⟪(T.F^[i + 1] a).2, T.nrm (T.F^[i + 1] a).1⟫ := by
      have h3 := hO.n_unit i hi
      have h4 := hO.κ_nonneg i hi
      rw [h1, norm_smul, h3, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h3 : (T.F^[i + 1] a).2 - (T.F^[i] a).2 =
        (u i - (T.F^[i] a).2) - (u (i + 1) - (T.F^[i + 1] a).2) := by rw [e]; abel
    have h4 := norm_sub_le (u i - (T.F^[i] a).2) (u (i + 1) - (T.F^[i + 1] a).2)
    rw [← h3, h2] at h4
    have h5 := hPs i hi.le
    have h6 := hPs (i + 1) hi
    have h7 := hκ (i + 1)
    have h8 := hKd (i + 1) hi
    have h9 : K * δ / lam i ^ 2 ≤ 4 * (K * δ / lam (i + 1) ^ 2) := by
      have k1 := hlam0 i
      have k2 := hlam0 (i + 1)
      have k3 : lam (i + 1) ≤ 2 * lam i := by
        rw [hlam]
        show 1 + ((min (i + 1) (k - (i + 1)) : ℕ) : ℝ) ≤ 2 * (1 + ((min i (k - i) : ℕ) : ℝ))
        have : 1 + min (i + 1) (k - (i + 1)) ≤ 2 * (1 + min i (k - i)) := by omega
        exact_mod_cast this
      have k4 : lam (i + 1) ^ 2 ≤ 4 * lam i ^ 2 := by
        have := pow_le_pow_left₀ k2.le k3 2
        calc _ ≤ _ := this
          _ = _ := by ring
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left k4 (mul_pos hK0 hδ0).le
      linarith
    have h10 := hd0 (i + 1) hi
    have h11 : cr * d (i + 1) ≤ d (i + 1) := mul_le_of_le_one_left h10.le hcr1
    linarith
  have hrefl := fun i (hi : i < k) => reflection (T.radius_pos (o (i + 1)).1) (hu1 (i + 1) hi)
    (hu1 i hi.le) (hne i hi) (hz (i + 1) hi) (hcone i hi)
  -- the states of the polygon
  have hZ : ∀ i ≤ k, ((z i, u i) : E3 × E3) ∈ T.MPos := by
    have hsucc : ∀ i < k, ((z (i + 1), u (i + 1)) : E3 × E3) ∈ T.MPos := fun i hi =>
      ⟨hu1 (i + 1) hi, _, _, (hrefl i hi).1, (hrefl i hi).2.1⟩
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 := hrefl j (by omega)
      rw [← hj] at h1
      have hc := hB.c_last
      have hr := hB.r_last
      have e : z k - T.ctr (o k).1 (o k).2 = z 0 - T.ctr (o 0).1 (o 0).2 := by
        rw [hzk, hc]; abel
      rw [e, huk, hr] at h1
      exact ⟨hu1 0 (Nat.zero_le _), _, _, h1.1, h1.2.1⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hsucc j hi
  have hZS : ∀ i ≤ k, flow0 s (z i, u i) ∈ T.Sigma s := fun i hi =>
    hg.flow0_mem_sigma hs (MPos_subset_M (hZ i hi))
  have hdist : ∀ i ≤ k, dist (flow0 s (z i, u i)) (flow0 s (T.F^[i] a)) < cr * d i := fun i hi => by
    have h1 := hDs i hi
    have h2 := hPs i hi
    have h3 := hKd i hi
    have h4 := mul_pos hcr0 (hd0 i hi)
    refine max_lt ?_ ?_
    · show dist (z i + s • u i) ((T.F^[i] a).1 + s • (T.F^[i] a).2) < _
      rw [dist_eq_norm, show z i + s • u i - ((T.F^[i] a).1 + s • (T.F^[i] a).2) =
        (z i - (T.F^[i] a).1) + s • (u i - (T.F^[i] a).2) by rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      have := mul_le_mul_of_nonneg_right hs1 (norm_nonneg (u i - (T.F^[i] a).2))
      have := norm_nonneg (u i - (T.F^[i] a).2)
      linarith
    · show dist (u i) (T.F^[i] a).2 < _
      rw [dist_eq_norm]
      have := norm_nonneg (u i - (T.F^[i] a).2)
      linarith
  have hZnt : ∀ i ≤ k, T.NoTang (z i, u i) := fun i hi => by
    refine (regular_of_pos hT hg h0 hs (MPos_subset_M (hZ i hi)) ?_).2
    have h1 := infDist_le_infDist_add_dist (s := T.SingS s) (x := flow0 s (T.F^[i] a))
      (y := flow0 s (z i, u i))
    rw [dist_comm] at h1
    have h2 := hdist i hi
    have h3 : cr * d i ≤ d i := mul_le_of_le_one_left (hd0 i hi).le hcr1
    rw [hd] at h2 h3
    simp only at h2 h3
    linarith
  -- they form an orbit
  have hstep : ∀ i < k, T.F (z i, u i) = (z (i + 1), u (i + 1)) := fun i hi => by
    have hZM := MPos_subset_M (hZ i hi.le)
    have hZc := hasCol_M hT hZM
    have hl := hside i hi
    have hr := hrefl i hi
    have hpt : (z i, u i).1 + l i • (z i, u i).2 = z (i + 1) := hl.2.symm
    have hc1 : T.IsCol (z i, u i) (o (i + 1)).1 (o (i + 1)).2 (l i) :=
      ⟨hτ0.trans_le hl.1, by rw [hpt]; exact hr.1, by rw [hpt]; exact hr.2.2.1⟩
    have hd' := hdist i hi.le
    rw [hd] at hd'
    obtain ⟨⟨j, v, h1, h2⟩, -⟩ := (hreg _ (hS i) (by have := hd0 i hi.le; rwa [hd] at this) _
      (hZS i hi.le) _ (hZS i hi.le) hd' hd').2
    rw [isCol_tau1_flow0 h0.le (hg.not_colBy (hM i) hs) (hcol i)] at h1
    rw [isCol_tau1_flow0 h0.le (hg.not_colBy hZM hs) hZc] at h2
    have e : (j, v) = o (i + 1) := isCol_obstacle_unique h1 (hIs i)
    have e1 : j = (o (i + 1)).1 := congrArg Prod.fst e
    have e2 : v = (o (i + 1)).2 := congrArg Prod.snd e
    rw [e1, e2] at h2
    have ht : T.tau1 (z i, u i) = l i := isCol_time_unique h2 hc1
    rw [F_eq hZc, ht, hpt, nrm_eq hr.1]
    exact Prod.ext rfl hr.2.2.2.symm
  have hit : ∀ i ≤ k, T.F^[i] (z 0, u 0) = (z i, u i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [Function.iterate_succ_apply', ih (by omega), hstep i hi]
  refine ⟨(z 0, u 0), hZ 0 (Nat.zero_le _), ?_, fun i hi => ?_⟩
  · rw [hit k le_rfl, hzk, huk]; rfl
  · rw [hit i hi.le]; exact hZnt i hi.le

/-- **Periodic orbits.** If the billiard map of the table on `(ℝ/2ℤ)³` is mixing then, for every
`ν ∈ ℤ³`, there is a periodic orbit of the billiard in `𝕋³`, without tangencies, whose displacement
in the lift is in `ν + 2ℤ³`. -/
theorem exists_periodic (hT : T.FiniteHorizon) (h2 : T.MixingTwo) (ν : Fin 3 → ℤ) :
    ∃ a ∈ T.MPos, ∃ (k : ℕ) (w : Fin 3 → ℤ), 2 ≤ k ∧ (∃ v, w = ν + 2 • v) ∧
      T.F^[k] a = tshift w a ∧ T.Fwd k a := by
  obtain ⟨τmin, hg⟩ := T.exists_sepBound
  have hτ := hg.1
  obtain ⟨s, hs⟩ : ∃ s, s = min (τmin / 2) (1 / 2) := ⟨_, rfl⟩
  have h0 : 0 < s := hs ▸ lt_min (by linarith) (by norm_num)
  have hsτ : s < τmin := lt_of_le_of_lt (hs ▸ min_le_left _ _) (by linarith)
  have hs1 : s ≤ 1 / 2 := hs ▸ min_le_right _ _
  obtain ⟨β, hβ, -, hpos⟩ := exists_good hT hg h0 hsτ
  obtain ⟨δ, hδ, hclose⟩ := closing_lemma hT hg h0 hsτ hs1 hβ
  obtain ⟨a, ha, b, hb, k, w, hk, hw, hab, hF⟩ := recurrence h2
    ((continuous_flow0 s).measurable (good_measurable hg hsτ β)) hpos ν hδ
  obtain ⟨Z, hZ, h3, h4⟩ := hclose a b k w ha hb hk hab hF
  exact ⟨Z, hZ, k, w, hk, hw, h3, h4⟩

/-- Three periodic orbits, without tangencies, with linearly independent displacements. -/
theorem exists_three_periodic (hT : T.FiniteHorizon) (h2 : T.MixingTwo) :
    ∃ (a : Fin 3 → E3 × E3) (k : Fin 3 → ℕ) (w : Fin 3 → Fin 3 → ℤ),
      (∀ j, a j ∈ T.M ∧ 1 ≤ k j ∧ T.F^[k j] (a j) = tshift (w j) (a j) ∧ T.Fwd (k j) (a j)) ∧
      LinearIndependent ℝ (fun j i => (w j i : ℝ)) := by
  choose a ha k w hk hw hF hfwd using fun j : Fin 3 => exists_periodic hT h2 (Pi.single j 1)
  refine ⟨a, k, w, fun j => ⟨MPos_subset_M (ha j), by have := hk j; omega, hF j, hfwd j⟩,
    indep_of_parity w fun i j => ?_⟩
  obtain ⟨v, hv⟩ := hw i
  rw [hv]
  simp only [two_nsmul, Pi.add_apply, Pi.single_apply, Int.cast_add, CharTwo.add_self_eq_zero,
    add_zero, eq_comm (a := j)]
  split_ifs <;> simp

/-- **The diffusion matrix is positive definite**, for every table with finite horizon such that the
billiard map on the doubled torus `(ℝ/2ℤ)³` is mixing. -/
theorem diffusion_posDef_of_mixingTwo (T : Table) (hT : T.FiniteHorizon) (h2 : T.MixingTwo) :
    T.diffusion.PosDef := by
  obtain ⟨a, k, w, h, hi⟩ := exists_three_periodic hT h2
  exact (diffusion_posDef T hT h2.mixing).2 a k w h hi

end Table

end Billiard3D
