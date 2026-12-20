module

public import Billiard3D.Coupling.Coupling
public import Billiard3D.Equidistribution.DiscCollisionDens
public import Billiard3D.Equidistribution.Motion
public import Billiard3D.FirstEncounter.FirstCells

/-!
# The states near a regular state (Paper `lem:rotated`)

* `Table.exists_near_regular`: the states near a state whose next collision is `σ`-regular collide next
  with the same obstacle, with the cosine bounded away from zero, uniformly (compactness modulo `ℤ³`).
* `Table.clear_near`: the states near a state whose last collision was a time between `2 s_♭` and
  `(5/2) s_♭` ago have no contact in the time interval `[-s_♭, s_♭]`.
* `norm_move_sub_le`: the motions near the identity move the states little.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

lemma norm_rotq_sub_le {a : ℍ} (ha : ‖a - 1‖ ≤ 1 / 2) (x : E3) :
    ‖rotq a x - x‖ ≤ 4 * ‖a - 1‖ * ‖x‖ := by
  have h1 : 1 / 2 ≤ ‖a‖ := by
    have := norm_sub_norm_le (1 : ℍ) a
    rw [norm_one, norm_sub_rev] at this
    linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
  have e0 : qOf (rotq a x - x) = qOf (rotq a x) - qOf x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, qOf_add, ← neg_one_smul ℝ x, qOf_smul, neg_one_smul]
  have e : qOf (rotq a x) - qOf x = ((a - 1) * qOf x - qOf x * (a - 1)) * a⁻¹ := by
    rw [rotq_of_ne ha0]
    have : (a - 1) * qOf x - qOf x * (a - 1) = a * qOf x - qOf x * a := by noncomm_ring
    rw [this, sub_mul, mul_assoc (qOf x), mul_inv_cancel₀ ha0, mul_one]
  rw [← norm_qOf (rotq a x - x), e0, e, norm_mul, norm_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by linarith)]
  have k := norm_sub_le ((a - 1) * qOf x) (qOf x * (a - 1))
  rw [norm_mul, norm_mul, norm_qOf] at k
  have : 0 ≤ ‖a - 1‖ * ‖x‖ := by positivity
  nlinarith

lemma norm_move_sub_le {c : E3} {t : E3 × ℍ} {x : E3 × E3} (ht : ‖t - (0, 1)‖ ≤ 1 / 2)
    (hx : ‖x.1 - c‖ ≤ 1) (hp : ‖x.2‖ ≤ 1) : ‖move c t x - x‖ ≤ 5 * ‖t - (0, 1)‖ := by
  have h1 : ‖t.1‖ ≤ ‖t - (0, 1)‖ := by
    have := norm_fst_le (t - (0, 1))
    rwa [Prod.fst_sub, sub_zero] at this
  have h2 : ‖t.2 - 1‖ ≤ ‖t - (0, 1)‖ := norm_snd_le (t - (0, 1))
  have k1 := norm_rotq_sub_le (h2.trans ht) (x.1 - c)
  have k2 := norm_rotq_sub_le (h2.trans ht) x.2
  have n0 := norm_nonneg (t.2 - 1)
  have m1 : 4 * ‖t.2 - 1‖ * ‖x.1 - c‖ ≤ 4 * ‖t.2 - 1‖ := mul_le_of_le_one_right (by positivity) hx
  have m2 : 4 * ‖t.2 - 1‖ * ‖x.2‖ ≤ 4 * ‖t.2 - 1‖ := mul_le_of_le_one_right (by positivity) hp
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have e : (move c t x - x).1 = t.1 + (rotq t.2 (x.1 - c) - (x.1 - c)) := by
      show c + t.1 + rotq t.2 (x.1 - c) - x.1 = _
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · show ‖rotq t.2 x.2 - x.2‖ ≤ _
    linarith

lemma norm_move_sub_move (c : E3) (t : E3 × ℍ) (x y : E3 × E3) :
    ‖move c t x - move c t y‖ = ‖x - y‖ := by
  have e1 : (move c t x - move c t y).1 = rotL t.2 (x - y).1 := by
    show (c + t.1 + rotq t.2 (x.1 - c)) - (c + t.1 + rotq t.2 (y.1 - c)) = rotL t.2 (x.1 - y.1)
    rw [add_sub_add_left_eq_sub, ← rotL_apply, ← rotL_apply, ← map_sub]
    congr 1; abel
  have e2 : (move c t x - move c t y).2 = rotL t.2 (x - y).2 := by
    show rotL t.2 x.2 - rotL t.2 y.2 = rotL t.2 (x.2 - y.2)
    rw [map_sub]
  rw [Prod.norm_def, Prod.norm_def, e1, e2, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

lemma tshift_sub (v : Fin 3 → ℤ) (x y : E3 × E3) : tshift v x - tshift v y = x - y :=
  Prod.ext (by show x.1 + lattice v - (y.1 + lattice v) = x.1 - y.1; abel) rfl

namespace Table

variable {T : Table} {P : Params}

/-- The cosine of the next collision, with the functions of `eq:tau-explicit`. -/
lemma tanH_of_isCol {x : E3 × E3} (hp : ‖x.2‖ = 1) {i : Fin T.k} {v : Fin 3 → ℤ}
    (hc : T.IsCol x i v (T.tau1 x)) : x ∈ T.meetsO (i, v) ∧
      tanH (T.ctr i v) (T.radius i) x = -(T.radius i * T.cosN x i v) ^ 2 := by
  have hr := T.radius_pos i
  obtain ⟨k1, -⟩ := eq_bounceAt hp hc.2.1 hc.2.2
  refine ⟨k1, ?_⟩
  have h1 : T.cosN x i v = tanCos (T.ctr i v) (T.radius i) x := ((hit hc).tau_explicit hr hp).1
  rw [h1, mul_tanCos hr,
    Real.sq_sqrt (by linarith [show tanH (T.ctr i v) (T.radius i) x < 0 from k1]), neg_neg]

lemma cosN_tshift (v : Fin 3 → ℤ) (x : E3 × E3) (i : Fin T.k) (w : Fin 3 → ℤ) :
    T.cosN (tshift v x) i (w + v) = T.cosN x i w := by
  have e : (tshift v x).1 + T.tau1 x • (tshift v x).2 - T.ctr i (w + v) =
      x.1 + T.tau1 x • x.2 - T.ctr i w := by
    rw [← tshift_sub_ctr v (x.1 + T.tau1 x • x.2) i w]; simp only [tshift]; abel
  rw [cosN, cosN, tau1_tshift, e]
  rfl

/-- The states near a state `x` with a next collision without tangencies. -/
lemma eventually_next {τmin : ℝ} (hg : T.SepBound τmin) {x : E3 × E3} (hp : ‖x.2‖ = 1)
    (hout : ∀ i w, T.radius i < ‖x.1 - T.ctr i w‖) (hc : T.HasCol x) (hn : T.NoTang x) :
    ∃ i v, ∃ c > 0, ∀ᶠ y in 𝓝 x, ‖y.2‖ = 1 → T.IsCol y i v (T.tau1 y) ∧ T.NoTang y ∧
      c ≤ T.cosN y i v := by
  obtain ⟨h1, h2⟩ := continuousWithinAt_F hp hout hc hn
  obtain ⟨i, v, hcol⟩ := isCol_tau1 hc
  have hr := T.radius_pos i
  obtain ⟨f, hf⟩ : ∃ f : E3 × E3 → ℝ, f = fun z => ⟪z.2, (T.radius i)⁻¹ • (z.1 - T.ctr i v)⟫ :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfx : ∀ y, T.IsCol y i v (T.tau1 y) → f (T.F y) = T.cosN y i v := by
    intro y hy
    obtain ⟨n, hne⟩ : ∃ n, n = (T.radius i)⁻¹ • (y.1 + T.tau1 y • y.2 - T.ctr i v) := ⟨_, rfl⟩
    have hn1 : ‖n‖ = 1 := by
      rw [hne, norm_smul, hy.2.1, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have e1 := F_eq (T := T) ⟨_, i, v, hy⟩
    rw [nrm_eq hy.2.1, ← hne] at e1
    rw [hf, e1]
    show ⟪y.2 - (2 * ⟪y.2, n⟫) • n, (T.radius i)⁻¹ • (y.1 + T.tau1 y • y.2 - T.ctr i v)⟫ = -⟪y.2, _⟫
    rw [← hne, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1]
    ring
  have hpos : 0 < T.cosN x i v := by
    rw [cosN, real_inner_smul_right, ← mul_neg]
    exact mul_pos (inv_pos.2 hr) (neg_pos.2 hcol.2.2)
  have h3 : ∀ᶠ z in 𝓝 (T.F x), T.cosN x i v / 2 < f z := by
    refine hfc.continuousAt.eventually_const_lt ?_
    rw [hfx x hcol]; linarith
  have h4 : ∀ᶠ z in 𝓝 (T.F x), ‖z.1 - (T.F x).1‖ < τmin := by
    have : Continuous fun z : E3 × E3 => ‖z.1 - (T.F x).1‖ := by fun_prop
    exact this.continuousAt.eventually_lt_const (by simpa using hg.1)
  refine ⟨i, v, T.cosN x i v / 2, by linarith, ?_⟩
  have h5 := (h1.and (h2.eventually (h3.and h4)))
  rw [eventually_nhdsWithin_iff] at h5
  filter_upwards [h5] with y hy hy1
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hy hy1
  obtain ⟨j, w, hcy⟩ := isCol_tau1 k1
  have hjw : (j, w) = (i, v) := by
    by_contra hne
    have m1 := hg.far hcy.2.1 hne
    have m2 : ‖(T.F x).1 - T.ctr i v‖ = T.radius i := by
      rw [show (T.F x).1 = _ from post_fst hc]; exact hcol.2.1
    rw [show (T.F y).1 = _ from post_fst k1] at k4
    have m3 := norm_sub_le_norm_sub_add_norm_sub (y.1 + T.tau1 y • y.2) (T.F x).1 (T.ctr i v)
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjw
  exact ⟨hcy, k2, by rw [← hfx y hcy]; exact k3.le⟩

/-- The states near a regular state have the same next obstacle, with the cosine bounded away from
zero, uniformly. -/
theorem exists_near_regular (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) : ∃ c₀ > 0, ∃ ε > 0,
    ∀ y ∈ T.Sigma P.sf, (∀ w ∈ T.Sing P.sf (-1), σ ≤ dist y w) →
      ∀ u ∈ Icc P.sf (3 / 2 * P.sf), ∃ i v, ∀ x : E3 × E3, ‖x.2‖ = 1 → ‖x - flow0 u y‖ < ε →
        T.IsCol x i v (T.tau1 x) ∧ T.NoTang x ∧ c₀ ≤ T.cosN x i v := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  have hsf : P.sf = P.τmin / 4 := rfl
  obtain ⟨A, hA⟩ : ∃ A, A = {y | y ∈ T.Sigma P.sf ∧ ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist y w} := ⟨_, rfl⟩
  have hAc : IsClosed A := by
    have e : A = T.Sigma P.sf ∩ ⋂ w ∈ T.Sing P.sf (-1), {y | σ ≤ dist y w} := by
      rw [hA]; ext y; simp
    rw [e]
    refine (hg.isClosed_sigma hs).inter (isClosed_biInter fun w _ => ?_)
    exact isClosed_le continuous_const (by fun_prop)
  have hAi : ∀ v, ∀ y ∈ A, tshift v y ∈ A := by
    intro v y hy
    rw [hA] at hy ⊢
    refine ⟨hg.sigma_tshift hs hy.1, fun w hw => ?_⟩
    have k := hy.2 _ (sing_tshift hF hg h0 hs (-1) (-v) w hw)
    have e : dist y (tshift (-v) w) = dist (tshift v y) w := by
      rw [dist_eq_norm, dist_eq_norm, ← tshift_sub v, tshift_tshift]
      simp [tshift_zero]
    rwa [e] at k
  obtain ⟨⟨K, hKA, hKc, hK⟩, -⟩ := compact_mod_lattice hAc (fun y hy => by
    rw [hA] at hy; exact (sigma_subset_Omega h0.le hy.1).2.1) hAi
  obtain ⟨K', hK'⟩ : ∃ K', K' = (fun z : ℝ × (E3 × E3) => flow0 z.1 z.2) ''
    (Icc P.sf (3 / 2 * P.sf) ×ˢ K) := ⟨_, rfl⟩
  have hK'c : IsCompact K' := by
    rw [hK']
    refine (isCompact_Icc.prod hKc).image ?_
    unfold flow0; fun_prop
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Fin T.k × (Fin 3 → ℤ) → Set (E3 × E3), U = fun (n : ℕ) (a : Fin T.k × (Fin 3 → ℤ)) =>
      interior {x | ‖x.2‖ = 1 → T.IsCol x a.1 a.2 (T.tau1 x) ∧ T.NoTang x ∧
        1 / ((n : ℝ) + 1) ≤ T.cosN x a.1 a.2} := ⟨_, rfl⟩
  have hUo : ∀ n a, IsOpen (U n a) := fun n a => by rw [hU]; exact isOpen_interior
  have hUm : ∀ a, Monotone fun n => U n a := fun a n m hnm => by
    rw [hU]
    refine interior_mono fun x hx hx1 => ?_
    obtain ⟨k1, k2, k3⟩ := hx hx1
    refine ⟨k1, k2, le_trans ?_ k3⟩
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    gcongr
  have hcov : K' ⊆ ⋃ n, ⋃ a, U n a := by
    rw [hK']
    rintro _ ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩
    have hyA : y ∈ A := hKA hy
    rw [hA] at hyA
    replace hu : u ∈ Icc P.sf (3 / 2 * P.sf) := hu
    obtain ⟨hyS, hyR⟩ := hyA
    obtain ⟨w, hw, hyw⟩ := hg.exists_base hs hyS
    have hcw := hasCol_M hF hw
    have hyn : T.NoTang y := by
      by_contra h
      have := hyR y ((mem_sing_neg_one hF hg h0 hs).2 ⟨hyS, h⟩)
      rw [dist_self] at this; linarith
    have hu0 : 0 ≤ u := h0.le.trans hu.1
    have hbig : P.sf + u < P.τmin := by linarith [hu.2]
    have hnw : ¬ T.ColBy w (P.sf + u) := hg.not_colBy hw hbig
    have hny : ¬ T.ColBy y u := by rw [hyw]; exact (flow0_add_aux h0.le hu0 hnw).2.1
    have hcy : T.HasCol y := hasCol_of_finiteHorizon hF (sigma_subset_Omega h0.le hyS)
    obtain ⟨i, v, c, hc, hev⟩ := eventually_next hg (x := flow0 u y)
      (sigma_subset_Omega h0.le hyS).2.1 (fun i z => by
        rw [hyw, flow0_flow0]; exact hg.out hw (by linarith) hbig i z)
      ((hasCol_flow0 hu0 hny).2 hcy) (hyn.flow0 hu0 hny hcy)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨(i, v), ?_⟩⟩
    rw [hU]
    refine mem_interior_iff_mem_nhds.2 (hev.mono fun x hx hx1 => ?_)
    obtain ⟨k1, k2, k3⟩ := hx hx1
    exact ⟨k1, k2, hn.le.trans k3⟩
  obtain ⟨n, hn⟩ := hK'c.elim_directed_cover (fun n => ⋃ a, U n a)
    (fun n => isOpen_iUnion fun a => hUo n a) hcov
    (Monotone.directed_le fun n m hnm => iUnion_mono fun a => hUm a hnm)
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hK'c (hUo n) hn
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ε, hε, fun y hyS hyR u hu => ?_⟩
  obtain ⟨v, hv⟩ := hK y (by rw [hA]; exact ⟨hyS, hyR⟩)
  obtain ⟨⟨i, w⟩, hb⟩ := hleb (flow0 u (tshift v y)) (by rw [hK']; exact ⟨(u, _), ⟨hu, hv⟩, rfl⟩)
  refine ⟨i, w - v, fun x hx1 hx => ?_⟩
  have hm : tshift v x ∈ Metric.ball (flow0 u (tshift v y)) ε := by
    rw [mem_ball_iff_norm, flow0_tshift, tshift_sub]; exact hx
  have k := hb hm
  rw [hU] at k
  obtain ⟨k1, k2, k3⟩ := interior_subset k hx1
  have e : w = w - v + v := by abel
  simp only at k1 k3
  rw [e] at k1 k3
  rw [tau1_tshift] at k1
  exact ⟨isCol_tshift.1 k1, noTang_tshift.1 k2, by rwa [cosN_tshift] at k3⟩

/-- The states near a state with the last collision a time `u ∈ [2 s_♭, (5/2) s_♭]` ago have no contact
in the time interval `[-s_♭, s_♭]`. -/
lemma clear_near (hT : T.Adm P) : ∃ η > 0, ∀ w ∈ T.M, ∀ u ∈ Icc (2 * P.sf) (5 / 2 * P.sf),
    ∀ x : E3 × E3, ‖x - flow0 u w‖ ≤ η → ∀ v, |v| ≤ P.sf → ∀ i z,
      T.radius i < ‖x.1 + v • x.2 - T.ctr i z‖ := by
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hsf : P.sf = P.τmin / 4 := rfl
  have hκ := P.κ_pos
  obtain ⟨R, hR⟩ : ∃ R, R = P.κ⁻¹ := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ inv_pos.2 hκ
  have hRi : ∀ i, T.radius i ≤ R := fun i => by
    rw [hR]; exact (le_inv_comm₀ (T.radius_pos i) P.κ_pos).2 (hT.const.curv i)
  obtain ⟨m, hm⟩ : ∃ m, m = min (P.sf / 4) (P.sf ^ 2 / (4 * R)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm1 : m ≤ P.sf / 4 := hm ▸ min_le_left _ _
  have hm2 : 4 * R * m ≤ P.sf ^ 2 := by
    have := (le_div_iff₀ (by positivity)).1 (hm ▸ min_le_right _ _ : m ≤ P.sf ^ 2 / (4 * R))
    linarith
  refine ⟨m / (1 + P.sf), by positivity, fun w hw u hu x hx v hv i z => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hx
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  obtain ⟨s, hs⟩ : ∃ s, s = u + v := ⟨_, rfl⟩
  have hs1 : P.sf ≤ s := by rw [hs]; linarith [hu.1]
  have hs2 : s ≤ 7 / 2 * P.sf := by rw [hs]; linarith [hu.2]
  have hclose : ‖(w.1 + s • w.2) - (x.1 + v • x.2)‖ ≤ m := by
    have e : (w.1 + s • w.2) - (x.1 + v • x.2) = -((x - flow0 u w).1 + v • (x - flow0 u w).2) := by
      show _ = -((x.1 - (w.1 + u • w.2)) + v • (x.2 - w.2))
      rw [hs]; module
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have a1 := norm_fst_le (x - flow0 u w)
    have a2 := norm_snd_le (x - flow0 u w)
    have a3 := mul_le_mul hv a2 (norm_nonneg _) h0.le
    linarith
  have htri : ‖w.1 + s • w.2 - T.ctr i z‖ ≤ m + ‖x.1 + v • x.2 - T.ctr i z‖ := by
    refine le_trans ?_ (add_le_add hclose le_rfl)
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  suffices h : T.radius i + m < ‖w.1 + s • w.2 - T.ctr i z‖ by linarith
  have hri := T.radius_pos i
  obtain ⟨hp, j, z', h1, h2⟩ := hw
  by_cases e : (j, z') = (i, z)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [line_sq hp, h1]
    have b1 : 0 ≤ 2 * s * ⟪w.2, w.1 - T.ctr j z'⟫ := by
      have : 0 ≤ s := h0.le.trans hs1
      positivity
    have b2 : P.sf ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h0.le hs1 2
    have b3 : T.radius j * m ≤ R * m := mul_le_mul_of_nonneg_right (hRi j) hm0.le
    have b4 : m ^ 2 ≤ (P.sf / 4) ^ 2 := pow_le_pow_left₀ hm0.le hm1 2
    have b5 : 0 < P.sf ^ 2 := by positivity
    nlinarith
  · have h3 := hg.far h1 e
    have h4 : ‖w.1 - T.ctr i z‖ ≤ ‖w.1 + s • w.2 - T.ctr i z‖ + s := by
      have : w.1 - T.ctr i z = (w.1 + s • w.2 - T.ctr i z) - s • w.2 := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hp, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
    linarith

end Table

end Billiard3D
