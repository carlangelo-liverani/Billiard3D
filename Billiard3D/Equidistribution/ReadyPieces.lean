module

public import Billiard3D.Equidistribution.MovedPair
public import Billiard3D.Equidistribution.DiscCollisionDens
public import Billiard3D.Equidistribution.BounceLip

/-!
# The regular points and the ready pieces (Paper `app:E`, "Ready pieces", `lem:regular-points`)

We start from a
point `c` of a pair of `𝒢`, such that the points `𝓕_♭^j x`, `j ≤ M + 1`, of `Σ_♭` are `σ`-regular, and we
follow a small disc around `c` through `M + 1` collisions (`Table.follow_disc`), and then for a free
flight of duration `s_♭` (`Table.free_step`). This gives the margin, and the cone parameter `a₊`
(`Table.Cols.cone`).
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- `𝓕_♭` is Lipschitz on the points with the same next obstacle and the cosine bounded away from zero. -/
lemma Adm.Fb_lipschitz (hT : T.Adm P) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ L ≥ 1,
    ∀ y ∈ T.Sigma P.sf, ∀ y' ∈ T.Sigma P.sf, ∀ (i : Fin T.k) (z : Fin 3 → ℤ), T.IsCol y i z (T.tau1 y) →
      T.IsCol y' i z (T.tau1 y') → c₀ ≤ T.cp P.sf y → c₀ ≤ T.cp P.sf y' →
      ‖T.Fb P.sf y - T.Fb P.sf y'‖ ≤ L * ‖y - y'‖ := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨ρ, hρ, hρi⟩ := exists_pos_le_of_finset Finset.univ T.radius fun i _ => T.radius_pos i
  have hR := P.R₀_pos
  obtain ⟨L, hL, h⟩ := T.hitO_lipschitz (R := P.R₀) (m := ρ * c₀) hR.le (by positivity) h0.le
  refine ⟨1 + L, by linarith, fun y hy y' hy' i z hc hc' hp hp' => ?_⟩
  have key : ∀ y ∈ T.Sigma P.sf, T.IsCol y i z (T.tau1 y) → c₀ ≤ T.cp P.sf y → ‖y.2‖ = 1 ∧
      ‖y.1 - T.ctr i z‖ ≤ P.R₀ ∧ tanH (T.ctr i z) (T.radius i) y ≤ -(ρ * c₀) ^ 2 := by
    intro y hy hc hp
    have hΩ := sigma_subset_Omega h0.le hy
    refine ⟨hΩ.2.1, ?_, ?_⟩
    · have e : y.1 - T.ctr i z = (y.1 + T.tau1 y • y.2 - T.ctr i z) - T.tau1 y • y.2 := by abel
      have k1 := (hT.const.flight y hΩ).2
      have k2 : T.radius i ≤ P.κ⁻¹ := (le_inv_comm₀ (T.radius_pos i) P.κ_pos).2 (hT.const.curv i)
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [hc.2.1, norm_smul, hΩ.2.1, mul_one, Real.norm_eq_abs, abs_of_pos hc.1]
      unfold TableConst.R₀; linarith
    · rw [(Fb_eq_hitO hF hg h0 hs hy hc).2.1]
      have := mul_le_mul (hρi i (Finset.mem_univ i)) hp hc₀.le (T.radius_pos i).le
      exact neg_le_neg (pow_le_pow_left₀ (by positivity) this 2)
  obtain ⟨a1, a2, a3⟩ := key y hy hc hp
  obtain ⟨b1, b2, b3⟩ := key y' hy' hc' hp'
  rw [(Fb_eq_hitO hF hg h0 hs hy hc).1, (Fb_eq_hitO hF hg h0 hs hy' hc').1]
  refine (h (i, z) y y' a1 b1 a2 b2 a3 b3).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The points of a small disc around a regular point have their next collision with the same obstacle,
and the cosine is bounded away from zero. -/
lemma regular_disc (hT : T.Adm P) {σ : ℝ} (hσ : 0 < σ) : ∃ c₀ > 0, ∃ r₁ > 0,
    ∀ {ℓ : StdPair} {ξ₀ : E2} {r : ℝ}, T.IsPair P ℓ → 0 < r → r ≤ r₁ → Metric.ball ξ₀ r ⊆ ℓ.D →
      (∀ w ∈ T.Sing P.sf (-1), σ ≤ dist (T.xf P.sf ℓ.toStdGraph ξ₀) w) →
      ∃ i z, ∀ ξ ∈ Metric.ball ξ₀ r, T.NoTang (T.xf P.sf ℓ.toStdGraph ξ) ∧
        T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        c₀ ≤ T.cp P.sf (T.xf P.sf ℓ.toStdGraph ξ) := by
  have hF := hT.const.finiteHorizon
  have hg := hT.const.sep
  have h0 := P.sf_pos
  have hs := P.sf_lt_τmin
  obtain ⟨Ch, hCh, hn⟩ := near_tangency hF hg h0 hs
  obtain ⟨C, hC, hch⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  obtain ⟨a, ha⟩ : ∃ a, a = min (σ / 2) (σ / (2 * Ch)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ σ / 2 := ha ▸ min_le_left _ _
  have ha2 : Ch * a ≤ σ / 2 := by
    have := mul_le_mul_of_nonneg_left (ha ▸ min_le_right _ _ : a ≤ σ / (2 * Ch)) hCh.le
    have e : Ch * (σ / (2 * Ch)) = σ / 2 := by field_simp
    linarith
  have hC0 : 0 < C := by linarith
  refine ⟨√a, Real.sqrt_pos.2 ha0, a / C, by positivity, fun {ℓ ξ₀ r} hℓ hr hr1 hb hreg => ?_⟩
  have hξ₀ := hb (Metric.mem_ball_self hr)
  have hz := hℓ.isPre.xf_mem hT hξ₀
  obtain ⟨i, v, -, h⟩ := hn a (√a) ha0 (Real.sqrt_pos.2 ha0) _ hz fun w hw => by
    rw [Real.sq_sqrt ha0.le]
    have := (hreg w hw).trans (dist_le_add_norm _ _)
    linarith
  have hlip : ∀ ξ ∈ Metric.ball ξ₀ r,
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ₀‖ ≤ a := fun ξ hξ => by
    refine (hch P ℓ rfl rfl rfl hT hℓ ξ (hb hξ) ξ₀ hξ₀).2.2.trans ?_
    have := (mem_ball_iff_norm.1 hξ).le.trans hr1
    rwa [le_div_iff₀ hC0, mul_comm] at this
  refine ⟨i, v, fun ξ hξ => ?_⟩
  have hx := hℓ.isPre.xf_mem hT (hb hξ)
  have hl := hlip ξ hξ
  obtain ⟨k1, k2⟩ := h _ hx ((norm_fst_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ₀)).trans hl)
    ((norm_snd_le (T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ₀)).trans hl)
  refine ⟨?_, k1, ?_⟩
  · by_contra hnt
    have k := hreg _ ((mem_sing_neg_one hF hg h0 hs).2 ⟨hx, hnt⟩)
    rw [dist_comm, dist_eq_norm] at k
    linarith
  · rw [cp_eq_hit hF hg h0 hs hx k1]
    exact k2

/-- A small disc around a regular point, through the next collision. -/
lemma collision_disc (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {σ : ℝ} (hσ : 0 < σ) : ∃ r₀ > 0, ∃ K ≥ 1, ∀ {ℓ : StdPair} {c : E2} {r : ℝ},
      T.IsPair P ℓ → 0 < r → r ≤ r₀ → Metric.ball c r ⊆ ℓ.D →
      (∀ w ∈ T.Sing P.sf (-1), σ ≤ dist (T.xf P.sf ℓ.toStdGraph c) w) →
      ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 r ∧ Y 0 = c ∧
        ℓ.Link ℓ₁ Y m ∧
        (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball c r ∧
          T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
        (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ ‖ζ - ζ'‖ ∧ ‖ζ - ζ'‖ ≤ K * ‖Y ζ - Y ζ'‖) ∧
        T.Cols P 1 ℓ ℓ₁ Y ∧ ∀ ζ ∈ ℓ₁.D, T.back (ℓ₁.phase ζ) ≤ 3 / 2 * P.sf := by
  obtain ⟨c₀, hc₀, r₁, hr₁, hreg⟩ := regular_disc hT hσ
  obtain ⟨r₂, hr₂, -, hstep⟩ := disc_dens_collision' hT hc hc₀
  obtain ⟨L, hL, hFb⟩ := hT.Fb_lipschitz hc₀
  obtain ⟨C, hC, hch⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hν1 := P.νe_lt_one P.a_pos
  have hC0 : 0 < C := by linarith
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C * (L * C), ?_, fun {ℓ c r} hℓ hr hr0 hb hσ' => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hL hC)
  obtain ⟨i, z, hcol⟩ := hreg hℓ hr (hr0.trans (min_le_left _ _)) hb hσ'
  obtain ⟨ℓ₁, Y, m, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hstep hℓ.isPre hr (hr0.trans (min_le_right _ _)) hb fun ξ hξ =>
      ⟨(hℓ.isPre.flat_next hT (hb hξ)).2.2.2 (hcol ξ hξ).1, (hcol ξ hξ).2⟩
  refine ⟨ℓ₁, Y, m, h1, h2, h3, h4, h5, fun ζ hζ ζ' hζ' => ⟨?_, ?_⟩, h7, h8⟩
  · exact (h6 ζ hζ ζ' hζ').trans (mul_le_of_le_one_left (norm_nonneg _) hν1.le)
  · obtain ⟨a1, a2⟩ := h5 ζ hζ
    obtain ⟨b1, b2⟩ := h5 ζ' hζ'
    have k1 := (hch P ℓ₁ rfl rfl rfl hT h1 ζ hζ ζ' hζ').2.1
    rw [a2, b2, inv_mul_le_iff₀ hC0] at k1
    have k2 := hFb _ (hℓ.isPre.xf_mem hT (hb a1)) _ (hℓ.isPre.xf_mem hT (hb b1)) i z (hcol _ a1).2.1
      (hcol _ b1).2.1 (hcol _ a1).2.2 (hcol _ b1).2.2
    have k3 := (hch P ℓ rfl rfl rfl hT hℓ _ (hb a1) _ (hb b1)).2.2
    calc _ ≤ C * (L * (C * ‖Y ζ - Y ζ'‖)) := k1.trans (by gcongr; exact k2.trans (by gcongr))
      _ = _ := by ring

/-- A small disc around a point, through `N` collisions. -/
lemma follow_disc (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {σ : ℝ} (hσ : 0 < σ) (N : ℕ) : ∃ r₀ > 0, ∃ K ≥ 1, ∀ {ℓ : StdPair} {c : E2} {r : ℝ},
      T.IsPair P ℓ → 0 < r → r ≤ r₀ → Metric.ball c r ⊆ ℓ.D →
      (∀ j ≤ N, ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)) w) →
      ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 r ∧ Y 0 = c ∧
        ℓ.Link ℓ₁ Y m ∧
        (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball c r ∧
          T.xf P.sf ℓ₁.toStdGraph ζ = (T.Fb P.sf)^[N + 1] (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
        (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ ‖ζ - ζ'‖ ∧ ‖ζ - ζ'‖ ≤ K * ‖Y ζ - Y ζ'‖) ∧
        T.Cols P (N + 1) ℓ ℓ₁ Y ∧ ∀ ζ ∈ ℓ₁.D, T.back (ℓ₁.phase ζ) ≤ 3 / 2 * P.sf := by
  obtain ⟨r₁, hr₁, K₁, hK₁, h₁⟩ := collision_disc hT hc hσ
  induction N with
  | zero =>
    refine ⟨r₁, hr₁, K₁, hK₁, fun {ℓ c r} hℓ hr hr0 hb hreg => ?_⟩
    exact h₁ hℓ hr hr0 hb (hreg 0 le_rfl)
  | succ N ih =>
    obtain ⟨r₀, hr₀, K, hK, h₀⟩ := ih
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, K₁ * K, one_le_mul_of_one_le_of_one_le hK₁ hK,
      fun {ℓ c r} hℓ hr hr0 hb hreg => ?_⟩
    obtain ⟨ℓ₁, Y, m, a1, a2, a3, a4, a5, a6, a7, -⟩ :=
      h₀ hℓ hr (hr0.trans (min_le_left _ _)) hb fun j hj => hreg j (by omega)
    have h0 : (0 : E2) ∈ ℓ₁.D := a2 ▸ Metric.mem_ball_self hr
    obtain ⟨ℓ₂, Y₂, m₂, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
      h₁ (c := 0) a1 hr (hr0.trans (min_le_right _ _)) a2.ge (by
        rw [(a5 0 h0).2, a3]; exact hreg (N + 1) le_rfl)
    refine ⟨ℓ₂, Y ∘ Y₂, m * m₂, b1, b2, by simp [b3, a3],
      a4.trans b4 (b2 ▸ Metric.isOpen_ball) (a2 ▸ Metric.isOpen_ball), fun ζ hζ => ?_,
      fun ζ hζ ζ' hζ' => ?_, a7.trans hT a1.isPre b7 b4.maps, b8⟩
    · have m1 := b4.maps hζ
      refine ⟨(a5 _ m1).1, ?_⟩
      rw [(b5 ζ hζ).2, (a5 _ m1).2, Function.iterate_succ_apply' _ (N + 1)]
      rfl
    · have m1 := b4.maps hζ
      have m2 := b4.maps hζ'
      refine ⟨(a6 _ m1 _ m2).1.trans (b6 ζ hζ ζ' hζ').1, (b6 ζ hζ ζ' hζ').2.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (a6 _ m1 _ m2).2 (by linarith)

/-- After `M + 1` collisions the parameter of the cone is `a₊`. -/
lemma Cols.cone (hT : T.Adm P) {ℓ ℓ' : StdPair} {Y : E2 → E2} (hℓ : T.IsPair P ℓ)
    (hm : ∀ ζ ∈ ℓ'.D, Y ζ ∈ ℓ.D) {N : ℕ} (hN : P.M ≤ N) (h : T.Cols P (N + 1) ℓ ℓ' Y) :
    LocalCone P.aplus P.b ℓ'.leaf := by
  obtain ⟨s, h1, h2, h3⟩ := h
  obtain ⟨W, hW⟩ : ∃ W, W = (fun ζ => ℓ.phase (Y ζ)) '' ℓ'.D := ⟨_, rfl⟩
  have hWl : W ⊆ ℓ.leaf := by
    rw [hW]; rintro _ ⟨ζ, hζ, rfl⟩; exact ℓ.mem_leaf (hm ζ hζ)
  have hΩ : ℓ.leaf ⊆ T.Omega := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hℓ.isPre.mem_Omega hT hξ
  have sub : ∀ {a b : ℝ} {A B : Set (E3 × E3)}, A ⊆ B → LocalCone a b B → LocalCone a b A :=
    fun hAB hB => ⟨fun x hx x' hx' => hB.1 x (hAB hx) x' (hAB hx'),
      fun x hx x' hx' => hB.2 x (hAB hx) x' (hAB hx')⟩
  have k := hT.const.secant_block_good (hWl.trans hΩ) (t := s) (δ₀ := s - P.τmin / 4) P.a_pos.le P.b_pos.le
    (sub hWl hℓ.std.isGen.graph.cone) (by
      rw [hW]; rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩
      exact ⟨N, hN, h3 ζ hζ ζ' hζ'⟩) (by
      rw [hW]; rintro _ ⟨ζ, hζ, rfl⟩; exact (h2 ζ hζ).2)
  have hl : ℓ'.leaf ⊆ T.flow s '' W := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [hW]
    exact ⟨_, ⟨ζ, hζ, rfl⟩, (h2 ζ hζ).1.symm⟩
  exact sub hl (k.mono le_rfl (by have := P.b_le; linarith))

/-- A free flight of duration `s_♭`, if the last collision was less than `(3/2) s_♭` before. -/
lemma free_step (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c) :
    ∃ r₀ > 0, ∀ {ℓ : StdPair} {r : ℝ}, T.IsPair P ℓ → 0 < r → r ≤ r₀ → ℓ.D = Metric.ball 0 r →
      (∀ ζ ∈ ℓ.D, T.back (ℓ.phase ζ) ≤ 3 / 2 * P.sf) →
      ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 r ∧ Y 0 = 0 ∧
        ℓ.Link ℓ₁ Y m ∧
        (∀ ζ ∈ ℓ₁.D, T.xf P.sf ℓ₁.toStdGraph ζ = T.xf P.sf ℓ.toStdGraph (Y ζ)) ∧
        (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ ‖ζ - ζ'‖) ∧
        T.Cols P 0 ℓ ℓ₁ Y ∧ ∀ ζ ∈ ℓ₁.D, 2 * P.sf ≤ T.back (ℓ₁.phase ζ) ∧
          T.back (ℓ₁.phase ζ) ≤ 5 / 2 * P.sf := by
  obtain ⟨r₁, hr₁, -, hstep⟩ := disc_dens_step hT hc one_pos
  have hsf : P.sf = P.τmin / 4 := rfl
  have hs := P.sf_pos
  have hν1 := P.νe_lt_one P.a_pos
  refine ⟨r₁, hr₁, fun {ℓ r} hℓ hr hr1 hD hb => ?_⟩
  have hpre := hℓ.isPre
  have hpast : ∀ ζ ∈ ℓ.D, ∃ w u, T.PastAt (ℓ.phase ζ) (Uop u 0) P.sf w u 0 ∧
      T.back (ℓ.phase ζ) = u ∧ ¬ T.ColBy (ℓ.phase ζ) (P.sf + P.τmin / 4) := fun ζ hζ => by
    obtain ⟨w, u, hw⟩ := hpre.past hT hζ
    have hu := hw.back_eq hs
    refine ⟨w, u, hw, hu, ?_⟩
    have k := hb ζ hζ
    rw [hu] at k
    rw [hw.eq]
    exact (flow0_add_aux (hs.le.trans hw.le) (by linarith)
      (hT.const.sep.not_colBy (MPos_subset_M hw.mem) (by linarith))).2.1
  have h0 : (0 : E2) ∈ ℓ.D := hD ▸ Metric.mem_ball_self hr
  obtain ⟨_, i, z, -⟩ := (hT.const.flight _ (hpre.mem_Omega hT h0)).1
  have hfree : T.TypeF ℓ.toStdGraph P.sf := fun ζ hζ hcb => by
    obtain ⟨-, -, -, -, h⟩ := hpast ζ hζ
    exact h (hcb.mono (by linarith))
  have hstepOn : T.IsStepOn P.toTableConst ℓ.toStdGraph P.sf i z :=
    ⟨le_rfl, P.sf_lt_τmin.le.trans P.τmin_le, (hpre.ready hT).not_colNow, fun ζ hζ hcb => by
      obtain ⟨-, -, -, -, h⟩ := hpast ζ hζ
      exact absurd hcb h⟩
  have hst : T.StarStep P ℓ P.sf i z ℓ.D :=
    ⟨hT.const, hℓ.std.isGen, hT.δ_le_gr, hstepOn, .inr ⟨.inl hfree, rfl⟩⟩
  obtain ⟨ℓ₀, s, d1, d2, d3⟩ := hpre.desc
  obtain ⟨ℓ₁, Y, m, e, hstd, hch, hY, hL, hp, hl⟩ := hstep d1 d2 d3 hst hℓ.std.toIsStdPair hr hr1
    hD.ge fun ⟨ξ, hξ, hcb⟩ => absurd hcb (hfree ξ hξ)
  refine ⟨ℓ₁, Y, m, hℓ.child hch hstd, e, hY, hL, fun ζ hζ => ?_, fun ζ hζ ζ' hζ' =>
    (hl ζ hζ ζ' hζ').trans (mul_le_of_le_one_left (norm_nonneg _) hν1.le),
    hst.cols (fun ζ hζ => ⟨hL.maps hζ, (hp ζ hζ).2⟩) fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · exact (hpre.flat_child hT hch (hL.maps hζ) (hp ζ hζ).2).1 (hfree _ (hL.maps hζ))
  · exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp only [cTime]; exact hs.le, by
      simpa [cTime] using hfree _ (hL.maps hζ)⟩
  · obtain ⟨w, u, hw, hu, -⟩ := hpast _ (hL.maps hζ)
    have hn := hfree _ (hL.maps hζ)
    rw [(hp ζ hζ).2, flow_eq_flow0 hn, (hw.free_flight hs.le hs.le hn).back_eq hs]
    have k := hb _ (hL.maps hζ)
    rw [hu] at k
    constructor <;> linarith [hw.le]

/-- **Paper `lem:regular-points`** (part 2 of 2: second statement) The ready piece `ℓ₁` around a good centre `c`. The paper
takes the image of the whole disc `B(c,r)`, parametrised by `B(c,r)`; here the domain of `ℓ₁` is the disc
`B(0,r)` in its own chart, and `Y` is the inverse of the parametrisation: it maps `B(0,r)` into `B(c,r)`.
The common time `T` of the paper is not stated: only the points `𝓕_♭^{M+1}` of the orbits are used. -/
theorem ready_piece (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    {σ : ℝ} (hσ : 0 < σ) : ∃ r₀ > 0, ∃ K ≥ 1, ∀ {ℓ : StdPair} {c : E2} {r : ℝ},
      T.IsPair P ℓ → 0 < r → r ≤ r₀ → Metric.ball c r ⊆ ℓ.D →
      (∀ j ≤ P.M + 1, ∀ w ∈ T.Sing P.sf (-1),
        σ ≤ dist ((T.Fb P.sf)^[j] (T.xf P.sf ℓ.toStdGraph c)) w) →
      ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.ReadyPiece P σ r ℓ₁ ∧ ℓ.Link ℓ₁ Y m ∧ Y 0 = c ∧
        (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball c r ∧
          T.xf P.sf ℓ₁.toStdGraph ζ = (T.Fb P.sf)^[P.M + 1] (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
        ∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ ‖ζ - ζ'‖ ∧ ‖ζ - ζ'‖ ≤ K * ‖Y ζ - Y ζ'‖ := by
  obtain ⟨r₁, hr₁, K, hK, h₁⟩ := follow_disc hT hc hσ P.M
  obtain ⟨r₂, hr₂, h₂⟩ := free_step hT hc
  obtain ⟨C, hC, hch⟩ := T.flat_chart P.toTableConst P.a_pos P.b_pos
  have hC0 : 0 < C := by linarith
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C * C * K, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hC) hK, fun {ℓ c r} hℓ hr hr0 hb hreg => ?_⟩
  obtain ⟨ℓ₁, Y, m, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h₁ hℓ hr (hr0.trans (min_le_left _ _)) hb
    fun j hj => hreg j (by omega)
  obtain ⟨ℓ₂, Y₂, m₂, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    h₂ a1 hr (hr0.trans (min_le_right _ _)) a2 a8
  have hL := a4.trans b4 (b2 ▸ Metric.isOpen_ball) (a2 ▸ Metric.isOpen_ball)
  have hx : ∀ ζ ∈ ℓ₂.D, T.xf P.sf ℓ₂.toStdGraph ζ =
      (T.Fb P.sf)^[P.M + 1] (T.xf P.sf ℓ.toStdGraph ((Y ∘ Y₂) ζ)) := fun ζ hζ => by
    rw [b5 ζ hζ, (a5 _ (b4.maps hζ)).2]; rfl
  have h0 : (0 : E2) ∈ ℓ₂.D := b2 ▸ Metric.mem_ball_self hr
  have hcone := (a7.trans hT a1.isPre b7 b4.maps).cone hT hℓ hL.maps le_rfl
  have hden := (Params.isStdPairOf_iff.1 b1.std).2
  refine ⟨ℓ₂, Y ∘ Y₂, m * m₂, ⟨⟨⟨{ b1.std.isGen.graph with cone := hcone }, hden⟩, b1.std.inConfig⟩,
    b1.ready hT, b2,
    fun ξ hξ => (b8 ξ hξ).1, fun ξ hξ => (b8 ξ hξ).2, ?_⟩, hL, by simp [b3, a3],
    fun ζ hζ => ⟨(a5 _ (b4.maps hζ)).1, hx ζ hζ⟩, fun ζ hζ ζ' hζ' => ?_⟩
  · rw [hx 0 h0]
    simp only [Function.comp_apply, b3, a3]
    exact hreg _ le_rfl
  · have m1 := b4.maps hζ
    have m2 := b4.maps hζ'
    refine ⟨(a6 _ m1 _ m2).1.trans (b6 ζ hζ ζ' hζ'), ?_⟩
    have k1 := (hch P ℓ₂ rfl rfl rfl hT b1 ζ hζ ζ' hζ').2.1
    rw [b5 ζ hζ, b5 ζ' hζ', inv_mul_le_iff₀ hC0] at k1
    have k2 := (hch P ℓ₁ rfl rfl rfl hT a1 _ m1 _ m2).2.2
    have k3 := (a6 _ m1 _ m2).2
    calc _ ≤ C * (C * (K * ‖Y (Y₂ ζ) - Y (Y₂ ζ')‖)) := k1.trans (by gcongr; exact k2.trans (by gcongr))
      _ = _ := by simp only [Function.comp_apply]; ring

end Table

end Billiard3D
