module

public import Billiard3D.CLT.DiscChainFirst
public import Billiard3D.CLT.DiscChainLoop
public import Billiard3D.CLT.SourceStates

/-!
# The points of one source that follow a periodic orbit (for Paper `lem:CLT-tube`)

`Table.source_chain`: the directions of a source whose orbit follows the track for the times
`1,…,L+1` are contained in one piece of a disc of the source front, which is mapped, after `L+2`
collisions, to a disc of a radius that depends only on `ε`; all the points of the piece follow the
track.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric RealInnerProductSpace
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- The directions of the source `(i,n)` whose orbit follows `O` up to the time `L+1`. -/
def follow (T : Table) (s d : ℝ) (O : ℕ → E3 × E3) (i : Fin T.k) (n : E3) (ε : ℝ) (L : ℕ) :
    Set E3 :=
  {p | ‖p‖ = 1 ∧ p ∈ T.srcDir d i n ∧ ∃ v, ∀ j, 1 ≤ j → j ≤ L + 1 →
    ‖(T.Fb s)^[j] (T.srcPt s d i n p) - tshift v (O j)‖ < ε}

lemma measurableSet_srcDir (T : Table) (d : ℝ) (i : Fin T.k) (n : E3) :
    MeasurableSet (T.srcDir d i n) :=
  (measurableSet_lt (f := fun _ => (0 : ℝ)) (g := fun p : E3 => ⟪p, n⟫) measurable_const
    (by fun_prop)).inter ((measurableSet_meets (c := T.ctr i 0) (r := T.radius i)).preimage
      (by fun_prop : Measurable fun p : E3 => (T.ctr i 0 + (T.radius i + d) • n, p)))

/-- The points of a source are in `Σ_♭`. -/
lemma srcPt_mem_sigma (hT : T.Adm P) {d : ℝ} (hd : 0 < d)
    (hds : ∀ i, 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2) {i : Fin T.k} {n p : E3} (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (h : p ∈ T.srcDir d i n) : T.srcPt P.sf d i n p ∈ T.Sigma P.sf :=
  (Xi_eq_Fb_srcPt hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin hd (hds i) hn
    ((mem_srcO_iff hd hn).2 ⟨hp, h⟩)).1

/-- The last obstacle of the points of a source. -/
lemma lastObs_srcPt {s d : ℝ} {i : Fin T.k} {n p : E3} (hp : ‖p‖ = 1) (h : p ∈ T.srcDir d i n) :
    T.LastObs s (T.srcPt s d i n p) i 0 := by
  rw [LastObs, srcPt, flow0_neg_flow0]
  exact (exitAt_spec (T.radius_pos i) (y := (T.ctr i 0 + (T.radius i + d) • n, p)) hp h.2).1

/-- The chain of the discs which contains all the directions of a source that follow a track. -/
theorem source_chain (hT : T.Adm P) (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c)
    (hZ : 2 * P.sf⁻¹ ≤ P.Z) {d : ℝ} (hd : 0 < d)
    (hds : ∀ i, 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2)
    {O : ℕ → E3 × E3} {ρ c Λ : ℝ} (h : T.IsTrack P.sf O ρ c Λ)
    (hback : ∀ η > 0, ∃ ε > 0, ∀ x ∈ T.Sigma P.sf, ∀ v, ‖T.Fb P.sf x - tshift v (O 1)‖ ≤ ε →
      ‖x - tshift v (O 0)‖ ≤ η) {Ch : ℝ} (hCh1 : 1 ≤ Ch)
    (hCh : ∀ ℓ, T.IsPair P ℓ → ∀ ξ ∈ ℓ.D, ∀ ξ' ∈ ℓ.D,
      ‖ξ - ξ'‖ ≤ Ch * ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ∧
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ξ'‖ ≤ Ch * ‖ξ - ξ'‖) :
    ∃ ε₁ > 0, ∀ ε > 0, ε ≤ ε₁ → ∀ (i : Fin T.k) (n : E3) (L : ℕ), ‖n‖ = 1 →
      (T.follow P.sf d O i n ε L).Nonempty →
    ∃ (ℓ₀ ℓ : StdPair) (Y : E2 → E2) (m : ℝ) (X : E2 → E3) (A : Set E2) (M : ℝ),
      T.Chain P Ch A ℓ₀ ℓ Y m (L + 2) (8 * Ch ^ 3 * Λ * ε) ∧ 0 < M ∧
      ContinuousOn (fun ζ => T.xf P.sf ℓ₀.toStdGraph (Y ζ)) ℓ.D ∧
      (∀ ζ ∈ ℓ.D, ‖X ζ‖ = 1 ∧ X ζ ∈ T.srcDir d i n ∧
        T.xf P.sf ℓ₀.toStdGraph (Y ζ) = T.srcPt P.sf d i n (X ζ) ∧
        ∃ v, ∀ j, 1 ≤ j → j ≤ L + 1 →
          ‖(T.Fb P.sf)^[j] (T.srcPt P.sf d i n (X ζ)) - tshift v (O j)‖ <
            Ch * (8 * Ch ^ 3 * Λ * ε) + ε) ∧
      (∀ Φ : E3 → ℝ≥0∞, Measurable Φ → ENNReal.ofReal M * ∫⁻ ζ, Φ (X ζ) ∂ℓ.chartMeas ≤
        ∫⁻ p in T.srcDir d i n, Φ p * ENNReal.ofReal ⟪n, p⟫ ∂area) ∧
      ∀ Φ : E3 → ℝ≥0∞, Measurable Φ → (∀ p, ‖p‖ = 1 → p ∈ T.srcDir d i n → Φ p ≠ 0 →
        p ∈ T.follow P.sf d O i n ε L) →
        ∫⁻ p in T.srcDir d i n, Φ p * ENNReal.ofReal ⟪n, p⟫ ∂area =
          ENNReal.ofReal M * ∫⁻ ζ, Φ (X ζ) ∂ℓ.chartMeas := by
  have hsf := P.sf_pos
  have hρ := h.ρ_pos
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  have hΛ := h.one_le
  obtain ⟨r₁, hr₁, hchain⟩ := exists_chain hT hc h hCh1 hCh
  obtain ⟨R₀, hR₀, hR₁, K₁, hK₁, hfirst⟩ := first_disc hT hZ hd hds h.c_pos (half_pos hρ) hr₁
  obtain ⟨κ, hκ, ε₂, hε₂, hchain⟩ := hchain R₀ K₁ hR₀ hR₁ hK₁
  obtain ⟨η, hη⟩ : ∃ η, η = min (ρ / 2) (min (κ / (2 * P.sf)) (R₀ / (4 * P.sf))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ ρ / 2 := hη ▸ min_le_left _ _
  have hη2 : 2 * η * P.sf ≤ κ := by
    have : η ≤ κ / (2 * P.sf) := hη ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη3 : 2 * η * P.sf < R₀ := by
    have : η ≤ R₀ / (4 * P.sf) := hη ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨ε₃, hε₃, hb⟩ := hback η hη0
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun ε hε hε1 i n L hn hne => ?_⟩
  have hε2 := hε1.trans (min_le_left _ _)
  have hε3 := hε1.trans (min_le_right _ _)
  -- the points that follow the track are close, at the time 0
  have hclose : ∀ p, ‖p‖ = 1 → p ∈ T.srcDir d i n → ∀ v,
      (∀ j, 1 ≤ j → j ≤ L + 1 →
        ‖(T.Fb P.sf)^[j] (T.srcPt P.sf d i n p) - tshift v (O j)‖ < ε) →
      ‖T.srcPt P.sf d i n p - tshift v (O 0)‖ ≤ η := fun p hp hpd v hv =>
    hb _ (srcPt_mem_sigma hT hd hds hn hp hpd) v ((hv 1 le_rfl (by omega)).le.trans hε3)
  obtain ⟨p₀, hp₀, hp₀d, v, hv⟩ := hne
  have hx₀ := hclose p₀ hp₀ hp₀d v hv
  have hx₀S := srcPt_mem_sigma hT hd hds hn hp₀ hp₀d
  obtain ⟨ℓ₀, V, M, Q, a1, a2, a3, a4, a5, a5c, a6, a7, a8, a9, a10⟩ := hfirst i n p₀ hn hp₀ hp₀d
    (h.cm_ge 0 v _ hx₀S (hx₀.trans (by linarith)))
  have h0 : (0 : E2) ∈ ℓ₀.D := a2 ▸ mem_ball_self hR₀
  have e0 : T.xf P.sf ℓ₀.toStdGraph 0 = T.srcPt P.sf d i n p₀ := by rw [(a5 0 h0).2.2.1, a4]
  -- all the points of `follow` are in the disc
  have hfol : ∀ p ∈ T.follow P.sf d O i n ε L, ‖p - p₀‖ ≤ 2 * η ∧ ∀ j, 1 ≤ j → j ≤ L + 1 →
      ‖(T.Fb P.sf)^[j] (T.srcPt P.sf d i n p) - (T.Fb P.sf)^[j] (T.srcPt P.sf d i n p₀)‖ ≤
        2 * ε := by
    rintro p ⟨hp, hpd, v', hv'⟩
    have hx := hclose p hp hpd v' hv'
    have hvv : v = v' := h.last 0 v v' _ hx₀S _ (srcPt_mem_sigma hT hd hds hn hp hpd)
      (hx₀.trans (by linarith)) (hx.trans (by linarith))
      ⟨i, 0, lastObs_srcPt hp₀ hp₀d, lastObs_srcPt hp hpd⟩
    subst hvv
    constructor
    · have k1 := norm_sub_le_norm_sub_add_norm_sub (T.srcPt P.sf d i n p) (tshift v (O 0))
        (T.srcPt P.sf d i n p₀)
      rw [norm_sub_rev (tshift v (O 0))] at k1
      have k2 : ‖p - p₀‖ ≤ ‖T.srcPt P.sf d i n p - T.srcPt P.sf d i n p₀‖ :=
        norm_snd_le (T.srcPt P.sf d i n p - T.srcPt P.sf d i n p₀)
      linarith
    · intro j hj hj'
      have k1 := norm_sub_le_norm_sub_add_norm_sub ((T.Fb P.sf)^[j] (T.srcPt P.sf d i n p))
        (tshift v (O j)) ((T.Fb P.sf)^[j] (T.srcPt P.sf d i n p₀))
      rw [norm_sub_rev (tshift v (O j))] at k1
      linarith [hv j hj hj', hv' j hj hj']
  obtain ⟨A, hA⟩ : ∃ A, A = {ξ | ξ ∈ ℓ₀.D ∧ V ξ ∈ T.follow P.sf d O i n ε L} := ⟨_, rfl⟩
  obtain ⟨ℓ, Y, m, H⟩ := hchain ε hε hε2 (v := v) (N := L) (A := A) a1 a2
    (fun ξ hξ => ⟨(a5 ξ hξ).2.2.2.2, by
      have k1 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ₀.toStdGraph ξ)
        (T.xf P.sf ℓ₀.toStdGraph 0) (tshift v (O 0))
      have k2 := (a5 ξ hξ).2.2.2.1
      rw [e0] at k1 k2
      linarith⟩)
    (fun j hj hj' => by rw [e0]; exact (hv j hj hj').le)
    (fun ξ hξ => by
      rw [hA] at hξ
      obtain ⟨hξD, hξf⟩ := hξ
      obtain ⟨k1, k2⟩ := hfol _ hξf
      refine ⟨(a7 ξ hξD).trans ((mul_le_mul_of_nonneg_right k1 hsf.le).trans hη2), hξD, ?_⟩
      rw [e0, (a5 ξ hξD).2.2.1]
      exact k2)
  have hDm : MeasurableSet ℓ.D := H.dom ▸ measurableSet_ball
  have hD₀m : MeasurableSet ℓ₀.D := a2 ▸ measurableSet_ball
  have hDo : IsOpen ℓ.D := H.dom ▸ isOpen_ball
  have hYD : MeasurableSet (Y '' ℓ.D) := (H.link.opn _ subset_rfl hDo).measurableSet
  have hYsub : Y '' ℓ.D ⊆ ℓ₀.D := H.link.maps.image_subset
  have hrad : 0 < 8 * Ch ^ 3 * Λ * ε := by positivity
  have hn1 : (0 : E2) ∈ ℓ.D := H.dom ▸ mem_ball_self hrad
  -- the integrals over the piece
  have hQd : T.srcDir d i n ∩ Q =ᵐ[area] Q := by
    filter_upwards [ae_area] with p hp
    refine ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
    obtain ⟨ξ, hξ, rfl⟩ := (a9 p hp).1 k
    exact (a5 ξ hξ).2.1
  have hpiece : ∀ Φ : E3 → ℝ≥0∞, ENNReal.ofReal (M * m) * ∫⁻ ζ, Φ (V (Y ζ)) ∂ℓ.chartMeas =
      ENNReal.ofReal M * ∫⁻ ξ in Y '' ℓ.D, Φ (V ξ) * ENNReal.ofReal (ℓ₀.ρ ξ) := fun Φ => by
    rw [ENNReal.ofReal_mul a3.le, mul_assoc, ← H.link.int fun ξ => Φ (V ξ)]
    have hρm : AEMeasurable (fun ζ => ENNReal.ofReal (ℓ.ρ ζ)) (volume.restrict ℓ.D) :=
      H.pair.std.isGen.toIsGenStdPair.integrableOn_ρ.aestronglyMeasurable.aemeasurable
        |>.ennreal_ofReal
    rw [StdPair.chartMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hρm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [Pi.mul_apply, mul_comm]
  have hSm := T.measurableSet_srcDir d i n
  refine ⟨ℓ₀, ℓ, Y, m, fun ζ => V (Y ζ), A, M * m, H, mul_pos a3 H.link.pos,
    a5c.comp H.link.cont H.link.maps, fun ζ hζ => ?_,
    fun Φ hΦ => ?_, fun Φ hΦ hsupp => ?_⟩
  · have hY := H.link.maps hζ
    obtain ⟨b1, b2, b3, -⟩ := a5 _ hY
    refine ⟨b1, b2, b3, v, fun j hj hj' => ?_⟩
    have k1 := H.hist ζ hζ 0 hn1 j hj (by omega)
    rw [H.base, e0, b3, sub_zero] at k1
    have k2 : ‖ζ‖ ≤ 8 * Ch ^ 3 * Λ * ε := by
      rw [H.dom] at hζ; exact (mem_ball_zero_iff.1 hζ).le
    have k3 : Ch * P.νe P.a ^ (L + 2 - j) * ‖ζ‖ ≤ Ch * (8 * Ch ^ 3 * Λ * ε) := by
      refine mul_le_mul ?_ k2 (norm_nonneg _) (by linarith)
      exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ hν.le hν1.le)
    have k4 := norm_sub_le_norm_sub_add_norm_sub
      ((T.Fb P.sf)^[j] (T.srcPt P.sf d i n (V (Y ζ))))
      ((T.Fb P.sf)^[j] (T.srcPt P.sf d i n p₀)) (tshift v (O j))
    linarith [hv j hj hj']
  · rw [hpiece]
    refine (mul_le_mul_right (lintegral_mono_set hYsub) _).trans ?_
    rw [← a10 Φ hΦ, ← setLIntegral_congr hQd]
    exact lintegral_mono_set inter_subset_left
  · rw [hpiece]
    have k1 : ∫⁻ ξ in Y '' ℓ.D, Φ (V ξ) * ENNReal.ofReal (ℓ₀.ρ ξ) =
        ∫⁻ ξ in ℓ₀.D, Φ (V ξ) * ENNReal.ofReal (ℓ₀.ρ ξ) := by
      rw [← setLIntegral_indicator_sub hYsub hYD]
      refine setLIntegral_congr_fun hD₀m fun ξ hξ => ?_
      by_cases hm : ξ ∈ Y '' ℓ.D
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]
        obtain ⟨b1, b2, -⟩ := a5 ξ hξ
        have : Φ (V ξ) = 0 := by
          by_contra hne
          exact hm (H.cover (hA ▸ ⟨hξ, hsupp _ b1 b2 hne⟩))
        rw [this, zero_mul]
    rw [k1, ← a10 Φ hΦ, ← setLIntegral_congr hQd, inter_comm, ← lintegral_indicator hSm,
      ← lintegral_indicator (a8.inter hSm)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_area] with p hp
    have hiff : p ∈ Q ∩ T.srcDir d i n ↔ p ∈ Q ∧ p ∈ T.srcDir d i n := Iff.rfl
    by_cases hps : p ∈ T.srcDir d i n
    · by_cases hpQ : p ∈ Q
      · rw [indicator_of_mem hps, indicator_of_mem (hiff.2 ⟨hpQ, hps⟩)]
      · rw [indicator_of_mem hps, indicator_of_notMem fun k => hpQ (hiff.1 k).1]
        have : Φ p = 0 := by
          by_contra hne
          have k2 := (hfol p (hsupp p hp hps hne)).1
          refine hpQ ((a9 p hp).2 (a6 p hp ?_))
          exact (mul_le_mul_of_nonneg_right k2 hsf.le).trans_lt hη3
        rw [this, zero_mul]
    · rw [indicator_of_notMem hps, indicator_of_notMem fun k => hps (hiff.1 k).2]

end Table

end Billiard3D
