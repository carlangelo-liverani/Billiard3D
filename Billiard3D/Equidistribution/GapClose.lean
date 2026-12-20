module

public import Billiard3D.Coupling.DiscCollisionPartner
public import Billiard3D.Coupling.OneCollisionCore
public import Billiard3D.Coupling.Coupling

/-!
# The gap of the curvatures of two close pairs (Paper `app:E`, "Back to the piece")

Two pairs on discs of the same radius, such that the points of one have partners in the other with small
gaps of the momenta: then the gaps of the curvatures are small as well, since the derivatives of the
fronts are uniformly Hölder (`Table.gapB_small`).
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- Two `C^{1,γ}` fronts that are uniformly close have close derivatives. -/
lemma IsFront.fderiv_sub_le {Q Q' : E3 → E3} {q₀ : E3} {s m H γ d t : ℝ} (h : IsFront Q q₀ s m H γ)
    (h' : IsFront Q' q₀ s m H γ) (hγ : 0 < γ) (hH : 0 ≤ H) (ht : 0 < t) (hts : t < s)
    (hd : ∀ q ∈ Metric.ball q₀ s, ‖Q q - Q' q‖ ≤ d) (v : E3) :
    ‖fderiv ℝ Q q₀ v - fderiv ℝ Q' q₀ v‖ ≤ (2 * d / t + 2 * (H * t ^ γ)) * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hv0 := norm_pos_iff.2 hv
  obtain ⟨q, hq⟩ : ∃ q, q = q₀ + (t * ‖v‖⁻¹) • v := ⟨_, rfl⟩
  have e1 : q - q₀ = (t * ‖v‖⁻¹) • v := by rw [hq]; abel
  have n1 : ‖q - q₀‖ = t := by
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
      inv_mul_cancel₀ hv0.ne', mul_one]
  have hqs : q ∈ Metric.ball q₀ s := by rw [mem_ball_iff_norm, n1]; exact hts
  have hq0 : q₀ ∈ Metric.ball q₀ s := Metric.mem_ball_self (ht.trans hts)
  have k1 := (h.taylor (q := q) (D := 1) (ε := t) hγ hH le_rfl ht.le (by rw [n1, one_mul])
    (by rwa [one_mul])).2
  have k2 := (h'.taylor (q := q) (D := 1) (ε := t) hγ hH le_rfl ht.le (by rw [n1, one_mul])
    (by rwa [one_mul])).2
  have k3 := hd q hqs
  have k4 := hd q₀ hq0
  have e2 : fderiv ℝ Q q₀ (q - q₀) - fderiv ℝ Q' q₀ (q - q₀) =
      (Q q - Q' q) - (Q q₀ - Q' q₀) - (Q q - Q q₀ - fderiv ℝ Q q₀ (q - q₀)) +
        (Q' q - Q' q₀ - fderiv ℝ Q' q₀ (q - q₀)) := by abel
  have k5 : ‖fderiv ℝ Q q₀ (q - q₀) - fderiv ℝ Q' q₀ (q - q₀)‖ ≤ 2 * d + 2 * (H * t ^ (1 + γ)) := by
    rw [e2]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
      (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith
  rw [e1, map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at k5
  have e3 : t ^ (1 + γ) = t * t ^ γ := by rw [Real.rpow_add ht, Real.rpow_one]
  rw [e3] at k5
  have e4 : (2 * d / t + 2 * (H * t ^ γ)) * ‖v‖ = (t⁻¹ * ‖v‖) * (2 * d + 2 * (H * (t * t ^ γ))) := by
    field_simp
  rw [e4]
  calc _ = (t⁻¹ * ‖v‖) * (t * ‖v‖⁻¹ * ‖fderiv ℝ Q q₀ v - fderiv ℝ Q' q₀ v‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k5 (by positivity)

lemma IsFront.sub {Q : E3 → E3} {q₀ q₁ : E3} {R s m H γ : ℝ} (h : IsFront Q q₀ R m H γ)
    (hs : Metric.ball q₁ s ⊆ Metric.ball q₀ R) : IsFront Q q₁ s m H γ :=
  ⟨fun q hq => h.1 q (hs hq), fun q hq => h.2 q (hs hq), fun q hq => h.3 q (hs hq),
    fun q hq => h.4 q (hs hq), fun q hq => h.5 q (hs hq),
    fun q hq q' hq' => h.6 q (hs hq) q' (hs hq')⟩

lemma Uop_zero_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : E →ₗ[ℝ] E) :
    Uop 0 B = B := by
  rw [Uop, zero_smul, add_zero, Ring.inverse_one, one_mul]

namespace Table

variable {T : Table} {P : Params}

/-- The partners are unique. -/
def UniquePartners (T : Table) (P : Params) : Prop := ∀ ℓ', T.IsPair P ℓ' → ∀ x ξ₁ ξ₂ u₁ u₂,
  T.IsPartner P.sf ℓ'.toStdGraph x ξ₁ u₁ → T.IsPartner P.sf ℓ'.toStdGraph x ξ₂ u₂ → ξ₁ = ξ₂ ∧ u₁ = u₂

/-- **The gap of the curvatures of close pairs is small.** -/
theorem gapB_small (hT : T.Adm P) (hU : T.UniquePartners P) : ∃ C ≥ 1, ∃ R₀ > 0, ∀ r, 0 < r →
    r ≤ R₀ → ∀ r₁, 0 < r₁ → r₁ ≤ r → ∀ η > 0, ∃ d₀ > 0, ∀ ℓ ℓ' : StdPair, T.IsPair P ℓ →
      T.IsPair P ℓ' → Metric.ball 0 r ⊆ ℓ.D → Metric.ball 0 r ⊆ ℓ'.D →
      ‖T.xf P.sf ℓ.toStdGraph 0 - T.xf P.sf ℓ'.toStdGraph 0‖ ≤ d₀ →
      (∀ ζ ∈ Metric.ball (0 : E2) r₁, ∃ ζ' u, T.IsPartner P.sf ℓ'.toStdGraph
        (T.xf P.sf ℓ.toStdGraph ζ) ζ' u ∧ |u| ≤ d₀ ∧ ‖ℓ.vel ζ - ℓ'.vel ζ'‖ ≤ d₀) →
      ∀ ζ, ‖ζ‖ ≤ r₁ / C → ∀ ξ' u, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ζ) ξ' u →
        T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ζ ξ' u ≤ η := by
  obtain ⟨C, R₀, hC, hR₀, hR₀s, hfr⟩ := T.exists_pair_front P.toTableConst P.a_pos P.b_pos P.Z_pos
    P.γ_pos
  have hs := P.sf_pos
  have hγ := P.γ_pos
  have hC0 : 0 < C := by linarith
  have hCC : C ≤ C * C := le_mul_of_one_le_left hC0.le hC
  refine ⟨4 * (C * C), by nlinarith, R₀, hR₀, fun r hr hrR r₁ hr₁ hr₁r η hη => ?_⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = r₁ / (4 * (C * C)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hsC : 4 * (C * (C * s)) = r₁ := by rw [hsdef]; field_simp
  have hsC1 : C * s ≤ C * (C * s) := le_mul_of_one_le_left (by positivity) hC
  have hsC2 : s ≤ C * s := le_mul_of_one_le_left hs0.le hC
  have hrs : r ≤ P.sf / 4 := hrR.trans hR₀s
  -- the choice of `t` and of `d₀`
  have hlim : Tendsto (fun t : ℝ => 2 * (C * t ^ P.γ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ P.γ) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) P.γ (Or.inr hγ.le)).tendsto
      rw [Real.zero_rpow hγ.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h1.const_mul C).const_mul 2
  obtain ⟨t, ht1, ht0, hts⟩ := ((hlim.eventually (gt_mem_nhds (half_pos (show (0 : ℝ) < η from hη)))).and
    (Ioo_mem_nhdsGT hs0)).exists
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = min (min (s / (1 + P.sf)) (P.sf / 4)) (η * t / (4 * (1 + C * P.sf))) := ⟨_, rfl⟩
  have hd0 : 0 < d₀ := by rw [hd₀]; positivity
  have hd1' : d₀ * (1 + P.sf) ≤ s :=
    (le_div_iff₀ (by positivity)).1 (hd₀ ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hd1'' : 0 < d₀ * P.sf := by positivity
  have hd1 : d₀ ≤ s := by linarith
  have hd2 : d₀ ≤ P.sf / 4 := hd₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : 2 * ((1 + C * P.sf) * d₀) / t ≤ η / 2 := by
    have k := (le_div_iff₀ (by positivity)).1 (hd₀ ▸ min_le_right _ _ :
      d₀ ≤ η * t / (4 * (1 + C * P.sf)))
    rw [div_le_iff₀ ht0]
    linarith
  refine ⟨d₀, hd0, fun ℓ ℓ' h h' hD hD' hcen hpart ζ hζ ξ' u hp => ?_⟩
  obtain ⟨f1, Q, f2, f3, f4, f5⟩ := hfr P ℓ rfl rfl rfl rfl rfl hT h r 0 hr hrR hD
    (by rw [abs_zero]; positivity)
  obtain ⟨-, Q', f2', f3', f4', f5'⟩ := hfr P ℓ' rfl rfl rfl rfl rfl hT h' r 0 hr hrR hD'
    (by rw [abs_zero]; positivity)
  rw [flow0_zero'] at f2 f3 f4 f5 f2' f3' f4' f5'
  obtain ⟨y, hy⟩ : ∃ y, y = T.xf P.sf ℓ.toStdGraph 0 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = T.xf P.sf ℓ'.toStdGraph 0 := ⟨_, rfl⟩
  rw [← hy] at f1 f2 f3 f4 f5 hcen
  rw [← hy'] at f2' f3' f4' f5' hcen
  have hrC : 4 * (C * s) ≤ r / C := by
    rw [le_div_iff₀ hC0]
    calc 4 * (C * s) * C = 4 * (C * (C * s)) := by ring
      _ ≤ r := by rw [hsC]; exact hr₁r
  -- uniqueness along the fronts
  have huniq : ∀ (W : StdPair), T.IsPair P W → ∀ (q : E3) (ζ₁ ζ₂ : E2) (u₁ u₂ : ℝ), ζ₁ ∈ W.D →
      ζ₂ ∈ W.D → |u₁| ≤ P.sf / 2 → |u₂| ≤ P.sf / 2 → (flow0 u₁ (T.xf P.sf W.toStdGraph ζ₁)).1 = q →
      (flow0 u₂ (T.xf P.sf W.toStdGraph ζ₂)).1 = q → ζ₁ = ζ₂ ∧ u₁ = u₂ :=
    fun W hW q ζ₁ ζ₂ u₁ u₂ m1 m2 a1 a2 e1 e2 =>
      hU W hW (q, 0) ζ₁ ζ₂ u₁ u₂ ⟨m1, a1, e1⟩ ⟨m2, a2, e2⟩
  obtain ⟨x, hx⟩ : ∃ x, x = T.xf P.sf ℓ.toStdGraph ζ := ⟨_, rfl⟩
  have hζs : ‖ζ‖ ≤ s := by rw [hsdef]; exact hζ
  have hζr : ζ ∈ Metric.ball (0 : E2) r := by
    rw [mem_ball_zero_iff]; linarith
  have hxy : ‖x.1 - y.1‖ ≤ C * s := by
    rw [hx]
    exact (norm_fst_le _).trans ((f1 ζ hζr).trans (mul_le_mul_of_nonneg_left hζs hC0.le))
  have hxy' : ‖x.1 - y'.1‖ ≤ C * s + s := by
    have := norm_sub_le_norm_sub_add_norm_sub x.1 y.1 y'.1
    have := (norm_fst_le (y - y')).trans hcen
    have e : (y - y').1 = y.1 - y'.1 := rfl
    rw [e] at this
    linarith
  have b1 : ∀ q ∈ Metric.ball x.1 s, ‖q - y.1‖ ≤ 2 * (C * s) ∧ q ∈ Metric.ball y.1 (r / C) :=
    fun q hq => by
      have := norm_sub_le_norm_sub_add_norm_sub q x.1 y.1
      rw [mem_ball_iff_norm] at hq ⊢
      constructor <;> linarith
  have b1' : ∀ q ∈ Metric.ball x.1 s, q ∈ Metric.ball y'.1 (r / C) := fun q hq => by
      have := norm_sub_le_norm_sub_add_norm_sub q x.1 y'.1
      rw [mem_ball_iff_norm] at hq ⊢
      linarith
  have hsmall : ∀ {q : E3} {z : E3}, q ∈ Metric.ball z (r / C) → C * ‖q - z‖ ≤ P.sf / 4 := by
    intro q z hq
    rw [mem_ball_iff_norm, lt_div_iff₀ hC0] at hq
    linarith
  -- the fronts are close
  have hclose : ∀ q ∈ Metric.ball x.1 s, ‖Q q - Q' q‖ ≤ (1 + C * P.sf) * d₀ := by
    intro q hq
    obtain ⟨k1, k2⟩ := b1 q hq
    obtain ⟨ζ₁, m1, u₁, n1, n2, n3, -⟩ := f5 q k2
    rw [sub_zero] at n2
    have hu₁ : |u₁| ≤ P.sf / 4 := n2.trans (hsmall k2)
    have hζ₁ : ζ₁ ∈ Metric.ball (0 : E2) r₁ := by
      rw [mem_ball_zero_iff]
      have := mul_le_mul_of_nonneg_left k1 hC0.le
      have : 0 < C * (C * s) := by positivity
      linarith
    obtain ⟨ζ₂, u₂, p1, p2, p3⟩ := hpart ζ₁ hζ₁
    have e1 : Q q = ℓ.vel ζ₁ := (congrArg Prod.snd n3).symm
    have e2 : q = (T.xf P.sf ℓ.toStdGraph ζ₁).1 + u₁ • ℓ.vel ζ₁ := (congrArg Prod.fst n3).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂, q₂ = (flow0 (u₂ + u₁) (T.xf P.sf ℓ'.toStdGraph ζ₂)).1 := ⟨_, rfl⟩
    have e3 : q₂ = (T.xf P.sf ℓ.toStdGraph ζ₁).1 + u₁ • ℓ'.vel ζ₂ := by
      rw [hq₂, ← flow0_flow0, ← p1.pos]; rfl
    have hqq : ‖q₂ - q‖ ≤ |u₁| * d₀ := by
      have : q₂ - q = u₁ • (ℓ'.vel ζ₂ - ℓ.vel ζ₁) := by rw [e3, e2]; module
      rw [this, norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left p3 (abs_nonneg _)
    have hq₂' : q₂ ∈ Metric.ball y'.1 (r / C) := by
      have a1 := norm_sub_le_norm_sub_add_norm_sub q₂ q y'.1
      have a2 := norm_sub_le_norm_sub_add_norm_sub q x.1 y'.1
      rw [mem_ball_iff_norm] at hq ⊢
      have a3 : |u₁| * d₀ ≤ P.sf * d₀ := mul_le_mul_of_nonneg_right (by linarith) hd0.le
      linarith
    obtain ⟨ζ₃, m3, u₃, o1, o2, o3, -⟩ := f5' q₂ hq₂'
    rw [sub_zero] at o2
    have hu₃ := o2.trans (hsmall hq₂')
    obtain ⟨e4, -⟩ := huniq ℓ' h' q₂ ζ₃ ζ₂ u₃ (u₂ + u₁) (hD' m3) p1.mem (by linarith)
      ((abs_add_le _ _).trans (by linarith)) (congrArg Prod.fst o3) hq₂.symm
    have e5 : Q' q₂ = ℓ'.vel ζ₂ := by rw [← e4]; exact (congrArg Prod.snd o3).symm
    have hlip : ‖Q' q₂ - Q' q‖ ≤ C * ‖q₂ - q‖ :=
      (convex_ball y'.1 (r / C)).norm_image_sub_le_of_norm_fderiv_le (fun z hz => f2'.diff z hz)
        (fun z hz => f2'.norm_le z hz) (b1' q hq) hq₂'
    have e6 : Q q - Q' q = (ℓ.vel ζ₁ - ℓ'.vel ζ₂) + (Q' q₂ - Q' q) := by rw [e1, e5]; abel
    rw [e6]
    refine (norm_add_le _ _).trans ((add_le_add p3 (hlip.trans
      (mul_le_mul_of_nonneg_left hqq hC0.le))).trans ?_)
    have : |u₁| * d₀ ≤ P.sf * d₀ := mul_le_mul_of_nonneg_right (by linarith) hd0.le
    have := mul_le_mul_of_nonneg_left this hC0.le
    linarith
  have hF := f2.sub (q₁ := x.1) (s := s) fun q hq => (b1 q hq).2
  have hF' := f2'.sub (q₁ := x.1) (s := s) b1'
  have hx0 : x.1 ∈ Metric.ball x.1 s := Metric.mem_ball_self hs0
  have key := hF.fderiv_sub_le hF' hγ hC0.le ht0 hts hclose
  -- the derivatives are the curvatures
  obtain ⟨ζ₁, m1, u₁, n1, n2, n3, n4⟩ := f5 x.1 (b1 x.1 hx0).2
  rw [sub_zero] at n2
  have hu₁ := n2.trans (hsmall (b1 x.1 hx0).2)
  have c1 : (fderiv ℝ Q x.1 : E3 →ₗ[ℝ] E3) = T.Bf P.sf ℓ.toStdGraph ζ := by
    obtain ⟨e1, e2⟩ := huniq ℓ h x.1 ζ₁ ζ u₁ 0 (hD m1) (hD hζr) (by linarith)
      (by rw [abs_zero]; positivity) (by rw [n3]) (by rw [flow0_zero', hx])
    rw [n4 (by linarith), e1, e2, Uop_zero_time]
  obtain ⟨ζ₃, m3, u₃, o1, o2, o3, o4⟩ := f5' x.1 (b1' x.1 hx0)
  rw [sub_zero] at o2
  have hu₃ := o2.trans (hsmall (b1' x.1 hx0))
  have c2 : (fderiv ℝ Q' x.1 : E3 →ₗ[ℝ] E3) = Uop u (T.Bf P.sf ℓ'.toStdGraph ξ') := by
    obtain ⟨e1, e2⟩ := huniq ℓ' h' x.1 ζ₃ ξ' u₃ u (hD' m3) hp.mem (by linarith) hp.abs_le
      (by rw [o3]) (by rw [hx]; exact hp.pos)
    rw [o4 (by linarith), e1, e2]
  rw [gapB, ← c1, ← c2]
  refine opN_le hη.le fun v => (key v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith

end Table

end Billiard3D
