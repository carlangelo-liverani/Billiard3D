module

public import Billiard3D.Persistence.LossCore
public import Billiard3D.FirstEncounter.TangencyMass

/-!
# The mass lost in one collision (Paper `lem:loss`)
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- `Table.near_tangency` for the tables with the constants `c`. -/
lemma Table.exists_near_const (T : Table) (c : TableConst) : ∃ Ch > 0, ∀ P : Params,
    P.toTableConst = c → T.IsConst P.toTableConst → ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma P.sf,
      (∀ w ∈ T.Sing P.sf (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
      ∃ i v, T.IsCol z i v (T.tau1 z) ∧
        ∀ z' ∈ T.Sigma P.sf, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
          T.IsCol z' i v (T.tau1 z') ∧
          c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫ := by
  by_cases hc : T.IsConst c
  · have hsf : c.sf < c.τmin := by
      have := c.τmin_pos
      unfold TableConst.sf; linarith
    obtain ⟨Ch, hCh, h⟩ := Table.near_tangency hc.finiteHorizon hc.sep c.sf_pos hsf
    exact ⟨Ch, hCh, fun P hP _ => by rw [hP]; exact h⟩
  · exact ⟨1, one_pos, fun P hP h => absurd (hP ▸ h) hc⟩

section

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {q : E2 → ℝ} {V : E2 → E2} {u : E2 → ℝ}
  {C e h H M : ℝ}

/-- Paper `lem:loss` (the bounds on `𝔮₋`). -/
lemma loss_a (hC : 0 ≤ C) (he : 0 < e) (hh : 0 ≤ h) (hp : T.Part P ℓ ℓ' q V u e h H) :
    ∀ ξ ∈ ℓ.D, 0 ≤ q ξ - T.update P C e h H ℓ ℓ' q V u ξ ∧
      q ξ - T.update P C e h H ℓ ℓ' q V u ξ ≤ q ξ ∧
      ((∀ ζ ∈ T.badSet P C e ℓ ℓ' q V u, e ^ (2 * P.bet) ≤
          ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖) →
        q ξ - T.update P C e h H ℓ ℓ' q V u ξ ≤
          Table.dbar P C e h * q ξ + Table.epsStar P C e H) := by
  intro ξ hξ
  have hr : 0 < e ^ (2 * P.bet) := Real.rpow_pos_of_pos he _
  obtain ⟨k1, k2, k3⟩ := Table.loss_a_aux (Table.dbar_nonneg (P := P) hC he hh)
    (Table.cutoff_nonneg (T := T) (P := P) (ℓ := ℓ) (X := T.badSet P C e ℓ ℓ' q V u) (ξ := ξ) hr)
    Table.cutoff_le_one (hp.nonneg ξ hξ) (Table.epsStar_nonneg (P := P) hC he hp.holder_nonneg)
  unfold Table.update
  exact ⟨by linarith, by linarith, fun hX => k3 (Table.cutoff_eq_one hr hX)⟩

/-- The geometric part of Paper `lem:loss` (the set where the loss is large): where the loss is large, `ξ` is in a set that depends
only on `ℓ` and `e`, or its partner is in a set that depends only on `ℓ'` and `e`. In this form the
estimate can be summed over many couples of pairs. -/
lemma loss_near (hT : T.Adm P) (hℓ : T.IsPair P ℓ) (hℓ' : T.IsPair P ℓ') {Ch Cf : ℝ}
    (hCh : 0 < Ch)
    (hnear : ∀ a c : ℝ, 0 < a → 0 < c → ∀ z ∈ T.Sigma P.sf,
      (∀ w ∈ T.Sing P.sf (-1), Ch * (a + c ^ 2) ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖) →
      ∃ i v, T.IsCol z i v (T.tau1 z) ∧
        ∀ z' ∈ T.Sigma P.sf, ‖z'.1 - z.1‖ ≤ a → ‖z'.2 - z.2‖ ≤ a →
          T.IsCol z' i v (T.tau1 z') ∧
          c ≤ -⟪z'.2, (T.radius i)⁻¹ • (z'.1 + T.tau1 z' • z'.2 - T.ctr i v)⟫)
    (hCf : 1 ≤ Cf)
    (hch : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D,
      Cf⁻¹ * ‖ξ - ζ‖ ≤ ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ∧
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ Cf * ‖ξ - ζ‖)
    (hch' : ∀ ξ ∈ ℓ'.D, ∀ ζ ∈ ℓ'.D,
      Cf⁻¹ * ‖ξ - ζ‖ ≤ ‖T.xf P.sf ℓ'.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph ζ‖ ∧
      ‖T.xf P.sf ℓ'.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph ζ‖ ≤ Cf * ‖ξ - ζ‖)
    (hC : 1 ≤ C) (he : 0 < e) (hh : 0 ≤ h)
    (hCe : C * e ^ (1 - 3 * P.bet) ≤ 1) (hp : T.Part P ℓ ℓ' q V u e h H)
    (hA : ∀ ξ ∈ ℓ.D, 0 ≤ q ξ - T.update P C e h H ℓ ℓ' q V u ξ ∧
      q ξ - T.update P C e h H ℓ ℓ' q V u ξ ≤ q ξ ∧
      ((∀ ζ ∈ T.badSet P C e ℓ ℓ' q V u, e ^ (2 * P.bet) ≤
          ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖) →
        q ξ - T.update P C e h H ℓ ℓ' q V u ξ ≤
          Table.dbar P C e h * q ξ + Table.epsStar P C e H))
    (hclose : ∀ ξ ∈ ℓ.D, 0 < q ξ →
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph (V ξ)‖ ≤ e ^ (2 * P.bet)) :
    ∀ ξ ∈ ℓ.D, Table.dbar P C e h * q ξ + Table.epsStar P C e H <
      q ξ - T.update P C e h H ℓ ℓ' q V u ξ →
      ξ ∈ (ℓ.layer ((C + 3 * Cf) * e ^ (2 * P.bet)) ∪ T.xf P.sf ℓ.toStdGraph ⁻¹'
          {x | ∃ w ∈ T.Sing P.sf (-1), dist x w < (Table.nearK Ch Cf C + 1) * e ^ (2 * P.bet)}) ∪
        {ξ ∈ ℓ.D | V ξ ∈ ℓ'.layer ((C + 3 * Cf) * e ^ (2 * P.bet))} := by
  have hC0 : 0 < C := by linarith
  have hCf0 : 0 < Cf := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = e ^ (2 * P.bet) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos he _
  have hc0 : 0 < e ^ P.bet := Real.rpow_pos_of_pos he _
  have hcr : (e ^ P.bet) ^ 2 = r := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul he.le]
    congr 1; push_cast; ring
  have hsm : C * e ≤ (e ^ P.bet) ^ 3 := by
    have e1 : e = e ^ (1 - 3 * P.bet) * (e ^ P.bet) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
      conv_lhs => rw [← Real.rpow_one e]
      congr 1; push_cast; ring
    have e2 : 0 < (e ^ P.bet) ^ 3 := by positivity
    calc C * e = C * e ^ (1 - 3 * P.bet) * (e ^ P.bet) ^ 3 := by rw [mul_assoc, ← e1]
      _ ≤ 1 * (e ^ P.bet) ^ 3 := mul_le_mul_of_nonneg_right hCe e2.le
      _ = _ := one_mul _
  rw [← hr] at hclose hA ⊢
  have hfac : ∀ {W : StdPair}, (∀ ξ ∈ W.D, ∀ ζ ∈ W.D,
      Cf⁻¹ * ‖ξ - ζ‖ ≤ ‖T.xf P.sf W.toStdGraph ξ - T.xf P.sf W.toStdGraph ζ‖ ∧
      ‖T.xf P.sf W.toStdGraph ξ - T.xf P.sf W.toStdGraph ζ‖ ≤ Cf * ‖ξ - ζ‖) → ∀ ξ ∈ W.D, ∀ ζ ∈ W.D,
      ∀ a, ‖T.xf P.sf W.toStdGraph ξ - T.xf P.sf W.toStdGraph ζ‖ ≤ a → ‖ξ - ζ‖ ≤ Cf * a :=
    fun hW ξ hξ ζ hζ a ha => by
      have := (hW ξ hξ ζ hζ).1.trans ha
      rwa [inv_mul_le_iff₀ hCf0] at this
  have hdb := Table.dbar_nonneg (P := P) hC0.le he hh
  have hep := Table.epsStar_nonneg (P := P) hC0.le he hp.holder_nonneg
  intro ξ hξ hlt
  have hqξ : 0 < q ξ := by
    refine lt_of_lt_of_le ?_ (hA ξ hξ).2.1
    have := hp.nonneg ξ hξ
    exact lt_of_le_of_lt (by positivity) hlt
  have : ∃ ζ ∈ T.badSet P C e ℓ ℓ' q V u,
      ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ < r := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd ((hA ξ hξ).2.2 hcon) (not_le.2 hlt)
  obtain ⟨ζ, ⟨hζ, hqζ, hbad⟩, hζr⟩ := this
  have hpζ := hp.partner ζ hζ hqζ
  have hpξ := hp.partner ξ hξ hqξ
  have hdξ := hfac hch ξ hξ ζ hζ r hζr.le
  have hCfr : 0 < Cf * r := by positivity
  rcases Table.not_good_near hT hℓ hℓ' hCh hnear hCf (fun ξ hξ ζ hζ => (hch' ξ hξ ζ hζ).2) hC hc0
    hsm hζ hpζ (hp.gap_le ζ hζ hqζ) (by rw [hcr]; exact hclose ζ hζ hqζ) hbad with k | k | k
  · refine .inl (.inl ⟨hξ, ?_⟩)
    have := Metric.infDist_le_infDist_add_dist (s := ℓ.Dᶜ) (x := ξ) (y := ζ)
    rw [dist_eq_norm] at this
    rw [hcr] at k
    linarith
  · refine .inr ⟨hξ, hpξ.mem, ?_⟩
    have a1 : ‖T.xf P.sf ℓ'.toStdGraph (V ξ) - T.xf P.sf ℓ'.toStdGraph (V ζ)‖ ≤ 3 * r := by
      have b1 := hclose ξ hξ hqξ
      have b2 := hclose ζ hζ hqζ
      rw [norm_sub_rev] at b1
      have b3 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ'.toStdGraph (V ξ))
        (T.xf P.sf ℓ.toStdGraph ξ) (T.xf P.sf ℓ'.toStdGraph (V ζ))
      have b4 := norm_sub_le_norm_sub_add_norm_sub (T.xf P.sf ℓ.toStdGraph ξ)
        (T.xf P.sf ℓ.toStdGraph ζ) (T.xf P.sf ℓ'.toStdGraph (V ζ))
      linarith
    have a2 := hfac hch' _ hpξ.mem _ hpζ.mem _ a1
    have := Metric.infDist_le_infDist_add_dist (s := ℓ'.Dᶜ) (x := V ξ) (y := V ζ)
    rw [dist_eq_norm] at this
    rw [hcr] at k
    linarith
  · obtain ⟨w, hw, hdw⟩ := k
    refine .inl (.inr ?_)
    rw [mem_preimage]
    refine ⟨w, hw, (dist_triangle _ (T.xf P.sf ℓ.toStdGraph ζ) _).trans_lt ?_⟩
    rw [hcr] at hdw
    rw [dist_eq_norm (T.xf P.sf ℓ.toStdGraph ξ)]; linarith

end

/-- **Paper `lem:loss`** The loss `q₋ = q - q₁∘𝓕_♭` is at most `𝔡̄ q + ε_*` outside a small set (that
`0 ≤ q₋ ≤ q` is in `loss_a`): the points where the loss is large are in a set `N₁ ℓ`,
or their partners are in a set `N₂ ℓ'`; the two sets depend only on the pair and on `e`, and their
measures are at most `C_L e^{2β}` times the boundary. -/
theorem loss_sets (T : Table) (P₀ : Params) {C : ℝ} (hC : 1 ≤ C) : ∃ CL ≥ 1, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ e : ℝ, 0 < e → C * e ^ (1 - 3 * P.bet) ≤ 1 →
    ∃ N₁ N₂ : StdPair → Set E2, (∀ ℓ, T.IsPair P ℓ →
        ℓ.chartMeas (N₁ ℓ) ≤ ENNReal.ofReal (CL * e ^ (2 * P.bet) * ℓ.bdry) ∧ N₂ ℓ ⊆ ℓ.D ∧
        MeasurableSet (N₂ ℓ) ∧
        ℓ.chartMeas (N₂ ℓ) ≤ ENNReal.ofReal (CL * e ^ (2 * P.bet) * ℓ.bdry)) ∧
      ∀ (ℓ ℓ' : StdPair), T.IsPair P ℓ → T.IsPair P ℓ' →
      ∀ (q : E2 → ℝ) (V : E2 → E2) (u : E2 → ℝ) (h H : ℝ), 0 ≤ h → T.Part P ℓ ℓ' q V u e h H →
        (∀ ξ ∈ ℓ.D, 0 < q ξ →
          ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph (V ξ)‖ ≤ e ^ (2 * P.bet)) →
        ∀ ξ ∈ ℓ.D, Table.dbar P C e h * q ξ + Table.epsStar P C e H <
          q ξ - T.update P C e h H ℓ ℓ' q V u ξ → ξ ∈ N₁ ℓ ∪ {ξ ∈ ℓ.D | V ξ ∈ N₂ ℓ'} := by
  obtain ⟨Cf, hCf, hchart⟩ := Table.flat_chart T P₀.toTableConst P₀.a_pos P₀.b_pos
  obtain ⟨CT, hCT, htan⟩ := tangency_mass T P₀.toTableConst P₀.a_pos P₀.b_pos
  obtain ⟨δ₁, hδ₁, htan⟩ := htan P₀ rfl rfl rfl
  obtain ⟨δ₂, hδ₂, hsmall⟩ := T.exists_massSmall P₀
  obtain ⟨Ch, hCh, hnear⟩ := T.exists_near_const P₀.toTableConst
  have hC0 : 0 < C := by linarith
  have hCf0 : 0 < Cf := by linarith
  have hK := Table.nearK_pos hCh hCf0 hC0
  have hπ := Real.pi_pos
  obtain ⟨G, hG⟩ : ∃ G, G = 16 * Real.pi * (C + 3 * Cf) := ⟨_, rfl⟩
  obtain ⟨K, hK'⟩ : ∃ K, K = CT * (Table.nearK Ch Cf C + 1) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  have hK0 : 0 < K := by rw [hK']; positivity
  refine ⟨1 + G + K, by linarith, min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro P hP hδ hT e he hCe
  have hcP : P.toTableConst = P₀.toTableConst := hP.1
  have hr0 : 0 < e ^ (2 * P.bet) := Real.rpow_pos_of_pos he _
  obtain ⟨r, hr⟩ : ∃ r, r = e ^ (2 * P.bet) := ⟨_, rfl⟩
  have hdist := (hsmall P hP (hδ.trans (min_le_right _ _))).distE_le
  refine ⟨fun ℓ => ℓ.layer ((C + 3 * Cf) * e ^ (2 * P.bet)) ∪ T.xf P.sf ℓ.toStdGraph ⁻¹'
    {x | ∃ w ∈ T.Sing P.sf (-1), dist x w < (Table.nearK Ch Cf C + 1) * e ^ (2 * P.bet)},
    fun ℓ => ℓ.layer ((C + 3 * Cf) * e ^ (2 * P.bet)), fun ℓ hℓ => ?_, ?_⟩
  · have hstd := hℓ.std.toIsStdPair
    have hg := hstd.toIsGenStdPair
    have hbd := hg.bdry_nonneg
    rw [← hr] at hr0 ⊢
    have hε0 : 0 < (C + 3 * Cf) * r := by positivity
    have hσ0 : 0 < (Table.nearK Ch Cf C + 1) * r := by positivity
    have m1 := Table.chartMeas_layer_le hstd hdist hε0
    have e1 : 16 * Real.pi * ((C + 3 * Cf) * r) * ℓ.bdry = G * r * ℓ.bdry := by rw [hG]; ring
    have b0 : 0 ≤ r * ℓ.bdry := by positivity
    rw [e1] at m1
    refine ⟨?_, fun ξ hξ => hξ.1, hg.measurableSet_layer _,
      m1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
    have hSo : IsOpen {x | ∃ w ∈ T.Sing P.sf (-1), dist x w < (Table.nearK Ch Cf C + 1) * r} := by
      have : {x | ∃ w ∈ T.Sing P.sf (-1), dist x w < (Table.nearK Ch Cf C + 1) * r} =
          ⋃ w ∈ T.Sing P.sf (-1), Metric.ball w ((Table.nearK Ch Cf C + 1) * r) := by
        ext x; simp
      rw [this]; exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have m2 := htan P hP (hδ.trans (min_le_left _ _)) hT ℓ hℓ _ hσ0
    obtain ⟨-, hm, heq⟩ := hℓ.flatMeas_eq hT
    rw [heq, Measure.map_apply_of_aemeasurable hm hSo.measurableSet] at m2
    refine (measure_union_le _ _).trans ((add_le_add m1 m2).trans ?_)
    have e2 : CT * ((Table.nearK Ch Cf C + 1) * r) * ℓ.bdry = K * r * ℓ.bdry := by rw [hK']; ring
    rw [e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · intro ℓ ℓ' h h' q V u h₀ H hh hpart hclose
    exact loss_near hT h h' hCh (hnear P hcP hT.const) hCf
      (fun ξ hξ ζ hζ => (hchart P ℓ hcP hP.2.1 hP.2.2.1 hT h ξ hξ ζ hζ).2)
      (fun ξ hξ ζ hζ => (hchart P ℓ' hcP hP.2.1 hP.2.2.1 hT h' ξ hξ ζ hζ).2) hC he hh hCe hpart
      (loss_a (T := T) hC0.le he hh hpart) hclose

end Billiard3D
