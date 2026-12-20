module

public import Billiard3D.Coupling.CountsCore
public import Billiard3D.Coupling.FirstSplit
public import Billiard3D.Coupling.FirstDefs

/-!
# The families after `n` collisions (Paper `lem:counts`)

The families are built by iterating `Table.one_collision`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The theorem `W_step`, at the parameters of §9: `Table.StepW` holds for `δ` small. -/
lemma exists_stepW (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (θ C : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ C ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → T.StepW P w θ (C * P.δ⁻¹) := by
  obtain ⟨w, θ, hθ, h⟩ := T.W_step c ha
  have hC : 0 ≤ 12 * (1 + w.Λ) := mul_nonneg (by norm_num) w.one_add_Λ_pos.le
  refine ⟨w, θ, _, hθ, hC, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ hℓ => ?_⟩
  obtain ⟨ℓ₀, s, d1, d2, d3, -⟩ := hℓ.desc
  obtain ⟨t, ⟨i, z, ht⟩, -⟩ := Table.step_exists hT.const hℓ.std.isGen hT.small (hℓ.ready hT)
  obtain ⟨_, 𝒢, hI, g4⟩ :=
    k P hP hδ hT.const hT.Z_ge hT.c_ge ℓ₀ ℓ s t i z d1 d2 d3 hℓ.std ht
  obtain ⟨g1, g2, g3, -⟩ := id hI
  refine ⟨t, 𝒢, ⟨i, z, ht⟩, g1, g2, g3, g4.trans ?_, hI.lc_le hℓ.std,
    hI.disjoint⟩
  rw [← ENNReal.ofReal_mul hθ.1.le]
  exact ENNReal.ofReal_add_le

/-- Iteration of `x (n+1) ≤ θ x n + D`. -/
lemma iterate_affine {x : ℕ → ℝ≥0∞} {θ D : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hD : 0 ≤ D)
    (h : ∀ n, x (n + 1) ≤ ENNReal.ofReal θ * x n + ENNReal.ofReal D) (n k : ℕ) :
    x (n + k) ≤ ENNReal.ofReal (θ ^ k) * x n + ENNReal.ofReal (D / (1 - θ)) := by
  have h1 : 0 < 1 - θ := sub_pos.2 hθ.2
  have h0 := hθ.1.le
  induction k with
  | zero => simp
  | succ k ih =>
    calc x (n + (k + 1)) ≤ ENNReal.ofReal θ * x (n + k) + ENNReal.ofReal D := h (n + k)
      _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (θ ^ k) * x n + ENNReal.ofReal (D / (1 - θ))) +
          ENNReal.ofReal D := by gcongr
      _ = ENNReal.ofReal (θ ^ (k + 1)) * x n + ENNReal.ofReal (θ * (D / (1 - θ)) + D) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, add_assoc,
          ← ENNReal.ofReal_add (by positivity) hD, ← pow_succ']
      _ = _ := by
        congr 3
        field_simp
        ring

/-- Iteration of the step from one collision to the next. The families `𝒜 n` are obtained from `𝒢`
by replacing each pair with the family of `Table.one_collision`. -/
theorem Table.Adm.families {T : Table} {P : Params} (hT : T.Adm P) {w : WParams} {θ C : ℝ}
    (hθ : θ ≤ 1) (hW : T.StepW P w θ C) {g : ℕ} (hg : P.τmax ≤ g * P.sf) {𝒢 : Coll}
    (h1 : P.IsGenFamily 𝒢) (h2 : ∀ i, T.IsPair P (𝒢.pair i)) :
    ∃ 𝒜 : ℕ → Coll, 𝒜 0 = 𝒢 ∧ ∀ n, P.IsGenFamily (𝒜 n) ∧ (∀ i, T.IsPair P ((𝒜 n).pair i)) ∧
      T.flatMeasColl P.sf (𝒜 (n + 1)) = Measure.map (T.Fb P.sf) (T.flatMeasColl P.sf (𝒜 n)) ∧
      (𝒜 (n + 1)).W w ≤ ENNReal.ofReal θ * (𝒜 n).W w + g * ENNReal.ofReal C ∧
      (∀ k 𝒢h, (∀ i, T.IsPair P (𝒢h.pair i)) → T.IsSplit P k 𝒢h (𝒜 n) →
        T.IsSplit P (k + 1) 𝒢h (𝒜 (n + 1))) ∧
      ∀ i, P.lc ((𝒜 (n + 1)).pair i) ≤ T.lcOne P := by
  have key : ∀ ℓ, ∃ 𝒜 : Coll, T.IsPair P ℓ → P.IsGenFamily 𝒜 ∧
      (∀ j, T.IsPair P (𝒜.pair j)) ∧
      T.flatMeasColl P.sf 𝒜 = Measure.map (T.Fb P.sf) (T.flatMeas P.sf ℓ) ∧
      𝒜.W w ≤ ENNReal.ofReal θ * ENNReal.ofReal (w.pairW ℓ) + g * ENNReal.ofReal C ∧
      (∀ j, T.IsAncestor P 1 ℓ (𝒜.pair j) ∧ P.lc (𝒜.pair j) ≤ T.lcOne P) ∧ T.DisjFlat P 𝒜 := fun ℓ => by
    by_cases h : T.IsPair P ℓ
    · obtain ⟨𝒜, k⟩ := T.one_collision hT hθ hW g ℓ h fun ξ hξ =>
        (hT.const.flight _ (h.std.isGen.mem_Omega (h.ready hT).not_colNow hξ)).2.trans hg
      exact ⟨𝒜, fun _ => k⟩
    · exact ⟨𝒢, fun h' => absurd h' h⟩
  choose O hO using key
  obtain ⟨𝒜, a0, a1⟩ : ∃ 𝒜 : ℕ → Coll, 𝒜 0 = 𝒢 ∧
      ∀ n, 𝒜 (n + 1) = (𝒜 n).bind fun i => O ((𝒜 n).pair i) :=
    ⟨fun n => Nat.rec 𝒢 (fun _ 𝒢' => 𝒢'.bind fun i => O (𝒢'.pair i)) n, rfl, fun _ => rfl⟩
  have hp : ∀ n, P.IsGenFamily (𝒜 n) ∧ ∀ i, T.IsPair P ((𝒜 n).pair i) := fun n => by
    induction n with
    | zero => rw [a0]; exact ⟨h1, h2⟩
    | succ n ih =>
      rw [a1]
      exact ⟨ih.1.bind fun i => (hO _ (ih.2 i)).1, fun x => (hO _ (ih.2 x.1)).2.1 x.2⟩
  refine ⟨𝒜, a0, fun n => ⟨(hp n).1, (hp n).2, ?_, ?_, ?_, ?_⟩⟩
  · have := (𝒜 n).countable
    have hae : ∀ᵐ x ∂(T.flatMeasColl P.sf (𝒜 n)), x ∈ T.Sigma P.sf := by
      rw [Table.flatMeasColl, Measure.ae_sum_iff]
      exact fun i => Measure.ae_smul_measure (((hp n).2 i).ae_sigma hT) _
    have hm := (hT.aemeasurable_Fb hae).1
    rw [a1, Table.flatMeasColl_bind, Table.flatMeasColl, Measure.map_sum hm]
    refine congrArg _ (funext fun i => ?_)
    rw [Measure.map_smul _ (hT.aemeasurable_Fb (((hp n).2 i).ae_sigma hT)).1,
      (hO _ ((hp n).2 i)).2.2.1]
  · have hmass : ∑' i, ENNReal.ofReal ((𝒜 n).p i) = 1 := by
      rw [← (hp n).1.mass_eq_one]
      exact tsum_congr fun j => (mul_one _).symm
    calc (𝒜 (n + 1)).W w = ∑' i, ENNReal.ofReal ((𝒜 n).p i) * (O ((𝒜 n).pair i)).W w := by
          rw [a1, Coll.W_bind]
      _ ≤ ∑' i, ENNReal.ofReal ((𝒜 n).p i) * (ENNReal.ofReal θ *
          ENNReal.ofReal (w.pairW ((𝒜 n).pair i)) + g * ENNReal.ofReal C) := by
        gcongr with i; exact (hO _ ((hp n).2 i)).2.2.2.1
      _ = _ := by
        simp_rw [mul_add, mul_left_comm _ (ENNReal.ofReal θ)]
        rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hmass, one_mul]
        rfl
  · rw [a1]
    exact fun k 𝒢h hh h => h.bind hT hh (hp n).2 (fun i => (hO _ ((hp n).2 i)).2.2.1)
      (fun i j => ((hO _ ((hp n).2 i)).2.2.2.2.1 j).1) fun i => (hO _ ((hp n).2 i)).2.2.2.2.2
  · rw [a1]
    exact fun x => ((hO _ ((hp n).2 x.1)).2.2.2.2.1 x.2).2

/-- The evolution of a family of pairs, from `Table.StepW`. -/
theorem Table.Adm.exists_evolution {T : Table} {P : Params} (hT : T.Adm P) {w : WParams} {θ C : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ C) (hW : T.StepW P w θ (C * P.δ⁻¹)) {k₁ g : ℕ}
    (hk₀ : θ ^ (k₁ + 1) ≤ 1 / 2) (hgP : P.τmax ≤ g * P.sf) {𝒢 : Coll} (g1 : P.IsGenFamily 𝒢)
    (g2 : ∀ i, T.IsPair P (𝒢.pair i)) :
    ∃ 𝒜 : ℕ → Coll, 𝒜 0 = 𝒢 ∧ T.Evolution P w (k₁ + 1) (g * C / (1 - θ) + 1) 𝒜 := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hδ0 := inv_pos.2 P.δ_pos
  obtain ⟨𝒜, a0, hA⟩ := hT.families hθ.2.le hW hgP g1 g2
  have hs : ∀ n m, T.IsSplit P m (𝒜 n) (𝒜 (n + m)) := fun n m => by
    induction m with
    | zero => exact Table.isSplit_refl _
    | succ m ih => exact (hA (n + m)).2.2.2.2.1 m _ (hA n).2.1 ih
  refine ⟨𝒜, a0, fun n => (hA n).1, fun n => (hA n).2.1, fun n => ?_, fun n m => ?_,
    fun n m j => let ⟨π, h, _⟩ := hs n m; ⟨π j, h j⟩, hs, fun n => (hA n).2.2.2.2.2⟩
  · rw [a0]
    have hae : ∀ᵐ x ∂(T.flatMeasColl P.sf 𝒢), x ∈ T.Sigma P.sf := by
      have := 𝒢.countable
      rw [Table.flatMeasColl, Measure.ae_sum_iff]
      exact fun i => Measure.ae_smul_measure ((g2 i).ae_sigma hT) _
    suffices H : AEMeasurable (T.Fb P.sf)^[n] (T.flatMeasColl P.sf 𝒢) ∧
        T.flatMeasColl P.sf (𝒜 n) = Measure.map (T.Fb P.sf)^[n] (T.flatMeasColl P.sf 𝒢) ∧
        ∀ᵐ x ∂(T.flatMeasColl P.sf (𝒜 n)), x ∈ T.Sigma P.sf from H.2.1
    induction n with
    | zero => rw [a0]; exact ⟨aemeasurable_id, Measure.map_id.symm, hae⟩
    | succ n ih =>
      obtain ⟨b1, b2, b3⟩ := ih
      obtain ⟨b4, b5⟩ := hT.aemeasurable_Fb b3
      rw [(hA n).2.2.1, Function.iterate_succ']
      rw [b2] at b4
      exact ⟨b4.comp_aemeasurable b1, by rw [b2, AEMeasurable.map_map_of_aemeasurable b4 b1], b5⟩
  · have hD : 0 ≤ g * (C * P.δ⁻¹) := by positivity
    refine (iterate_affine (x := fun n => (𝒜 n).W w) hθ hD (fun n => ?_) n m).trans
      (add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_))
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg g), ENNReal.ofReal_natCast]
      exact (hA n).2.2.2.1
    · gcongr
      calc θ ^ m ≤ θ ^ ((k₁ + 1) * (m / (k₁ + 1))) :=
            pow_le_pow_of_le_one hθ.1.le hθ.2.le (Nat.mul_div_le _ _)
        _ = (θ ^ (k₁ + 1)) ^ (m / (k₁ + 1)) := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hθ.1.le _) hk₀ _
    · rw [← mul_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le

/-- **Paper `lem:counts`** For every family `𝒢` of pairs the steps and the cutting rule can be chosen
so that the families `𝒜 n = 𝓕^n_{♭,*}𝒢` of the descendants produced by the step of the `n`-th
collision satisfy: `𝒜 n` is a family of pairs, `μ^♭_{𝒜 n} = (𝓕_♭^n)_* μ^♭_𝒢`,
`W(𝒜 (n+k)) ≤ 2^{-⌊k/k₀⌋} W(𝒜 n) + C₀ δ⁻¹`, and each pair of `𝒜 (n+k)` has an ancestor in `𝒜 n`,
`k` collisions before; the descendants of a pair of `𝒜 n` carry the image of its measure (these
are the fields of `Table.Evolution`). The weights `w`, `k₀` and `C₀` depend only on the table and
on `a`. -/ theorem counts (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (k₀ : ℕ) (C₀ : ℝ), 1 ≤ k₀ ∧ 0 < C₀ ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      ∀ 𝒢 : Coll, P.IsGenFamily 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
      ∃ 𝒜 : ℕ → Coll, 𝒜 0 = 𝒢 ∧ T.Evolution P w k₀ C₀ 𝒜 := by
  obtain ⟨w, θ, C, hθ, hC, h⟩ := exists_stepW T c ha
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hθ.2
  have hk₀ : θ ^ (k₁ + 1) ≤ 1 / 2 := (pow_le_pow_of_le_one hθ.1.le hθ.2.le k₁.le_succ).trans hk₁.le
  obtain ⟨g, hg⟩ := exists_nat_ge (c.τmax / c.sf)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  refine ⟨w, k₁ + 1, g * C / (1 - θ) + 1, by omega, by positivity, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  refine ⟨δ₀, hδ₀, fun P hP hδ hT 𝒢 g1 g2 => ?_⟩
  have hgP : P.τmax ≤ g * P.sf := by
    have hc : P.toTableConst = c := hP.1.trans h1
    rw [hc]
    exact (div_le_iff₀ c.sf_pos).1 hg
  exact hT.exists_evolution hθ hC (k P hP hδ hT) hk₀ hgP g1 g2

end Billiard3D
