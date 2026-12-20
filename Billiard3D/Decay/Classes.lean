module

public import Billiard3D.Decay.Reweight
public import Billiard3D.FirstEncounter.FirstClose

/-!
# The classes `𝒰_r` and the regularization lemma (Paper `def:classes`, `lem:regular`)

The measures are on the lift `E3 × E3`, as everywhere: an equality between the image of a measure
under `𝓕_♭` and a measure on the torus is tested on periodic functions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- Exponentials against logarithms: `K q^n X ≤ 1` as soon as `n ≥ C (1 + ln X)`. -/
lemma exists_log_rate {q K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hK : 0 < K) :
    ∃ C ≥ 1, ∀ X ≥ 1, ∀ n : ℕ, C * (1 + Real.log X) ≤ n → K * q ^ n * X ≤ 1 := by
  have hl : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq hq1)
  refine ⟨max 1 (max 1 (Real.log K) / -Real.log q), le_max_left _ _, fun X hX n hn => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlX := Real.log_nonneg hX
  have h1 : max 1 (Real.log K) * (1 + Real.log X) ≤ n * -Real.log q := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (max 1 (Real.log K) / -Real.log q))
      (by linarith : 0 ≤ 1 + Real.log X)
    have := this.trans hn
    rwa [div_mul_eq_mul_div, div_le_iff₀ hl] at this
  have h2 : Real.log K + Real.log X ≤ max 1 (Real.log K) * (1 + Real.log X) := by
    have a1 := le_max_left 1 (Real.log K)
    have a2 := le_max_right 1 (Real.log K)
    nlinarith
  have h3 : Real.log (K * q ^ n * X) ≤ 0 := by
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_mul hK.ne' (by positivity), Real.log_pow]
    linarith
  exact (Real.log_nonpos_iff (by positivity)).1 h3

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc r : ℕ} {B C₀ : ℝ}

/-- **Paper `def:classes`** The class `𝒰_r`: the probability measures `ν` on `Σ_♭` such that
`(𝓕_♭^{r N_c})_* ν = μ^♭_𝒢` for a standard family `𝒢` of pairs. -/
def cls (T : Table) (P : Params) (w : WParams) (B : ℝ) (Nc r : ℕ) : Set (Measure (E3 × E3)) :=
  {ν | IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ T.Sigma P.sf) ∧
    ∃ 𝒢 : Coll, P.IsStdFamily w B 𝒢 ∧ (∀ i, T.IsPair P (𝒢.pair i)) ∧
      Measure.map (T.Fb P.sf)^[r * Nc] ν = T.flatMeasColl P.sf 𝒢}

/-- The conclusion of Paper `lem:counts` (`Billiard3D.counts`): every family of pairs has an
evolution. -/
def Evolves (T : Table) (P : Params) (w : WParams) (k₀ : ℕ) (C₀ : ℝ) : Prop :=
  ∀ 𝒢 : Coll, P.IsGenFamily 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
    ∃ 𝒜 : ℕ → Coll, 𝒜 0 = 𝒢 ∧ T.Evolution P w k₀ C₀ 𝒜

/-- `𝒰_r ⊂ 𝒰_{r+1}`. -/
theorem cls_succ (hT : T.Adm P) (hev : T.Evolves P w k₀ C₀) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀)
    (hB : 2 * C₀ ≤ B) (hN : k₀ ≤ Nc) : T.cls P w B Nc r ⊆ T.cls P w B Nc (r + 1) := by
  rintro ν ⟨h1, h2, 𝒢, h3, h4, h5⟩
  obtain ⟨𝒜, rfl, hE⟩ := hev 𝒢 h3.toIsGenFamily h4
  refine ⟨h1, h2, 𝒜 Nc, hE.isStdFamily hk₀ hC₀ hB h3 hN, hE.pairs Nc, ?_⟩
  rw [add_mul, one_mul, hT.map_iterate_add h2, h5, hE.meas Nc]

/-- `(𝓕_♭^{N_c})_* 𝒰_{r+1} ⊂ 𝒰_r`. -/
theorem map_mem_cls (hT : T.Adm P) {ν : Measure (E3 × E3)} (hν : ν ∈ T.cls P w B Nc (r + 1)) :
    Measure.map (T.Fb P.sf)^[Nc] ν ∈ T.cls P w B Nc r := by
  obtain ⟨h1, h2, 𝒢, h3, h4, h5⟩ := hν
  obtain ⟨k1, k2⟩ := hT.iterate_Fb_ae h2 Nc
  refine ⟨(Measure.isProbabilityMeasure_map_iff k1).2 h1, k2, 𝒢, h3, h4, ?_⟩
  rw [← hT.map_iterate_add h2, ← h5]
  congr 2; ring

/-- `𝒰_r` is convex, also for countable convex combinations. -/
theorem cls_convex (hT : T.Adm P) {J : Type} [Countable J] {c : J → ℝ}
    {ν : J → Measure (E3 × E3)} (hc : ∀ j, 0 ≤ c j) (h1 : HasSum c 1)
    (hν : ∀ j, 0 < c j → ν j ∈ T.cls P w B Nc r) :
    Measure.sum (fun j => ENNReal.ofReal (c j) • ν j) ∈ T.cls P w B Nc r := by
  have hz : ∀ j, j ∉ {j | 0 < c j} → c j = 0 := fun j hj => le_antisymm (not_lt.1 hj) (hc j)
  have e : Measure.sum (fun j => ENNReal.ofReal (c j) • ν j) =
      Measure.sum fun j : {j // 0 < c j} => ENNReal.ofReal (c j) • ν j := by
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    refine (tsum_subtype_eq_of_support_subset (s := {j | 0 < c j})
      (f := fun j => (ENNReal.ofReal (c j) • ν j) s) fun j hj => ?_).symm
    by_contra hn
    refine hj ?_
    simp [hz j hn]
  have h1' : HasSum (fun j : {j // 0 < c j} => c j) 1 :=
    (hasSum_subtype_iff_of_support_subset (s := {j | 0 < c j}) (f := c) fun j hj => by
      by_contra hn; exact hj (hz j hn)).2 h1
  choose a1 a2 𝒢 a3 a4 a5 using fun j : {j // 0 < c j} => hν j j.2
  have hne : ∀ j, Nonempty (𝒢 j).ι := fun j => by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact one_ne_zero ((a3 j).hasSum.unique hasSum_empty)
  obtain ⟨𝒢₀, h𝒢₀⟩ : ∃ 𝒢₀ : Coll, 𝒢₀ =
      ⟨{j // 0 < c j}, fun j => c j, fun j => (𝒢 j).pair (hne j).some, fun j => j.2⟩ := ⟨_, rfl⟩
  subst h𝒢₀
  have hg0 : P.IsGenFamily ⟨{j // 0 < c j}, fun j => c j, fun j => (𝒢 j).pair (hne j).some,
      fun j => j.2⟩ := ⟨fun j => (a3 j).pair _, h1'⟩
  have hae : ∀ᵐ x ∂(Measure.sum fun j : {j // 0 < c j} => ENNReal.ofReal (c j) • ν j),
      x ∈ T.Sigma P.sf := by
    rw [Measure.ae_sum_iff]
    exact fun j => Measure.ae_smul_measure (a2 j) _
  have hmass : ∑' j : {j // 0 < c j}, ENNReal.ofReal (c j) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => j.2.le) h1'.summable, h1'.tsum_eq,
      ENNReal.ofReal_one]
  rw [e]
  refine ⟨⟨?_⟩, hae, Coll.bind ⟨{j // 0 < c j}, fun j => c j, fun j => (𝒢 j).pair (hne j).some,
      fun j => j.2⟩ 𝒢, ⟨hg0.bind fun j => (a3 j).toIsGenFamily,
    fun x => (a3 x.1).std x.2, ?_⟩, fun x => a4 x.1 x.2, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ, ← hmass]
    refine tsum_congr fun j => ?_
    have := a1 j
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  · rw [Coll.W_bind]
    calc _ ≤ ∑' j : {j // 0 < c j}, ENNReal.ofReal (c j) * ENNReal.ofReal (P.δ⁻¹ * B) :=
          tsum_le_tsum fun j => mul_le_mul_right (a3 j).W_le _
      _ = _ := by rw [ENNReal.tsum_mul_right, hmass, one_mul]
  · rw [Measure.map_sum (hT.iterate_Fb_ae hae _).1, flatMeasColl_bind]
    refine congrArg _ (funext fun j => ?_)
    rw [Measure.map_smul _ (hT.iterate_Fb_ae (a2 j) _).1, a5 j]

lemma IsPair.flatW_univ (hT : T.Adm P) {ℓ : StdPair} (h : T.IsPair P ℓ) {d : E2 → ℝ} {ε H : ℝ}
    (hd : ℓ.Weight P d ε H) : T.flatW P ℓ d univ = ENNReal.ofReal (ℓ.wt d) := by
  rw [flatW, Measure.map_apply_of_aemeasurable (h.aemeasurable_xf hT _) MeasurableSet.univ,
    preimage_univ, hd.chartMeas_univ h.std.isGen.toIsGenStdPair]

/-- If `2𝔠_♭ ≤ 𝔠`, then after a collision the log-Hölder constants are at most
`𝔠 - (1-ν_*^γ)𝔠/2`. -/
lemma lcOne_le (h : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c) :
    T.lcOne P + (1 - P.νs P.a ^ P.γ) / 2 * P.c ≤ P.c := by
  have := cflat_spec (T := T) (c := P.toTableConst) (b := P.b)
    (Z := P.Z) (A := P.c / 2) P.a_pos P.γ_pos (by linarith)
  unfold lcOne
  nlinarith

/-- The family of the pairs `ℓ_{d_j}`, with weights `p_j m_j / m`, for a family of pairs of mass one
and functions `d_j` with `∑ p_j m_j = m`. -/
lemma exists_rewFamily (hT : T.Adm P) {𝒢 : Coll} (hp : ∀ j, T.IsPair P (𝒢.pair j))
    {d : 𝒢.ι → E2 → ℝ} {ε H m : ℝ} (hm : 0 < m) (hd : ∀ j, (𝒢.pair j).Weight P (d j) ε H)
    (hs : ∀ j, P.IsStdPair ((𝒢.pair j).rew (d j)))
    (hsum : ∑' j, ENNReal.ofReal (𝒢.p j) * ENNReal.ofReal ((𝒢.pair j).wt (d j)) =
      ENNReal.ofReal m) :
    ∃ 𝒢' : Coll, P.IsGenFamily 𝒢' ∧ (∀ j, T.IsPair P (𝒢'.pair j)) ∧
      𝒢'.W w ≤ ENNReal.ofReal ((1 + w.Λ) / m) * 𝒢.W w ∧
      T.flatMeasColl P.sf 𝒢' = ENNReal.ofReal m⁻¹ •
        Measure.sum fun j => ENNReal.ofReal (𝒢.p j) • T.flatW P (𝒢.pair j) (d j) := by
  have hg : ∀ j, P.IsGenStdPair (𝒢.pair j) := fun j => (hp j).std.isGen.toIsGenStdPair
  have hw : ∀ j, 0 < (𝒢.pair j).wt (d j) := fun j => (hd j).wt_pos (hg j)
  have hm' := inv_pos.2 hm
  refine ⟨⟨𝒢.ι, fun j => m⁻¹ * (𝒢.p j * (𝒢.pair j).wt (d j)), fun j => (𝒢.pair j).rew (d j),
    fun j => mul_pos hm' (mul_pos (𝒢.p_pos j) (hw j))⟩, ⟨fun j => (hs j).toIsGenStdPair, ?_⟩,
    fun j => (hp j).rew (hs j), ?_, ?_⟩
  · refine Coll.mass_eq_one_iff.1 ?_
    change ∑' j, ENNReal.ofReal (m⁻¹ * (𝒢.p j * (𝒢.pair j).wt (d j))) * 1 = 1
    have : ∀ j, ENNReal.ofReal (m⁻¹ * (𝒢.p j * (𝒢.pair j).wt (d j))) * 1 = ENNReal.ofReal m⁻¹ *
        (ENNReal.ofReal (𝒢.p j) * ENNReal.ofReal ((𝒢.pair j).wt (d j))) := fun j => by
      rw [mul_one, ENNReal.ofReal_mul hm'.le, ENNReal.ofReal_mul (𝒢.p_pos j).le]
    rw [tsum_congr this, ENNReal.tsum_mul_left, hsum, ← ENNReal.ofReal_mul hm'.le,
      inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]
  · rw [Coll.W, Coll.W, Coll.sum, Coll.sum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j => ?_
    have hγ := w.one_add_Λ_pos
    have b0 := (hg j).bdry_nonneg
    have b1 := (hd j).bdry_rew_le (hg j)
    have b2 := w.pairW_le (hs j).toIsGenStdPair
    have b3 := w.bdry_le_pairW (hg j)
    have b4 := (hs j).toIsGenStdPair.bdry_nonneg
    have hpj := 𝒢.p_pos j
    have hwj := hw j
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hpj.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc m⁻¹ * (𝒢.p j * (𝒢.pair j).wt (d j)) *
          w.pairW ((𝒢.pair j).rew (d j))
        ≤ m⁻¹ * (𝒢.p j * (𝒢.pair j).wt (d j)) *
          ((1 + w.Λ) * (((𝒢.pair j).wt (d j))⁻¹ * (𝒢.pair j).bdry)) := by
          refine mul_le_mul_of_nonneg_left (b2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left b1 hγ.le
      _ = (1 + w.Λ) / m * (𝒢.p j * (𝒢.pair j).bdry) := by field_simp
      _ ≤ _ := by gcongr
  · ext s hs'
    rw [flatMeasColl, smul_apply, Measure.sum_apply _ hs', Measure.sum_apply _ hs', smul_eq_mul,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hwj := hw j
    have hpj := 𝒢.p_pos j
    rw [(hp j).flatMeas_rew hT (hd j) (hs j), smul_smul, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm'.le]
    congr 2
    field_simp

set_option maxHeartbeats 2000000 in
/-- **Paper `lem:regular`** `𝒰_r ⊂ 𝒰_{r+1}`, `(𝓕_♭^{N_c})_* 𝒰_{r+1} ⊂ 𝒰_r` and `𝒰_r` is convex,
if `N_c ≥ k₀` and `B ≥ 2C₀`. Moreover, let `𝒢 = {(p_i, ℓ_i)}` be a family of pairs with `W(𝒢) ≤ A δ⁻¹`,
and `d_i : ℓ_i^♭ → [ε,1]` functions, written in the charts, with `Hol(d_i) ≤ H`; let `m = ∑ p_i ∫
d_i dμ^♭_{ℓ_i}` (`StdPair.wt`). Then `m⁻¹ ∑ p_i d_i μ^♭_{ℓ_i}` (`Table.flatW`) is in `𝒰_r` if `r
N_c ≥ C_R (1 + ln(AH/(εm)))`. The constant `C_R` does not depend on `δ`. The hypothesis
`Table.Evolves` is the conclusion of Paper `lem:counts`. -/
theorem regular (T : Table) (P₀ : Params) (w : WParams) {k₀ : ℕ} {C₀ B : ℝ} (hk₀ : 1 ≤ k₀)
    (hC₀ : 0 < C₀) (hB : 2 * C₀ ≤ B) : ∃ CR > 0, ∀ P : Params, P.SameBut P₀ → T.Adm P →
    2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c → T.Evolves P w k₀ C₀ →
    (∀ Nc r : ℕ, k₀ ≤ Nc → T.cls P w B Nc r ⊆ T.cls P w B Nc (r + 1) ∧
      (∀ ν ∈ T.cls P w B Nc (r + 1), Measure.map (T.Fb P.sf)^[Nc] ν ∈ T.cls P w B Nc r) ∧
      ∀ (J : Type) [Countable J] (c : J → ℝ) (ν : J → Measure (E3 × E3)), (∀ j, 0 ≤ c j) →
        HasSum c 1 → (∀ j, 0 < c j → ν j ∈ T.cls P w B Nc r) →
        Measure.sum (fun j => ENNReal.ofReal (c j) • ν j) ∈ T.cls P w B Nc r) ∧
    ∀ 𝒢 : Coll, P.IsGenFamily 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
    ∀ (d : 𝒢.ι → E2 → ℝ) (A H ε m : ℝ), 1 ≤ A → 1 ≤ H → 0 < ε → ε ≤ 1 →
      𝒢.W w ≤ ENNReal.ofReal (A * P.δ⁻¹) →
      (∀ i, ∀ ξ ∈ (𝒢.pair i).D, ε ≤ d i ξ ∧ d i ξ ≤ 1) →
      (∀ i, ∀ ξ ∈ (𝒢.pair i).D, ∀ ζ ∈ (𝒢.pair i).D, |d i ξ - d i ζ| ≤
        H * ‖T.xf P.sf (𝒢.pair i).toStdGraph ξ - T.xf P.sf (𝒢.pair i).toStdGraph ζ‖ ^ P.γ) →
      HasSum (fun i => 𝒢.p i * (𝒢.pair i).wt (d i)) m →
      ∀ Nc r : ℕ, CR * (1 + Real.log (A * H / (ε * m))) ≤ ((r * Nc : ℕ) : ℝ) →
        (ENNReal.ofReal m⁻¹ • Measure.sum fun i =>
          ENNReal.ofReal (𝒢.p i) • T.flatW P (𝒢.pair i) (d i)) ∈ T.cls P w B Nc r := by
  have hB0 : 0 < B := by linarith
  have hγm := w.one_add_Λ_pos
  -- the constants
  obtain ⟨q, hq⟩ : ∃ q, q = P₀.νs P₀.a ^ P₀.γ := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.rpow_pos_of_pos (P₀.νs_pos P₀.a_pos) _
  have hq1 : q < 1 := hq ▸ νs_rpow_lt_one P₀.a_pos P₀.γ_pos
  have hc0 := P₀.c_pos
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (1 - q) / 2 * P₀.c := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; have := sub_pos.2 hq1; positivity
  have hKf := P₀.one_le_Kf
  have hKg : 0 < P₀.Kf ^ P₀.γ := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨C₁, hC₁, h₁⟩ := exists_log_rate hq0 hq1 (K := P₀.Kf ^ P₀.γ / μ) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_log_rate (q := 1 / 2) (by norm_num) (by norm_num)
    (K := 2 * (1 + w.Λ) * (1 + C₀) / B) (by positivity)
  have hk₀' : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hkC : 0 ≤ (k₀ : ℝ) * (C₂ + 1) := by positivity
  refine ⟨2 * (C₁ + k₀ * (C₂ + 1) + 1) + 1, by positivity, fun P hP hT hc hev =>
    ⟨fun Nc r hN => ⟨cls_succ hT hev hk₀ hC₀ hB hN, fun ν hν => map_mem_cls hT hν,
      fun J _ c ν a1 a2 a3 => cls_convex hT a1 a2 a3⟩, ?_⟩⟩
  intro 𝒢 hg hp d A H ε m hA hH hε hε1 hW hd hdH hm Nc r hN
  have eK : P.Kf = P₀.Kf := by simp only [Params.Kf, hP.1, hP.2.2.1]
  have eγ : P.γ = P₀.γ := hP.2.2.2.2.1
  have ec : P.c = P₀.c := hP.2.2.2.2.2
  have eq : P.νs P.a ^ P.γ = q := by rw [hq, hP.1, hP.2.1, eγ]
  have hνs := P.νs_pos P.a_pos
  have hδ := inv_pos.2 P.δ_pos
  have hKP := P.one_le_Kf
  -- the weights on the pairs that are reached by a map with a Lipschitz inverse
  have hHol : ∀ (x t K : ℝ), 0 ≤ x → 0 ≤ t → 0 ≤ K → x ≤ K * t →
      H * x ^ P.γ ≤ H * K ^ P.γ * t ^ P.γ := fun x t K hx ht hK h => by
    rw [mul_assoc, ← Real.mul_rpow hK ht]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h P.γ_pos.le) (by linarith)
  have hw0 : ∀ i, (𝒢.pair i).Weight P (d i) ε (H * P.Kf ^ P.γ) := fun i =>
    ⟨hε, by positivity, fun ξ hξ => (hd i ξ hξ).1, fun ξ hξ => (hd i ξ hξ).2, fun ξ hξ ζ hζ =>
      (hdH i ξ hξ ζ hζ).trans (hHol _ _ _ (norm_nonneg _) (norm_nonneg _) (by linarith)
        (((hp i).hasPast hT).norm_xf_sub_le hT (hp i).std.isGen hξ hζ))⟩
  -- the mass
  have hwt : ∀ i, ε ≤ (𝒢.pair i).wt (d i) ∧ (𝒢.pair i).wt (d i) ≤ 1 := fun i =>
    (hw0 i).wt_mem (hp i).std.isGen.toIsGenStdPair
  have hmε : ε ≤ m := by
    have := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hwt i).1 (𝒢.p_pos i).le)
      (hg.hasSum.mul_right ε) hm
    rwa [one_mul] at this
  have hm1 : m ≤ 1 := hasSum_le (fun i => mul_le_of_le_one_right (𝒢.p_pos i).le (hwt i).2) hm
    hg.hasSum
  have hm0 : 0 < m := hε.trans_le hmε
  have hmsum : ∑' i, ENNReal.ofReal (𝒢.p i) * ENNReal.ofReal ((𝒢.pair i).wt (d i)) =
      ENNReal.ofReal m := by
    rw [← hm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (𝒢.p_pos i).le (hε.le.trans (hwt i).1)) hm.summable]
    exact tsum_congr fun i => (ENNReal.ofReal_mul (𝒢.p_pos i).le).symm
  -- the times
  obtain ⟨X, hX⟩ : ∃ X, X = A * H / (ε * m) := ⟨_, rfl⟩
  have hX1 : H / ε ≤ X := by
    rw [hX, div_le_div_iff₀ hε (by positivity)]
    have : H * (ε * m) ≤ H * (ε * A) := by gcongr; linarith
    linarith
  have hX2 : A / m ≤ X := by
    rw [hX, div_le_div_iff₀ hm0 (by positivity)]
    have : A * (ε * m) ≤ A * (H * m) := by gcongr; linarith
    linarith
  have hX3 : 1 ≤ X := ((one_le_div₀ hm0).2 (hm1.trans hA)).trans hX2
  rw [← hX] at hN
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + Real.log X := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by have := Real.log_nonneg hX3; linarith
  rw [← hL] at hN
  obtain ⟨N, hN'⟩ : ∃ N, N = r * Nc := ⟨_, rfl⟩
  rw [← hN'] at hN
  obtain ⟨n, hn⟩ : ∃ n, n = N / 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  have hnk : n ≤ k := by omega
  have hn2 : (N : ℝ) ≤ 2 * n + 1 := by exact_mod_cast (by omega : N ≤ 2 * n + 1)
  have hn3 : (C₁ + k₀ * (C₂ + 1) + 1) * L ≤ n := by nlinarith
  have hkL : 0 ≤ (k₀ : ℝ) * (C₂ + 1) * L := by positivity
  have t1 : C₁ * L ≤ n := by linarith
  have t2 : (k₀ : ℝ) * ((C₂ + 1) * L) ≤ k := by
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  have t3 : C₂ * L ≤ (k / k₀ : ℕ) := by
    have h1 : k < k₀ * (k / k₀ + 1) := Nat.lt_mul_div_succ k (by omega)
    have h2 : (k : ℝ) ≤ k₀ * ((k / k₀ : ℕ) + 1) := by exact_mod_cast h1.le
    have h3 := le_of_mul_le_mul_left (t2.trans h2) (by linarith)
    linarith
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
    refine ⟨n - 1, ?_⟩
    have a1 : 0 ≤ C₁ * L := by positivity
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  rw [hL] at t1 t3
  have r1 := h₁ X hX3 n t1
  have r2 := h₂ X hX3 (k / k₀) t3
  -- the densities
  obtain ⟨𝒜, h𝒜, hE⟩ := hev 𝒢 hg hp
  subst h𝒜
  obtain ⟨π, Y, hY, hpush⟩ := hE.push hT n (d := d) fun i =>
    (hw0 i).continuousOn (hp i).std.isGen.toIsGenStdPair
  have hw1 : ∀ j, ((𝒜 n).pair j).Weight P (fun ζ => d (π j) (Y j ζ)) ε
      (H * (P.Kf * P.νs P.a ^ n) ^ P.γ) := fun j =>
    ⟨hε, by positivity, fun ζ hζ => (hd _ _ (hY j ζ hζ).1).1, fun ζ hζ => (hd _ _ (hY j ζ hζ).1).2,
      fun ξ hξ ζ hζ => (hdH _ _ (hY j ξ hξ).1 _ (hY j ζ hζ).1).trans
        (hHol _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity)
          ((hY j ξ hξ).2.2.2 ζ hζ 0 (Nat.zero_le n)))⟩
  have hlc : ∀ j, P.lc ((𝒜 n).pair j) ≤ T.lcOne P := by rw [hn']; exact hE.lc_le n'
  have hstd : ∀ j, P.IsStdPair (((𝒜 n).pair j).rew fun ζ => d (π j) (Y j ζ)) := fun j => by
    have hgj := (hE.pairs n j).std.isGen.toIsGenStdPair
    refine ⟨(hw1 j).isGen_rew hgj, ((hw1 j).logHolder_rew_le hgj).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    have e1 : (P.Kf * P.νs P.a ^ n) ^ P.γ = P₀.Kf ^ P₀.γ * q ^ n := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← eq, eK, eγ, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul hνs.le, ← Real.rpow_mul hνs.le, mul_comm (n : ℝ)]
    have e2 : H * (P.Kf * P.νs P.a ^ n) ^ P.γ / ε ≤ μ := by
      have h3 : P₀.Kf ^ P₀.γ / μ * q ^ n * (H / ε) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hX1 (by positivity)).trans r1
      calc _ = μ * (P₀.Kf ^ P₀.γ / μ * q ^ n * (H / ε)) := by rw [e1]; field_simp
        _ ≤ μ * 1 := mul_le_mul_of_nonneg_left h3 hμ0.le
        _ = μ := mul_one μ
    have e3 := lcOne_le hc
    rw [eq, ec, ← hμ] at e3
    rw [ec]
    linarith [hlc j]
  -- the measure after `n` collisions
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Measure.sum fun i =>
    ENNReal.ofReal ((𝒜 0).p i) • T.flatW P ((𝒜 0).pair i) (d i) := ⟨_, rfl⟩
  have hσs : ∀ᵐ x ∂σ, x ∈ T.Sigma P.sf := by
    have := (𝒜 0).countable
    rw [hσ, Measure.ae_sum_iff]
    exact fun i => Measure.ae_smul_measure ((hp i).ae_sigma_flatW hT _) _
  have hσ1 : σ univ = ENNReal.ofReal m := by
    rw [hσ, Measure.sum_apply _ MeasurableSet.univ, ← hmsum]
    refine tsum_congr fun i => ?_
    rw [smul_apply, smul_eq_mul, (hp i).flatW_univ hT (hw0 i)]
  rw [← hσ] at hpush ⊢
  have hmsum' : ∑' j, ENNReal.ofReal ((𝒜 n).p j) *
      ENNReal.ofReal (((𝒜 n).pair j).wt fun ζ => d (π j) (Y j ζ)) = ENNReal.ofReal m := by
    have := congrArg (fun μ : Measure (E3 × E3) => μ univ) hpush
    rw [Measure.map_apply_of_aemeasurable (hT.iterate_Fb_ae hσs n).1 MeasurableSet.univ,
      preimage_univ, hσ1, Measure.sum_apply _ MeasurableSet.univ] at this
    rw [this]
    refine tsum_congr fun j => ?_
    rw [smul_apply, smul_eq_mul, (hE.pairs n j).flatW_univ hT (hw1 j)]
  obtain ⟨𝒢', g1, g2, g3, g4⟩ := exists_rewFamily (w := w) hT (hE.pairs n) hm0 hw1 hstd hmsum'
  rw [← hpush] at g4
  obtain ⟨ℬ, hℬ, hF⟩ := hev 𝒢' g1 g2
  have hmi := inv_pos.2 hm0
  have hνs : ∀ᵐ x ∂(ENNReal.ofReal m⁻¹ • σ), x ∈ T.Sigma P.sf := Measure.ae_smul_measure hσs _
  refine ⟨⟨?_⟩, hνs, ℬ k, ⟨hF.family k, fun i => (hF.pairs k i).std.toIsStdPair, ?_⟩,
    hF.pairs k, ?_⟩
  · rw [smul_apply, smul_eq_mul, hσ1, ← ENNReal.ofReal_mul hmi.le, inv_mul_cancel₀ hm0.ne',
      ENNReal.ofReal_one]
  · -- the boundary
    have w1 : (𝒜 n).W w ≤ ENNReal.ofReal ((A + C₀) * P.δ⁻¹) := by
      have := hE.W_le 0 n
      rw [zero_add] at this
      refine this.trans ?_
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      refine le_trans (mul_le_of_le_one_left' ?_) hW
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num) (by norm_num))
    have w2 := hF.W_le 0 k
    rw [zero_add, hℬ] at w2
    refine w2.trans ((add_le_add_left (mul_le_mul_right (g3.trans
      (mul_le_mul_right w1 _)) _) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1 / 2) ^ (k / k₀) := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy]; positivity
    rw [← hy] at r2 ⊢
    have w3 : y * ((1 + w.Λ) / m * (A + C₀)) ≤ B / 2 := by
      have a1 : A + C₀ ≤ (1 + C₀) * A := by nlinarith
      have a2 : 2 * (1 + w.Λ) * (1 + C₀) / B * y * (A / m) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hX2 (by positivity)).trans r2
      calc y * ((1 + w.Λ) / m * (A + C₀)) ≤ y * ((1 + w.Λ) / m * ((1 + C₀) * A)) := by gcongr
        _ = B / 2 * (2 * (1 + w.Λ) * (1 + C₀) / B * y * (A / m)) := by field_simp
        _ ≤ B / 2 * 1 := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = B / 2 := mul_one _
    have := mul_le_mul_of_nonneg_right w3 hδ.le
    nlinarith
  · rw [← hN', hk, hT.map_iterate_add hνs, Measure.map_smul _ (hT.iterate_Fb_ae hσs n).1, ← g4,
      hF.meas k, hℬ]

end Table

end Billiard3D
