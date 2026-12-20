module

public import Billiard3D.FirstEncounter.FirstClose

/-!
# The constants of Paper `prop:persistence`
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology

noncomputable section

namespace Billiard3D

namespace Params

variable (P : Params) {C D M e η : ℝ} {k : ℕ}

/-- `λ = (1 + τ_min a/2)^{-1}`. -/
def lm : ℝ := (1 + 1 / 2 * P.τmin * P.a)⁻¹

/-- `λ' = (1 + λ)/2`. -/
def lm' : ℝ := (1 + P.lm) / 2

/-- `a = γ(1 - 3β)`. -/
def al : ℝ := P.γ * (1 - 3 * P.bet)

/-- `ϑ = λ'^a`. -/
def th : ℝ := P.lm' ^ P.al

/-- `ē_k = λ'^k ē`. -/
def ek (e : ℝ) (k : ℕ) : ℝ := P.lm' ^ k * e

/-- The constant `C_H`. -/
def cH (C : ℝ) : ℝ := 2 * C / (P.th - P.lm)

/-- `h̄_k = ϑ^k (η + C_H ē^a)`. -/
def hk (C e η : ℝ) (k : ℕ) : ℝ := P.th ^ k * (η + P.cH C * e ^ P.al)

/-- The constant in the Hölder constants of the functions `𝔮_k`. -/
def cA (D : ℝ) : ℝ := D / (1 - P.νs P.a ^ P.γ)

/-- The Hölder constant of the functions `𝔮_k`, for the distance of the positions. -/
def Hk (D M e : ℝ) (k : ℕ) : ℝ := P.cA D * M * ((P.ek e k ^ (2 * P.bet)) ^ P.γ)⁻¹

lemma lm_pos : 0 < P.lm := by
  have := P.τmin_pos
  have := P.a_pos
  unfold lm; positivity

lemma lm_lt_one : P.lm < 1 := by
  have := P.τmin_pos
  have := P.a_pos
  exact inv_lt_one_of_one_lt₀ (by have : 0 < 1 / 2 * P.τmin * P.a := by positivity
                                  linarith)

lemma lm'_pos : 0 < P.lm' := by have := P.lm_pos; unfold lm'; linarith

lemma lm'_lt_one : P.lm' < 1 := by have := P.lm_lt_one; unfold lm'; linarith

lemma lm_lt_lm' : P.lm < P.lm' := by have := P.lm_lt_one; unfold lm'; linarith

lemma bet_mul : P.bet * (1 + P.γ) = P.γ / 2 := by
  have := P.γ_pos
  unfold bet; field_simp

lemma bet_lt : P.bet < 1 / 4 := by
  have := P.γ_pos
  have := P.γ_lt
  have := P.bet_mul
  nlinarith [P.bet_pos]

/-- `β ≤ a ≤ 2β`, `a ≤ γ(1-β)`, `a < 1`. -/
lemma al_bounds : P.bet ≤ P.al ∧ P.al ≤ 2 * P.bet ∧ 0 < P.al ∧ P.al < 1 := by
  have h1 := P.γ_pos
  have h2 := P.γ_lt
  have h3 := P.bet_mul
  have h4 := P.bet_pos
  have h5 := P.bet_lt
  have e : P.al = P.bet * (2 - P.γ) := by unfold al; nlinarith
  rw [e]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma th_pos : 0 < P.th := Real.rpow_pos_of_pos P.lm'_pos _

lemma th_lt_one : P.th < 1 := Real.rpow_lt_one P.lm'_pos.le P.lm'_lt_one P.al_bounds.2.2.1

lemma lm'_le_rpow {s : ℝ} (hs : s ≤ 1) : P.lm' ≤ P.lm' ^ s := by
  conv_lhs => rw [← Real.rpow_one P.lm']
  exact Real.rpow_le_rpow_of_exponent_ge P.lm'_pos P.lm'_lt_one.le hs

lemma lm_lt_th : P.lm < P.th := P.lm_lt_lm'.trans_le (P.lm'_le_rpow P.al_bounds.2.2.2.le)

lemma cH_nonneg (hC : 0 ≤ C) : 0 ≤ P.cH C :=
  div_nonneg (by linarith) (sub_pos.2 P.lm_lt_th).le

lemma νs_rpow_lt : P.νs P.a ^ P.γ < 1 :=
  Real.rpow_lt_one (P.νs_pos P.a_pos).le (P.νs_lt_one P.a_pos) P.γ_pos

lemma cA_mul : P.cA D * (1 - P.νs P.a ^ P.γ) = D :=
  div_mul_cancel₀ _ (sub_pos.2 P.νs_rpow_lt).ne'

lemma le_cA (hD : 0 ≤ D) : D ≤ P.cA D := by
  have h1 := P.νs_rpow_lt
  have h2 : 0 < P.νs P.a ^ P.γ := Real.rpow_pos_of_pos (P.νs_pos P.a_pos) _
  exact le_div_self hD (by linarith) (by linarith)

lemma ek_pos (he : 0 < e) : 0 < P.ek e k := mul_pos (pow_pos P.lm'_pos _) he

lemma ek_le (he : 0 < e) : P.ek e k ≤ e :=
  mul_le_of_le_one_left he.le (pow_le_one₀ P.lm'_pos.le P.lm'_lt_one.le)

lemma ek_succ : P.ek e (k + 1) = P.lm' * P.ek e k := by unfold ek; rw [pow_succ]; ring

lemma ek_rpow (he : 0 < e) (s : ℝ) : P.ek e k ^ s = (P.lm' ^ s) ^ k * e ^ s := by
  unfold ek
  rw [Real.mul_rpow (pow_pos P.lm'_pos _).le he.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul P.lm'_pos.le, ← Real.rpow_mul P.lm'_pos.le, mul_comm s]

/-- `ē_k^s ≤ ϑ^k ē^s` for `s ≥ a`. -/
lemma ek_rpow_le (he : 0 < e) {s : ℝ} (hs : P.al ≤ s) : P.ek e k ^ s ≤ P.th ^ k * e ^ s := by
  rw [P.ek_rpow he]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg P.lm'_pos.le _) ?_ _)
    (Real.rpow_nonneg he.le _)
  exact Real.rpow_le_rpow_of_exponent_ge P.lm'_pos P.lm'_lt_one.le hs

lemma hk_nonneg (hC : 0 ≤ C) (he : 0 < e) (hη : 0 ≤ η) : 0 ≤ P.hk C e η k := by
  have := P.cH_nonneg hC
  have := P.th_pos
  have := Real.rpow_nonneg he.le P.al
  unfold hk; positivity

lemma hk_le (hC : 0 ≤ C) (he : 0 < e) (hη : 0 ≤ η) : P.hk C e η k ≤ η + P.cH C * e ^ P.al := by
  have := P.cH_nonneg hC
  have := Real.rpow_nonneg he.le P.al
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ P.th_pos.le P.th_lt_one.le)

lemma Hk_nonneg (hD : 0 ≤ D) (hM : 0 ≤ M) (he : 0 < e) : 0 ≤ P.Hk D M e k := by
  have h1 := hD.trans (P.le_cA hD)
  have h2 := P.ek_pos (k := k) he
  unfold Hk; positivity

/-- The smallness conditions on `ē` and `η`. -/
structure Small (C s r₃ e η : ℝ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ 1
  η_nonneg : 0 ≤ η
  s1 : C * e ^ (1 - 3 * P.bet) ≤ P.lm'
  s2 : e ^ (2 * P.bet) ≤ r₃
  s3 : e ^ (2 * P.bet) ≤ s / 4
  s4 : C * (η + P.cH C * e ^ P.al + e ^ (P.γ / 2) + e ^ (1 - 3 * P.bet)) ≤ (1 - P.lm) / 2

/-- The conditions hold for `η` and `ē` small. -/
lemma exists_small (C : ℝ) {s r₃ : ℝ} (hC : 1 ≤ C) (hs : 0 < s) (hr : 0 < r₃) :
    ∃ η₀ > 0, ∃ e₀ > 0, ∀ η e, 0 ≤ η → η ≤ η₀ → 0 < e → e ≤ e₀ → P.Small C s r₃ e η := by
  have h1 := P.lm_lt_one
  have h2 := P.lm'_pos
  have h3 := P.bet_pos
  have h4 := P.bet_lt
  have h5 := P.γ_pos
  have h6 := P.al_bounds.2.2.1
  have hcH := P.cH_nonneg (by linarith : 0 ≤ C)
  have lim : ∀ p : ℝ, 0 < p → Tendsto (fun e : ℝ => e ^ p) (𝓝 0) (𝓝 0) := fun p hp => by
    have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rwa [Real.zero_rpow hp.ne'] at this
  have l1 : Tendsto (fun e : ℝ => C * e ^ (1 - 3 * P.bet)) (𝓝 0) (𝓝 0) := by
    simpa using (lim _ (by linarith : 0 < 1 - 3 * P.bet)).const_mul C
  have l2 := lim (2 * P.bet) (by linarith)
  have l4 : Tendsto (fun e : ℝ => C * (P.cH C * e ^ P.al + e ^ (P.γ / 2) + e ^ (1 - 3 * P.bet)))
      (𝓝 0) (𝓝 0) := by
    simpa using ((((lim _ h6).const_mul (P.cH C)).add (lim _ (by linarith : 0 < P.γ / 2))).add
      (lim _ (by linarith : 0 < 1 - 3 * P.bet))).const_mul C
  have key := ((l1.eventually (gt_mem_nhds h2)).and ((l2.eventually (gt_mem_nhds hr)).and
    ((l2.eventually (gt_mem_nhds (by linarith : 0 < s / 4))).and
      (l4.eventually (gt_mem_nhds (by linarith : 0 < (1 - P.lm) / 4))))))
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨(1 - P.lm) / 4 / C, by have : 0 < 1 - P.lm := by linarith
                                 positivity, min 1 (ρ / 2), by positivity, ?_⟩
  intro η e hη hη' he he'
  have he2 := he'.trans (min_le_right _ _)
  obtain ⟨b1, b2, b3, b4⟩ := hb (y := e) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos he]; linarith)
  refine ⟨he, he'.trans (min_le_left _ _), hη, b1.le, b2.le, b3.le, ?_⟩
  rw [le_div_iff₀ (by linarith)] at hη'
  linarith

namespace Small

variable {P} {s r₃ : ℝ} (hS : P.Small C s r₃ e η)
include hS

lemma ek_small (hC : 0 ≤ C) : P.Small C s r₃ (P.ek e k) 0 := by
  have h1 := P.ek_pos (k := k) hS.e_pos
  have h2 := P.ek_le (k := k) hS.e_pos
  have h3 := P.bet_pos
  have h4 := P.bet_lt
  have h5 := P.γ_pos
  have h6 := P.al_bounds.2.2.1
  have hcH := P.cH_nonneg hC
  have mono : ∀ p : ℝ, 0 ≤ p → P.ek e k ^ p ≤ e ^ p := fun p hp => Real.rpow_le_rpow h1.le h2 hp
  refine ⟨h1, h2.trans hS.e_le, le_rfl, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (mono _ (by linarith)) hC).trans hS.s1
  · exact (mono _ (by linarith)).trans hS.s2
  · exact (mono _ (by linarith)).trans hS.s3
  · refine (mul_le_mul_of_nonneg_left ?_ hC).trans hS.s4
    have := mul_le_mul_of_nonneg_left (mono _ h6.le) hcH
    have := mono (P.γ / 2) (by linarith)
    have := mono (1 - 3 * P.bet) (by linarith)
    linarith [hS.η_nonneg]

lemma c0 (hC : 0 ≤ C) : C * P.ek e k ^ (1 - 3 * P.bet) ≤ 1 :=
  (hS.ek_small hC).s1.trans P.lm'_lt_one.le

lemma c4 (hC : 0 ≤ C) :
    C * P.ek e k ^ (1 - P.bet) ≤ P.lm' * P.ek e k ^ (2 * P.bet) := by
  have h := hS.ek_small (k := k) hC
  have e1 : P.ek e k ^ (1 - P.bet) = P.ek e k ^ (1 - 3 * P.bet) * P.ek e k ^ (2 * P.bet) := by
    rw [← Real.rpow_add h.e_pos]; congr 1; ring
  rw [e1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.s1 (Real.rpow_nonneg h.e_pos.le _)

lemma c4' (hC : 0 ≤ C) : C * P.ek e k ^ (1 - P.bet) ≤ P.ek e (k + 1) ^ (2 * P.bet) := by
  refine (hS.c4 hC).trans ?_
  rw [P.ek_succ, Real.mul_rpow P.lm'_pos.le (P.ek_pos hS.e_pos).le]
  exact mul_le_mul_of_nonneg_right (P.lm'_le_rpow (by linarith [P.bet_lt]))
    (Real.rpow_nonneg (P.ek_pos hS.e_pos).le _)

lemma c5 (hC : 0 ≤ C) : C * P.ek e k ^ (1 - P.bet) ≤ s / 4 := by
  have h := hS.ek_small (k := k) hC
  refine (hS.c4 hC).trans ((mul_le_of_le_one_left (Real.rpow_nonneg h.e_pos.le _)
    P.lm'_lt_one.le).trans h.s3)

/-- The gap of the velocities. -/
lemma c2 (hC : 0 ≤ C) : P.lm * P.ek e k + C * (P.hk C e η k * P.ek e k +
    (P.ek e k / P.ek e k ^ P.bet) ^ (1 + P.γ) + P.ek e k ^ 2 / (P.ek e k ^ P.bet) ^ 3) ≤
      P.ek e (k + 1) := by
  have h := hS.ek_small (k := k) hC
  have hh := P.hk_le (k := k) hC hS.e_pos hS.η_nonneg
  have hs4 := hS.s4
  have hle := P.ek_le (k := k) hS.e_pos
  rw [P.ek_succ]
  obtain ⟨x, hx⟩ : ∃ x, x = P.ek e k := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ h.e_pos
  rw [← hx] at hle ⊢
  have e1 : (x / x ^ P.bet) ^ (1 + P.γ) = x * x ^ (P.γ / 2) := by
    have : x / x ^ P.bet = x ^ (1 - P.bet) := by rw [Real.rpow_sub hx0, Real.rpow_one]
    rw [this, ← Real.rpow_mul hx0.le]
    conv_rhs => rw [← Real.rpow_one x, ← Real.rpow_mul hx0.le, one_mul, ← Real.rpow_add hx0]
    congr 1
    linarith [P.bet_mul]
  have e2 : x ^ 2 / (x ^ P.bet) ^ 3 = x * x ^ (1 - 3 * P.bet) := by
    have : (x ^ P.bet) ^ 3 = x ^ (3 * P.bet) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    rw [this, Real.rpow_sub hx0, Real.rpow_one]; ring
  rw [e1, e2]
  have m1 : x ^ (P.γ / 2) ≤ e ^ (P.γ / 2) :=
    Real.rpow_le_rpow hx0.le hle (by linarith [P.γ_pos])
  have m2 : x ^ (1 - 3 * P.bet) ≤ e ^ (1 - 3 * P.bet) :=
    Real.rpow_le_rpow hx0.le hle (by linarith [P.bet_lt])
  have m3 : C * (P.hk C e η k + x ^ (P.γ / 2) + x ^ (1 - 3 * P.bet)) ≤ (1 - P.lm) / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) hC).trans hs4
  calc _ = x * (P.lm + C * (P.hk C e η k + x ^ (P.γ / 2) + x ^ (1 - 3 * P.bet))) := by ring
    _ ≤ x * (P.lm + (1 - P.lm) / 2) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
    _ = P.lm' * x := by unfold lm'; ring

/-- The gap of the curvatures. -/
lemma c3 (hC : 0 ≤ C) : P.lm * P.hk C e η k + C * (P.ek e k / P.ek e k ^ P.bet +
    (P.ek e k / P.ek e k ^ P.bet) ^ P.γ) ≤ P.hk C e η (k + 1) := by
  have h := hS.ek_small (k := k) hC
  have hal := P.ek_rpow (k := k) hS.e_pos P.al
  have hγ := P.γ_pos
  have hγ1 := P.γ_lt
  have hb := P.bet_pos
  have hb1 := P.bet_lt
  obtain ⟨x, hx⟩ : ∃ x, x = P.ek e k := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ h.e_pos
  have hx1 : x ≤ 1 := hx ▸ h.e_le
  rw [← hx] at hal ⊢
  have e0 : x / x ^ P.bet = x ^ (1 - P.bet) := by rw [Real.rpow_sub hx0, Real.rpow_one]
  have m1 : x ^ (1 - P.bet) ≤ x ^ P.al := by
    refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ?_
    unfold al; nlinarith
  have m2 : (x ^ (1 - P.bet)) ^ P.γ ≤ x ^ P.al := by
    rw [← Real.rpow_mul hx0.le]
    refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ?_
    unfold al; nlinarith
  rw [e0]
  have hth : (P.lm' ^ P.al) = P.th := rfl
  rw [hth] at hal
  have hd := sub_pos.2 P.lm_lt_th
  have e1 : P.cH C * (P.th - P.lm) = 2 * C := div_mul_cancel₀ _ hd.ne'
  have m3 : C * (x ^ (1 - P.bet) + (x ^ (1 - P.bet)) ^ P.γ) ≤ 2 * C * (P.th ^ k * e ^ P.al) := by
    rw [← hal]
    calc _ ≤ C * (x ^ P.al + x ^ P.al) := mul_le_mul_of_nonneg_left (add_le_add m1 m2) hC
      _ = _ := by ring
  have m4 : 0 ≤ (P.th - P.lm) * (P.th ^ k * η) :=
    mul_nonneg hd.le (mul_nonneg (pow_nonneg P.th_pos.le _) hS.η_nonneg)
  unfold hk
  rw [← e1] at m3
  rw [pow_succ]
  nlinarith

/-- The Hölder constants. -/
lemma c6 (hD : 0 ≤ D) (hM : 0 ≤ M) : P.νs P.a ^ P.γ * P.Hk D M e k +
    D * M * ((P.ek e (k + 1) ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ P.Hk D M e (k + 1) := by
  have h1 := P.ek_pos (k := k) hS.e_pos
  have h2 := P.ek_pos (k := k + 1) hS.e_pos
  have h3 : P.ek e (k + 1) ≤ P.ek e k := by
    rw [P.ek_succ]; exact mul_le_of_le_one_left h1.le P.lm'_lt_one.le
  have h4 : ((P.ek e k ^ (2 * P.bet)) ^ P.γ)⁻¹ ≤ ((P.ek e (k + 1) ^ (2 * P.bet)) ^ P.γ)⁻¹ :=
    inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
      (Real.rpow_le_rpow h2.le h3 (by linarith [P.bet_pos])) P.γ_pos.le)
  have h5 := hD.trans (P.le_cA hD)
  have h6 : 0 ≤ P.νs P.a ^ P.γ := Real.rpow_nonneg (P.νs_pos P.a_pos).le _
  have e1 := P.cA_mul (D := D)
  obtain ⟨y, hy⟩ : ∃ y, y = ((P.ek e (k + 1) ^ (2 * P.bet)) ^ P.γ)⁻¹ := ⟨_, rfl⟩
  unfold Hk
  rw [← hy] at h4 ⊢
  calc _ ≤ P.νs P.a ^ P.γ * (P.cA D * M * y) + D * M * y := by gcongr
    _ = (P.νs P.a ^ P.γ * P.cA D + D) * M * y := by ring
    _ = P.cA D * M * y := by linear_combination (-(M * y)) * e1

/-- `𝔡̄_k ≤ 2C ϑ^k (η + (C_H + 1) ē^β)`. -/
lemma dbar_le (hC : 0 ≤ C) : Table.dbar P C (P.ek e k) (P.hk C e η k) ≤
    2 * C * (P.cH C + 1) * (P.th ^ k * (η + e ^ P.bet)) := by
  have h1 := P.ek_rpow_le (k := k) hS.e_pos P.al_bounds.2.1
  have hcH := P.cH_nonneg hC
  have hth := pow_nonneg P.th_pos.le k
  have m1 : e ^ P.al ≤ e ^ P.bet :=
    Real.rpow_le_rpow_of_exponent_ge hS.e_pos hS.e_le P.al_bounds.1
  have m2 : e ^ (2 * P.bet) ≤ e ^ P.bet :=
    Real.rpow_le_rpow_of_exponent_ge hS.e_pos hS.e_le (by linarith [P.bet_pos])
  have hη := hS.η_nonneg
  have he := hS.e_pos
  have h2 : P.hk C e η k + P.ek e k ^ (2 * P.bet) ≤
      (P.cH C + 1) * (P.th ^ k * (η + e ^ P.bet)) := by
    calc _ ≤ P.th ^ k * (η + P.cH C * e ^ P.bet) + P.th ^ k * e ^ P.bet := by
          unfold hk; gcongr; exact h1.trans (by gcongr)
      _ = P.th ^ k * (η + P.cH C * e ^ P.bet + e ^ P.bet) := by ring
      _ ≤ P.th ^ k * (η + P.cH C * e ^ P.bet + e ^ P.bet + P.cH C * η) := by
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hcH hη)) hth
      _ = _ := by ring
  unfold Table.dbar
  calc _ ≤ 2 * C * ((P.cH C + 1) * (P.th ^ k * (η + e ^ P.bet))) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = _ := by ring

/-- `ε_* ≤ Const M ϑ^k ē^β`. -/
lemma epsStar_le (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    Table.epsStar P C (P.ek e k) (D * P.Hk D M e k) ≤
      D * P.cA D * C ^ P.γ * M * (P.th ^ k * (η + e ^ P.bet)) := by
  have h1 := P.ek_pos (k := k) hS.e_pos
  have hal := P.ek_rpow_le (k := k) hS.e_pos (le_refl P.al)
  have h5 := hD.trans (P.le_cA hD)
  have hCγ := Real.rpow_nonneg hC P.γ
  have m1 : e ^ P.al ≤ η + e ^ P.bet := by
    have := Real.rpow_le_rpow_of_exponent_ge hS.e_pos hS.e_le P.al_bounds.1
    linarith [hS.η_nonneg]
  have hth := pow_nonneg P.th_pos.le k
  obtain ⟨x, hx⟩ : ∃ x, x = P.ek e k := ⟨_, rfl⟩
  unfold Table.epsStar Hk
  rw [← hx] at h1 hal ⊢
  have e1 : ((x ^ (2 * P.bet)) ^ P.γ)⁻¹ * (C * x ^ (1 - P.bet)) ^ P.γ = C ^ P.γ * x ^ P.al := by
    rw [Real.mul_rpow hC (Real.rpow_nonneg h1.le _), ← Real.rpow_mul h1.le, ← Real.rpow_mul h1.le,
      ← Real.rpow_neg h1.le, mul_left_comm, ← Real.rpow_add h1]
    congr 2
    unfold al; ring
  calc _ = D * P.cA D * M * (((x ^ (2 * P.bet)) ^ P.γ)⁻¹ * (C * x ^ (1 - P.bet)) ^ P.γ) := by ring
    _ = D * P.cA D * C ^ P.γ * M * x ^ P.al := by rw [e1]; ring
    _ ≤ D * P.cA D * C ^ P.γ * M * (P.th ^ k * (η + e ^ P.bet)) := by
        gcongr
        exact hal.trans (mul_le_mul_of_nonneg_left m1 hth)

end Small

end Params

end Billiard3D
