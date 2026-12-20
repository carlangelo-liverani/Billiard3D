module

public import Billiard3D.Decay.SourcePieces
public import Billiard3D.FirstEncounter.FirstCells

/-!
# The states of a source (for Paper `lem:CLT-tube`)

Notation of the proof of Paper `lem:sources` (`Decay/Sources.lean`, `Decay/SourcePieces.lean`): the points of
the sources are `z = Table.srcZ d i n = c_i + (r_i + d) n`, `‖n‖ = 1`, the directions are those of
`Table.srcO d i n = {p ∈ 𝕊² : ⟪p, n⟫ > c_*}`, and `Table.srcPt` is the state on `Σ_♭` of the orbit of `(z,p)`.

* `Table.Xi s (z,p) = 𝓕_♭(z,p)` is the state at the time `s_♭` after the next collision of `(z,p)`;
* `Table.Xi_eq_Fb_srcPt`: it is the image under `𝓕_♭` of `Table.srcPt`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable (T : Table)

/-- The point `z = c_i + (r_i + d) n` of `𝒵`, with normal `ν(z) = n`. -/
def srcZ (d : ℝ) (i : Fin T.k) (n : E3) : E3 := T.ctr i 0 + (T.radius i + d) • n

/-- `𝔒(z) = {p ∈ 𝕊² : ⟪p, ν(z)⟫ > c_*}`, for `z = srcZ d i n`. -/
def srcO (d : ℝ) (i : Fin T.k) (n : E3) : Set E3 := {p | ‖p‖ = 1 ∧ T.srcCos d i < ⟪p, n⟫}

/-- `Ξ(z,p)`, the point of the orbit of `(z,p)` at time `s_♭` after its next collision:
`Φ_s(𝓕(z,p)) = 𝓕_♭(z,p)`. -/
def Xi (s : ℝ) (x : E3 × E3) : E3 × E3 := T.Fb s x

variable {T}

section Src

variable {d : ℝ} {i : Fin T.k} {n p : E3}

lemma srcZ_sub (d : ℝ) (i : Fin T.k) (n : E3) : T.srcZ d i n - T.ctr i 0 = (T.radius i + d) • n := by
  rw [srcZ, add_sub_cancel_left]

lemma measurableSet_srcO (d : ℝ) (i : Fin T.k) (n : E3) : MeasurableSet (T.srcO d i n) := by
  show MeasurableSet ({p : E3 | ‖p‖ = 1} ∩ {p | T.srcCos d i < ⟪p, n⟫})
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_lt measurable_const (by fun_prop))

lemma mem_srcO_iff (hd : 0 < d) (hn : ‖n‖ = 1) :
    p ∈ T.srcO d i n ↔ ‖p‖ = 1 ∧ p ∈ T.srcDir d i n := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, (mem_srcDir_iff hd hn hp).2 (by rwa [real_inner_comm])⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, by rw [real_inner_comm]; exact (mem_srcDir_iff hd hn hp).1 h⟩

/-- The states `(z,p)`, `p ∈ 𝔒(z)`. -/
lemma of_mem_srcO (hd : 0 < d) (hn : ‖n‖ = 1) (hp : p ∈ T.srcO d i n) :
    ‖p‖ = 1 ∧ ‖T.srcZ d i n - T.ctr i 0‖ = T.radius i + d ∧ 0 < ⟪p, T.srcZ d i n - T.ctr i 0⟫ ∧
      tanH (T.ctr i 0) (T.radius i) (T.srcZ d i n, p) < 0 := by
  have hR : 0 < T.radius i + d := by have := T.radius_pos i; linarith
  obtain ⟨hp1, h0, h3⟩ := (mem_srcO_iff hd hn).1 hp
  refine ⟨hp1, ?_, ?_, h3⟩
  · rw [srcZ_sub, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  · rw [srcZ_sub, real_inner_smul_right]; exact mul_pos hR h0

section Flow

variable (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hT hg h0 hs

/-- A source state `x` (on the sphere of radius `r_i + d` around `c = c_{i,w}`, leaving it, on a line
that meets the obstacle) lies on the orbit of the state `e` that leaves the obstacle, at a time
`t(z,p) ∈ [0, s]` (`eq:t-source`); so `𝓕_♭ x = 𝓕_♭ (Φ_s e)`, that is `Ξ = 𝓕_♭ ∘ π_♭`. -/
lemma Fb_src (hd : 0 < d) (hds : 2 * T.radius i * d + d ^ 2 ≤ s ^ 2) {w : Fin 3 → ℤ}
    {x : E3 × E3} (hp : ‖x.2‖ = 1) (h1 : ‖x.1 - T.ctr i w‖ = T.radius i + d)
    (h2 : 0 < ⟪x.2, x.1 - T.ctr i w⟫) (h3 : tanH (T.ctr i w) (T.radius i) x < 0) :
    exitAt (T.ctr i w) (T.radius i) x ∈ T.M ∧
      T.Fb s x = T.Fb s (flow0 s (exitAt (T.ctr i w) (T.radius i) x)) := by
  have hr := T.radius_pos i
  obtain ⟨e, he⟩ : ∃ e, e = exitAt (T.ctr i w) (T.radius i) x := ⟨_, rfl⟩
  have hsp := exitAt_spec hr hp h3
  rw [← he] at hsp ⊢
  have he2 : e.2 = x.2 := by rw [he]; rfl
  have heM : e ∈ T.M := ⟨by rw [he2]; exact hp, i, w, hsp.1, hsp.2.le⟩
  refine ⟨heM, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = tanS (T.ctr i w) x := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha, tanS, real_inner_comm]; exact h2
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * T.radius i * d + d ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hH : -tanH (T.ctr i w) (T.radius i) x = a ^ 2 - q := by
    rw [tanH_eq hp, h1, ← ha, hq]; ring
  obtain ⟨t, ht⟩ : ∃ t, t = a - √(a ^ 2 - q) := ⟨_, rfl⟩
  have hx : x = flow0 t e := by
    rw [he, ht]
    refine Prod.ext ?_ rfl
    simp only [flow0, exitAt, ← ha, hH]
    module
  have hS1 : 0 ≤ √(a ^ 2 - q) := Real.sqrt_nonneg _
  have hS1sq : √(a ^ 2 - q) ^ 2 = a ^ 2 - q := Real.sq_sqrt (by linarith)
  have hS2sq : √q ^ 2 = q := Real.sq_sqrt hq0
  have hS2 : 0 ≤ √q := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg]
    refine Real.sqrt_le_iff.2 ⟨ha0.le, by linarith⟩
  have hts : t ≤ s := by
    have k1 : t ≤ √q := by
      rw [ht]
      by_contra hlt
      push Not at hlt
      have k2 : (√(a ^ 2 - q) + √q) ^ 2 < a ^ 2 := by
        have : 0 ≤ √(a ^ 2 - q) + √q := by positivity
        nlinarith
      nlinarith [mul_nonneg hS1 hS2]
    exact k1.trans (Real.sqrt_le_iff.2 ⟨h0.le, by rw [hq]; exact hds⟩)
  have hc := hasCol_of_finiteHorizon hT (M_subset_Omega heM)
  rw [hx, Fb, Fb, hg.F_flow0 ht0 (hts.trans_lt hs) heM hc, hg.F_flow0 h0.le hs heM hc]

omit hT hg h0 hs in
lemma srcPt_eq (s d : ℝ) (i : Fin T.k) (n p : E3) :
    T.srcPt s d i n p = flow0 s (exitAt (T.ctr i 0) (T.radius i) (T.srcZ d i n, p)) := rfl

/-- `Ξ = 𝓕_♭ ∘ π_♭` on the states of the sources. -/
lemma Xi_eq_Fb_srcPt (hd : 0 < d) (hds : 2 * T.radius i * d + d ^ 2 ≤ s ^ 2) (hn : ‖n‖ = 1)
    (hp : p ∈ T.srcO d i n) :
    T.srcPt s d i n p ∈ T.Sigma s ∧ T.Xi s (T.srcZ d i n, p) = T.Fb s (T.srcPt s d i n p) := by
  obtain ⟨k1, k2, k3, k4⟩ := of_mem_srcO hd hn hp
  obtain ⟨e1, e2⟩ := Fb_src hT hg h0 hs hd hds (x := (T.srcZ d i n, p)) k1 k2 k3 k4
  exact ⟨hg.flow0_mem_sigma hs e1, e2⟩

end Flow

end Src

end Table

end Billiard3D
