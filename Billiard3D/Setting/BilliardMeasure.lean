module

public import Billiard3D.Setting.LineMeasure
public import Billiard3D.Setting.FlatSection

/-!
# The billiard measure (Paper `sec:setting`)

Paper: `dμ = c ⟪p,n(q)⟫ dA(q) dω(p)` on `𝓜`, `c` a normalizing constant, is invariant under `𝓕`.

**The formulation.** `𝓜 ⊂ 𝕋³ × 𝕊²` is modelled by a `ℤ³`-periodic subset of `ℝ³ × ℝ³`. A subset of the
`𝓜` of the paper is a `ℤ³`-invariant set `A` of the lift (`IsPeriodic A`), and
* `Table.liftMeasure` is the `ℤ³`-invariant measure `⟪p,n⟫ dA dω` on the whole lift, of infinite mass;
  `𝓕` preserves it (`Table.measurePreserving_F`), with no condition on the sets;
* `Table.mu` is the *probability* measure `c⟪p,n⟫ dA dω` on the states of the obstacles `(i,0)`, one copy
  for each obstacle of the paper. For periodic `A` the number `μ(A)` is the one of the paper: it does not depend on the
  copies chosen (`Table.lintegral_copies`), and `μ(𝓕⁻¹ A) = μ(A)` (`Table.mu_preimage_F`). Estimates
  on `μ` are sums over the finitely many `i` (`Table.lintegral_mu`) and hold for every measurable set;
* `Table.muFlat s = (Φ_s)_* μ` is `μ^♭`.

**The proof** (Paper: "it is well known"). By `LineMeasure.lean`, in the coordinates (velocity, line) the
measure of the states that leave an obstacle `a` is `lineMeasure` on the lines that meet `a`; the same
holds for the states just after a collision with `a`, in terms of the line before it. A free flight does
not change the line, and for each line (tangencies included) "the next obstacle met" is a bijection of the
obstacles met by the line (`Table.tsum_next`).
-/

@[expose] public section

open Metric RealInnerProductSpace MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-! ## Measurability by countable pieces -/

lemma measurable_of_pieces {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {f f₀ : α → β} {g : ι → α → β} {N : ι → Set α} (hN : ∀ i, MeasurableSet (N i))
    (hg : ∀ i, Measurable (g i)) (hf₀ : Measurable f₀) (h : ∀ i, ∀ x ∈ N i, f x = g i x)
    (h₀ : ∀ x, (∀ i, x ∉ N i) → f x = f₀ x) : Measurable f := by
  intro s hs
  have e : f ⁻¹' s = (⋃ i, N i ∩ g i ⁻¹' s) ∪ ((⋂ i, (N i)ᶜ) ∩ f₀ ⁻¹' s) := by
    ext x
    by_cases hx : ∃ i, x ∈ N i
    · obtain ⟨i, hi⟩ := hx
      constructor
      · intro hxs
        exact Or.inl (mem_iUnion.2 ⟨i, hi, by rw [mem_preimage, ← h i x hi]; exact hxs⟩)
      · rintro (hxs | hxs)
        · obtain ⟨j, hj, hjs⟩ := mem_iUnion.1 hxs
          rw [mem_preimage, h j x hj]; exact hjs
        · exact absurd hi (mem_iInter.1 hxs.1 i)
    · push Not at hx
      constructor
      · intro hxs
        exact Or.inr ⟨mem_iInter.2 hx, by rw [mem_preimage, ← h₀ x hx]; exact hxs⟩
      · rintro (hxs | hxs)
        · obtain ⟨j, hj, -⟩ := mem_iUnion.1 hxs
          exact absurd hj (hx j)
        · rw [mem_preimage, h₀ x hx]; exact hxs.2
  rw [e]
  exact (MeasurableSet.iUnion fun i => (hN i).inter (hg i hs)).union
    ((MeasurableSet.iInter fun i => (hN i).compl).inter (hf₀ hs))

/-! ## Lines and balls -/

lemma ae_lineMeasure : ∀ᵐ y ∂lineMeasure, ‖y.2‖ = 1 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae ae_area)

section Lines

variable {c : E3} {r : ℝ} {y : E3 × E3}

lemma exitAt_spec (hr : 0 < r) (hp : ‖y.2‖ = 1) (hy : y ∈ meets c r) :
    ‖(exitAt c r y).1 - c‖ = r ∧ 0 < ⟪(exitAt c r y).2, (exitAt c r y).1 - c⟫ := by
  have hH : 0 < -tanH c r y := neg_pos.2 hy
  have hs := Real.sq_sqrt hH.le
  constructor
  · have h := norm_line_sq (c := c) (r := r) hp (-tanS c y + √(-tanH c r y))
    have h' : ‖(exitAt c r y).1 - c‖ ^ 2 = r ^ 2 := by
      simp only [exitAt]; linear_combination h + hs
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h'
  · have h := line_inner (q := y.1) (c := c) hp (-tanS c y + √(-tanH c r y))
    simp only [exitAt]
    rw [h, real_inner_comm, ← tanS]
    linarith [Real.sqrt_pos.2 hH]

/-- A state of the line that leaves the ball is `exitAt`. -/
lemma eq_exitAt (hp : ‖y.2‖ = 1) {t : ℝ} (h1 : ‖y.1 + t • y.2 - c‖ = r)
    (h2 : 0 < ⟪y.2, y.1 + t • y.2 - c⟫) :
    y ∈ meets c r ∧ (y.1 + t • y.2, y.2) = exitAt c r y := by
  have h := norm_line_sq (c := c) (r := r) hp t
  rw [h1, sub_self] at h
  rw [line_inner hp, real_inner_comm, ← tanS] at h2
  have e : -tanH c r y = (t + tanS c y) ^ 2 := by linarith
  have e2 : √(-tanH c r y) = t + tanS c y := by rw [e, Real.sqrt_sq (by linarith)]
  refine ⟨?_, ?_⟩
  · show tanH c r y < 0
    nlinarith
  · rw [exitAt, e2]; congr 3; ring

/-- The point where the line enters the ball. -/
lemma eq_bounceAt (hp : ‖y.2‖ = 1) {t : ℝ} (h1 : ‖y.1 + t • y.2 - c‖ = r)
    (h2 : ⟪y.2, y.1 + t • y.2 - c⟫ < 0) :
    y ∈ meets c r ∧ t = -tanS c y - √(-tanH c r y) := by
  have h := norm_line_sq (c := c) (r := r) hp t
  rw [h1, sub_self] at h
  rw [line_inner hp, real_inner_comm, ← tanS] at h2
  have e : -tanH c r y = (-(t + tanS c y)) ^ 2 := by linarith
  have e2 : √(-tanH c r y) = -(t + tanS c y) := by rw [e, Real.sqrt_sq (by linarith)]
  refine ⟨?_, by rw [e2]; ring⟩
  show tanH c r y < 0
  nlinarith

lemma bounceAt_sphere (hr : 0 < r) (hp : ‖y.2‖ = 1) (hy : y ∈ meets c r) :
    ‖(bounceAt c r y).1 - c‖ = r := by
  have hH : 0 < -tanH c r y := neg_pos.2 hy
  have hs := Real.sq_sqrt hH.le
  have h := norm_line_sq (c := c) (r := r) hp (-tanS c y - √(-tanH c r y))
  have h' : ‖(bounceAt c r y).1 - c‖ ^ 2 = r ^ 2 := by
    simp only [bounceAt]; linear_combination h + hs
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h'

lemma negLine_mem_meets : negLine y ∈ meets c r ↔ y ∈ meets c r := by
  have e1 : tanS c (negLine y) = -tanS c y := by simp [tanS, negLine]
  have e2 : tanH c r (negLine y) = tanH c r y := by
    simp only [tanH, tanPerp, e1]; simp [negLine]
  simp only [meets, mem_ofPred_eq, e2]

/-- `outMeasure` is carried by the states that leave the ball. -/
lemma ae_outMeasure (hr : 0 < r) :
    ∀ᵐ x ∂outMeasure c r, ‖x.2‖ = 1 ∧ ‖x.1 - c‖ = r ∧ 0 < ⟪x.2, x.1 - c⟫ := by
  have hS : MeasurableSet {x : E3 × E3 | ‖x.2‖ = 1 ∧ ‖x.1 - c‖ = r ∧ 0 < ⟪x.2, x.1 - c⟫} := by
    have e : {x : E3 × E3 | ‖x.2‖ = 1 ∧ ‖x.1 - c‖ = r ∧ 0 < ⟪x.2, x.1 - c⟫}
        = {x | ‖x.2‖ = 1} ∩ ({x | ‖x.1 - c‖ = r} ∩ {x | 0 < ⟪x.2, x.1 - c⟫}) := rfl
    rw [e]
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
  have hm : Measurable ((meets c r).indicator fun y =>
      {x : E3 × E3 | ‖x.2‖ = 1 ∧ ‖x.1 - c‖ = r ∧ 0 < ⟪x.2, x.1 - c⟫}ᶜ.indicator
        (1 : E3 × E3 → ℝ≥0∞) (exitAt c r y)) :=
    ((measurable_one.indicator hS.compl).comp measurable_exitAt).indicator measurableSet_meets
  rw [ae_iff, ← compl_ofPred, ← lintegral_indicator_one hS.compl,
    lintegral_exitAt hr (measurable_one.indicator hS.compl), lintegral_eq_zero_iff hm]
  filter_upwards [ae_lineMeasure] with y hy
  by_cases h : y ∈ meets c r
  · rw [indicator_of_mem h, indicator_of_notMem]
    · rfl
    · exact fun hn => hn ⟨hy, exitAt_spec hr hy h⟩
  · rw [indicator_of_notMem h]; rfl

end Lines

namespace Table

variable (T : Table)

/-! ## The lines and the billiard map -/

section Next

variable {T}

/-- The state in which the line of `y` leaves the obstacle `a`. -/
abbrev exitO (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) (y : E3 × E3) : E3 × E3 :=
  exitAt (T.ctr a.1 a.2) (T.radius a.1) y

/-- The state just after the collision with the obstacle `a`, along the line of `y`. -/
abbrev bounceO (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) (y : E3 × E3) : E3 × E3 :=
  bounceAt (T.ctr a.1 a.2) (T.radius a.1) y

/-- The line of `y` meets the interior of the obstacle `a`. -/
abbrev meetsO (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) : Set (E3 × E3) :=
  meets (T.ctr a.1 a.2) (T.radius a.1)

lemma exitO_mem {a : Fin T.k × (Fin 3 → ℤ)} {y : E3 × E3} (hp : ‖y.2‖ = 1) (hy : y ∈ T.meetsO a) :
    T.exitO a y ∈ T.MPos := by
  obtain ⟨h1, h2⟩ := exitAt_spec (T.radius_pos a.1) hp hy
  exact ⟨hp, a.1, a.2, h1, h2⟩

variable (hT : T.FiniteHorizon)
include hT

/-- After the obstacle `a`, the line of `y` meets an obstacle `b`, and `𝓕` is `bounceO b`. -/
lemma exists_next {a : Fin T.k × (Fin 3 → ℤ)} {y : E3 × E3} (hp : ‖y.2‖ = 1)
    (hy : y ∈ T.meetsO a) : ∃ b, y ∈ T.meetsO b ∧ T.F (T.exitO a y) = T.bounceO b y := by
  have hw := exitO_mem hp hy
  have hc := hasCol_of_finiteHorizon hT (M_subset_Omega (MPos_subset_M hw))
  obtain ⟨i, z, hcol⟩ := isCol_tau1 hc
  obtain ⟨u, hu⟩ : ∃ u, u = -tanS (T.ctr a.1 a.2) y + √(-tanH (T.ctr a.1 a.2) (T.radius a.1) y)
      + T.tau1 (T.exitO a y) := ⟨_, rfl⟩
  have e : (T.exitO a y).1 + T.tau1 (T.exitO a y) • (T.exitO a y).2 = y.1 + u • y.2 := by
    rw [hu]; simp only [exitO, exitAt]; module
  have h1 := hcol.2.1
  have h2 := hcol.2.2
  rw [e] at h1 h2
  obtain ⟨k1, k2⟩ := eq_bounceAt hp h1 h2
  refine ⟨(i, z), k1, ?_⟩
  rw [F_eq hc, e, nrm_eq h1]
  show _ = bounceAt (T.ctr i z) (T.radius i) y
  rw [bounceAt, ← k2]
  rfl

/-- Two obstacles met by the line of `y` with the same next state coincide. -/
lemma next_inj {a a' : Fin T.k × (Fin 3 → ℤ)} {y : E3 × E3} (hp : ‖y.2‖ = 1)
    (hy : y ∈ T.meetsO a) (hy' : y ∈ T.meetsO a') (h : T.F (T.exitO a y) = T.F (T.exitO a' y)) :
    a = a' := by
  have hcol : ∀ w ∈ T.MPos, T.HasCol w := fun w hw =>
    hasCol_of_finiteHorizon hT (M_subset_Omega (MPos_subset_M hw))
  have k1 := (exitAt_spec (T.radius_pos a.1) hp hy).1
  have k2 := (exitAt_spec (T.radius_pos a'.1) hp hy').1
  have hw := exitO_mem hp hy
  have hw' := exitO_mem hp hy'
  obtain ⟨w, e⟩ : ∃ w, w = T.exitO a y := ⟨_, rfl⟩
  obtain ⟨w', e'⟩ : ∃ w', w' = T.exitO a' y := ⟨_, rfl⟩
  change ‖(T.exitO a y).1 - _‖ = _ at k1
  change ‖(T.exitO a' y).1 - _‖ = _ at k2
  rw [← e] at hw k1 h
  rw [← e'] at hw' k2 h
  have h2 := (F_star_F hw (hcol _ hw)).2.2
  rw [h, (F_star_F hw' (hcol _ hw')).2.2] at h2
  have h3 : w' = w := by
    rw [← star_star (MPos_subset_M hw'), h2, star_star (MPos_subset_M hw)]
  rw [h3] at k2
  exact obstacle_unique k1 k2

/-- Before the obstacle `b`, the line of `y` meets an obstacle `a`. -/
lemma exists_prev {b : Fin T.k × (Fin 3 → ℤ)} {y : E3 × E3} (hp : ‖y.2‖ = 1)
    (hy : y ∈ T.meetsO b) :
    ∃ a, y ∈ T.meetsO a ∧ ‖(T.F (T.exitO a y)).1 - T.ctr b.1 b.2‖ = T.radius b.1 := by
  have hp' : ‖(negLine y).2‖ = 1 := by simpa [negLine] using hp
  have hv := exitO_mem (a := b) hp' (negLine_mem_meets.2 hy)
  have hvs := (exitAt_spec (T.radius_pos b.1) hp' (negLine_mem_meets.2 hy)).1
  change ‖(T.exitO b (negLine y)).1 - _‖ = _ at hvs
  obtain ⟨t, ht⟩ : ∃ t : ℝ, T.exitO b (negLine y) = (y.1 + t • y.2, -y.2) := by
    refine ⟨-(-tanS (T.ctr b.1 b.2) (negLine y)
      + √(-tanH (T.ctr b.1 b.2) (T.radius b.1) (negLine y))), Prod.ext ?_ rfl⟩
    simp only [exitO, exitAt, negLine]
    module
  obtain ⟨v, hvdef⟩ : ∃ v, v = T.exitO b (negLine y) := ⟨_, rfl⟩
  rw [← hvdef] at hv hvs ht
  have hc : T.HasCol v := hasCol_of_finiteHorizon hT (M_subset_Omega (MPos_subset_M hv))
  have hw : T.star (T.F v) ∈ T.MPos := star_mem_MPos (post_mem_MPos hc hv.1)
  obtain ⟨-, -, h3⟩ := F_star_F hv hc
  have hu : T.star (T.F v) = (y.1 + (t - T.tau1 v) • y.2, y.2) := by
    rw [star_F hc]
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = T.tau1 v := ⟨_, rfl⟩
    rw [← hτ, ht]
    refine Prod.ext ?_ (neg_neg _)
    simp only
    module
  obtain ⟨-, i, z, h1, h2⟩ := id hw
  rw [hu] at h1 h2
  obtain ⟨k1, k2⟩ := eq_exitAt hp h1 h2
  refine ⟨(i, z), k1, ?_⟩
  have h5 : T.exitO (i, z) y = T.star (T.F v) := by rw [hu]; exact k2.symm
  rw [h5, h3]
  exact hvs

/-- For each line, "the next obstacle" is a bijection of the obstacles met by the line. -/
lemma tsum_next {y : E3 × E3} (hp : ‖y.2‖ = 1) (f : E3 × E3 → ℝ≥0∞) :
    ∑' a, (T.meetsO a).indicator (fun y => f (T.F (T.exitO a y))) y
      = ∑' a, (T.meetsO a).indicator (fun y => f (T.bounceO a y)) y := by
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin T.k × (Fin 3 → ℤ)), S = {a | y ∈ T.meetsO a} := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ S ↔ y ∈ T.meetsO a := fun a => by rw [hS]; rfl
  choose next hnext using fun a : S => exists_next hT hp ((hmem a).1 a.2)
  let N : S → S := fun a => ⟨next a, (hmem _).2 (hnext a).1⟩
  have hinj : Function.Injective N := by
    intro a a' h
    have h' : next a = next a' := congrArg Subtype.val h
    exact Subtype.ext (next_inj hT hp ((hmem a).1 a.2) ((hmem a').1 a'.2)
      (by rw [(hnext a).2, (hnext a').2, h']))
  have hsurj : Function.Surjective N := by
    intro b
    obtain ⟨a, ha, h⟩ := exists_prev hT hp ((hmem b).1 b.2)
    refine ⟨⟨a, (hmem a).2 ha⟩, Subtype.ext ?_⟩
    have h1 := hnext ⟨a, (hmem a).2 ha⟩
    have h2 : T.F (T.exitO a y) = T.bounceO (next ⟨a, (hmem a).2 ha⟩) y := h1.2
    rw [h2] at h
    exact obstacle_unique (bounceAt_sphere (T.radius_pos _) hp h1.1) h
  have key : ∀ g : Fin T.k × (Fin 3 → ℤ) → E3 × E3 → ℝ≥0∞,
      ∑' a, (T.meetsO a).indicator (g a) y = ∑' a : S, g a y := by
    intro g
    rw [tsum_subtype S fun a => g a y]
    refine tsum_congr fun a => ?_
    by_cases h : a ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hmem a).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hmem a).2 h)]
  rw [key, key, ← (Equiv.ofBijective N ⟨hinj, hsurj⟩).tsum_eq fun a : S => f (T.bounceO a y)]
  exact tsum_congr fun a => by rw [(hnext a).2]; rfl

end Next

/-! ## Measurability of `𝓕`, `τ`, `n` and `*` -/

section Measurability

variable {T}

/-- The states with a collision with the obstacle `a`. -/
def colO (T : Table) (a : Fin T.k × (Fin 3 → ℤ)) : Set (E3 × E3) :=
  {x | T.IsCol x a.1 a.2 (colTime (T.ctr a.1 a.2) (T.radius a.1) x)}

lemma mem_colO {a : Fin T.k × (Fin 3 → ℤ)} {x : E3 × E3} {t : ℝ} (h : T.IsCol x a.1 a.2 t) :
    x ∈ T.colO a ∧ t = colTime (T.ctr a.1 a.2) (T.radius a.1) x := by
  have e := isCol_eq_colTime h
  exact ⟨by show T.IsCol _ _ _ _; rw [← e]; exact h, e⟩

lemma measurable_colTime (c : E3) (r : ℝ) : Measurable (colTime c r) := by
  unfold colTime colDisc; fun_prop

lemma measurableSet_colO (a : Fin T.k × (Fin 3 → ℤ)) : MeasurableSet (T.colO a) := by
  obtain ⟨g, hg⟩ : ∃ g, g = colTime (T.ctr a.1 a.2) (T.radius a.1) := ⟨_, rfl⟩
  have hm : Measurable g := hg ▸ measurable_colTime _ _
  have e : T.colO a = {x | 0 < g x} ∩ ({x | ‖x.1 + g x • x.2 - T.ctr a.1 a.2‖ = T.radius a.1} ∩
      {x | ⟪x.2, x.1 + g x • x.2 - T.ctr a.1 a.2⟫ < 0}) := by rw [hg]; rfl
  rw [e]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

lemma measurableSet_hasCol : MeasurableSet {x | T.HasCol x} := by
  have e : {x | T.HasCol x} = ⋃ a, T.colO a := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, i, z, h⟩
      exact ⟨(i, z), (mem_colO (a := (i, z)) h).1⟩
    · rintro ⟨a, h⟩
      exact ⟨_, a.1, a.2, h⟩
  rw [e]
  exact MeasurableSet.iUnion measurableSet_colO

/-- The collision time is measurable. -/
theorem measurable_tau1 : Measurable T.tau1 := by
  refine measurable_of_pieces (f₀ := fun _ => 0)
    (N := fun a => T.colO a ∩ ⋂ b, ((T.colO b)ᶜ ∪ {x | colTime (T.ctr a.1 a.2) (T.radius a.1) x
      ≤ colTime (T.ctr b.1 b.2) (T.radius b.1) x}))
    (g := fun a => colTime (T.ctr a.1 a.2) (T.radius a.1)) (fun a => ?_)
    (fun a => measurable_colTime _ _) measurable_const ?_ ?_
  · exact (measurableSet_colO a).inter (MeasurableSet.iInter fun b =>
      (measurableSet_colO b).compl.union
        (measurableSet_le (measurable_colTime _ _) (measurable_colTime _ _)))
  · rintro a x ⟨h1, h2⟩
    refine le_antisymm (tau1_le h1) ?_
    obtain ⟨i, z, hc⟩ := isCol_tau1 ⟨_, a.1, a.2, h1⟩
    obtain ⟨k1, k2⟩ := mem_colO (a := (i, z)) hc
    rw [k2]
    exact (mem_iInter.1 h2 (i, z)).resolve_left fun hn => hn k1
  · intro x hx
    by_cases hc : T.HasCol x
    · exfalso
      obtain ⟨i, z, hcol⟩ := isCol_tau1 hc
      obtain ⟨k1, k2⟩ := mem_colO (a := (i, z)) hcol
      refine hx (i, z) ⟨k1, mem_iInter.2 fun b => ?_⟩
      by_cases hb : x ∈ T.colO b
      · refine Or.inr ?_
        show colTime _ _ x ≤ _
        rw [← k2]
        exact tau1_le hb
      · exact Or.inl hb
    · have : T.colSet x = ∅ := not_nonempty_iff_eq_empty.1 hc
      rw [tau1, this, Real.sInf_empty]

lemma measurable_nrm : Measurable T.nrm := by
  have h1 : ∀ a : Fin T.k × (Fin 3 → ℤ),
      MeasurableSet {q : E3 | ‖q - T.ctr a.1 a.2‖ = T.radius a.1} :=
    fun a => measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h2 : ∀ a : Fin T.k × (Fin 3 → ℤ),
      Measurable fun q : E3 => (T.radius a.1)⁻¹ • (q - T.ctr a.1 a.2) := fun a => by fun_prop
  have h3 : ∀ a : Fin T.k × (Fin 3 → ℤ), ∀ q ∈ {q : E3 | ‖q - T.ctr a.1 a.2‖ = T.radius a.1},
      T.nrm q = (T.radius a.1)⁻¹ • (q - T.ctr a.1 a.2) :=
    fun a q hq => nrm_eq (i := a.1) (w := a.2) hq
  refine measurable_of_pieces (f₀ := fun _ => 0) h1 h2 measurable_const h3 fun q hq => ?_
  rw [nrm, dite_eq_right]
  rintro ⟨a, ha⟩
  exact hq a ha

lemma measurable_star : Measurable T.star := by
  have := measurable_nrm (T := T)
  unfold star; fun_prop

/-- The billiard map is measurable. -/
theorem measurable_F : Measurable T.F := by
  classical
  have h1 := measurable_nrm (T := T)
  have h2 := measurable_tau1 (T := T)
  have e : T.F = fun x => if T.HasCol x then (x.1 + T.tau1 x • x.2,
      x.2 - (2 * ⟪x.2, T.nrm (x.1 + T.tau1 x • x.2)⟫) • T.nrm (x.1 + T.tau1 x • x.2)) else x := by
    ext1 x
    by_cases hc : T.HasCol x
    · rw [ite_eq_left hc, F_eq hc]
    · rw [ite_eq_right hc, F, post_of_not hc]
  rw [e]
  have h3 : Measurable fun x : E3 × E3 => T.nrm (x.1 + T.tau1 x • x.2) := h1.comp (by fun_prop)
  exact Measurable.ite measurableSet_hasCol (by fun_prop) measurable_id

end Measurability

/-! ## The invariant measure on the lift -/

/-- The measure `⟪p,n⟫ dA dω` on the states that leave the obstacle `a`. -/
abbrev outO (a : Fin T.k × (Fin 3 → ℤ)) : Measure (E3 × E3) :=
  outMeasure (T.ctr a.1 a.2) (T.radius a.1)

/-- The `ℤ³`-invariant measure `⟪p,n(q)⟫ dA(q) dω(p)` on the whole periodic set `𝓜 ⊂ ℝ³ × ℝ³`. -/
def liftMeasure : Measure (E3 × E3) := Measure.sum T.outO

/-- The measure `⟪p,n(q)⟫ dA(q) dω(p)` on the states of the obstacles `(i,0)`: one copy for each
obstacle of the paper. -/
def cellMeasure : Measure (E3 × E3) := Measure.sum fun i : Fin T.k => T.outO (i, 0)

variable {T}

lemma ae_outO (a : Fin T.k × (Fin 3 → ℤ)) :
    ∀ᵐ x ∂T.outO a, x ∈ T.MPos ∧ ‖x.1 - T.ctr a.1 a.2‖ = T.radius a.1 := by
  filter_upwards [ae_outMeasure (c := T.ctr a.1 a.2) (T.radius_pos a.1)] with x hx
  exact ⟨⟨hx.1, a.1, a.2, hx.2.1, hx.2.2⟩, hx.2.1⟩

lemma lintegral_F_lift (hT : T.FiniteHorizon) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (T.F x) ∂T.liftMeasure = ∫⁻ x, f x ∂T.liftMeasure := by
  have h1 : ∀ a, ∫⁻ x, f (T.F x) ∂T.outO a
      = ∫⁻ y, (T.meetsO a).indicator (fun y => f (T.F (T.exitO a y))) y ∂lineMeasure := fun a =>
    lintegral_exitAt (T.radius_pos a.1) (f := fun x => f (T.F x)) (hf.comp measurable_F)
  have h2 : ∀ a, ∫⁻ x, f x ∂T.outO a
      = ∫⁻ y, (T.meetsO a).indicator (fun y => f (T.bounceO a y)) y ∂lineMeasure := fun a =>
    lintegral_bounceAt (T.radius_pos a.1) hf
  rw [liftMeasure, lintegral_sum_measure, lintegral_sum_measure, tsum_congr h1, tsum_congr h2,
    ← lintegral_tsum, ← lintegral_tsum]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_lineMeasure] with y hy
    exact tsum_next hT hy f
  · exact fun a => ((hf.comp measurable_bounceAt).indicator measurableSet_meets).aemeasurable
  · exact fun a => (((hf.comp measurable_F).comp measurable_exitAt).indicator
      measurableSet_meets).aemeasurable

/-- Remark, not used in the proofs. The billiard map preserves the measure `⟪p,n(q)⟫ dA(q) dω(p)`, on the periodic
lift of `𝓜`. -/
theorem measurePreserving_F (hT : T.FiniteHorizon) :
    MeasurePreserving T.F T.liftMeasure T.liftMeasure := by
  refine ⟨measurable_F, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_F hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (measurable_F hs),
    ← lintegral_F_lift hT (measurable_one.indicator hs)]
  rfl

lemma lintegral_star_out (a : Fin T.k × (Fin 3 → ℤ)) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (T.star x) ∂T.outO a = ∫⁻ x, f x ∂T.outO a := by
  rw [← lintegral_starAt (c := T.ctr a.1 a.2) (T.radius_pos a.1) hf]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_outO a] with x hx
  rw [star, nrm_eq hx.2, starAt]

/-! ## The translations, and the passage to one copy of each obstacle -/

/-- The integrals on two copies of the same obstacle. -/
lemma lintegral_tshift_out {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) (i : Fin T.k)
    (z v : Fin 3 → ℤ) : ∫⁻ x, f (tshift v x) ∂T.outO (i, z) = ∫⁻ x, f x ∂T.outO (i, z + v) := by
  have hs : Measurable (tshift v) := by unfold tshift; fun_prop
  rw [outO, outO, lintegral_outMeasure (T.radius_pos i) (f := fun x => f (tshift v x)) (hf.comp hs),
    lintegral_outMeasure (T.radius_pos i) hf]
  refine lintegral_congr fun p => ?_
  congr 1
  refine lintegral_congr fun n => ?_
  simp only [tshift, ctr_add_lattice, add_right_comm]

/-- A subset of the `𝓜` of the paper is a `ℤ³`-invariant subset of the lift. -/
def _root_.Billiard3D.IsPeriodic (A : Set (E3 × E3)) : Prop := ∀ v x, tshift v x ∈ A ↔ x ∈ A

/-- The integral of a periodic function does not depend on the copies of the obstacles. -/
theorem lintegral_copies {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ v x, f (tshift v x) = f x) (z : Fin T.k → Fin 3 → ℤ) :
    ∑' i, ∫⁻ x, f x ∂T.outO (i, z i) = ∫⁻ x, f x ∂T.cellMeasure := by
  rw [cellMeasure, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [← zero_add (z i), ← lintegral_tshift_out hf]
  simp only [hper]

/-- The states on the sphere of the obstacle `b`. -/
def onO (T : Table) (b : Fin T.k × (Fin 3 → ℤ)) : Set (E3 × E3) :=
  {x | ‖x.1 - T.ctr b.1 b.2‖ = T.radius b.1}

lemma measurableSet_onO (b : Fin T.k × (Fin 3 → ℤ)) : MeasurableSet (T.onO b) :=
  measurableSet_eq_fun (by fun_prop) (by fun_prop)

lemma onO_unique {b b' : Fin T.k × (Fin 3 → ℤ)} {x : E3 × E3} (h : x ∈ T.onO b)
    (h' : x ∈ T.onO b') : b = b' := obstacle_unique (i := b.1) (z := b.2) (j := b'.1) (w := b'.2) h h'

lemma tsum_onO {b : Fin T.k × (Fin 3 → ℤ)} {x : E3 × E3} (h : x ∈ T.onO b)
    (g : E3 × E3 → ℝ≥0∞) : ∑' b', (T.onO b').indicator g x = g x := by
  rw [tsum_eq_single b, indicator_of_mem h]
  exact fun b' hb' => indicator_of_notMem (fun h' => hb' (onO_unique h' h)) _

lemma indicator_onO_tshift {f : E3 × E3 → ℝ≥0∞} (hper : ∀ v x, f (tshift v x) = f x)
    (j : Fin T.k) (w : Fin 3 → ℤ) (x : E3 × E3) :
    (T.onO (j, w)).indicator f (tshift w x) = (T.onO (j, 0)).indicator f x := by
  have : tshift w x ∈ T.onO (j, w) ↔ x ∈ T.onO (j, 0) := by
    have e := tshift_sub_ctr (T := T) w x.1 j 0
    rw [zero_add] at e
    show ‖x.1 + lattice w - T.ctr j w‖ = _ ↔ ‖x.1 - T.ctr j 0‖ = _
    rw [e]
  by_cases h : x ∈ T.onO (j, 0)
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h), hper]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]

lemma lintegral_onO_lift {f : E3 × E3 → ℝ≥0∞} (b : Fin T.k × (Fin 3 → ℤ)) :
    ∫⁻ x, (T.onO b).indicator f x ∂T.liftMeasure = ∫⁻ x, f x ∂T.outO b := by
  rw [liftMeasure, lintegral_sum_measure, tsum_eq_single b]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_outO b] with x hx
    have h : x ∈ T.onO b := hx.2
    rw [indicator_of_mem h]
  · intro b' hb
    rw [← lintegral_zero (μ := T.outO b')]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_outO b'] with x hx
    have h : x ∈ T.onO b' := hx.2
    exact indicator_of_notMem (fun h' => hb (onO_unique h h')) _

lemma lintegral_F_out (hT : T.FiniteHorizon) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ v x, f (tshift v x) = f x) (i : Fin T.k) :
    ∫⁻ x, f (T.F x) ∂T.outO (i, 0)
      = ∑' j, ∑' z, ∫⁻ x, (T.onO (j, 0)).indicator f (T.F x) ∂T.outO (i, z) := by
  have hfS : ∀ b, Measurable fun x => (T.onO b).indicator f (T.F x) := fun b =>
    (hf.indicator (measurableSet_onO b)).comp measurable_F
  have e1 : ∫⁻ x, f (T.F x) ∂T.outO (i, 0)
      = ∫⁻ x, ∑' b, (T.onO b).indicator f (T.F x) ∂T.outO (i, 0) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_outO (T := T) (i, 0)] with x hx
    have hc := hasCol_of_finiteHorizon hT (M_subset_Omega (MPos_subset_M hx.1))
    obtain ⟨-, j, w, h, -⟩ := post_mem_MPos hc hx.1.1
    have h' : T.F x ∈ T.onO (j, w) := h
    exact (tsum_onO h' f).symm
  rw [e1, lintegral_tsum fun b => (hfS b).aemeasurable]
  obtain ⟨A, hA⟩ : ∃ A : Fin T.k → (Fin 3 → ℤ) → ℝ≥0∞, ∀ j w, A j w
      = ∫⁻ x, (T.onO (j, w)).indicator f (T.F x) ∂T.outO (i, 0) := ⟨_, fun _ _ => rfl⟩
  have e2 : ∀ b : Fin T.k × (Fin 3 → ℤ),
      ∫⁻ x, (T.onO b).indicator f (T.F x) ∂T.outO (i, 0) = A b.1 b.2 := fun b => (hA b.1 b.2).symm
  rw [tsum_congr e2, tsum_prod]
  refine tsum_congr fun j => ?_
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun w => ?_
  have h := lintegral_tshift_out (T := T) (hfS (j, -w)) i w (-w)
  rw [add_neg_cancel] at h
  rw [Equiv.neg_apply, hA, ← h]
  refine lintegral_congr fun x => ?_
  rw [F_tshift, indicator_onO_tshift hper]

lemma lintegral_F_cell (hT : T.FiniteHorizon) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ v x, f (tshift v x) = f x) :
    ∫⁻ x, f (T.F x) ∂T.cellMeasure = ∫⁻ x, f x ∂T.cellMeasure := by
  rw [cellMeasure, lintegral_sum_measure, lintegral_sum_measure,
    tsum_congr (lintegral_F_out hT hf hper), tsum_comm]
  refine tsum_congr fun j => ?_
  rw [← lintegral_onO_lift (j, 0), ← lintegral_F_lift hT (hf.indicator (measurableSet_onO _)),
    liftMeasure, lintegral_sum_measure]
  obtain ⟨A, hA⟩ : ∃ A : Fin T.k → (Fin 3 → ℤ) → ℝ≥0∞, ∀ i z, A i z
      = ∫⁻ x, (T.onO (j, 0)).indicator f (T.F x) ∂T.outO (i, z) := ⟨_, fun _ _ => rfl⟩
  have e2 : ∀ b : Fin T.k × (Fin 3 → ℤ),
      ∫⁻ x, (T.onO (j, 0)).indicator f (T.F x) ∂T.outO b = A b.1 b.2 := fun b => (hA b.1 b.2).symm
  rw [tsum_congr e2, tsum_prod]
  simp only [hA]

/-! ## The probability measure `μ` -/

lemma outO_lt_top (a : Fin T.k × (Fin 3 → ℤ)) : T.outO a univ < ∞ := by
  rw [← lintegral_one, lintegral_outMeasure (T.radius_pos a.1) measurable_const]
  have h : ∀ᵐ p ∂area, ENNReal.ofReal (T.radius a.1 ^ 2) * ∫⁻ n, 1 * ENNReal.ofReal ⟪p, n⟫ ∂area
      ≤ ENNReal.ofReal (T.radius a.1 ^ 2) * area univ := by
    filter_upwards [ae_area] with p hp
    refine mul_le_mul_right ?_ _
    rw [← lintegral_one]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_area] with n hn
    rw [one_mul]
    refine ENNReal.ofReal_le_one.2 ((real_inner_le_norm p n).trans ?_)
    rw [hp, hn, one_mul]
  refine (lintegral_mono_ae h).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    (measure_lt_top _ _)

lemma area_ne_zero : area ≠ 0 := by
  intro h
  have h1 : area univ = 0 := by rw [h]; rfl
  rw [area, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    Measure.measure_univ_eq_zero] at h1
  exact Measure.toSphere_ne_zero _ h1

lemma outO_ne_zero (a : Fin T.k × (Fin 3 → ℤ)) : T.outO a univ ≠ 0 := by
  have hr := T.radius_pos a.1
  intro h
  have hm : Measurable fun p : E3 => ENNReal.ofReal (T.radius a.1 ^ 2) *
      ∫⁻ n, 1 * ENNReal.ofReal ⟪p, n⟫ ∂area :=
    (Measurable.lintegral_prod_right' (f := fun x : E3 × E3 => 1 * ENNReal.ofReal ⟪x.1, x.2⟫)
      (by fun_prop)).const_mul _
  rw [← lintegral_one, lintegral_outMeasure hr measurable_const, lintegral_eq_zero_iff hm] at h
  have hne : (ae area).NeBot := ae_neBot.2 area_ne_zero
  obtain ⟨p, hp0, hp⟩ := (h.and ae_area).exists
  have h1 := lintegral_cyl hr hp (f := fun _ => 1) measurable_const
  have hp1 : ENNReal.ofReal (T.radius a.1 ^ 2) * ∫⁻ n, 1 * ENNReal.ofReal ⟪p, n⟫ ∂area = 0 := hp0
  rw [hp1, lintegral_one, Measure.restrict_apply_univ] at h1
  have ho : IsOpen (cyl p (T.radius a.1)) := by
    have e : cyl p (T.radius a.1) = {q | 0 < ⟪p, q⟫} ∩ ({q | ⟪p, q⟫ < 1} ∩
        {q | ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 < T.radius a.1 ^ 2}) := rfl
    rw [e]
    exact (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun q => ⟪p, q⟫) (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (f := fun q => ⟪p, q⟫) (g := fun _ => (1 : ℝ)) (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (f := fun q => ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2) (g := fun _ => T.radius a.1 ^ 2)
          (by fun_prop) (by fun_prop)))
  refine (ho.measure_pos volume ⟨(1 / 2 : ℝ) • p, ?_⟩).ne' h1
  have e : ⟪p, (1 / 2 : ℝ) • p⟫ = 1 / 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; norm_num
  refine ⟨by rw [e]; norm_num, by rw [e]; norm_num, ?_⟩
  rw [e, norm_smul, hp]
  norm_num
  positivity

variable (T)

/-- **Paper `txt:2`** The probability measure `dμ = c⟪p,n(q)⟫ dA(q) dω(p)`, `c` the normalizing constant,
on the states of one copy `(i,0)` of each obstacle. -/
def mu : Measure (E3 × E3) := (T.cellMeasure univ)⁻¹ • T.cellMeasure

variable {T}

lemma cell_lt_top : T.cellMeasure univ < ∞ := by
  rw [cellMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun i _ => outO_lt_top _

lemma cell_ne_zero (hT : T.FiniteHorizon) : T.cellMeasure univ ≠ 0 := by
  have hk : Nonempty (Fin T.k) := by
    by_contra hk
    rw [not_nonempty_iff] at hk
    have hv : (EuclideanSpace.single 0 1 : E3) ≠ 0 := by simp
    obtain ⟨t, ht⟩ := hT 0 _ hv
    obtain ⟨i, -⟩ := mem_iUnion.1 (interior_subset ht)
    exact hk.elim i
  obtain ⟨i⟩ := hk
  intro h
  rw [cellMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_eq_zero_iff] at h
  exact outO_ne_zero _ (h i)

theorem isProbabilityMeasure_mu (hT : T.FiniteHorizon) : IsProbabilityMeasure T.mu := by
  constructor
  rw [mu, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (cell_ne_zero hT) cell_lt_top.ne

lemma lintegral_mu (f : E3 × E3 → ℝ≥0∞) :
    ∫⁻ x, f x ∂T.mu = (T.cellMeasure univ)⁻¹ * ∑' i, ∫⁻ x, f x ∂T.outO (i, 0) := by
  rw [mu, lintegral_smul_measure, cellMeasure, lintegral_sum_measure, smul_eq_mul]

/-- `μ` is carried by the states just after a collision: grazing states have measure `0`. -/
lemma ae_mu : ∀ᵐ x ∂T.mu, x ∈ T.MPos := by
  refine Measure.ae_smul_measure ?_ _
  rw [cellMeasure, Measure.ae_sum_iff]
  exact fun i => (ae_outO (i, 0)).mono fun x hx => hx.1

/-- `μ` is invariant under the billiard map: `∫ f ∘ 𝓕 dμ = ∫ f dμ` for every measurable
`f ≥ 0` on `𝓜`, that is, periodic. -/
theorem lintegral_mu_F (hT : T.FiniteHorizon) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ v x, f (tshift v x) = f x) : ∫⁻ x, f (T.F x) ∂T.mu = ∫⁻ x, f x ∂T.mu := by
  rw [mu, lintegral_smul_measure, lintegral_smul_measure, lintegral_F_cell hT hf hper]

/-- **Paper `txt:2`** `μ(𝓕⁻¹ A) = μ(A)` for every measurable subset `A` of `𝓜` (a periodic set). -/
theorem mu_preimage_F (hT : T.FiniteHorizon) {A : Set (E3 × E3)} (hA : MeasurableSet A)
    (hper : IsPeriodic A) : T.mu (T.F ⁻¹' A) = T.mu A := by
  classical
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one (measurable_F hA),
    ← lintegral_mu_F hT (measurable_one.indicator hA)]
  · rfl
  · intro v x
    simp only [indicator, hper v x, Pi.one_apply]

/-- `μ` is invariant under the time reversal `(x,p) ↦ (x, 2⟪p,n⟫n - p)`. -/
theorem measurePreserving_star : MeasurePreserving T.star T.mu T.mu := by
  refine ⟨measurable_star, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_star hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (measurable_star hs), lintegral_mu, lintegral_mu]
  congr 1
  refine tsum_congr fun i => ?_
  rw [← lintegral_star_out _ (measurable_one.indicator hs)]
  rfl

/-! ## The measure `μ^♭` on `Σ_♭` -/

variable (T)

/-- Paper `sec:alignment`: `μ^♭ = (Φ_s)_* μ`, `s = s_♭`. -/
def muFlat (s : ℝ) : Measure (E3 × E3) := T.mu.map (T.flow s)

variable {T}

section
variable {τmin s : ℝ} (hg : T.SepBound τmin) (hs : s < τmin)
include hg hs

lemma muFlat_eq : T.muFlat s = T.mu.map (flow0 s) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_mu] with x hx
  exact hg.flow_eq hs (MPos_subset_M hx)

lemma muFlat_apply {A : Set (E3 × E3)} (hA : MeasurableSet A) :
    T.muFlat s A = T.mu (flow0 s ⁻¹' A) := by
  rw [muFlat_eq hg hs, Measure.map_apply (continuous_flow0 s).measurable hA]

theorem isProbabilityMeasure_muFlat (hT : T.FiniteHorizon) : IsProbabilityMeasure (T.muFlat s) := by
  have := isProbabilityMeasure_mu hT
  rw [muFlat_eq hg hs]
  infer_instance

lemma ae_muFlat {P : E3 × E3 → Prop} (h : ∀ x ∈ T.MPos, P (flow0 s x)) : ∀ᵐ z ∂T.muFlat s, P z := by
  have hm : MeasurePreserving (flow0 s) T.mu (T.muFlat s) :=
    ⟨(continuous_flow0 s).measurable, (muFlat_eq hg hs).symm⟩
  let e : (E3 × E3) ≃ᵐ (E3 × E3) :=
    { toFun := flow0 s
      invFun := flow0 (-s)
      left_inv := fun x => by rw [flow0_flow0, add_neg_cancel, flow0_zero']
      right_inv := fun x => by rw [flow0_flow0, neg_add_cancel, flow0_zero']
      measurable_toFun := (continuous_flow0 s).measurable
      measurable_invFun := (continuous_flow0 (-s)).measurable }
  rw [← hm.map_eq]
  exact (e.measurableEmbedding.ae_map_iff).2 (ae_mu.mono h)

lemma ae_muFlat_sigma : ∀ᵐ z ∂T.muFlat s, z ∈ T.Sigma s :=
  ae_muFlat hg hs fun _ hx => hg.flow0_mem_sigma hs (MPos_subset_M hx)

/-- Paper `sec:alignment`: `μ^♭` is invariant under `𝓕_♭`: `μ^♭(𝓕_♭⁻¹ A) = μ^♭(A)` for every measurable
periodic `A`. -/
theorem muFlat_preimage_Fb (hT : T.FiniteHorizon) (h0 : 0 ≤ s) {A : Set (E3 × E3)}
    (hA : MeasurableSet A) (hper : IsPeriodic A) : T.muFlat s (T.Fb s ⁻¹' A) = T.muFlat s A := by
  have hm := (continuous_flow0 s).measurable
  have hB : MeasurableSet ((fun z => flow0 s (T.F z)) ⁻¹' A) := (hm.comp measurable_F) hA
  have hFx : ∀ x ∈ T.MPos, T.F (flow0 s x) = T.F x ∧ T.Fb s (flow0 s x) = flow0 s (T.F x) :=
    fun x hx => by
      have hM := MPos_subset_M hx
      have hc := hasCol_of_finiteHorizon hT (M_subset_Omega hM)
      exact ⟨hg.F_flow0 h0 hs hM hc, hg.Fb_flow0 h0 hs hM hc⟩
  have e1 : T.muFlat s (T.Fb s ⁻¹' A) = T.muFlat s ((fun z => flow0 s (T.F z)) ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [ae_muFlat (P := fun z => T.Fb s z = flow0 s (T.F z)) hg hs fun x hx => by
      rw [(hFx x hx).1, (hFx x hx).2]] with z hz
    show T.Fb s z ∈ A ↔ flow0 s (T.F z) ∈ A
    rw [hz]
  have hper' : IsPeriodic (flow0 s ⁻¹' A) := fun v x => by
    rw [mem_preimage, flow0_tshift, hper v, mem_preimage]
  rw [e1, muFlat_apply hg hs hB, muFlat_apply hg hs hA, ← mu_preimage_F hT (hm hA) hper']
  refine measure_congr ?_
  filter_upwards [ae_mu] with x hx
  show flow0 s (T.F (flow0 s x)) ∈ A ↔ flow0 s (T.F x) ∈ A
  rw [(hFx x hx).1]

end

end Table

end Billiard3D

end
