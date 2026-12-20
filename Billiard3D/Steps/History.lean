module

public import Billiard3D.Steps.Steps

/-!
# Children, descendants and their history (Paper `sec:steps`, `lem:history`)

* `Table.IsStar`: the choices of `D_*`: `D_c` or `D_f` for a step of type N, `D` for type F or T.
* `Table.IsChild P ℓ t ℓ'`: `ℓ'` is a child of `ℓ`, for the admissible step `t`.
* `Table.Descends P ℓ₀ s ℓ`: `ℓ` is a descendant of `ℓ₀`, at time `s` (the sum of the steps).
* `Table.SameItinN.concat`: if `x, x'` have the same itinerary up to time `s` and `Φ_s x, Φ_s x'`
  up to time `t`, then `x, x'` have the same itinerary up to time `s + t`.
* `Table.history`: Paper `lem:history`.
-/

@[expose] public section

open Metric RealInnerProductSpace Set

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table}

/-! ## Concatenation of itineraries -/

lemma iterate_F_add (x : E3 × E3) (n k : ℕ) : T.F^[n + k] x = T.F^[k] (T.F^[n] x) := by
  rw [add_comm, Function.iterate_add_apply]

lemma cTime_add (x : E3 × E3) (n k : ℕ) :
    T.cTime x (n + k) = T.cTime x n + T.cTime (T.F^[n] x) k := by
  induction k with
  | zero => simp [cTime]
  | succ k ih => rw [← add_assoc, cTime, cTime, ih, iterate_F_add, add_assoc]

lemma cTime_mono (x : E3 × E3) : Monotone (T.cTime x) :=
  monotone_nat_of_le_succ fun n => by
    rw [cTime]; exact le_add_of_nonneg_right (T.tau1_nonneg _)

section Restart

variable {x : E3 × E3} {s : ℝ} {n : ℕ} (h : T.NCol x s n)
include h

/-- `Φ_s x` is on the free flight that follows the `n`-th collision. -/
lemma NCol.restart_hasCol : T.HasCol (T.flow s x) ↔ T.HasCol (T.F^[n] x) := by
  rw [h.flow_eq.2]
  exact hasCol_flow0 (sub_nonneg.2 h.2.1) h.2.2

/-- The collisions of `Φ_s x` are those of `x` after time `s`. -/
lemma NCol.restart_iterate (hc : T.HasCol (T.F^[n] x)) (k : ℕ) :
    T.F^[k + 1] (T.flow s x) = T.F^[n + (k + 1)] x := by
  rw [h.flow_eq.2, iterate_F_flow0 (sub_nonneg.2 h.2.1) h.2.2 hc, iterate_F_add x n (k + 1)]

/-- `T_{n+k+1}(x) = s + T_{k+1}(Φ_s x)`. -/
lemma NCol.restart_cTime (hc : T.HasCol (T.F^[n] x)) (k : ℕ) :
    T.cTime x (n + (k + 1)) = s + T.cTime (T.flow s x) (k + 1) := by
  rw [h.flow_eq.2, cTime_flow0 (sub_nonneg.2 h.2.1) h.2.2 hc, cTime_add]
  ring

lemma NCol.restart_isCol (hc : T.HasCol (T.F^[n] x)) {i : Fin T.k} {z : Fin 3 → ℤ} :
    T.IsCol (T.flow s x) i z (T.tau1 (T.flow s x)) ↔
      T.IsCol (T.F^[n] x) i z (T.tau1 (T.F^[n] x)) := by
  rw [h.flow_eq.2]
  exact isCol_tau1_flow0 (sub_nonneg.2 h.2.1) h.2.2 hc

lemma NCol.concat {t : ℝ} {m : ℕ} (h' : T.NCol (T.flow s x) t m) : T.NCol x (s + t) (n + m) := by
  cases m with
  | zero =>
    obtain ⟨-, h2, h3⟩ := h'
    simp only [cTime, sub_zero, Function.iterate_zero, id_eq] at h2 h3
    refine ⟨h.1, by have := h.2.1; rw [add_zero]; linarith, fun hcb => h3 ?_⟩
    rw [add_zero] at hcb
    refine ⟨h.restart_hasCol.2 hcb.1, ?_⟩
    rw [h.flow_eq.2, tau1_flow0 (sub_nonneg.2 h.2.1) h.2.2 hcb.1]
    linarith [hcb.2]
  | succ m =>
    obtain ⟨h1, h2, h3⟩ := h'
    have hc := h.restart_hasCol.1 (h1 0 m.succ_pos)
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · rcases lt_trichotomy k n with hlt | rfl | hgt
      · exact h.1 k hlt
      · exact hc
      · obtain ⟨j, rfl⟩ : ∃ j, k = n + (j + 1) := ⟨k - n - 1, by omega⟩
        rw [← h.restart_iterate hc]
        exact h1 _ (by omega)
    · rw [h.restart_cTime hc]
      linarith
    · rw [h.restart_cTime hc, ← h.restart_iterate hc, add_sub_add_left_eq_sub]
      exact h3

/-- If `x` has `n` collisions up to time `s`, and `Φ_s x` has no collision in `(d,t]`, then `x` has
none in `(s+d, s+t]`. -/
lemma NCol.noColAfter (hc : T.HasCol (T.F^[n] x)) {t d : ℝ} (hd : 0 ≤ d)
    (h' : T.NoColAfter d t (T.flow s x)) : T.NoColAfter (s + d) (s + t) x := by
  intro k hk
  rcases lt_or_ge k n with hlt | hge
  · have := T.cTime_mono x (by omega : k + 1 ≤ n)
    linarith [h.2.1]
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    rw [add_assoc, h.restart_cTime hc] at hk ⊢
    linarith [h' j (by linarith)]

end Restart

/-- Concatenation: if the orbits of `x, x'` have the same itinerary up to time `s`, and those of
`Φ_s x, Φ_s x'` up to time `t`, then those of `x, x'` have the same itinerary up to time `s+t`. The
collisions are interlaced at time `s` because those up to time `s` are in `(0,s]` and the next ones
are after `s`. -/
lemma SameItinN.concat {x x' : E3 × E3} {s t : ℝ} {n m : ℕ} (h : T.SameItinN n s x x')
    (h' : T.SameItinN m t (T.flow s x) (T.flow s x')) : T.SameItinN (n + m) (s + t) x x' := by
  obtain ⟨hx, hx', hobs, hint⟩ := h
  obtain ⟨hy, hy', hobs', hint'⟩ := h'
  refine ⟨hx.concat hy, hx'.concat hy', fun k hk => ?_, fun k hk1 hk => ?_⟩
  · rcases lt_or_ge k n with hlt | hge
    · exact hobs k hlt
    · have hc := hx.restart_hasCol.1 (hy.1 0 (by omega))
      have hc' := hx'.restart_hasCol.1 (hy'.1 0 (by omega))
      obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
      obtain ⟨i, z, a, a'⟩ := hobs' j (by omega)
      cases j with
      | zero => exact ⟨i, z, (hx.restart_isCol hc).1 a, (hx'.restart_isCol hc').1 a'⟩
      | succ j =>
        rw [hx.restart_iterate hc] at a
        rw [hx'.restart_iterate hc'] at a'
        exact ⟨i, z, a, a'⟩
  · rcases lt_or_ge k n with hlt | hge
    · exact hint k hk1 hlt
    · have hc := hx.restart_hasCol.1 (hy.1 0 (by omega))
      have hc' := hx'.restart_hasCol.1 (hy'.1 0 (by omega))
      obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
      cases j with
      | zero =>
        have e := hx.restart_cTime hc 0
        have e' := hx'.restart_cTime hc' 0
        have p := tau1_pos (hy.1 0 (by omega))
        have p' := tau1_pos (hy'.1 0 (by omega))
        simp only [cTime, zero_add, Function.iterate_zero, id_eq, add_zero] at e e' p p' ⊢
        have q := hx.2.1
        have q' := hx'.2.1
        exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      | succ j =>
        have := hint' (j + 1) (by omega) (by omega)
        rw [add_assoc, hx.restart_cTime hc, hx'.restart_cTime hc', hx.restart_cTime hc,
          hx'.restart_cTime hc', max_add_add_left, min_add_add_left]
        linarith

lemma SameItin.concat {x x' : E3 × E3} {s t : ℝ} (h : T.SameItin s x x')
    (h' : T.SameItin t (T.flow s x) (T.flow s x')) : T.SameItin (s + t) x x' := by
  obtain ⟨n, h⟩ := sameItin_iff.1 h
  obtain ⟨m, h'⟩ := sameItin_iff.1 h'
  exact sameItin_iff.2 ⟨_, h.concat h'⟩

/-! ## Children and descendants -/

variable (T) in
/-- The set `D_*` of Paper `sec:steps`, for the step `t` with the obstacle `(i,z)`: `D_c` or `D_f` if
`t` is of type N, and `D` if `t` is of type F or T. -/
def IsStar (W : StdGraph) (δ t : ℝ) (i : Fin T.k) (z : Fin 3 → ℤ) (Ds : Set E2) : Prop :=
  (T.TypeN W δ t i z ∧ (Ds = T.Dc W i z ∨ Ds = T.Dm W i z)) ∨
    ((T.TypeF W t ∨ T.TypeT W δ t i z) ∧ Ds = W.D)

variable (T) in
/-- **Paper `def:children` (part 1 of 2: child)** **Paper `txt:5.2` (part 6 of 7: the definition of child)** The pair `ℓ'`, with `G' ∈ 𝒞²`, is a child
of the generalized standard pair `ℓ`, with the admissible step `t`: `𝔾'(D') ⊂ Φ_t(𝔾(D_*))`. The
class `Γ` is not required for `ℓ'`. -/
structure IsChild (P : Params) (ℓ : StdPair) (t : ℝ) (ℓ' : StdPair) : Prop where
  gen : P.IsGenStdPairOf T ℓ
  contDiff : ∀ ξ ∈ ℓ'.D, ContDiffAt ℝ 2 ℓ'.G ξ
  sub : ∃ i z Ds, T.IsStepOn P.toTableConst ℓ.toStdGraph t i z ∧
    T.IsStar ℓ.toStdGraph P.δ t i z Ds ∧ ℓ'.leaf ⊆ T.flow t '' (ℓ.phase '' Ds)

variable (T) in
/-- **Paper `def:children` (part 2 of 2: descendant)**
**Paper `txt:5.2` (part 7 of 7: the definition of descendant)** `ℓ` is a descendant of `ℓ₀`: the last
pair of a chain `ℓ₀, ℓ₁, …, ℓₙ = ℓ`, `n ≥ 0`, in which each pair is a child of the previous one,
each with its own admissible step; `s` is the sum of the steps. -/
inductive Descends (P : Params) (ℓ₀ : StdPair) : ℝ → StdPair → Prop
  | refl : Descends P ℓ₀ 0 ℓ₀
  | child {s t : ℝ} {ℓ ℓ' : StdPair} (h : Descends P ℓ₀ s ℓ) (h' : T.IsChild P ℓ t ℓ') :
      Descends P ℓ₀ (s + t) ℓ'

section Step

variable {P : Params} (hP : T.IsConst P.toTableConst) {ℓ : StdPair}
  (hℓ : P.IsGenStdPairOf T ℓ) {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} {Ds : Set E2}

include hP hℓ in
/-- The points of `D_*` are on the same side of the tangency: either none of them collides in the
step, or all of them do. -/
lemma IsStar.dichotomy (hδ : P.δ ≤ P.δ₀ P.b)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hD : T.IsStar ℓ.toStdGraph P.δ t i z Ds) : Ds ⊆ ℓ.D ∧
      ((∀ ξ ∈ Ds, ¬ T.ColBy (ℓ.phase ξ) t) ∨ ∀ ξ ∈ Ds, T.ColBy (ℓ.phase ξ) t) := by
  rcases hD with ⟨hN, rfl | rfl⟩ | ⟨hF | hT, rfl⟩
  · refine ⟨fun ξ hξ => hξ.1, .inr fun ξ hξ => ?_⟩
    rw [(one_obstacle_b hP hℓ hδ hs hN.1).1] at hξ
    exact hξ.2
  · refine ⟨fun ξ hξ => hξ.1, .inl fun ξ hξ hc => ?_⟩
    have : ξ ∈ T.Dc ℓ.toStdGraph i z := by
      rw [(one_obstacle_b hP hℓ hδ hs hN.1).1]
      exact ⟨hξ.1, hc⟩
    exact absurd hξ.2 (not_lt.2 this.2.le)
  · exact ⟨subset_rfl, .inl hF⟩
  · refine ⟨subset_rfl, .inr fun ξ hξ => ?_⟩
    have h1 := ((types hP hℓ hδ hs).1 hT).1
    rw [← h1, (one_obstacle_b hP hℓ hδ hs hT.1).1] at hξ
    exact hξ.2

include hP hℓ in
/-- Paper, proof of `lem:history`: in one step two points of `D_*` have the same itinerary. -/
lemma IsStar.sameItin (hδ : P.δ ≤ P.δ₀ P.b)
    (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hD : T.IsStar ℓ.toStdGraph P.δ t i z Ds) {ξ ξ' : E2} (hξ : ξ ∈ Ds) (hξ' : ξ' ∈ Ds) :
    T.SameItin t (ℓ.phase ξ) (ℓ.phase ξ') := by
  have hτ := P.τmin_pos
  have ht : 0 ≤ t := by linarith [hs.le_t]
  obtain ⟨hsub, h | h⟩ := hD.dichotomy hP hℓ hδ hs
  · have key : ∀ ζ ∈ Ds, T.NCol (ℓ.phase ζ) t 0 := fun ζ hζ =>
      ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ht, by simpa [cTime] using h ζ hζ⟩
    exact ⟨0, key ξ hξ, key ξ' hξ', fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
  · have col : ∀ ζ ∈ Ds, T.IsCol (ℓ.phase ζ) i z (T.tau1 (ℓ.phase ζ)) ∧
        ¬ T.ColBy (T.F (ℓ.phase ζ)) (t - T.tau1 (ℓ.phase ζ)) := fun ζ hζ => by
      obtain ⟨k1, -, -, k4⟩ := hs.col ζ (hsub hζ) ((h ζ hζ).mono (by linarith))
      exact ⟨k1, fun hc => k4 (hc.mono (by linarith))⟩
    have key : ∀ ζ ∈ Ds, T.NCol (ℓ.phase ζ) t 1 := fun ζ hζ => by
      refine ⟨fun k hk => ?_, ?_, ?_⟩
      · obtain rfl : k = 0 := by omega
        exact (h ζ hζ).1
      · simpa [cTime] using (h ζ hζ).2
      · simpa [cTime] using (col ζ hζ).2
    refine ⟨1, key ξ hξ, key ξ' hξ', fun k hk => ?_, fun k h1 h2 => by omega⟩
    obtain rfl : k = 0 := by omega
    exact ⟨i, z, (col ξ hξ).1, (col ξ' hξ').1⟩

include hP hℓ in
/-- No point of the leaf collides in the last `τmin/4` of a step. -/
lemma IsStepOn.noColAfter (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z) {ξ : E2}
    (hξ : ξ ∈ ℓ.D) : T.NoColAfter (t - P.τmin / 4) t (ℓ.phase ξ) := by
  have hτ := P.τmin_pos
  have hΩ := hℓ.mem_Omega hs.not_colNow hξ
  intro k hk
  have h1 : T.cTime (ℓ.phase ξ) 1 = T.tau1 (ℓ.phase ξ) := by simp [cTime]
  have h2 : T.cTime (ℓ.phase ξ) 2 = T.tau1 (ℓ.phase ξ) + T.tau1 (T.F (ℓ.phase ξ)) := by
    simp [cTime]
  have hcb : T.ColBy (ℓ.phase ξ) (t + P.τmin / 4) :=
    ⟨(hP.flight _ hΩ).1, by linarith [T.cTime_mono (ℓ.phase ξ) (by omega : 1 ≤ k + 1)]⟩
  obtain ⟨-, -, k3, k4⟩ := hs.col ξ hξ hcb
  cases k with
  | zero => rw [zero_add, h1]; exact k3
  | succ k =>
    exfalso
    have h3 := T.cTime_mono (ℓ.phase ξ) (by omega : 2 ≤ k + 1 + 1)
    exact k4 ⟨(hP.flight _ (post_mem_Omega hcb.1 hΩ.2.1)).1, by linarith⟩

end Step

/-! ## The history of a descendant -/

variable {P : Params} {ℓ₀ ℓ : StdPair} {s : ℝ}

/-- The leaf of a descendant `ℓ` at time `s` is contained in the image under `Φ_s` of a set `W₀` of
points of the leaf of `ℓ₀` that have pairwise the same itinerary up to time `s`; if `s ≠ 0`, they
have no collision in the last `τmin/4`. -/
theorem Descends.exists_origin (hP : T.IsConst P.toTableConst) (hδ : P.δ ≤ P.δ₀ P.b)
    (hΩ : ℓ₀.leaf ⊆ T.Omega) (h : T.Descends P ℓ₀ s ℓ) :
    ∃ W₀ ⊆ ℓ₀.leaf, ℓ.leaf ⊆ T.flow s '' W₀ ∧
      (∀ x ∈ W₀, ∀ x' ∈ W₀, T.SameItin s x x') ∧
      (s = 0 ∨ P.τmin / 4 ≤ s ∧ ∀ x ∈ W₀, T.NoColAfter (s - P.τmin / 4) s x) := by
  have hτ := P.τmin_pos
  induction h with
  | refl =>
    refine ⟨ℓ₀.leaf, subset_rfl, fun x hx => ⟨x, hx, flow_zero x⟩, fun x _ x' _ => ?_, .inl rfl⟩
    have key : ∀ x, T.NCol x 0 0 := fun x =>
      ⟨fun k hk => absurd hk (Nat.not_lt_zero k), le_rfl, by simpa [cTime] using not_colBy_zero x⟩
    exact ⟨0, key x, key x', fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
  | @child s t ℓ ℓ' _ h' ih =>
    obtain ⟨W₀, hsub, hleaf, hitin, hlast⟩ := ih
    obtain ⟨i, z, Ds, hst, hD, hleaf'⟩ := h'.sub
    have hℓ := h'.gen
    have hs0 : 0 ≤ s := by
      rcases hlast with rfl | h
      · exact le_rfl
      · linarith [h.1]
    have ht := hst.le_t
    have hDs := (hD.dichotomy hP hℓ hδ hst).1
    refine ⟨{x ∈ W₀ | T.flow s x ∈ ℓ.phase '' Ds}, fun x hx => hsub hx.1, ?_, ?_, .inr ⟨?_, ?_⟩⟩
    · intro y hy
      obtain ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ := hleaf' hy
      obtain ⟨x, hx, e⟩ := hleaf (ℓ.mem_leaf (hDs hξ))
      refine ⟨x, ⟨hx, ξ, hξ, e.symm⟩, ?_⟩
      have hp := (hΩ (hsub hx)).2.1
      obtain ⟨n, hn⟩ := exists_nat_gt ((s + t) / P.τmin)
      rw [flow_add hs0 (by linarith)
        ⟨n, hP.gapBound.settled hp ((div_lt_iff₀ P.τmin_pos).1 hn)⟩, e]
    · rintro x ⟨hx, ξ, hξ, e⟩ x' ⟨hx', ξ', hξ', e'⟩
      refine (hitin x hx x' hx').concat ?_
      rw [← e, ← e']
      exact hD.sameItin hP hℓ hδ hst hξ hξ'
    · linarith
    · rintro x ⟨hx, ξ, hξ, e⟩
      obtain ⟨n, hn⟩ := hitin x hx x hx
      have hy := hℓ.mem_Omega hst.not_colNow (hDs hξ)
      have hc : T.HasCol (T.F^[n] x) := by
        rw [← hn.1.restart_hasCol, ← e]
        exact (hP.flight _ hy).1
      have k := hn.1.noColAfter hc (by linarith : 0 ≤ t - P.τmin / 4)
        (e ▸ hst.noColAfter hP hℓ (hDs hξ))
      rwa [← add_sub_assoc] at k

/-- **Paper `lem:history`** Let
`ℓ₀` be a ready initial-standard pair of the table `T` and `δ ≤ c.δ₀ b`, a positive threshold that
depends only on the table and on `b` ("`δ` small enough" in the paper). Then the
leaf of every descendant of `ℓ₀` is monotone and satisfies the local cone condition `eq:SC` with
the parameters `(a,b)`. (It is a surface by definition, the graph of a `𝒞²` function.) -/
theorem history (hP : T.IsConst P.toTableConst) (hδ : P.δ ≤ P.δ₀ P.b)
    (h₀ : P.IsInitialPairOf T ℓ₀) (hr : T.IsReady P.toTableConst ℓ₀.toStdGraph)
    (h : T.Descends P ℓ₀ s ℓ) : IsMonotoneSet ℓ.leaf ∧ LocalCone P.a P.b ℓ.leaf := by
  suffices hc : LocalCone P.a P.b ℓ.leaf from ⟨hc.1, hc⟩
  have hτ := P.τmin_pos
  have hΩ : ℓ₀.leaf ⊆ T.Omega := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact h₀.isStdPairOf.isGen.mem_Omega hr.not_colNow hξ
  have sub : ∀ {a b : ℝ} {A B : Set (E3 × E3)}, A ⊆ B → LocalCone a b B → LocalCone a b A :=
    fun hAB hB => ⟨fun x hx x' hx' => hB.1 x (hAB hx) x' (hAB hx'),
      fun x hx x' hx' => hB.2 x (hAB hx) x' (hAB hx')⟩
  obtain ⟨W₀, hsub, hleaf, hitin, hlast⟩ := h.exists_origin hP hδ hΩ
  have hW₀ : LocalCone P.aplus P.b W₀ := sub hsub h₀.graph.cone
  rcases hlast with rfl | ⟨hs, hno⟩
  · refine sub (fun x hx => ?_) (hW₀.mono P.a_le_aplus le_rfl)
    obtain ⟨y, hy, rfl⟩ := hleaf hx
    rwa [flow_zero]
  · refine sub hleaf ((hP.secant_block (hsub.trans hΩ) P.aplus_pos.le P.b_pos.le hW₀
      (by linarith) hitin hno).mono ?_ ?_)
    · rw [min_eq_right P.aplus_le]
      refine P.a_le.trans (mul_le_mul_of_nonneg_right ?_ P.aplus_pos.le)
      exact pow_le_pow_of_le_one P.χ_pos.le P.χ_lt_one.le (Nat.le_succ _)
    · have := P.b_le
      linarith

end Table

end Billiard3D

end
