module

public import Billiard3D.Setting.FlatSection
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Singular sets (Paper `def:sing`, `lem:sing`)

`Reg s n` is `ℜ_n`, `Sing s n = Σ_♭ ∖ ℜ_n` is `𝔖_n`; `s` is the paper's `s_♭ = τmin/4`, any `0 < s < τmin`
is allowed.

* "Tangent collision" in Paper `def:sing` is a tangential contact (`TangState`), which is *not* a
  collision. For `n ≥ 0` the last contact of `z`, at the time `-s`, is included: the points of
  `Σ_♭` with a tangential last contact are in `𝔖_n` for every `n ≥ 0`.
* There is no backward flow in `Flow.lean`. "The orbit of `z` followed backward up to its
  `(n+1)`-th collision" is the orbit of a state `w ∈ 𝓜` (just after that collision) with
  `z = Φ_{T_n(w) + s} w`, on the times `[0, T_n(w)]` (`RegB`).
* `𝓕_♭` is not injective on `Σ_♭`: a point of `𝓜` at a tangential contact and the last collision
  before it have the same image. So `𝓕_♭^{-j}` is defined only on `ℜ_j`, where the preimage is
  unique (`regB_preimage`); it is `z ↦ (𝓕_♭^j z^*)^*` (`Fbinv`).
* The torus: all sets live in the periodic lift. `Σ_♭` and `𝔖_n` are closed and invariant under
  the translations by `ℤ³`; compactness is the one of their image in `(ℝ³/ℤ³) × ℝ³`
  (`torusProj`), or, equivalently, the existence of a compact subset that meets every orbit of
  `ℤ³`.
-/

@[expose] public section

open Metric RealInnerProductSpace Filter Topology
open scoped Classical

noncomputable section

namespace Billiard3D

/-! ## Topological lemmas, and the torus -/

/-- A subset of `S` that is a neighbourhood in `S` of each of its points is open in `S`. -/
lemma exists_open_of_nhdsWithin {X : Type*} [TopologicalSpace X] {S A : Set X} (hA : A ⊆ S)
    (h : ∀ z ∈ A, ∀ᶠ y in 𝓝[S] z, y ∈ A) : ∃ O, IsOpen O ∧ A = S ∩ O := by
  refine ⟨interior {y | y ∈ S → y ∈ A}, isOpen_interior, ?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨hA hz, mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (h z hz))⟩
  · rintro ⟨hz, hO⟩
    exact interior_subset hO hz

/-- `ℤ³` as a subgroup of `ℝ³`. -/
def latticeSub : AddSubgroup E3 :=
  (AddMonoidHom.mk' lattice lattice_add).range

/-- The projection `ℝ³ × ℝ³ → 𝕋³ × ℝ³`. -/
def torusProj (x : E3 × E3) : (E3 ⧸ latticeSub) × E3 := (QuotientAddGroup.mk x.1, x.2)

lemma continuous_torusProj : Continuous torusProj :=
  (QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd

lemma torusProj_eq_iff {x y : E3 × E3} : torusProj x = torusProj y ↔ ∃ v, y = tshift v x := by
  rw [torusProj, torusProj, Prod.mk.injEq, QuotientAddGroup.eq]
  constructor
  · rintro ⟨⟨v, hv⟩, h2⟩
    refine ⟨v, Prod.ext ?_ h2.symm⟩
    have hv' : lattice v = -x.1 + y.1 := hv
    simp [tshift, hv']
  · rintro ⟨v, rfl⟩
    refine ⟨⟨v, ?_⟩, rfl⟩
    show lattice v = -x.1 + (x.1 + lattice v)
    abel

/-- Compactness modulo `ℤ³`: a closed set of unit velocities, invariant under `ℤ³`, has compact
image in `𝕋³ × ℝ³`, and a compact subset meets all the `ℤ³`-orbits. -/
lemma compact_mod_lattice {A : Set (E3 × E3)} (hc : IsClosed A) (hp : ∀ x ∈ A, ‖x.2‖ = 1)
    (hinv : ∀ v, ∀ x ∈ A, tshift v x ∈ A) :
    (∃ K ⊆ A, IsCompact K ∧ ∀ x ∈ A, ∃ v, tshift v x ∈ K) ∧ IsCompact (torusProj '' A) := by
  have hK : IsCompact (closedBall (0 : E3) 2 ×ˢ closedBall (0 : E3) 1 ∩ A) :=
    ((isCompact_closedBall 0 2).prod (isCompact_closedBall 0 1)).inter_right hc
  have hcov : ∀ x ∈ A, ∃ v, tshift v x ∈ closedBall (0 : E3) 2 ×ˢ closedBall (0 : E3) 1 ∩ A := by
    intro x hx
    obtain ⟨v, hv⟩ := exists_lattice_near x.1
    refine ⟨-v, ⟨?_, ?_⟩, hinv _ _ hx⟩
    · have e : lattice (-v) = -lattice v := by
        have := lattice_sub 0 v
        rwa [zero_sub, lattice_zero, zero_sub] at this
      simp only [tshift, mem_closedBall, dist_zero_right, e, ← sub_eq_add_neg]
      exact hv
    · simp only [tshift, mem_closedBall, dist_zero_right]
      exact (hp x hx).le
  refine ⟨⟨_, Set.inter_subset_right, hK, hcov⟩, ?_⟩
  have e : torusProj '' A = torusProj '' (closedBall (0 : E3) 2 ×ˢ closedBall (0 : E3) 1 ∩ A) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono Set.inter_subset_right)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := hcov x hx
    exact ⟨_, hv, (torusProj_eq_iff.2 ⟨v, rfl⟩).symm⟩
  rw [e]
  exact hK.image continuous_torusProj

namespace Table

variable (T : Table)

/-! ## Definitions -/

/-- `ℜ_{-m}`, `m ≥ 1`: the points of `Σ_♭` whose orbit has no tangential contact forward in time,
up to the `m`-th collision. -/
def RegF (s : ℝ) (m : ℕ) : Set (E3 × E3) :=
  {z ∈ T.Sigma s | ∀ t ∈ Set.Icc 0 (T.cTime z m), ¬ T.TangState (T.flow t z)}

/-- `ℜ_n`, `n ≥ 0`: the points `z` whose orbit has no tangential contact backward in time, up to the
`(n+1)`-th collision, the last contact (at the time `-s`) included. Here `w` is the state just
after the `(n+1)`-th collision backward in time, so that the last collision of `z` is the `n`-th
collision of `w`. -/
def RegB (s : ℝ) (n : ℕ) : Set (E3 × E3) :=
  {z | ∃ w ∈ T.M, (∀ t ∈ Set.Icc 0 (T.cTime w n), ¬ T.TangState (T.flow t w)) ∧
    z = T.flow (T.cTime w n + s) w}

/-- `ℜ_n`, `n ∈ ℤ` (Paper `def:sing`). -/
def Reg (s : ℝ) : ℤ → Set (E3 × E3)
  | Int.ofNat n => T.RegB s n
  | Int.negSucc m => T.RegF s (m + 1)

/-- **Paper `def:sing`** The singular set of order `n`, `𝔖_n = Σ_♭ ∖ ℜ_n` (`ℜ_n = Reg s n`). -/
def Sing (s : ℝ) (n : ℤ) : Set (E3 × E3) := T.Sigma s \ T.Reg s n

/-- No tangential contact during the first `m` flights of `x`. -/
def Fwd (m : ℕ) (x : E3 × E3) : Prop := ∀ j < m, T.NoTang (T.F^[j] x)

/-- The involution `z ↦ z^*` of `Σ_♭` (proof of Paper `lem:sing`). -/
def starb (s : ℝ) (z : E3 × E3) : E3 × E3 := flow0 s (T.star (flow0 (-s) z))

/-- The map `𝓕_♭^{-j}`, as `z ↦ (𝓕_♭^j z^*)^*`; it is the inverse of `𝓕_♭^j` on `ℜ_n`, `n ≥ j`
(`regB_preimage`). -/
def Fbinv (s : ℝ) (j : ℕ) (z : E3 × E3) : E3 × E3 := T.starb s ((T.Fb s)^[j] (T.starb s z))

variable {T}

lemma reg_ofNat (s : ℝ) (n : ℕ) : T.Reg s n = T.RegB s n := rfl

lemma reg_neg (s : ℝ) {m : ℕ} (hm : 1 ≤ m) : T.Reg s (-m) = T.RegF s m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

lemma fwd_zero (x : E3 × E3) : T.Fwd 0 x := fun _ h => absurd h (Nat.not_lt_zero _)

lemma fwd_succ {m : ℕ} {x : E3 × E3} : T.Fwd (m + 1) x ↔ T.NoTang x ∧ T.Fwd m (T.F x) := by
  constructor
  · intro h
    exact ⟨h 0 m.succ_pos, fun j hj => h (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨h0, h⟩ (_ | j) hj
    · exact h0
    · exact h j (Nat.lt_of_succ_lt_succ hj)

lemma Fwd.mono {m j : ℕ} {x : E3 × E3} (h : T.Fwd m x) (hj : j ≤ m) : T.Fwd j x :=
  fun k hk => h k (hk.trans_le hj)

/-! ## The definitions in terms of the flights -/

section
variable (hT : T.FiniteHorizon)
include hT

lemma hasCol_M {x : E3 × E3} (hx : x ∈ T.M) : T.HasCol x :=
  hasCol_of_finiteHorizon hT (M_subset_Omega hx)

lemma F_mem_MPos' {x : E3 × E3} (hx : x ∈ T.Omega) : T.F x ∈ T.MPos :=
  post_mem_MPos (hasCol_of_finiteHorizon hT hx) hx.2.1

lemma iterate_mem_Omega {x : E3 × E3} (hx : x ∈ T.Omega) (j : ℕ) : T.F^[j] x ∈ T.Omega := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact M_subset_Omega (MPos_subset_M (F_mem_MPos' hT ih))

lemma iterate_mem_MPos {x : E3 × E3} (hx : x ∈ T.MPos) (j : ℕ) : T.F^[j] x ∈ T.MPos := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact F_mem_MPos' hT (M_subset_Omega (MPos_subset_M ih))

omit hT in
lemma iterate_mem_M {x : E3 × E3} (hx : x ∈ T.M) (j : ℕ) : T.F^[j] x ∈ T.M := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact F_mem_M ih

/-- Along the orbit of `x`, no tangential contact up to the `m`-th collision iff none in the first
`m` flights. -/
lemma fwd_iff {m : ℕ} {x : E3 × E3} (hx : x ∈ T.Omega) (h0 : ¬ T.TangState x) :
    (∀ t ∈ Set.Icc 0 (T.cTime x m), ¬ T.TangState (T.flow t x)) ↔ T.Fwd m x := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ => fwd_zero x, fun _ t ht => ?_⟩
    have : t = 0 := le_antisymm ht.2 ht.1
    rw [this, flow_zero]
    exact h0
  | succ m ih =>
    have hc := hasCol_of_finiteHorizon hT hx
    have hF := F_mem_MPos' hT hx
    have hFM := MPos_subset_M hF
    have hadd : ∀ t, 0 ≤ t → T.flow (T.tau1 x + t) x = T.flow t (T.F x) := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_settled hT (x := T.F x) hF.1 t
      have := flow_of_colBy (n := n) (t := T.tau1 x + t) (x := x) ⟨hc, by linarith⟩
        (by rw [add_sub_cancel_left]; exact hn)
      rwa [add_sub_cancel_left] at this
    rw [fwd_succ, ← ih (M_subset_Omega hFM) ((mem_MPos_iff_not_tang hFM).1 hF), cTime_succ']
    have hτ := T.tau1_nonneg x
    have hT' := T.cTime_nonneg (T.F x) m
    constructor
    · intro h
      refine ⟨fun t ht0 ht1 => ?_, fun t ht => ?_⟩
      · have := h t ⟨ht0.le, by linarith⟩
        rwa [flow_eq_flow0 fun hb => absurd hb.2 (not_le.2 ht1)] at this
      · have := h (T.tau1 x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rwa [hadd t ht.1] at this
    · rintro ⟨h1, h2⟩ t ⟨ht0, ht1⟩
      rcases ht0.eq_or_lt with rfl | hpos
      · rw [flow_zero]; exact h0
      · rcases lt_or_ge t (T.tau1 x) with hlt | hge
        · rw [flow_eq_flow0 fun hb => absurd hb.2 (not_le.2 hlt)]
          exact h1 t hpos hlt
        · have := h2 (t - T.tau1 x) ⟨by linarith, by linarith⟩
          rwa [← hadd _ (by linarith), add_sub_cancel] at this

/-- Reversed orbits, `n` collisions. -/
lemma rev_orbit {w : E3 × E3} (hw : w ∈ T.MPos) {n : ℕ} (h : T.Fwd n w) :
    T.Fwd n (T.star (T.F^[n] w)) ∧ T.F^[n] (T.star (T.F^[n] w)) = T.star w := by
  induction n with
  | zero => exact ⟨fwd_zero _, rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (h.mono n.le_succ)
    have hy := iterate_mem_MPos hT hw n
    have hc := hasCol_M hT (MPos_subset_M hy)
    obtain ⟨-, -, e⟩ := F_star_F hy hc
    rw [Function.iterate_succ_apply']
    refine ⟨fwd_succ.2 ⟨noTang_star_F hy hc (h n n.lt_succ_self), ?_⟩, ?_⟩
    · rw [e]; exact i1
    · rw [Function.iterate_succ_apply, e]; exact i2

/-- Uniqueness of the preimage under `𝓕`, in the absence of tangential contacts. -/
lemma F_inj {w w' : E3 × E3} (hw : w ∈ T.MPos) (hn : T.NoTang w) (hw' : w' ∈ T.M)
    (h : T.F w' = T.F w) : w' = w := by
  have hwM := MPos_subset_M hw
  have e := star_F (hasCol_M hT hw')
  rw [h, star_F (hasCol_M hT hwM)] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e2' : w.2 = w'.2 := neg_injective e2
  rcases lt_trichotomy (T.tau1 w') (T.tau1 w) with hlt | heq | hgt
  · exfalso
    obtain ⟨_, i, v, hv, _⟩ := id hw'
    have := hn.out (M_subset_Omega hwM) (sub_pos.2 hlt) (by linarith [tau1_pos (hasCol_M hT hw')]) i v
    have e3 : w.1 + (T.tau1 w - T.tau1 w') • w.2 = w'.1 := by
      rw [sub_smul, ← add_sub_assoc, e1, e2', add_sub_cancel_right]
    rw [e3, hv] at this
    exact lt_irrefl _ this
  · rw [heq, e2'] at e1
    exact Prod.ext (add_right_cancel e1).symm e2'.symm
  · exfalso
    obtain ⟨_, i, v, hv, hv'⟩ := hw
    have e3 : w'.1 + (T.tau1 w' - T.tau1 w) • w'.2 = w.1 := by
      rw [sub_smul, ← add_sub_assoc, ← e1, e2', add_sub_cancel_right]
    have := contact_tangent (M_subset_Omega hw') (sub_pos.2 hgt)
      (fun hb => absurd hb.2 (not_le.2 (by linarith [tau1_pos (hasCol_M hT hwM)])))
      (i := i) (z := v) (by rw [e3]; exact hv)
    rw [e3, ← e2'] at this
    exact hv'.ne' this

lemma iterate_F_inj {w w' : E3 × E3} (hw : w ∈ T.MPos) (hw' : w' ∈ T.M) {j : ℕ} (hn : T.Fwd j w)
    (h : T.F^[j] w' = T.F^[j] w) : w' = w := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (hn.mono j.le_succ) (F_inj hT (iterate_mem_MPos hT hw j) (hn j j.lt_succ_self)
      (iterate_mem_M hw' j) h)

variable {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s) (hs : s < τmin)
include hg h0 hs

lemma fwd_flow0 {x : E3 × E3} (hx : x ∈ T.M) {m : ℕ} : T.Fwd m (flow0 s x) ↔ T.Fwd m x := by
  cases m with
  | zero => exact ⟨fun _ => fwd_zero _, fun _ => fwd_zero _⟩
  | succ m =>
    rw [fwd_succ, fwd_succ, hg.noTang_flow0 h0 hs hx (hasCol_M hT hx),
      hg.F_flow0 h0.le hs hx (hasCol_M hT hx)]

lemma Fb_iterate {x : E3 × E3} (hx : x ∈ T.M) (j : ℕ) :
    (T.Fb s)^[j] (flow0 s x) = flow0 s (T.F^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have := iterate_mem_M hx j
    rw [Function.iterate_succ_apply', ih, hg.Fb_flow0 h0.le hs this (hasCol_M hT this),
      Function.iterate_succ_apply']

lemma Fb_iterate_mem {z : E3 × E3} (hz : z ∈ T.Sigma s) (j : ℕ) : (T.Fb s)^[j] z ∈ T.Sigma s := by
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
  rw [Fb_iterate hT hg h0 hs hx]
  exact hg.flow0_mem_sigma hs (iterate_mem_M hx j)

/-- `ℜ_{-m}`: no tangential contact during the next `m` flights. -/
lemma mem_regF_iff {z : E3 × E3} {m : ℕ} : z ∈ T.RegF s m ↔ z ∈ T.Sigma s ∧ T.Fwd m z := by
  refine and_congr_right fun hz => fwd_iff hT (sigma_subset_Omega h0.le hz) ?_
  rintro ⟨i, v, h1, _⟩
  exact (hg.sigma_out h0 hs hz i v).ne' h1

omit hT hg h0 hs in
lemma starb_flow0 (x : E3 × E3) : T.starb s (flow0 s x) = flow0 s (T.star x) := by
  rw [starb, flow0_flow0, add_neg_cancel, flow0_zero']

/-- `ℜ_n`, `n ≥ 0`, in terms of the base point: `x` is not at a tangential contact, and the first
`n` flights of `x^*` have no tangential contact. -/
lemma flow0_mem_regB_iff {x : E3 × E3} (hx : x ∈ T.M) {n : ℕ} :
    flow0 s x ∈ T.RegB s n ↔ x ∈ T.MPos ∧ T.Fwd n (T.star x) := by
  have key : ∀ w ∈ T.M, T.flow (T.cTime w n + s) w = flow0 s (T.F^[n] w) := by
    intro w hw
    have hN : T.NCol w (T.cTime w n + s) n :=
      ⟨fun k _ => hasCol_M hT (iterate_mem_M hw k), by linarith, by
        rw [add_sub_cancel_left]; exact hg.not_colBy (iterate_mem_M hw n) hs⟩
    rw [hN.flow_eq.2, add_sub_cancel_left]
  have hM0 : ∀ w ∈ T.M, (∀ t ∈ Set.Icc 0 (T.cTime w n), ¬ T.TangState (T.flow t w)) ↔
      w ∈ T.MPos ∧ T.Fwd n w := by
    intro w hw
    constructor
    · intro h
      have h1 := h 0 ⟨le_rfl, cTime_nonneg w n⟩
      rw [flow_zero] at h1
      exact ⟨(mem_MPos_iff_not_tang hw).2 h1, (fwd_iff hT (M_subset_Omega hw) h1).1 h⟩
    · rintro ⟨h1, h2⟩
      exact (fwd_iff hT (M_subset_Omega hw) ((mem_MPos_iff_not_tang hw).1 h1)).2 h2
  constructor
  · rintro ⟨w, hw, h, e⟩
    obtain ⟨hwp, hf⟩ := (hM0 w hw).1 h
    rw [key w hw] at e
    have e' : x = T.F^[n] w := by
      have := congrArg (flow0 (-s)) e
      rwa [flow0_flow0, flow0_flow0, add_neg_cancel, flow0_zero', flow0_zero'] at this
    rw [e']
    exact ⟨iterate_mem_MPos hT hwp n, (rev_orbit hT hwp hf).1⟩
  · rintro ⟨hxp, hf⟩
    obtain ⟨k1, k2⟩ := rev_orbit hT (star_mem_MPos hxp) hf
    have hw : T.star (T.F^[n] (T.star x)) ∈ T.MPos :=
      star_mem_MPos (iterate_mem_MPos hT (star_mem_MPos hxp) n)
    refine ⟨_, MPos_subset_M hw, (hM0 _ (MPos_subset_M hw)).2 ⟨hw, k1⟩, ?_⟩
    rw [key _ (MPos_subset_M hw), k2, star_star hx]

lemma regB_subset (n : ℕ) : T.RegB s n ⊆ T.Sigma s := by
  rintro _ ⟨w, hw, _, rfl⟩
  have hN : T.NCol w (T.cTime w n + s) n :=
    ⟨fun k _ => hasCol_M hT (iterate_mem_M hw k), by linarith, by
      rw [add_sub_cancel_left]; exact hg.not_colBy (iterate_mem_M hw n) hs⟩
  rw [hN.flow_eq.2, add_sub_cancel_left]
  exact hg.flow0_mem_sigma hs (iterate_mem_M hw n)

lemma mem_regB_iff {z : E3 × E3} {n : ℕ} :
    z ∈ T.RegB s n ↔ z ∈ T.Sigma s ∧ flow0 (-s) z ∈ T.MPos ∧ T.Fwd n (T.starb s z) := by
  constructor
  · intro h
    have hz := regB_subset hT hg h0 hs n h
    refine ⟨hz, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
    rw [flow0_flow0, add_neg_cancel, flow0_zero', starb_flow0,
      fwd_flow0 hT hg h0 hs (star_mem_M hx)]
    exact (flow0_mem_regB_iff hT hg h0 hs hx).1 h
  · rintro ⟨hz, h⟩
    obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
    rw [flow0_flow0, add_neg_cancel, flow0_zero', starb_flow0,
      fwd_flow0 hT hg h0 hs (star_mem_M hx)] at h
    exact (flow0_mem_regB_iff hT hg h0 hs hx).2 h

omit hT h0 in
lemma starb_mem {z : E3 × E3} (hz : z ∈ T.Sigma s) : T.starb s z ∈ T.Sigma s := by
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
  rw [starb_flow0]
  exact hg.flow0_mem_sigma hs (star_mem_M hx)

omit hT h0 in
/-- `z ↦ z^*` is an involution of `Σ_♭`. -/
theorem starb_starb {z : E3 × E3} (hz : z ∈ T.Sigma s) : T.starb s (T.starb s z) = z := by
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
  rw [starb_flow0, starb_flow0, star_star hx]

/-- The set `Σ⁰_♭` of the proof of Paper `lem:sing` is `𝔖_0`. -/
theorem sing_zero : T.Sing s 0 = {z ∈ T.Sigma s | T.TangState (flow0 (-s) z)} := by
  ext z
  refine and_congr_right fun hz => ?_
  show z ∉ T.RegB s 0 ↔ _
  have hM := (hg.mem_sigma_iff hs).1 hz
  rw [mem_regB_iff hT hg h0 hs, mem_MPos_iff_not_tang hM]
  simp [hz, fwd_zero]

/-- Remark, not used in the proofs. Time reversal (proof of Paper `lem:sing`): `𝔖_n = Σ⁰_♭ ∪ {z : z^* ∈ 𝔖_{-n}}`, `n ≥ 1`. -/
theorem sing_reversal {n : ℕ} (hn : 1 ≤ n) :
    T.Sing s n = T.Sing s 0 ∪ {z ∈ T.Sigma s | T.starb s z ∈ T.Sing s (-n)} := by
  rw [sing_zero hT hg h0 hs]
  ext z
  simp only [Sing, reg_neg s hn, reg_ofNat, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
    mem_regB_iff hT hg h0 hs, mem_regF_iff hT hg h0 hs]
  by_cases hz : z ∈ T.Sigma s
  · have hM := (hg.mem_sigma_iff hs).1 hz
    have hz' := starb_mem hg hs hz
    rw [mem_MPos_iff_not_tang hM]
    tauto
  · tauto

/-! ## The first statement, `n < 0` -/

lemma Fb_eqOn {y : E3 × E3} (hy : y ∈ T.Sigma s) : T.Fb s y = flow0 s (T.F y) :=
  hg.flow_eq hs (MPos_subset_M (F_mem_MPos' hT (sigma_subset_Omega h0.le hy)))

/-- One step: near a point of `Σ_♭` with no tangential contact before the next collision there are
only such points, and `𝓕_♭` is continuous there. -/
lemma continuousWithinAt_Fb {z : E3 × E3} (hz : z ∈ T.Sigma s) (hn : T.NoTang z) :
    (∀ᶠ y in 𝓝[T.Sigma s] z, T.NoTang y) ∧ ContinuousWithinAt (T.Fb s) (T.Sigma s) z := by
  have hzO := sigma_subset_Omega h0.le hz
  have hsub : T.Sigma s ⊆ {y : E3 × E3 | ‖y.2‖ = 1} := fun y hy =>
    (sigma_subset_Omega h0.le hy).2.1
  obtain ⟨h1, h2⟩ := continuousWithinAt_F hzO.2.1 (hg.sigma_out h0 hs hz)
    (hasCol_of_finiteHorizon hT hzO) hn
  refine ⟨(h1.filter_mono (nhdsWithin_mono _ hsub)).mono fun y hy => hy.2, ?_⟩
  have h3 := (continuous_flow0 s).continuousAt.comp_continuousWithinAt (h2.mono hsub)
  exact h3.congr (fun y hy => Fb_eqOn hT hg h0 hs hy) (Fb_eqOn hT hg h0 hs hz)

/-- The first statement of Paper `lem:sing` for `n = -m < 0`, at a point. Induction on `m`, as in the paper. -/
theorem fwd_continuous {m : ℕ} {z : E3 × E3} (hz : z ∈ T.Sigma s) (hf : T.Fwd m z) :
    (∀ᶠ y in 𝓝[T.Sigma s] z, T.Fwd m y) ∧
      ∀ j ≤ m, ContinuousWithinAt (T.Fb s)^[j] (T.Sigma s) z := by
  induction m generalizing z with
  | zero =>
    refine ⟨Eventually.of_forall fun y => fwd_zero y, fun j hj => ?_⟩
    rw [Nat.le_zero.1 hj]
    exact continuousWithinAt_id
  | succ m ih =>
    obtain ⟨hn, hf'⟩ := fwd_succ.1 hf
    obtain ⟨c1, c2⟩ := continuousWithinAt_Fb hT hg h0 hs hz hn
    have hshift : ∀ y ∈ T.Sigma s, (T.Fwd m (T.Fb s y) ↔ T.Fwd m (T.F y)) := by
      intro y hy
      rw [Fb_eqOn hT hg h0 hs hy]
      exact fwd_flow0 hT hg h0 hs
        (MPos_subset_M (F_mem_MPos' hT (sigma_subset_Omega h0.le hy)))
    have hmaps : Set.MapsTo (T.Fb s) (T.Sigma s) (T.Sigma s) := fun y hy =>
      Fb_iterate_mem hT hg h0 hs hy 1
    obtain ⟨d1, d2⟩ := ih (hmaps hz) ((hshift z hz).2 hf')
    have ht : Tendsto (T.Fb s) (𝓝[T.Sigma s] z) (𝓝[T.Sigma s] (T.Fb s z)) :=
      c2.tendsto_nhdsWithin hmaps
    constructor
    · filter_upwards [c1, ht.eventually d1, self_mem_nhdsWithin] with y y1 y2 y3
      exact fwd_succ.2 ⟨y1, (hshift y y3).1 y2⟩
    · rintro (_ | j) hj
      · exact continuousWithinAt_id
      · rw [Function.iterate_succ]
        exact (d2 j (Nat.le_of_succ_le_succ hj)).comp c2 hmaps

/-! ## The first statement, `n ≥ 0` -/

omit hT h0 in
lemma continuousOn_starb : ContinuousOn (T.starb s) (T.Sigma s) := by
  refine (continuous_flow0 s).comp_continuousOn
    (hg.continuousOn_star.comp (continuous_flow0 (-s)).continuousOn ?_)
  exact fun z hz => (hg.mem_sigma_iff hs).1 hz

omit hT h0 in
lemma tendsto_base (z : E3 × E3) :
    Tendsto (flow0 (-s)) (𝓝[T.Sigma s] z) (𝓝[T.M] (flow0 (-s) z)) :=
  (continuous_flow0 (-s)).continuousWithinAt.tendsto_nhdsWithin
    fun _ hy => (hg.mem_sigma_iff hs).1 hy

omit hT h0 hs in
/-- On `𝓜`, not being at a tangential contact is an open condition. -/
lemma eventually_MPos {x : E3 × E3} (hx : x ∈ T.MPos) : ∀ᶠ y in 𝓝[T.M] x, y ∈ T.MPos := by
  obtain ⟨_, i, v, h1, h2⟩ := hx
  have hc : Continuous fun y : E3 × E3 => ⟪y.2, y.1 - T.ctr i v⟫ := by fun_prop
  filter_upwards [hg.eventually_obs h1, self_mem_nhdsWithin,
    (hc.continuousAt.eventually_const_lt h2).filter_mono nhdsWithin_le_nhds] with y y1 y2 y3
  exact ⟨y2.1, i, v, y1, y3⟩

/-- The first statement of Paper `lem:sing` for `n ≥ 0`, at a point. -/
theorem regB_continuous {n : ℕ} {z : E3 × E3} (hz : z ∈ T.RegB s n) :
    (∀ᶠ y in 𝓝[T.Sigma s] z, y ∈ T.RegB s n) ∧
      ∀ j ≤ n, ContinuousWithinAt (T.Fbinv s j) (T.Sigma s) z := by
  obtain ⟨hzS, hb, hf⟩ := (mem_regB_iff hT hg h0 hs).1 hz
  have hz' := starb_mem hg hs hzS
  have hmaps : Set.MapsTo (T.starb s) (T.Sigma s) (T.Sigma s) := fun y hy =>
    starb_mem hg hs hy
  have cs := continuousOn_starb hg hs z hzS
  obtain ⟨d1, d2⟩ := fwd_continuous hT hg h0 hs hz' hf
  constructor
  · filter_upwards [(tendsto_base hg hs z).eventually (eventually_MPos hg hb),
      (cs.tendsto_nhdsWithin hmaps).eventually d1, self_mem_nhdsWithin] with y y1 y2 y3
    exact (mem_regB_iff hT hg h0 hs).2 ⟨y3, y1, y2⟩
  · intro j hj
    have e1 : ContinuousWithinAt (fun y => (T.Fb s)^[j] (T.starb s y)) (T.Sigma s) z :=
      (d2 j hj).comp cs hmaps
    have e2 : ContinuousWithinAt (T.starb s) (T.Sigma s) ((T.Fb s)^[j] (T.starb s z)) :=
      continuousOn_starb hg hs _ (Fb_iterate_mem hT hg h0 hs hz' j)
    have e3 : Set.MapsTo (fun y => (T.Fb s)^[j] (T.starb s y)) (T.Sigma s) (T.Sigma s) :=
      fun y hy => Fb_iterate_mem hT hg h0 hs (hmaps hy) j
    exact ContinuousWithinAt.comp (t := T.Sigma s) (g := T.starb s)
      (f := fun y => (T.Fb s)^[j] (T.starb s y)) e2 e1 e3

/-- On `ℜ_n` the map `𝓕_♭^{-j}`, `j ≤ n`, is well defined: `Fbinv s j z` is the only point of
`Σ_♭` that `𝓕_♭^j` maps to `z`. -/
theorem regB_preimage {n : ℕ} {z : E3 × E3} (hz : z ∈ T.RegB s n) {j : ℕ} (hj : j ≤ n) :
    T.Fbinv s j z ∈ T.Sigma s ∧ (T.Fb s)^[j] (T.Fbinv s j z) = z ∧
      ∀ y ∈ T.Sigma s, (T.Fb s)^[j] y = z → y = T.Fbinv s j z := by
  have hzS := regB_subset hT hg h0 hs n hz
  obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hzS
  obtain ⟨hxp, hf⟩ := (flow0_mem_regB_iff hT hg h0 hs hx).1 hz
  have hsx := star_mem_MPos hxp
  obtain ⟨k1, k2⟩ := rev_orbit hT hsx (hf.mono hj)
  rw [star_star hx] at k2
  have hw : T.star (T.F^[j] (T.star x)) ∈ T.MPos := star_mem_MPos (iterate_mem_MPos hT hsx j)
  have e : T.Fbinv s j (flow0 s x) = flow0 s (T.star (T.F^[j] (T.star x))) := by
    rw [Fbinv, starb_flow0, Fb_iterate hT hg h0 hs (star_mem_M hx),
      starb_flow0]
  rw [e]
  refine ⟨hg.flow0_mem_sigma hs (MPos_subset_M hw), ?_, fun y hy hyz => ?_⟩
  · rw [Fb_iterate hT hg h0 hs (MPos_subset_M hw), k2]
  · obtain ⟨x', hx', rfl⟩ := hg.exists_base hs hy
    rw [Fb_iterate hT hg h0 hs hx'] at hyz
    have e' := congrArg (flow0 (-s)) hyz
    rw [flow0_flow0, flow0_flow0, add_neg_cancel, flow0_zero', flow0_zero'] at e'
    rw [iterate_F_inj hT hw hx' k1 (e'.trans k2.symm)]

/-! ## The obstacles -/

/-- The `(j+1)`-th collision of `z ∈ Σ_♭` is with the obstacle of the last contact of
`𝓕_♭^{j+1} z`. -/
theorem isCol_iff_lastObs {z : E3 × E3} (hz : z ∈ T.Sigma s) (j : ℕ) (i : Fin T.k)
    (v : Fin 3 → ℤ) : T.IsCol (T.F^[j] z) i v (T.tau1 (T.F^[j] z)) ↔
      T.LastObs s ((T.Fb s)^[j + 1] z) i v := by
  have hO := iterate_mem_Omega hT (sigma_subset_Omega h0.le hz) j
  have hc := hasCol_of_finiteHorizon hT hO
  have e : flow0 (-s) ((T.Fb s)^[j + 1] z) = T.F (T.F^[j] z) := by
    obtain ⟨x, hx, rfl⟩ := hg.exists_base hs hz
    rw [Fb_iterate hT hg h0 hs hx, flow0_flow0, add_neg_cancel, flow0_zero',
      Function.iterate_succ_apply, ← Function.iterate_succ_apply' (f := T.F),
      Function.iterate_succ_apply, hg.F_flow0 h0.le hs hx (hasCol_M hT hx)]
  rw [LastObs, e, F, post_fst hc]
  constructor
  · exact fun h => h.2.1
  · intro h
    obtain ⟨i', v', hc'⟩ := isCol_tau1 hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (obstacle_unique hc'.2.1 h)
    exact hc'

omit hT h0 in
/-- If `G : Σ_♭ → Σ_♭` is continuous at `z`, the obstacle of the last contact of `G` is locally
constant. -/
lemma eventually_lastObs {G : E3 × E3 → E3 × E3} {z : E3 × E3} (hz : z ∈ T.Sigma s)
    (hG : ContinuousWithinAt G (T.Sigma s) z) (hm : Set.MapsTo G (T.Sigma s) (T.Sigma s)) :
    ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ i v, T.LastObs s (G y) i v ↔ T.LastObs s (G z) i v := by
  have h1 : Tendsto (fun y => flow0 (-s) (G y)) (𝓝[T.Sigma s] z) (𝓝[T.M] (flow0 (-s) (G z))) :=
    ((continuous_flow0 (-s)).continuousAt.comp_continuousWithinAt hG).tendsto_nhdsWithin
      fun y hy => (hg.mem_sigma_iff hs).1 (hm hy)
  exact h1.eventually (hg.eventually_obs_iff ((hg.mem_sigma_iff hs).1 (hm hz)))

lemma Fbinv_mem {z : E3 × E3} (hz : z ∈ T.Sigma s) (j : ℕ) : T.Fbinv s j z ∈ T.Sigma s :=
  starb_mem hg hs (Fb_iterate_mem hT hg h0 hs (starb_mem hg hs hz) j)

lemma reg_subset (n : ℤ) : T.Reg s n ⊆ T.Sigma s := by
  cases n with
  | ofNat n => exact regB_subset hT hg h0 hs n
  | negSucc m => exact fun z hz => hz.1

/-- `ℜ_n` is open in `Σ_♭`. -/
theorem reg_open (n : ℤ) : ∃ O, IsOpen O ∧ T.Reg s n = T.Sigma s ∩ O := by
  refine exists_open_of_nhdsWithin (reg_subset hT hg h0 hs n) fun z hz => ?_
  cases n with
  | ofNat n => exact (regB_continuous hT hg h0 hs hz).1
  | negSucc m =>
    obtain ⟨h1, h2⟩ := (mem_regF_iff hT hg h0 hs).1 hz
    filter_upwards [(fwd_continuous hT hg h0 hs h1 h2).1, self_mem_nhdsWithin] with y y1 y2
    exact (mem_regF_iff hT hg h0 hs).2 ⟨y2, y1⟩

/-! ## Invariance under `ℤ³` and compactness -/

omit hT hg h0 hs in
lemma fwd_tshift {v : Fin 3 → ℤ} {m : ℕ} {x : E3 × E3} : T.Fwd m (tshift v x) ↔ T.Fwd m x := by
  refine forall₂_congr fun j _ => ?_
  rw [iterate_F_tshift, noTang_tshift]

lemma reg_tshift {n : ℤ} {v : Fin 3 → ℤ} {z : E3 × E3} (hz : z ∈ T.Sigma s) :
    tshift v z ∈ T.Reg s n ↔ z ∈ T.Reg s n := by
  have hz' : tshift v z ∈ T.Sigma s := hg.sigma_tshift hs hz
  cases n with
  | ofNat n =>
    show _ ∈ T.RegB s n ↔ _ ∈ T.RegB s n
    have e : T.starb s (tshift v z) = tshift v (T.starb s z) := by
      rw [starb, flow0_tshift, star_tshift ((hg.mem_sigma_iff hs).1 hz), flow0_tshift, starb]
    rw [mem_regB_iff hT hg h0 hs, mem_regB_iff hT hg h0 hs, e, fwd_tshift,
      flow0_tshift, mem_MPos_tshift]
    simp [hz, hz']
  | negSucc m =>
    show _ ∈ T.RegF s (m + 1) ↔ _ ∈ T.RegF s (m + 1)
    rw [mem_regF_iff hT hg h0 hs, mem_regF_iff hT hg h0 hs, fwd_tshift]
    simp [hz, hz']

/-- `𝔖_n` is closed (in `ℝ³ × ℝ³`). -/
theorem sing_closed (n : ℤ) : IsClosed (T.Sing s n) := by
  obtain ⟨O, hO, e⟩ := reg_open hT hg h0 hs n
  have : T.Sing s n = T.Sigma s ∩ Oᶜ := by
    ext z
    simp only [Sing, e, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [this]
  exact (hg.isClosed_sigma hs).inter hO.isClosed_compl

lemma sing_tshift (n : ℤ) (v : Fin 3 → ℤ) : ∀ z ∈ T.Sing s n, tshift v z ∈ T.Sing s n :=
  fun _ hz => ⟨hg.sigma_tshift hs hz.1, fun h => hz.2 ((reg_tshift hT hg h0 hs hz.1).1 h)⟩

omit hT in
/-- `Σ_♭` is compact, in `𝕋³ × ℝ³`. -/
theorem sigma_compact : (∃ K ⊆ T.Sigma s, IsCompact K ∧ ∀ x ∈ T.Sigma s, ∃ v, tshift v x ∈ K) ∧
    IsCompact (torusProj '' T.Sigma s) :=
  compact_mod_lattice (hg.isClosed_sigma hs) (fun _ hx => (sigma_subset_Omega h0.le hx).2.1)
    fun _ _ hx => hg.sigma_tshift hs hx

/-- `𝔖_n` is compact, in `𝕋³ × ℝ³`. -/
theorem sing_compact (n : ℤ) :
    (∃ K ⊆ T.Sing s n, IsCompact K ∧ ∀ x ∈ T.Sing s n, ∃ v, tshift v x ∈ K) ∧
      IsCompact (torusProj '' T.Sing s n) :=
  compact_mod_lattice (sing_closed hT hg h0 hs n)
    (fun _ hx => (sigma_subset_Omega h0.le hx.1).2.1) (sing_tshift hT hg h0 hs n)

end

/-! ## The lemma -/

/-- **Paper `lem:sing` (partial: the first statement, and the compactness of `𝔖_n`; the measure statements
are missing)** For a table with finite horizon whose obstacles are at distance at least `τmin`
from each other, and `0 < s < τmin` (Paper: `s = s_♭ = τmin/4`):
* `ℜ_n` is open in `Σ_♭`, for all `n ∈ ℤ`;
* for `n = -m < 0`, on `ℜ_n` the maps `𝓕_♭^j`, `j ≤ m`, are continuous and the obstacles (of the
  periodic lift) of the first `m` collisions are locally constant;
* for `n ≥ 0`, on `ℜ_n` the maps `𝓕_♭^{-j} = Fbinv s j`, `j ≤ n`, are well defined
  (`Fbinv s j z` is the only preimage of `z` in `Σ_♭`) and continuous, and the obstacles of the last
  `n + 1` collisions (the last contacts of `𝓕_♭^{-j} z`, `0 ≤ j ≤ n`) are locally constant;
* `𝔖_n` is closed and invariant under `ℤ³`, and its image in `𝕋³ × ℝ³` is compact. -/
theorem singular_sets (hT : T.FiniteHorizon) {τmin s : ℝ} (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) :
    (∀ n : ℤ, ∃ O, IsOpen O ∧ T.Reg s n = T.Sigma s ∩ O) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∀ j ≤ m, ContinuousOn (T.Fb s)^[j] (T.Reg s (-m))) ∧
      ∀ z ∈ T.Reg s (-m), ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ j < m, ∀ i v,
        T.IsCol (T.F^[j] y) i v (T.tau1 (T.F^[j] y)) ↔
          T.IsCol (T.F^[j] z) i v (T.tau1 (T.F^[j] z))) ∧
    (∀ n : ℕ,
      (∀ j ≤ n, ContinuousOn (T.Fbinv s j) (T.Reg s n)) ∧
      (∀ j ≤ n, ∀ z ∈ T.Reg s n, T.Fbinv s j z ∈ T.Sigma s ∧ (T.Fb s)^[j] (T.Fbinv s j z) = z ∧
        ∀ y ∈ T.Sigma s, (T.Fb s)^[j] y = z → y = T.Fbinv s j z) ∧
      ∀ z ∈ T.Reg s n, ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ j ≤ n, ∀ i v,
        T.LastObs s (T.Fbinv s j y) i v ↔ T.LastObs s (T.Fbinv s j z) i v) ∧
    ∀ n : ℤ, IsClosed (T.Sing s n) ∧ (∀ v, ∀ z ∈ T.Sing s n, tshift v z ∈ T.Sing s n) ∧
      IsCompact (torusProj '' T.Sing s n) := by
  refine ⟨reg_open hT hg h0 hs, fun m hm => ?_, fun n => ⟨fun j hj z hz => ?_, fun j hj z hz =>
    regB_preimage hT hg h0 hs hz hj, fun z hz => ?_⟩, fun n => ⟨sing_closed hT hg h0 hs n,
    sing_tshift hT hg h0 hs n, (sing_compact hT hg h0 hs n).2⟩⟩
  · rw [reg_neg s hm]
    refine ⟨fun j hj z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨h1, h2⟩ := (mem_regF_iff hT hg h0 hs).1 hz
      exact ((fwd_continuous hT hg h0 hs h1 h2).2 j hj).mono fun _ hy => hy.1
    · obtain ⟨h1, h2⟩ := (mem_regF_iff hT hg h0 hs).1 hz
      have key : ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ j ∈ Finset.range m, ∀ i v,
          T.LastObs s ((T.Fb s)^[j + 1] y) i v ↔ T.LastObs s ((T.Fb s)^[j + 1] z) i v := by
        refine (Finset.eventually_all _).2 fun j hj => ?_
        exact eventually_lastObs hg hs h1
          ((fwd_continuous hT hg h0 hs h1 h2).2 (j + 1) (Finset.mem_range.1 hj))
          fun y hy => Fb_iterate_mem hT hg h0 hs hy (j + 1)
      filter_upwards [key, self_mem_nhdsWithin] with y hy hyS j hj i v
      rw [isCol_iff_lastObs hT hg h0 hs hyS, isCol_iff_lastObs hT hg h0 hs h1]
      exact hy j (Finset.mem_range.2 hj) i v
  · exact ((regB_continuous hT hg h0 hs hz).2 j hj).mono (regB_subset hT hg h0 hs n)
  · have key : ∀ᶠ y in 𝓝[T.Sigma s] z, ∀ j ∈ Finset.range (n + 1), ∀ i v,
        T.LastObs s (T.Fbinv s j y) i v ↔ T.LastObs s (T.Fbinv s j z) i v := by
      refine (Finset.eventually_all _).2 fun j hj => ?_
      exact eventually_lastObs hg hs (regB_subset hT hg h0 hs n hz)
        ((regB_continuous hT hg h0 hs hz).2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
        fun y hy => Fbinv_mem hT hg h0 hs hy j
    exact key.mono fun y hy j hj => hy j (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))

end Table

end Billiard3D

end
