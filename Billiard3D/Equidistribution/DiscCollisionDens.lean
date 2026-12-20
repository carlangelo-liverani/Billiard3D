module

public import Billiard3D.Equidistribution.DiscStep
public import Billiard3D.Equidistribution.CosLast
public import Billiard3D.FirstEncounter.TangencyMassCore
public import Billiard3D.Coupling.DiscCollisionCore
public import Billiard3D.Decay.SourceCollision

/-!
# A disc through one collision, with the transported density (for Paper `lem:rotated` and `lem:CLT-tube`)

`Table.disc_dens_collision`: as `Table.disc_collision`, for the descendants of the ready
initial-standard pairs (so that it applies to the source fronts), with the transported density.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' : StdPair} {t : ℝ} {ξ ξ₀ : E2} {i : Fin T.k}
  {z : Fin 3 → ℤ}

/-- The next collision of `π_♭(y)`, `y` in the leaf, is that of `y`. -/
lemma IsPre.flat_next (hT : T.Adm P) (h : T.IsPre P ℓ) (hξ : ξ ∈ ℓ.D) :
    (∀ i z, T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ↔
      T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ))) ∧
    (T.xf P.sf ℓ.toStdGraph ξ).2 = ℓ.vel ξ ∧
    (T.xf P.sf ℓ.toStdGraph ξ).1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) • ℓ.vel ξ =
      ℓ.pos ξ + T.tau1 (ℓ.phase ξ) • ℓ.vel ξ ∧
    (T.NoTang (T.xf P.sf ℓ.toStdGraph ξ) → T.NoTang (ℓ.phase ξ)) := by
  have hs := P.sf_pos
  obtain ⟨w, u, hw⟩ := h.past hT hξ
  have hM := MPos_subset_M hw.mem
  have hc := (hT.const.flight w (M_subset_Omega hM)).1
  have hu := hs.le.trans hw.le
  have hn : ¬ T.ColBy w P.sf := fun k => hw.free (k.mono hw.le)
  have e0 : T.xf P.sf ℓ.toStdGraph ξ = flow0 P.sf w := hw.piFlat_eq hs
  have e1 := tau1_flow0 hu hw.free hc
  have e2 := fun i z => isCol_tau1_flow0 (i := i) (z := z) hu hw.free hc
  rw [← hw.eq] at e1 e2
  have e4 : T.tau1 (flow0 P.sf w) = T.tau1 w - P.sf := tau1_flow0 hs.le hn hc
  have e5 : ℓ.phase ξ = flow0 (u - P.sf) (flow0 P.sf w) := by
    rw [flow0_flow0, add_sub_cancel]; exact hw.eq
  have hv : w.2 = ℓ.vel ξ := (congrArg Prod.snd hw.eq).symm
  have hp : ℓ.pos ξ = w.1 + u • w.2 := congrArg Prod.fst hw.eq
  rw [e0]
  refine ⟨fun i z => ?_, hv, ?_, fun k s h0 h1 => ?_⟩
  · rw [e2, isCol_tau1_flow0 hs.le hn hc]
  · rw [e4, e1, hp, ← hv]
    simp only [flow0]
    module
  · have k1 := k (s + (u - P.sf)) (by linarith [hw.le]) (by rw [e4]; rw [e1] at h1; linarith)
    rwa [show flow0 (s + (u - P.sf)) (flow0 P.sf w) = flow0 s (ℓ.phase ξ) by
      rw [e5]; refine Prod.ext ?_ rfl; simp only [flow0]; module] at k1

/-- `c_+` in terms of the quantities of the step. -/
lemma IsPre.cp_eq (hT : T.Adm P) (h : T.IsPre P ℓ) (hξ : ξ ∈ ℓ.D)
    (hp : T.ColPt P.toTableConst ℓ.toStdGraph t i z ξ)
    (hc : T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ))) :
    T.cp P.sf (T.xf P.sf ℓ.toStdGraph ξ) = T.cosAt ℓ.toStdGraph i z ξ := by
  obtain ⟨h1, h2, h3, -⟩ := h.flat_next hT hξ
  have hk := (h1 i z).2 hc
  rw [cp_eq_hit hT.const.finiteHorizon hT.const.sep P.sf_pos P.sf_lt_τmin (h.xf_mem hT hξ) hk,
    ← hp.cos_eq, h2]
  congr 2
  have e : (hit hk).point = T.qAt ℓ.toStdGraph i z ξ := by
    change (T.xf P.sf ℓ.toStdGraph ξ).1 + T.tau1 (T.xf P.sf ℓ.toStdGraph ξ) •
      (T.xf P.sf ℓ.toStdGraph ξ).2 = ℓ.pos ξ + T.tauAt ℓ.toStdGraph i z ξ • ℓ.vel ξ
    rw [h2, h3, hp.tau1_eq]
  rw [Hit.normal, e]; rfl

/-- The time since the last collision, after a free flight from a state just after a collision. -/
lemma back_flow0 {w : E3 × E3} {u : ℝ} (hw : w ∈ T.MPos) (hu : 0 < u) (hn : ¬ T.ColBy w u) :
    T.back (flow0 u w) = u :=
  PastAt.back_eq (T := T) (w := w) (B := Uop u 0) (s := u) (Θ := 0)
    ⟨hw, le_rfl, hn, rfl, by simp, by simp, by simp, rfl⟩ hu

/-- A step which ends `τmin/4` after the last collision (in Paper `lem:step-exists`, `3τmin/8`): the points
that collide do so at least `τmin/4` and at most
`(3/8) τmin` before the end of the step. -/
lemma exists_step_margin (hT : T.Adm P) (hℓ : P.IsGenStdPairOf T ℓ)
    (hr : T.IsReady P.toTableConst ℓ.toStdGraph) :
    ∃ t, T.IsStep P.toTableConst ℓ.toStdGraph t ∧
      ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t → t - T.tau1 (ℓ.phase ξ) ≤ 3 / 2 * P.sf := by
  have hP := hT.const
  obtain ⟨s1, s2⟩ := P.small P.b_pos hT.small
  have hτ := P.τmin_pos
  have hsf : P.sf = P.τmin / 4 := rfl
  obtain ⟨first, i, z, hin, hout⟩ := one_obstacle_a hP hℓ hT.small hr
  obtain ⟨G, hG⟩ : ∃ G, G = T.tauG ℓ.toStdGraph := ⟨_, rfl⟩
  rw [← hG] at hin hout
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {s | ∃ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) = s ∧ s < G + P.τmin / 2} :=
    ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀, h₀⟩ := exists_lt_tauG T (W := ℓ.toStdGraph) ⟨0, hℓ.graph.zero_mem⟩
    (by linarith : 0 < P.τmin / 2)
  rw [← hG] at h₀
  have hS₀ : T.tau1 (ℓ.phase ξ₀) ∈ S := by rw [hS]; exact ⟨ξ₀, hξ₀, rfl, h₀⟩
  have ub1 : ∀ s ∈ S, s ≤ P.τmax - P.τmin / 4 := by
    rw [hS]; rintro _ ⟨ξ, hξ, rfl, -⟩; exact (first ξ hξ).2.2
  have ub2 : ∀ s ∈ S, s ≤ G + P.Cτ P.b * √P.δ := by
    rw [hS]; rintro _ ⟨ξ, hξ, rfl, hlt⟩; exact (hin ξ hξ hlt).2.2
  obtain ⟨Ts, hTs⟩ : ∃ Ts, Ts = sSup S := ⟨_, rfl⟩
  have le1 : Ts ≤ P.τmax - P.τmin / 4 := hTs ▸ csSup_le ⟨_, hS₀⟩ ub1
  have le2 : Ts ≤ G + P.Cτ P.b * √P.δ := hTs ▸ csSup_le ⟨_, hS₀⟩ ub2
  have le3 : ∀ s ∈ S, s ≤ Ts := fun s hs => hTs ▸ le_csSup ⟨_, ub1⟩ hs
  have h₁ := le3 _ hS₀
  have h₂ := (first ξ₀ hξ₀).2.1
  have hwin : ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) (Ts + P.τmin / 4 + P.τmin / 4) →
      T.tau1 (ℓ.phase ξ) < G + P.τmin / 2 := fun ξ hξ hcb => by
    by_contra h
    have := hout ξ hξ (not_lt.1 h)
    linarith [hcb.2]
  refine ⟨Ts + P.τmin / 4, ⟨i, z, by linarith, by linarith, hr.not_colNow, fun ξ hξ hcb => ?_⟩,
    fun ξ hξ hcb => ?_⟩
  · obtain ⟨k1, k2, -⟩ := hin ξ hξ (hwin ξ hξ hcb)
    have k3 := le3 _ (by rw [hS]; exact ⟨ξ, hξ, rfl, hwin ξ hξ hcb⟩)
    refine ⟨k1, (first ξ hξ).2.1.le, by linarith, ?_⟩
    exact hP.sep.not_colBy (MPos_subset_M (post_mem_MPos hcb.1 (ℓ.norm_vel ξ))) (by linarith)
  · have k := (hin ξ hξ (hwin ξ hξ (hcb.mono (by linarith)))).2.1
    linarith

lemma NCol.unique {x : E3 × E3} {t : ℝ} {n m : ℕ} (h : T.NCol x t n) (h' : T.NCol x t m) : n = m := by
  have key : ∀ {n m : ℕ}, T.NCol x t n → T.NCol x t m → ¬ n < m := fun {n m} h h' hlt => by
    refine h.2.2 ⟨h'.1 n hlt, ?_⟩
    have k := T.cTime_mono x (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one, cTime] at k
    linarith [h'.2.1]
  rcases lt_trichotomy n m with k | k | k
  · exact absurd k (key h h')
  · exact k
  · exact absurd k (key h' h)

/-- The points of `ℓ'` come from points of `ℓ`, by the map `Y`, after a time `s` with exactly `N`
collisions, with the same itinerary; the last `τmin/4` is free. -/
def Cols (T : Table) (P : Params) (N : ℕ) (ℓ ℓ' : StdPair) (Y : E2 → E2) : Prop :=
  ∃ s, P.τmin / 4 ≤ s ∧ (∀ ζ ∈ ℓ'.D, ℓ'.phase ζ = T.flow s (ℓ.phase (Y ζ)) ∧
      T.NoColAfter (s - P.τmin / 4) s (ℓ.phase (Y ζ))) ∧
    ∀ ζ ∈ ℓ'.D, ∀ ζ' ∈ ℓ'.D, T.SameItinN N s (ℓ.phase (Y ζ)) (ℓ.phase (Y ζ'))

lemma Cols.trans (hT : T.Adm P) {N N' : ℕ} {ℓ ℓ' ℓ'' : StdPair} {Y Y' : E2 → E2}
    (hℓ' : T.IsPre P ℓ') (h : T.Cols P N ℓ ℓ' Y) (h' : T.Cols P N' ℓ' ℓ'' Y')
    (hm : ∀ ζ ∈ ℓ''.D, Y' ζ ∈ ℓ'.D) : T.Cols P (N + N') ℓ ℓ'' (Y ∘ Y') := by
  obtain ⟨s, h1, h2, h3⟩ := h
  obtain ⟨s', k1, k2, k3⟩ := h'
  have hτ := P.τmin_pos
  refine ⟨s + s', by linarith, fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
  · obtain ⟨a1, a2⟩ := h2 _ (hm ζ hζ)
    obtain ⟨b1, b2⟩ := k2 ζ hζ
    have hc := (hT.const.flight _ (hℓ'.mem_Omega hT (hm ζ hζ))).1
    rw [a1] at b1 b2 hc
    refine ⟨b1.trans (flow_add_const hT.const (x := ℓ.phase (Y (Y' ζ))) (ℓ.norm_vel _)
      (by linarith) (by linarith)).symm, ?_⟩
    have n1 := (h3 _ (hm ζ hζ) _ (hm ζ hζ)).1
    have := n1.noColAfter (n1.restart_hasCol.1 hc) (by linarith : 0 ≤ s' - P.τmin / 4) b2
    rwa [← add_sub_assoc] at this
  · refine (h3 _ (hm ζ hζ) _ (hm ζ' hζ')).concat ?_
    rw [← (h2 _ (hm ζ hζ)).1, ← (h2 _ (hm ζ' hζ')).1]
    exact k3 ζ hζ ζ' hζ'

/-- One step. -/
lemma StarStep.cols {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2} (hst : T.StarStep P ℓ t i z Ds)
    {Y : E2 → E2} {N : ℕ} (hY : ∀ ζ ∈ ℓ'.D, Y ζ ∈ Ds ∧ ℓ'.phase ζ = T.flow t (ℓ.phase (Y ζ)))
    (hN : ∀ ζ ∈ ℓ'.D, T.NCol (ℓ.phase (Y ζ)) t N) : T.Cols P N ℓ ℓ' Y := by
  refine ⟨t, hst.step.le_t, fun ζ hζ => ⟨(hY ζ hζ).2, ?_⟩, fun ζ hζ ζ' hζ' => ?_⟩
  · exact hst.step.noColAfter hst.const hst.gen (hst.subset (hY ζ hζ).1)
  · obtain ⟨n, hn⟩ := sameItin_iff.1 (hst.sameItin (hY ζ hζ).1 (hY ζ' hζ').1)
    rwa [hn.1.unique (hN ζ hζ)] at hn

/-- `NoTang` after a free flight. -/
lemma NoTang.flow0 {x : E3 × E3} {t : ℝ} (h : T.NoTang x) (ht : 0 ≤ t) (hn : ¬ T.ColBy x t)
    (hc : T.HasCol x) : T.NoTang (flow0 t x) := fun u hu hu' => by
  rw [tau1_flow0 ht hn hc] at hu'
  rw [flow0_flow0]
  exact h _ (by linarith) (by linarith)

/-- The steps of a small disc through the next collision; with the number of collisions and the time
since the last one. -/
theorem disc_dens_collision' (hT : T.Adm P)
    (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ r₁ > 0, r₁ ≤ P.δ / 4 ∧ ∀ {ℓ : StdPair} {ξ₀ : E2} {r : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ},
      T.IsPre P ℓ → 0 < r → r ≤ r₁ → Metric.ball ξ₀ r ⊆ ℓ.D →
      (∀ ξ ∈ Metric.ball ξ₀ r, T.NoTang (ℓ.phase ξ) ∧
        T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        c₀ ≤ T.cp P.sf (T.xf P.sf ℓ.toStdGraph ξ)) →
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 r ∧ Y 0 = ξ₀ ∧
      ℓ.Link ℓ₁ Y m ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball ξ₀ r ∧
        T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
      (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖) ∧
      T.Cols P 1 ℓ ℓ₁ Y ∧ ∀ ζ ∈ ℓ₁.D, T.back (ℓ₁.phase ζ) ≤ 3 / 2 * P.sf := by
  obtain ⟨r₁, hr₁, hr₁δ, hstep⟩ := disc_dens_step hT hc hc₀
  have hτ := P.τmin_pos
  have hν := P.νe_pos P.a_pos
  have hν1 := P.νe_lt_one P.a_pos
  refine ⟨r₁, hr₁, hr₁δ, ?_⟩
  suffices key : ∀ n : ℕ, ∀ {ℓ : StdPair} {ξ₀ : E2} {r : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ},
      T.IsPre P ℓ → 0 < r → r ≤ r₁ → Metric.ball ξ₀ r ⊆ ℓ.D →
      (∀ ξ ∈ Metric.ball ξ₀ r, T.NoTang (ℓ.phase ξ) ∧
        T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        c₀ ≤ T.cp P.sf (T.xf P.sf ℓ.toStdGraph ξ)) →
      T.tau1 (ℓ.phase ξ₀) ≤ n * (P.τmin / 4) →
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 r ∧ Y 0 = ξ₀ ∧
      ℓ.Link ℓ₁ Y m ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball ξ₀ r ∧
        T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
      (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖) ∧
      T.Cols P 1 ℓ ℓ₁ Y ∧ ∀ ζ ∈ ℓ₁.D, T.back (ℓ₁.phase ζ) ≤ 3 / 2 * P.sf by
    intro ℓ ξ₀ r i z h hr hr1 hball hcol
    obtain ⟨n, hn⟩ := exists_nat_ge (T.tau1 (ℓ.phase ξ₀) / (P.τmin / 4))
    exact key n h hr hr1 hball hcol ((div_le_iff₀ (by linarith)).1 hn)
  intro n
  induction n with
  | zero =>
    intro ℓ ξ₀ r i z h hr hr1 hball hcol hle
    have hc := Metric.mem_ball_self (x := ξ₀) hr
    have := (((h.flat_next hT (hball hc)).1 i z).1 (hcol ξ₀ hc).2.1).1
    simp only [Nat.cast_zero, zero_mul] at hle
    linarith
  | succ n ih =>
    intro ℓ ξ₀ r i z h hr hr1 hball hcol hle
    have hc := Metric.mem_ball_self (x := ξ₀) hr
    have hℓ := h.std.isGen
    have hcol' : ∀ ξ ∈ Metric.ball ξ₀ r, T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)) :=
      fun ξ hξ => ((h.flat_next hT (hball hξ)).1 i z).1 (hcol ξ hξ).2.1
    obtain ⟨t, ⟨i', z', hs⟩, hmar⟩ := exists_step_margin hT hℓ (h.ready hT)
    obtain ⟨Ds, hD, hsub⟩ := hs.disc_subset hT.const hℓ hT.small hr hball fun ξ hξ =>
      ⟨⟨_, i, z, hcol' ξ hξ⟩, (hcol ξ hξ).1⟩
    obtain ⟨ℓ₀, s, h₀, hr₀, hd⟩ := h.desc
    have hst : T.StarStep P ℓ t i' z' Ds := ⟨hT.const, hℓ, hT.δ_le_gr, hs, hD⟩
    obtain ⟨ℓ₁, Y, m, e, hstd, hch, hY, hL, hp, hl⟩ := hstep h₀ hr₀ hd hst h.std.toIsStdPair hr hr1
      hsub fun hcb ξ hξ => by
        have q := hst.colPt_all hcb ξ (hsub hξ)
        have hcbξ : T.ColBy (ℓ.phase ξ) t := by
          rcases (hD.dichotomy hT.const hℓ hT.small hs).2 with k | k
          · obtain ⟨x, hx, hxc⟩ := hcb
            exact absurd hxc (k x hx)
          · exact k ξ (hsub hξ)
        have hk := (hs.col ξ (hball hξ) (hcbξ.mono (by linarith))).1
        rw [← h.cp_eq hT (hball hξ) q hk]
        exact (hcol ξ hξ).2.2
    have ht := hs.le_t
    have hfc := fun ζ (hζ : ζ ∈ ℓ₁.D) =>
      h.flat_child hT hch (ζ := ζ) (hball (hp ζ hζ).1) (hp ζ hζ).2
    have horig : ∀ ζ ∈ ℓ₁.D, ∀ ξ ∈ ℓ.D, ℓ₁.phase ζ = T.flow t (ℓ.phase ξ) → ξ = Y ζ :=
      fun ζ hζ ξ hξ he => hst.eq_of_flow_eq (hsub (hp ζ hζ).1) hξ (he.symm.trans (hp ζ hζ).2)
    rcases (hD.dichotomy hT.const hℓ hT.small hs).2 with hno | hcb
    · -- no collision in this step
      have hfc' : ∀ ζ ∈ ℓ₁.D, T.xf P.sf ℓ₁.toStdGraph ζ = T.xf P.sf ℓ.toStdGraph (Y ζ) :=
        fun ζ hζ => (hfc ζ hζ).1 (hno _ (hsub (hp ζ hζ).1))
      have h0 : (0 : E2) ∈ ℓ₁.D := e ▸ Metric.mem_ball_self hr
      obtain ⟨ℓ₂, Y₂, m₂, h₂, e₂, hY₂, hL₂, hp₂, hl₂, hC₂, hb₂⟩ := ih (ℓ := ℓ₁) (ξ₀ := 0) (i := i) (z := z)
        (h.child hch hstd) hr hr1 e.ge
        (fun ζ hζ => by
          have m1 := (hp ζ (e ▸ hζ)).1
          rw [hfc' ζ (e ▸ hζ), (hp ζ (e ▸ hζ)).2, flow_eq_flow0 (hno _ (hsub m1))]
          exact ⟨(hcol _ m1).1.flow0 (by linarith) (hno _ (hsub m1)) ⟨_, i, z, hcol' _ m1⟩,
            (hcol _ m1).2⟩) (by
          have hn := hno ξ₀ (hsub hc)
          rw [(hp 0 h0).2, hY, flow_eq_flow0 hn, tau1_flow0 (by linarith) hn
            ⟨_, i, z, hcol' ξ₀ hc⟩]
          push_cast at hle
          linarith)
      refine ⟨ℓ₂, Y ∘ Y₂, m * m₂, h₂, e₂, by simp [hY₂, hY],
        hL.trans hL₂ (e₂ ▸ Metric.isOpen_ball) (e ▸ Metric.isOpen_ball),
        fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_, ?_, hb₂⟩
      · obtain ⟨m1, m2⟩ := hp₂ ζ hζ
        rw [← e] at m1
        exact ⟨(hp _ m1).1, m2.trans (congrArg (T.Fb P.sf) (hfc' _ m1))⟩
      · have m1 := (hp₂ ζ hζ).1
        have m1' := (hp₂ ζ' hζ').1
        rw [← e] at m1 m1'
        refine (hl _ m1 _ m1').trans ((mul_le_of_le_one_left (norm_nonneg _) hν1.le).trans ?_)
        exact hl₂ ζ hζ ζ' hζ'
      · have k : T.Cols P 0 ℓ ℓ₁ Y := hst.cols (fun ζ hζ => ⟨hsub (hp ζ hζ).1, (hp ζ hζ).2⟩)
          fun ζ hζ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp only [cTime]; linarith, by
            simpa [cTime] using hno _ (hsub (hp ζ hζ).1)⟩
        have := k.trans hT (h.child hch hstd) hC₂ hL₂.maps
        rwa [zero_add] at this
    · -- the collision
      refine ⟨ℓ₁, Y, m, h.child_col hT hch hstd fun ζ hζ ξ hξ he => ?_, e, hY, hL,
        fun ζ hζ => ⟨(hp ζ hζ).1, (hfc ζ hζ).2 (hcb _ (hsub (hp ζ hζ).1))⟩, hl, ?_, fun ζ hζ => ?_⟩
      · rw [horig ζ hζ ξ hξ he]
        exact hcb _ (hsub (hp ζ hζ).1)
      · refine hst.cols (fun ζ hζ => ⟨hsub (hp ζ hζ).1, (hp ζ hζ).2⟩) fun ζ hζ => ?_
        have c1 := hcb _ (hsub (hp ζ hζ).1)
        obtain ⟨-, -, k3, k4⟩ := hs.col _ (hball (hp ζ hζ).1) (c1.mono (by linarith))
        refine ⟨fun k hk => ?_, by simp only [cTime, Function.iterate_zero, id_eq]; linarith [c1.2],
          fun h' => k4 ?_⟩
        · obtain rfl : k = 0 := by omega
          exact c1.1
        · simp only [cTime, Function.iterate_zero, id_eq, zero_add, Function.iterate_one] at h'
          exact h'.mono (by linarith)
      · have c1 := hcb _ (hsub (hp ζ hζ).1)
        obtain ⟨-, -, k3, k4⟩ := hs.col _ (hball (hp ζ hζ).1) (c1.mono (by linarith))
        have hn : ¬ T.ColBy (T.F (ℓ.phase (Y ζ))) (t - T.tau1 (ℓ.phase (Y ζ))) := fun h' =>
          k4 (h'.mono (by linarith))
        rw [(hp ζ hζ).2, (flow_of_colBy (n := 0) c1 hn).trans (flow_eq_flow0 hn)]
        rw [back_flow0 (post_mem_MPos c1.1 (ℓ.norm_vel _)) (by linarith) hn]
        exact hmar _ (hball (hp ζ hζ).1) c1

/-- The steps of a small disc through the next collision. -/
theorem disc_dens_collision (hT : T.Adm P)
    (hc : 2 * T.cflat P.toTableConst P.a P.b P.Z P.γ ≤ P.c) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ r₁ > 0, r₁ ≤ P.δ / 4 ∧ ∀ {ℓ : StdPair} {ξ₀ : E2} {r : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ},
      T.IsPre P ℓ → 0 < r → r ≤ r₁ → Metric.ball ξ₀ r ⊆ ℓ.D →
      (∀ ξ ∈ Metric.ball ξ₀ r, T.NoTang (T.xf P.sf ℓ.toStdGraph ξ) ∧
        T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ)) ∧
        c₀ ≤ T.cp P.sf (T.xf P.sf ℓ.toStdGraph ξ)) →
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (m : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 r ∧ Y 0 = ξ₀ ∧
      ℓ.Link ℓ₁ Y m ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball ξ₀ r ∧
        T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ))) ∧
      ∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  obtain ⟨r₁, h1, h2, h⟩ := disc_dens_collision' hT hc hc₀
  refine ⟨r₁, h1, h2, fun {_ _ _ _ _} a b c d e => ?_⟩
  obtain ⟨ℓ₁, Y, m, k1, k2, k3, k4, k5, k6, -⟩ := h a b c d fun ξ hξ =>
    ⟨(a.flat_next hT (d hξ)).2.2.2 (e ξ hξ).1, (e ξ hξ).2⟩
  exact ⟨ℓ₁, Y, m, k1, k2, k3, k4, k5, k6⟩

end Table

end Billiard3D
