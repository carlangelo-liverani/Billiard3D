module

public import Billiard3D.Coupling.FlatPairs
public import Billiard3D.Coupling.BallChild

/-!
# A disc of a pair through one collision: the steps (for Paper `lem:one-collision`)

* `Table.IsStepOn.disc_subset`: if no point of a disc has a tangential contact before its next
  collision, the disc is contained in one of the sets `D_*` of the step.
* `Table.IsPair.disc_step`: one step of the disc.
* `Table.IsPair.disc_iterate`: the steps through the next collision.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {ℓ ℓ' ℓ'' : StdPair} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ}
  {ξ ξ₀ : E2} {R : ℝ}

private lemma Adm.small₀ (hT : T.Adm P) : P.δ ≤ P.δ₀ P.b := hT.δ_le_gr.trans (min_le_left _ _)

private lemma desc_trans {s s' : ℝ} (h : T.Descends P ℓ s ℓ') (h' : T.Descends P ℓ' s' ℓ'') :
    T.Descends P ℓ (s + s') ℓ'' := by
  induction h' with
  | refl => simpa using h
  | child _ hc ih => rw [← add_assoc]; exact ih.child hc

/-- The curvature at `𝓕_♭ x` of the front that has curvature `B` at `x ∈ Σ_♭`. -/
def Bnext {T : Table} {x : E3 × E3} {i : Fin T.k} {z : Fin 3 → ℤ} {t : ℝ} (s : ℝ)
    (hk : T.IsCol x i z t) (B : E3 →ₗ[ℝ] E3) : E3 →ₗ[ℝ] E3 :=
  Uop s (thetaOp (T.radius i)⁻¹ (hit hk).normal x.2 (Uop t B))

private lemma Bnext_congr {x y : E3 × E3} {s : ℝ} {B B' : E3 →ₗ[ℝ] E3} (e : x = y) (e' : B = B')
    (hk : T.IsCol x i z (T.tau1 x)) (hk' : T.IsCol y i z (T.tau1 y)) :
    Bnext s hk B = Bnext s hk' B' := by
  subst e e'; rfl

/-- The pairs are ready. -/
private lemma IsPair.isReady (hT : T.Adm P) (h : T.IsPair P ℓ) :
    T.IsReady P.toTableConst ℓ.toStdGraph := by
  obtain ⟨ℓ₀, s, -, hr, hd, -⟩ := h.desc
  cases hd with
  | refl => exact hr
  | child hd' hc =>
    obtain ⟨i, z, Ds, hst, hsub⟩ := hc.exists_starStep hT
    refine IsStep.isReady hc.gen ⟨i, z, hst.step⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨ξ, hξ, e⟩ := hsub ζ hζ
    exact ⟨_, ⟨ξ, hst.subset hξ, rfl⟩, e.symm⟩

/-- No tangential contact before the next collision: this passes from `π_♭(y)` to `y`. -/
lemma IsPair.noTang_phase (hT : T.Adm P) (h : T.IsPair P ℓ) (hξ : ξ ∈ ℓ.D)
    (hn : T.NoTang (T.xf P.sf ℓ.toStdGraph ξ)) : T.NoTang (ℓ.phase ξ) := by
  intro s h0 hs
  have hb := (h.flat_point hT hξ).1
  have k := hn (s + (T.back (ℓ.phase ξ) - P.sf)) (by linarith)
    (by rw [(h.flat_next hT hξ).1]; linarith)
  rwa [xf, piFlat, flow0_flow0, show P.sf - T.back (ℓ.phase ξ) +
    (s + (T.back (ℓ.phase ξ) - P.sf)) = s by ring] at k

/-- In a step of type N, a point with no tangential contact before its next collision is not on the
tangency set `h = 0` of the obstacle of the step. -/
lemma IsStepOn.hAt_ne_zero (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z)
    (hN : T.TypeN ℓ.toStdGraph P.δ t i z) (hξ : ξ ∈ ℓ.D) (hc : T.HasCol (ℓ.phase ξ))
    (hn : T.NoTang (ℓ.phase ξ)) : T.hAt ℓ.toStdGraph i z ξ ≠ 0 := by
  intro h0
  have hτ := P.τmin_pos
  obtain ⟨ξ', hξ', hc'⟩ := hN.1
  obtain ⟨k1, -, k2, -⟩ := hs.col ξ' hξ' (hc'.mono (by linarith))
  have hm := meets_of_isCol (c := P.toTableConst) hξ' k1 (by linarith [hs.t_le])
  have e' := (isCol_phase_iff.1 k1).2.2
  have hd := (tauO_sub_le hP P.a_pos.le hℓ.graph hm hξ hξ').trans_lt (P.small P.b_pos hδ).1
  have hS := (((types hP hℓ hδ hs).2 hN).2.1 ξ hξ).2
  have e : tanTau (T.ctr i z) (T.radius i) (ℓ.phase ξ) = -tanS (T.ctr i z) (ℓ.phase ξ) := by
    have : tanH (T.ctr i z) (T.radius i) (ℓ.phase ξ) = 0 := h0
    simp [tanTau, tanCos, this]
  rw [e, ← e'] at hd
  have hlt := (abs_lt.1 hd).2
  -- the point does not collide in the step
  have hno : t + P.τmin / 4 < T.tau1 (ℓ.phase ξ) := by
    by_contra hle
    obtain ⟨j1, -⟩ := hs.col ξ hξ ⟨hc, not_lt.1 hle⟩
    exact absurd h0 (isCol_phase_iff.1 j1).2.1.ne
  refine hn (-tanS (T.ctr i z) (ℓ.phase ξ)) (by linarith) (by linarith) ⟨i, z, ?_, ?_⟩
  · have e1 : (flow0 (-tanS (T.ctr i z) (ℓ.phase ξ)) (ℓ.phase ξ)).1 - T.ctr i z =
        tanPerp (T.ctr i z) (ℓ.phase ξ) := by
      simp only [flow0, tanPerp]; module
    have e2 : ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ ^ 2 = T.radius i ^ 2 := by
      have : tanH (T.ctr i z) (T.radius i) (ℓ.phase ξ) = 0 := h0
      unfold tanH at this; linarith
    rw [e1]
    exact (sq_eq_sq₀ (norm_nonneg _) (T.radius_pos i).le).1 e2
  · change ⟪(ℓ.phase ξ).2, (ℓ.phase ξ).1 + (-tanS (T.ctr i z) (ℓ.phase ξ)) • (ℓ.phase ξ).2 -
      T.ctr i z⟫ = 0
    have hp : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
    rw [line_inner hp, tanS, real_inner_comm, add_neg_cancel]

/-- If no point of a disc has a tangential contact before its next collision, then the disc is
contained in a set `D_*` of the step. -/
lemma IsStepOn.disc_subset (hP : T.IsConst P.toTableConst) (hℓ : P.IsGenStdPairOf T ℓ)
    (hδ : P.δ ≤ P.δ₀ P.b) (hs : T.IsStepOn P.toTableConst ℓ.toStdGraph t i z) (hR : 0 < R)
    (hball : Metric.ball ξ₀ R ⊆ ℓ.D)
    (hn : ∀ ξ ∈ Metric.ball ξ₀ R, T.HasCol (ℓ.phase ξ) ∧ T.NoTang (ℓ.phase ξ)) :
    ∃ Ds, T.IsStar ℓ.toStdGraph P.δ t i z Ds ∧ Metric.ball ξ₀ R ⊆ Ds := by
  rcases T.types_cases ℓ.toStdGraph P.δ t i z with h | h | ⟨-, -, hN⟩
  · exact ⟨_, .inr ⟨.inl h.1, rfl⟩, hball⟩
  · exact ⟨_, .inr ⟨.inr h.2.1, rfl⟩, hball⟩
  have h0 : ∀ ξ ∈ Metric.ball ξ₀ R, T.hAt ℓ.toStdGraph i z ξ ≠ 0 := fun ξ hξ =>
    hs.hAt_ne_zero hP hℓ hδ hN (hball hξ) (hn ξ hξ).1 (hn ξ hξ).2
  have hcont := (continuousOn_hAt (T := T) (i := i) (z := z) hℓ).mono hball
  have hpre := (convex_ball ξ₀ R).isPreconnected.image _ hcont
  have hc : ξ₀ ∈ Metric.ball ξ₀ R := Metric.mem_ball_self hR
  have hnot : (0 : ℝ) ∉ T.hAt ℓ.toStdGraph i z '' Metric.ball ξ₀ R := by
    rintro ⟨ξ, hξ, e⟩; exact h0 ξ hξ e
  rcases lt_or_gt_of_ne (h0 ξ₀ hc) with k | k
  · refine ⟨_, .inl ⟨hN, .inl rfl⟩, fun ξ hξ => ⟨hball hξ, ?_⟩⟩
    by_contra hle
    exact hnot (hpre.ordConnected.out (mem_image_of_mem _ hc) (mem_image_of_mem _ hξ)
      ⟨k.le, not_lt.1 hle⟩)
  · refine ⟨_, .inl ⟨hN, .inr rfl⟩, fun ξ hξ => ⟨hball hξ, ?_⟩⟩
    by_contra hle
    exact hnot (hpre.ordConnected.out (mem_image_of_mem _ hξ) (mem_image_of_mem _ hc)
      ⟨not_lt.1 hle, k.le⟩)

/-- One step of a disc without tangential contacts: the disc is carried to the domain of a child,
and either all its points collide in the step, or none. -/
lemma IsPair.disc_step (hT : T.Adm P) (h : T.IsPair P ℓ) (hR : 0 < R) (hRδ : R ≤ P.δ / 4)
    (hball : Metric.ball ξ₀ R ⊆ ℓ.D)
    (hn : ∀ ξ ∈ Metric.ball ξ₀ R, T.HasCol (ℓ.phase ξ) ∧ T.NoTang (ℓ.phase ξ)) :
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (t : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 R ∧ Y 0 = ξ₀ ∧
      P.τmin / 4 ≤ t ∧ T.IsChild P ℓ t ℓ₁ ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball ξ₀ R ∧ ℓ₁.phase ζ = T.flow t (ℓ.phase (Y ζ))) ∧
      (∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖) ∧
      ((∀ ξ ∈ Metric.ball ξ₀ R, ¬ T.ColBy (ℓ.phase ξ) t) ∨
        ∀ ξ ∈ Metric.ball ξ₀ R, T.ColBy (ℓ.phase ξ) t) := by
  have hℓ := h.std.isGen
  obtain ⟨t, ⟨i, z, hs⟩, -⟩ := step_exists hT.const hℓ hT.small₀ (h.isReady hT)
  obtain ⟨Ds, hD, hsub⟩ := hs.disc_subset hT.const hℓ hT.small₀ hR hball hn
  obtain ⟨ℓ₀, s, h₀, hr₀, hd, -⟩ := h.desc
  obtain ⟨ℓ₁, Y, e, hstd, hc, hY, hp, hl⟩ :=
    ball_child hT h₀ hr₀ hd ⟨hT.const, hℓ, hT.δ_le_gr, hs, hD⟩ hR hRδ hsub
  refine ⟨ℓ₁, Y, t, h.child hc hstd, e, hY, hs.le_t, hc, hp, hl, ?_⟩
  rcases (hD.dichotomy hT.const hℓ hT.small₀ hs).2 with k | k
  · exact .inl fun ξ hξ => k ξ (hsub hξ)
  · exact .inr fun ξ hξ => k ξ (hsub hξ)

/-- The steps of a disc through the next collision: `n` bounds the number of the steps. -/
lemma IsPair.disc_iterate (hT : T.Adm P) (hR : 0 < R) (hRδ : R ≤ P.δ / 4) (n : ℕ) :
    ∀ (ℓ : StdPair) (ξ₀ : E2), T.IsPair P ℓ → Metric.ball ξ₀ R ⊆ ℓ.D →
    (∀ ξ ∈ Metric.ball ξ₀ R, T.NoTang (T.xf P.sf ℓ.toStdGraph ξ) ∧
      T.IsCol (T.xf P.sf ℓ.toStdGraph ξ) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph ξ))) →
    T.tau1 (ℓ.phase ξ₀) ≤ n * (P.τmin / 4) →
    ∃ (ℓ₁ : StdPair) (Y : E2 → E2) (s : ℝ), T.IsPair P ℓ₁ ∧ ℓ₁.D = Metric.ball 0 R ∧ Y 0 = ξ₀ ∧
      0 ≤ s ∧ T.Descends P ℓ s ℓ₁ ∧
      (∀ ζ ∈ ℓ₁.D, Y ζ ∈ Metric.ball ξ₀ R ∧ ℓ₁.phase ζ = T.flow s (ℓ.phase (Y ζ)) ∧
        T.xf P.sf ℓ₁.toStdGraph ζ = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (Y ζ)) ∧
        ∀ hk : T.IsCol (T.xf P.sf ℓ.toStdGraph (Y ζ)) i z (T.tau1 (T.xf P.sf ℓ.toStdGraph (Y ζ))),
          T.Bf P.sf ℓ₁.toStdGraph ζ = Bnext P.sf hk (T.Bf P.sf ℓ.toStdGraph (Y ζ))) ∧
      ∀ ζ ∈ ℓ₁.D, ∀ ζ' ∈ ℓ₁.D, ‖Y ζ - Y ζ'‖ ≤ P.νe P.a * ‖ζ - ζ'‖ := by
  have hτ := P.τmin_pos
  induction n with
  | zero =>
    intro ℓ ξ₀ h hball hcol hle
    have hc := Metric.mem_ball_self (x := ξ₀) hR
    have k := ((h.flat_next hT (hball hc)).2.1 i z).1 (hcol ξ₀ hc).2
    have := k.1
    simp only [Nat.cast_zero, zero_mul] at hle
    linarith
  | succ n ih =>
    intro ℓ ξ₀ h hball hcol hle
    have hc := Metric.mem_ball_self (x := ξ₀) hR
    have hcol' : ∀ ξ ∈ Metric.ball ξ₀ R, T.IsCol (ℓ.phase ξ) i z (T.tau1 (ℓ.phase ξ)) :=
      fun ξ hξ => ((h.flat_next hT (hball hξ)).2.1 i z).1 (hcol ξ hξ).2
    obtain ⟨ℓ₁, Y, t, h₁, e, hY, ht, hch, hp, hl, hd⟩ := h.disc_step hT hR hRδ hball fun ξ hξ =>
      ⟨⟨_, i, z, hcol' ξ hξ⟩, h.noTang_phase hT (hball hξ) (hcol ξ hξ).1⟩
    have hfc := fun ζ (hζ : ζ ∈ ℓ₁.D) =>
      h.flat_child hT hch h₁.std.isGen hζ (hball (hp ζ hζ).1) (hp ζ hζ).2
    have hdesc : T.Descends P ℓ t ℓ₁ := by simpa using Descends.refl.child hch
    rcases hd with hd | hd
    · -- no collision in this step
      have hfc' : ∀ ζ ∈ ℓ₁.D, T.xf P.sf ℓ₁.toStdGraph ζ = T.xf P.sf ℓ.toStdGraph (Y ζ) ∧
          T.Bf P.sf ℓ₁.toStdGraph ζ = T.Bf P.sf ℓ.toStdGraph (Y ζ) := fun ζ hζ => by
        rcases hfc ζ hζ with k | k
        · exact k.2
        · exact absurd k.1 (hd _ (hp ζ hζ).1)
      have h0 : (0 : E2) ∈ ℓ₁.D := e ▸ Metric.mem_ball_self hR
      obtain ⟨ℓ₂, Y₂, s, h₂, e₂, hY₂, hs, hd₂, hp₂, hl₂⟩ := ih ℓ₁ 0 h₁ e.ge
        (fun ζ hζ => by
          rw [(hfc' ζ (e ▸ hζ)).1]; exact hcol _ (hp ζ (e ▸ hζ)).1) (by
          have hn := hd ξ₀ hc
          rw [(hp 0 h0).2, hY, flow_eq_flow0 hn, tau1_flow0 (by linarith) hn
            ⟨_, i, z, hcol' ξ₀ hc⟩]
          push_cast at hle
          linarith)
      have hν := P.νe_pos P.a_pos
      have hν1 := P.νe_lt_one P.a_pos
      refine ⟨ℓ₂, Y ∘ Y₂, t + s, h₂, e₂, by simp [hY₂, hY], by linarith, desc_trans hdesc hd₂,
        fun ζ hζ => ?_, fun ζ hζ ζ' hζ' => ?_⟩
      · obtain ⟨m1, m2, m3, m4⟩ := hp₂ ζ hζ
        rw [← e] at m1
        obtain ⟨j1, j2⟩ := hp _ m1
        obtain ⟨k1, k2⟩ := hfc' _ m1
        have hp1 : ‖(ℓ.phase (Y (Y₂ ζ))).2‖ = 1 := ℓ.norm_vel _
        obtain ⟨N, hN⟩ := exists_nat_gt ((t + s) / P.τmin)
        refine ⟨j1, ?_, m3.trans (congrArg (T.Fb P.sf) k1), fun hk => ?_⟩
        · rw [m2, j2]
          exact (flow_add (by linarith) hs ⟨N, hT.const.gapBound.settled hp1
            ((div_lt_iff₀ hτ).1 hN)⟩).symm
        · have hk' : T.IsCol (T.xf P.sf ℓ₁.toStdGraph (Y₂ ζ)) i z
              (T.tau1 (T.xf P.sf ℓ₁.toStdGraph (Y₂ ζ))) := k1.symm ▸ hk
          exact (m4 hk').trans (Bnext_congr k1 k2 hk' hk)
      · have m1 := (hp₂ ζ hζ).1
        have m1' := (hp₂ ζ' hζ').1
        rw [← e] at m1 m1'
        refine (hl _ m1 _ m1').trans ((mul_le_of_le_one_left (norm_nonneg _) hν1.le).trans ?_)
        exact hl₂ ζ hζ ζ' hζ'
    · -- the collision
      refine ⟨ℓ₁, Y, t, h₁, e, hY, by linarith, hdesc, fun ζ hζ => ?_, hl⟩
      obtain ⟨j1, j2⟩ := hp ζ hζ
      rcases hfc ζ hζ with k | ⟨-, k1, i', z', hk', k2⟩
      · exact absurd (hd _ j1) k.1
      refine ⟨j1, j2, k1, fun hk => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (isCol_obstacle_unique hk' hk)
      exact k2

end Table

end Billiard3D
