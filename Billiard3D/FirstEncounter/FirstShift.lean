module

public import Billiard3D.Setting.SingularSets
public import Billiard3D.Coupling.Fronts

/-!
# Translations of pairs by `ℤ³`

Paper §9 works in the torus. Here a pair is in the lift `ℝ³`, and its translates by `ℤ³` are pairs.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The translate of a graph by `v ∈ ℤ³`. -/
def StdGraph.shift (v : Fin 3 → ℤ) (W : StdGraph) : StdGraph :=
  { W with center := W.center + lattice v }

/-- The translate of a pair by `v ∈ ℤ³`. -/
def StdPair.shift (v : Fin 3 → ℤ) (ℓ : StdPair) : StdPair :=
  { ℓ with center := ℓ.center + lattice v }

section Graph

variable {W : StdGraph} {v : Fin 3 → ℤ} {P : Params}

lemma StdGraph.pos_shift (ξ : E2) : (W.shift v).pos ξ = W.pos ξ + lattice v := by
  show W.center + lattice v + _ = W.center + _ + lattice v
  exact add_right_comm _ _ _

lemma StdGraph.phase_shift (ξ : E2) : (W.shift v).phase ξ = tshift v (W.phase ξ) :=
  Prod.ext (StdGraph.pos_shift ξ) rfl

lemma StdGraph.leaf_shift : (W.shift v).leaf = tshift v '' W.leaf := by
  rw [StdGraph.leaf, StdGraph.leaf, image_image]
  exact image_congr fun ξ _ => StdGraph.phase_shift ξ

lemma StdGraph.holderSemi_shift {F : Type*} [NormedAddCommGroup F] (γ : ℝ) (ψ : E2 → F) :
    (W.shift v).holderSemi γ ψ = W.holderSemi γ ψ := by
  unfold StdGraph.holderSemi
  simp only [StdGraph.pos_shift, add_sub_add_right_eq_sub]
  rfl

lemma localCone_tshift {a b : ℝ} {S : Set (E3 × E3)} (h : LocalCone a b S) :
    LocalCone a b (tshift v '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h.1 x hx y hy
    simpa only [fl, fm, tshift, add_sub_add_right_eq_sub] using this
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h.2 x hx y hy
    simpa only [fm, tshift, add_sub_add_right_eq_sub] using this

lemma Params.IsGraph.shift {α : ℝ} (h : P.IsGraph α W) : P.IsGraph α (W.shift v) where
  admissible := h.admissible
  simplyConnected := h.simplyConnected
  noSlits := h.noSlits
  zero_mem := h.zero_mem
  contDiff := h.contDiff
  G_zero := h.G_zero
  grad_zero := h.grad_zero
  dist_lt' := by
    obtain ⟨δ', h1, h2⟩ := h.dist_lt'
    refine ⟨δ', h1, fun ξ hξ => ?_⟩
    rw [StdGraph.pos_shift]
    show ‖W.pos ξ + lattice v - (W.center + lattice v)‖ ≤ δ'
    rw [add_sub_add_right_eq_sub]
    exact h2 ξ hξ
  holder_B := by
    have e : (W.shift v).holderNorm P.γ (W.shift v).B = W.holderNorm P.γ W.B := by
      unfold StdGraph.holderNorm
      rw [StdGraph.holderSemi_shift]
      rfl
    rw [e]
    exact h.holder_B
  cone := by rw [StdGraph.leaf_shift]; exact localCone_tshift h.cone

end Graph

namespace Table

variable {T : Table} {v : Fin 3 → ℤ} {P : Params} {ℓ ℓ' : StdPair} {t : ℝ}

lemma hasCol_tshift {x : E3 × E3} : T.HasCol (tshift v x) ↔ T.HasCol x := by
  rw [HasCol, HasCol, colSet_tshift]

lemma colBy_tshift {x : E3 × E3} : T.ColBy (tshift v x) t ↔ T.ColBy x t := by
  rw [ColBy, ColBy, hasCol_tshift, tau1_tshift]

lemma settled_tshift (n : ℕ) : ∀ (t : ℝ) (x : E3 × E3),
    T.Settled n t (tshift v x) ↔ T.Settled n t x := by
  induction n with
  | zero => exact fun t x => not_congr colBy_tshift
  | succ n ih =>
    intro t x
    have e : T.post (tshift v x) = tshift v (T.post x) := F_tshift v x
    show (T.ColBy _ t → T.Settled n _ _) ↔ (T.ColBy x t → T.Settled n _ _)
    rw [colBy_tshift, tau1_tshift, e, ih]

lemma flowN_tshift (n : ℕ) : ∀ (t : ℝ) (x : E3 × E3),
    T.flowN n t (tshift v x) = tshift v (T.flowN n t x) := by
  induction n with
  | zero => exact fun t x => flow0_tshift t v x
  | succ n ih =>
    intro t x
    have e : T.post (tshift v x) = tshift v (T.post x) := F_tshift v x
    by_cases h : T.ColBy x t
    · simp only [flowN, ite_eq_left h, ite_eq_left (colBy_tshift.2 h), tau1_tshift, e, ih]
    · simp only [flowN, ite_eq_right h, ite_eq_right (mt colBy_tshift.1 h), flow0_tshift]

/-- The flow commutes with the translations by `ℤ³`. -/
theorem flow_tshift (t : ℝ) (x : E3 × E3) : T.flow t (tshift v x) = tshift v (T.flow t x) := by
  have e : ∀ n, T.Settled n t (tshift v x) = T.Settled n t x :=
    fun n => propext (settled_tshift n t x)
  by_cases h : ∃ n, T.Settled n t x
  · obtain ⟨n, hn⟩ := h
    rw [flow_eq_flowN hn, flow_eq_flowN ((settled_tshift n t x).2 hn), flowN_tshift]
  · have h' : ¬ ∃ n, T.Settled n t (tshift v x) := by simpa only [e] using h
    rw [flow, flow, dite_eq_right h, dite_eq_right h']

lemma Fb_tshift (s : ℝ) (x : E3 × E3) : T.Fb s (tshift v x) = tshift v (T.Fb s x) := by
  rw [Fb, Fb, F_tshift, flow_tshift]

lemma iterate_Fb_tshift (s : ℝ) (j : ℕ) (x : E3 × E3) :
    (T.Fb s)^[j] (tshift v x) = tshift v ((T.Fb s)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Fb_tshift]

lemma back_tshift (x : E3 × E3) : T.back (tshift v x) = T.back x :=
  tau1_tshift v (x.1, -x.2)

lemma piFlat_tshift (s : ℝ) (x : E3 × E3) : T.piFlat s (tshift v x) = tshift v (T.piFlat s x) := by
  rw [piFlat, piFlat, back_tshift, flow0_tshift]

lemma xf_shift (s : ℝ) (W : StdGraph) (ξ : E2) :
    T.xf s (W.shift v) ξ = tshift v (T.xf s W ξ) := by
  rw [xf, xf, StdGraph.phase_shift, piFlat_tshift]

lemma Bf_shift (s : ℝ) (W : StdGraph) (ξ : E2) : T.Bf s (W.shift v) ξ = T.Bf s W ξ := by
  rw [Bf, Bf, StdGraph.phase_shift, back_tshift]
  rfl

lemma tshift_mem_config {q : E3} (h : q ∈ T.config) : q + lattice v ∈ T.config := fun h' => h (by
  have := T.interior_scatterers_add_lattice h' (-v)
  rwa [add_assoc, ← lattice_add, add_neg_cancel, lattice_zero, add_zero] at this)

lemma colNow_tshift {x : E3 × E3} : T.ColNow (tshift v x) ↔ T.ColNow x :=
  exists_obs_tshift (v := v) (q := x.1) (P := fun i y => ‖y‖ = T.radius i ∧ ⟪x.2, y⟫ ≠ 0)

lemma hAt_shift (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (ξ : E2) :
    T.hAt (W.shift v) i (z + v) ξ = T.hAt W i z ξ := by
  have e : (tshift v (W.phase ξ)).1 - T.ctr i (z + v) = (W.phase ξ).1 - T.ctr i z :=
    tshift_sub_ctr v _ i z
  have e2 : (tshift v (W.phase ξ)).2 = (W.phase ξ).2 := rfl
  rw [hAt, hAt, StdGraph.phase_shift]
  simp only [tanH, tanPerp, tanS, e, e2]

end Table

open Table

variable {T : Table} {v : Fin 3 → ℤ} {P : Params} {ℓ ℓ' : StdPair} {t : ℝ}

lemma Params.logHolder_shift : P.logHolder (ℓ.shift v) = P.logHolder ℓ :=
  StdGraph.holderSemi_shift (W := ℓ.toStdGraph) _ _

lemma StdGraph.InConfig.shift {W : StdGraph} (h : W.InConfig T) : (W.shift v).InConfig T :=
  fun ξ hξ => by rw [StdGraph.pos_shift]; exact tshift_mem_config (h ξ hξ)

lemma Params.IsGenStdPairOf.shift (h : P.IsGenStdPairOf T ℓ) : P.IsGenStdPairOf T (ℓ.shift v) where
  graph := h.graph.shift
  ρ_pos := h.ρ_pos
  integral_one := h.integral_one
  logHolder_ne_top := by rw [Params.logHolder_shift]; exact h.logHolder_ne_top
  inConfig := h.inConfig.shift

lemma Params.IsStdPairOf.shift (h : P.IsStdPairOf T ℓ) : P.IsStdPairOf T (ℓ.shift v) where
  toIsGenStdPair := h.isGen.shift.toIsGenStdPair
  logHolder_le := by rw [Params.logHolder_shift]; exact h.logHolder_le
  inConfig := h.inConfig.shift

lemma Params.IsInitialPairOf.shift (h : P.IsInitialPairOf T ℓ) :
    P.IsInitialPairOf T (ℓ.shift v) where
  graph := h.graph.shift
  density := by
    obtain ⟨h1, h2, h3, h4⟩ := h.density
    refine ⟨h1, h2, fun ξ hξ ζ hζ => ?_, h4⟩
    have e : (ℓ.shift v).pos ξ - (ℓ.shift v).pos ζ = ℓ.pos ξ - ℓ.pos ζ := by
      rw [show (ℓ.shift v).pos ξ = _ from StdGraph.pos_shift (W := ℓ.toStdGraph) ξ,
        show (ℓ.shift v).pos ζ = _ from StdGraph.pos_shift (W := ℓ.toStdGraph) ζ,
        add_sub_add_right_eq_sub]
    rw [e]
    exact h3 ξ hξ ζ hζ
  inConfig := h.inConfig.shift

namespace Table

lemma IsReady.shift {c : TableConst} {W : StdGraph} (h : T.IsReady c W) :
    T.IsReady c (W.shift v) where
  not_colNow ξ hξ := by rw [StdGraph.phase_shift, colNow_tshift]; exact h.not_colNow ξ hξ
  past ξ hξ i z s hc := by
    rw [StdGraph.pos_shift] at hc
    refine h.past ξ hξ i (z - v) s ((isCol_tshift (v := v)).1 ?_)
    rw [sub_add_cancel]
    exact hc
  future ξ hξ := by rw [StdGraph.phase_shift, colBy_tshift]; exact h.future ξ hξ

lemma IsStepOn.shift {c : TableConst} {W : StdGraph} {i : Fin T.k} {z : Fin 3 → ℤ}
    (h : T.IsStepOn c W t i z) : T.IsStepOn c (W.shift v) t i (z + v) where
  le_t := h.le_t
  t_le := h.t_le
  not_colNow ξ hξ := by rw [StdGraph.phase_shift, colNow_tshift]; exact h.not_colNow ξ hξ
  col ξ hξ hc := by
    rw [StdGraph.phase_shift] at hc ⊢
    rw [colBy_tshift] at hc
    rw [tau1_tshift, isCol_tshift, F_tshift, colBy_tshift]
    exact h.col ξ hξ hc

lemma IsStar.shift {W : StdGraph} {δ : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
    (h : T.IsStar W δ t i z Ds) : T.IsStar (W.shift v) δ t i (z + v) Ds := by
  have hA : T.hAt (W.shift v) i (z + v) = T.hAt W i z := funext fun ξ => hAt_shift W i z ξ
  have hC : ∀ ξ, T.ColBy ((W.shift v).phase ξ) t ↔ T.ColBy (W.phase ξ) t := fun ξ => by
    rw [StdGraph.phase_shift, colBy_tshift]
  have hD : (W.shift v).D = W.D := rfl
  unfold IsStar TypeN TypeF TypeT Dc Dm at h ⊢
  simpa only [hA, hC, hD] using h

lemma IsChild.shift (h : T.IsChild P ℓ t ℓ') : T.IsChild P (ℓ.shift v) t (ℓ'.shift v) where
  gen := h.gen.shift
  contDiff := h.contDiff
  sub := by
    obtain ⟨i, z, Ds, h1, h2, h3⟩ := h.sub
    refine ⟨i, z + v, Ds, h1.shift, h2.shift, ?_⟩
    rw [show (ℓ'.shift v).leaf = _ from StdGraph.leaf_shift (W := ℓ'.toStdGraph)]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ := h3 hy
    refine ⟨_, ⟨ξ, hξ, rfl⟩, ?_⟩
    rw [show (ℓ.shift v).phase ξ = _ from StdGraph.phase_shift (W := ℓ.toStdGraph) ξ, flow_tshift]

lemma Descends.shift {s : ℝ} (h : T.Descends P ℓ s ℓ') :
    T.Descends P (ℓ.shift v) s (ℓ'.shift v) := by
  induction h with
  | refl => exact .refl
  | child _ h' ih => exact .child ih h'.shift

/-- A translate of a pair is a pair. -/
theorem IsPair.shift (h : T.IsPair P ℓ) : T.IsPair P (ℓ.shift v) where
  std := h.std.shift
  desc := by
    obtain ⟨ℓ₀, s, h1, h2, h3, h4⟩ := h.desc
    refine ⟨ℓ₀.shift v, s, h1.shift, h2.shift, h3.shift, ?_⟩
    rw [show (ℓ.shift v).leaf = _ from StdGraph.leaf_shift (W := ℓ.toStdGraph),
      show (ℓ₀.shift v).leaf = _ from StdGraph.leaf_shift (W := ℓ₀.toStdGraph)]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, k1, rfl⟩ := h4 y hy
    exact ⟨_, ⟨x, hx, rfl⟩, colBy_tshift.2 k1, flow_tshift s x⟩

/-- A translate of an ancestor. -/
theorem IsAncestor.shift {N : ℕ} (h : T.IsAncestor P N ℓ ℓ') :
    T.IsAncestor P N (ℓ.shift v) (ℓ'.shift v) := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1.shift, fun ζ hζ => ?_⟩
  obtain ⟨ξ, hξ, k1, k2⟩ := h2 ζ hζ
  refine ⟨ξ, hξ, ?_, ?_⟩
  · rw [show (ℓ.shift v).phase ξ = _ from StdGraph.phase_shift (W := ℓ.toStdGraph) ξ,
      show (ℓ'.shift v).phase ζ = _ from StdGraph.phase_shift (W := ℓ'.toStdGraph) ζ,
      flow_tshift, k1]
  · rw [show T.xf P.sf (ℓ.shift v).toStdGraph ξ = _ from xf_shift _ ℓ.toStdGraph ξ,
      show T.xf P.sf (ℓ'.shift v).toStdGraph ζ = _ from xf_shift _ ℓ'.toStdGraph ζ,
      iterate_Fb_tshift, k2]

/-- Translations and `𝓕_♭^{-j}`. -/
lemma Fbinv_tshift {τmin s : ℝ} (hT : T.FiniteHorizon) (hg : T.SepBound τmin) (h0 : 0 < s)
    (hs : s < τmin) {z : E3 × E3} (hz : z ∈ T.Sigma s) (j : ℕ) :
    T.Fbinv s j (tshift v z) = tshift v (T.Fbinv s j z) := by
  have e : ∀ {y}, y ∈ T.Sigma s → T.starb s (tshift v y) = tshift v (T.starb s y) := fun hy => by
    rw [starb, flow0_tshift, star_tshift ((hg.mem_sigma_iff hs).1 hy), flow0_tshift, starb]
  rw [Fbinv, e hz, iterate_Fb_tshift,
    e (Fb_iterate_mem hT hg h0 hs (starb_mem hg hs hz) j), Fbinv]

end Table

end Billiard3D
