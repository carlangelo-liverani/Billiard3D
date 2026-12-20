module

public import Billiard3D.Equidistribution.Motion
public import Billiard3D.Coupling.Fronts
public import Billiard3D.Setting.SingularSets

/-!
# The moved pairs (Paper `app:E`, "Moved pieces")

* `StdPair.moved ℓ t`: the pair `ℓ` carried by the small motion `t` about its centre: we move the pair,
  not the obstacles. The conditions of `Γ₊` and the class of densities are invariant.
* `Table.ReadyPiece`: a ready initial-standard pair on a disc, with a margin in the times of the last and
  of the next collision, whose centre is `σ`-regular: the pairs to which Paper `lem:rotated` applies.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal Quaternion

noncomputable section

namespace Billiard3D

/-- The pair `ℓ` moved by `t`, about its centre. -/
def StdPair.moved (ℓ : StdPair) (t : E3 × ℍ) : StdPair :=
  { ℓ with center := ℓ.center + t.1, rot := ℓ.rot.trans (rotL t.2) }

namespace StdPair

variable (ℓ : StdPair) (t : E3 × ℍ)

@[simp] lemma moved_D : (ℓ.moved t).D = ℓ.D := rfl
@[simp] lemma moved_ρ : (ℓ.moved t).ρ = ℓ.ρ := rfl
@[simp] lemma moved_G : (ℓ.moved t).G = ℓ.G := rfl

lemma moved_pos (ξ : E2) : (ℓ.moved t).pos ξ = ℓ.center + t.1 + rotq t.2 (ℓ.pos ξ - ℓ.center) := by
  simp only [StdGraph.pos, moved, add_sub_cancel_left, LinearIsometryEquiv.trans_apply, rotL_apply]

lemma moved_vel (ξ : E2) : (ℓ.moved t).vel ξ = rotq t.2 (ℓ.vel ξ) := rfl

lemma moved_phase (ξ : E2) : (ℓ.moved t).phase ξ = move ℓ.center t (ℓ.phase ξ) :=
  Prod.ext (ℓ.moved_pos t ξ) rfl

lemma moved_pos_sub (ξ ζ : E2) :
    (ℓ.moved t).pos ξ - (ℓ.moved t).pos ζ = rotL t.2 (ℓ.pos ξ - ℓ.pos ζ) := by
  rw [moved_pos, moved_pos, add_sub_add_left_eq_sub, ← rotL_apply, ← rotL_apply, ← map_sub]
  congr 1; abel

lemma norm_moved_pos_sub (ξ ζ : E2) :
    ‖(ℓ.moved t).pos ξ - (ℓ.moved t).pos ζ‖ = ‖ℓ.pos ξ - ℓ.pos ζ‖ := by
  rw [moved_pos_sub, LinearIsometryEquiv.norm_map]

lemma moved_B (ξ : E2) (v : E3) : (ℓ.moved t).B ξ v = rotL t.2 (ℓ.B ξ ((rotL t.2).symm v)) := by
  have e1 : ∀ w, (ℓ.moved t).hess3 ξ w = rotL t.2 (ℓ.hess3 ξ ((rotL t.2).symm w)) := fun w => rfl
  have e2 : (ℓ.moved t).N ξ = ℓ.N ξ := rfl
  have e3 : (ℓ.moved t).vel ξ = rotL t.2 (ℓ.vel ξ) := rfl
  have e4 : ∀ w, perp (rotL t.2 (ℓ.vel ξ)) (rotL t.2 w) = rotL t.2 (perp (ℓ.vel ξ) w) := fun w => by
    rw [perp_apply, perp_apply, LinearIsometryEquiv.inner_map_map, map_sub, map_smul]
  have e5 : perp (rotL t.2 (ℓ.vel ξ)) v = rotL t.2 (perp (ℓ.vel ξ) ((rotL t.2).symm v)) := by
    rw [← e4, LinearIsometryEquiv.apply_symm_apply]
  have e6 : ∀ (W : StdGraph) (w : E3), W.B ξ w =
      -(W.N ξ • perp (W.vel ξ) (W.hess3 ξ (perp (W.vel ξ) w))) := fun W w => by
    simp [StdGraph.B]
  rw [e6, e6, e3, e2, e5, e1, LinearIsometryEquiv.symm_apply_apply, e4,
    map_neg, map_smul]

lemma moved_leaf : (ℓ.moved t).leaf = move ℓ.center t '' ℓ.leaf := by
  rw [StdGraph.leaf, StdGraph.leaf, ← image_comp]
  exact image_congr fun ξ _ => ℓ.moved_phase t ξ

lemma moved_holderNorm_B (γ : ℝ) : (ℓ.moved t).holderNorm γ (ℓ.moved t).B = ℓ.holderNorm γ ℓ.B := by
  have e : ∀ ξ, (ℓ.moved t).B ξ = ((rotL t.2).toContinuousLinearEquiv : E3 →L[ℝ] E3) ∘L ℓ.B ξ ∘L
      ((rotL t.2).symm.toContinuousLinearEquiv : E3 →L[ℝ] E3) := fun ξ => by
    ext1 v; exact ℓ.moved_B t ξ v
  have hn : ∀ A : E3 →L[ℝ] E3, ‖((rotL t.2).toContinuousLinearEquiv : E3 →L[ℝ] E3) ∘L A ∘L
      ((rotL t.2).symm.toContinuousLinearEquiv : E3 →L[ℝ] E3)‖ = ‖A‖ := fun A => by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
    · show ‖rotL t.2 (A ((rotL t.2).symm v))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      refine (A.le_opNorm _).trans (by rw [LinearIsometryEquiv.norm_map])
    · have k := (((rotL t.2).toContinuousLinearEquiv : E3 →L[ℝ] E3) ∘L A ∘L
        ((rotL t.2).symm.toContinuousLinearEquiv : E3 →L[ℝ] E3)).le_opNorm (rotL t.2 v)
      have e : ‖(((rotL t.2).toContinuousLinearEquiv : E3 →L[ℝ] E3) ∘L A ∘L
        ((rotL t.2).symm.toContinuousLinearEquiv : E3 →L[ℝ] E3)) (rotL t.2 v)‖ = ‖A v‖ := by
        show ‖rotL t.2 (A ((rotL t.2).symm (rotL t.2 v)))‖ = _
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply]
      rwa [e, LinearIsometryEquiv.norm_map] at k
  have hs : ∀ ξ ξ', ‖(ℓ.moved t).B ξ - (ℓ.moved t).B ξ'‖ = ‖ℓ.B ξ - ℓ.B ξ'‖ := fun ξ ξ' => by
    rw [← hn (ℓ.B ξ - ℓ.B ξ'), e, e, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  have h0 : ∀ ξ, ‖(ℓ.moved t).B ξ‖ = ‖ℓ.B ξ‖ := fun ξ => by rw [e, hn]
  clear hn e
  unfold StdGraph.holderNorm StdGraph.holderSemi
  refine congrArg₂ (· + ·) (iSup_congr fun ξ => iSup_congr fun _ => by rw [h0]) ?_
  refine iSup_congr fun ξ => iSup_congr fun _ => iSup_congr fun ξ' => iSup_congr fun _ =>
    iSup_congr fun _ => ?_
  rw [hs, norm_moved_pos_sub]

end StdPair

/-- The motions preserve the local cone condition. -/
lemma LocalCone.move {a b : ℝ} {S : Set (E3 × E3)} (h : LocalCone a b S) (c : E3) (t : E3 × ℍ) :
    LocalCone a b (Billiard3D.move c t '' S) := by
  have e1 : ∀ x y : E3 × E3, (Billiard3D.move c t y).1 - (Billiard3D.move c t x).1 =
      rotL t.2 (y.1 - x.1) := fun x y => by
    show (c + t.1 + rotq t.2 (y.1 - c)) - (c + t.1 + rotq t.2 (x.1 - c)) = _
    rw [add_sub_add_left_eq_sub, ← rotL_apply, ← rotL_apply, ← map_sub]
    congr 1; abel
  have e2 : ∀ x : E3 × E3, (Billiard3D.move c t x).2 = rotL t.2 x.2 := fun x => rfl
  have hl : ∀ x y : E3 × E3, fl (Billiard3D.move c t x) (Billiard3D.move c t y) = fl x y := fun x y => by
    rw [fl, fl, e1, e2, e2, ← map_add, LinearIsometryEquiv.inner_map_map]
  have hm : ∀ x y : E3 × E3, fm (Billiard3D.move c t x) (Billiard3D.move c t y) = fm x y := fun x y => by
    rw [fm, fm, e1, e2, e2, ← map_sub, LinearIsometryEquiv.inner_map_map]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hl, hm]; exact h.1 x hx y hy
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hm, e1, e2, e2, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact h.2 x hx y hy

/-- (In the proof of Paper `lem:rotated` (second statement).) The moved pair is an initial-standard pair. -/
theorem Params.IsInitialPair.moved {P : Params} {ℓ : StdPair} (h : P.IsInitialPair ℓ) (t : E3 × ℍ) :
    P.IsInitialPair (ℓ.moved t) := by
  have hg := h.graph
  refine ⟨{ hg with
    dist_lt' := ?_
    holder_B := (ℓ.moved_holderNorm_B t P.γ).le.trans hg.holder_B
    cone := ?_ }, ?_⟩
  · obtain ⟨δ', h1, h2⟩ := hg.dist_lt'
    refine ⟨δ', h1, fun ξ hξ => ?_⟩
    rw [ℓ.moved_pos t]
    show ‖ℓ.center + t.1 + rotq t.2 (ℓ.pos ξ - ℓ.center) - (ℓ.center + t.1)‖ ≤ δ'
    rw [add_sub_cancel_left, norm_rotq]
    exact h2 ξ hξ
  · rw [ℓ.moved_leaf t]
    exact hg.cone.move _ _
  · obtain ⟨h1, h2, h3, h4⟩ := h.density
    exact ⟨h1, h2, fun ξ hξ ζ hζ => by rw [ℓ.norm_moved_pos_sub t]; exact h3 ξ hξ ζ hζ, h4⟩

/-- A ready initial-standard pair on the disc of radius `r`, whose points had the last collision at
times between `-(5/2) s_♭` and `-2 s_♭`, and whose centre is `σ`-regular: it is at distance at least `σ`
from `𝔖_{-1}`, on `Σ_♭`. -/
structure Table.ReadyPiece (T : Table) (P : Params) (σ r : ℝ) (ℓ : StdPair) : Prop where
  init : P.IsInitialPairOf T ℓ
  ready : T.IsReady P.toTableConst ℓ.toStdGraph
  dom : ℓ.D = Metric.ball 0 r
  back_ge : ∀ ξ ∈ ℓ.D, 2 * P.sf ≤ T.back (ℓ.phase ξ)
  back_le : ∀ ξ ∈ ℓ.D, T.back (ℓ.phase ξ) ≤ 5 / 2 * P.sf
  reg : ∀ w ∈ T.Sing P.sf (-1), σ ≤ dist (T.xf P.sf ℓ.toStdGraph 0) w

end Billiard3D
