module

public import Billiard3D.StandardPairs.BoundaryConnected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Increments of the logarithm, walks on a grid (for Paper `eq:hole-free-ind`)

First of three files (`GridWalks`, `GridLoops`, `HoleFree`) on hole-free sets. Mathlib has neither
winding numbers nor the theorem "no holes implies simply connected".

* `HasInc f γ c`: `f ∘ γ` has a continuous logarithm with increment `c`; it is additive
  (`HasInc.trans`) and unique (`HasInc.unique`);
* `gridGraph V δ`: the graph of the points of `δℤ²` in `V`, with the edges contained in `V`;
  `toPath`, `toHom`: the path along a walk and its homotopy class;
* `ZeroInc V`: the closed paths in `V` have winding number zero around the points out of `V`;
* `square_subset`: if `ZeroInc V`, at a corner of a closed walk in which `x₀ + x₁` is maximal, and
  which is visited only once, the square inside the corner is contained in `V`.
-/

@[expose] public section

open Set Filter Topology Complex

noncomputable section

namespace Billiard3D

/-! ## Increments of the logarithm along a path -/

/-- The continuous function `f ∘ γ` has a continuous logarithm, whose increment is `c`. -/
def HasInc {X : Type*} [TopologicalSpace X] (f : X → ℂ) {p q : X} (γ : Path p q) (c : ℂ) : Prop :=
  ∃ (z : ℂ) (h : Path z (z + c)), ∀ t, Complex.exp (h t) = f (γ t)

section Inc

variable {X : Type*} [TopologicalSpace X] {f : X → ℂ} {p q r : X}

lemma HasInc.trans {γ : Path p q} {γ' : Path q r} {c c' : ℂ} (h : HasInc f γ c)
    (h' : HasInc f γ' c') : HasInc f (γ.trans γ') (c + c') := by
  obtain ⟨z, g, hg⟩ := h
  obtain ⟨z', g', hg'⟩ := h'
  have e : Complex.exp (z + c) = Complex.exp z' := by
    have h1 := hg 1
    have h2 := hg' 0
    simp only [Path.target, Path.source] at h1 h2
    rw [h1, h2]
  have e' : Complex.exp (z + c - z') = 1 := by
    rw [Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
  let g'' : Path (z + c) (z + (c + c')) :=
    { toFun := fun t => g' t + (z + c - z')
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp; ring }
  refine ⟨z, g.trans g'', fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with ht
  · exact hg _
  · change Complex.exp (g' _ + (z + c - z')) = _
    rw [Complex.exp_add, e', mul_one, hg']

/-- The increment along a path in a set where `f` has a continuous logarithm. -/
lemma hasInc_of_log {S : Set X} {l : X → ℂ} (hl : ContinuousOn l S)
    (he : ∀ x ∈ S, Complex.exp (l x) = f x) (γ : Path p q) (hγ : ∀ t, γ t ∈ S) :
    HasInc f γ (l q - l p) := by
  refine ⟨l p, ⟨⟨fun t => l (γ t), ?_⟩, by simp, by simp⟩, fun t => he _ (hγ t)⟩
  exact hl.comp_continuous γ.continuous hγ

lemma HasInc.unique {γ : Path p q} {c c' : ℂ} (h : HasInc f γ c) (h' : HasInc f γ c') : c = c' := by
  obtain ⟨z, g, hg⟩ := h
  obtain ⟨z', g', hg'⟩ := h'
  have := eq_of_exp_eq_one (S := (univ : Set unitInterval)) isPreconnected_univ
    (f := fun t => g t - g' t) (by fun_prop)
    (fun t _ => by rw [Complex.exp_sub, hg, hg', ← hg', div_self (Complex.exp_ne_zero _)])
    (mem_univ 0) (mem_univ 1)
  simp only [Path.target, Path.source] at this
  linear_combination -this

lemma HasInc.map {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {φ : X → Y} (hφ : Continuous φ)
    {γ : Path p q} {c : ℂ} : HasInc f (γ.map hφ) c ↔ HasInc (f ∘ φ) γ c := Iff.rfl

end Inc

/-! ## Homotopies in convex subsets -/

variable {V : Set E2}

/-- Two paths in a convex subset of `V`, with the same endpoints, are homotopic in `V`. -/
lemma homotopic_of_convex {C : Set E2} (hC : Convex ℝ C) (hCV : C ⊆ V) {p q : V} {γ γ' : Path p q}
    (h : ∀ t, (γ t : E2) ∈ C) (h' : ∀ t, (γ' t : E2) ∈ C) : γ.Homotopic γ' :=
  ⟨{ toFun := fun x => ⟨(1 - (x.1 : ℝ)) • (γ x.2 : E2) + (x.1 : ℝ) • (γ' x.2 : E2),
        hCV (hC (h _) (h' _) (by linarith [x.1.2.2]) x.1.2.1 (by ring))⟩
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     map_zero_left := fun x => by ext1; simp
     map_one_left := fun x => by ext1; simp
     prop' := fun t x hx => by
      rcases hx with rfl | rfl <;> ext1 <;> simp [← add_smul] }⟩

/-- The segment `[p,q] ⊂ V`, as a path in `V`. -/
def segPath {p q : V} (h : segment ℝ (p : E2) q ⊆ V) : Path p q where
  toFun t := ⟨(1 - (t : ℝ)) • (p : E2) + (t : ℝ) • (q : E2),
    h ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by ext1; simp
  target' := by ext1; simp

lemma segPath_mem {p q : V} (h : segment ℝ (p : E2) q ⊆ V) (t : unitInterval) :
    (segPath h t : E2) ∈ segment ℝ (p : E2) q :=
  ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, rfl⟩

lemma segPath_mem_convex {C : Set E2} (hC : Convex ℝ C) {p q : V}
    (h : segment ℝ (p : E2) q ⊆ V) (hp : (p : E2) ∈ C) (hq : (q : E2) ∈ C) (t : unitInterval) :
    (segPath h t : E2) ∈ C := hC.segment_subset hp hq (segPath_mem h t)

/-! ## Grids -/

/-- The point `δ a` of the grid `δ ℤ²`. -/
def gp (δ : ℝ) (a : ℤ × ℤ) : E2 := !₂[δ * a.1, δ * a.2]

@[simp] lemma gp_zero (δ : ℝ) (a : ℤ × ℤ) : gp δ a 0 = δ * a.1 := rfl
@[simp] lemma gp_one (δ : ℝ) (a : ℤ × ℤ) : gp δ a 1 = δ * a.2 := rfl

/-- `a` and `b` are the endpoints of an edge of `ℤ²`. -/
def Nbr (a b : ℤ × ℤ) : Prop :=
  (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨ (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))

lemma Nbr.symm {a b : ℤ × ℤ} (h : Nbr a b) : Nbr b a := by unfold Nbr at *; omega

/-- The graph with the points of `δ ℤ² ∩ V` as vertices, and the edges contained in `V`. -/
def gridGraph (V : Set E2) (δ : ℝ) : SimpleGraph {a : ℤ × ℤ // gp δ a ∈ V} where
  Adj a b := Nbr a.1 b.1 ∧ segment ℝ (gp δ a) (gp δ b) ⊆ V
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun a h => by have := h.1; unfold Nbr at this; omega⟩

/-- A vertex as a point of `V`. -/
def vpt {δ : ℝ} (a : {a : ℤ × ℤ // gp δ a ∈ V}) : V := ⟨gp δ a, a.2⟩

/-- The path in `V` along a walk. -/
def toPath {δ : ℝ} {a b : {a : ℤ × ℤ // gp δ a ∈ V}} : (gridGraph V δ).Walk a b →
    Path (vpt a) (vpt b)
  | .nil => Path.refl _
  | .cons (v := c) h w => (segPath (p := vpt a) (q := vpt c) h.2).trans (toPath w)

/-- The homotopy class in `V` of a walk. -/
def toHom {δ : ℝ} {a b : {a : ℤ × ℤ // gp δ a ∈ V}} (w : (gridGraph V δ).Walk a b) :
    Path.Homotopic.Quotient (vpt a) (vpt b) := .mk (toPath w)

open Path.Homotopic

section Walks

variable {δ : ℝ} {a b c : {a : ℤ × ℤ // gp δ a ∈ V}}

lemma toHom_nil : toHom (.nil : (gridGraph V δ).Walk a a) = Quotient.refl _ := rfl

lemma toHom_cons (h : (gridGraph V δ).Adj a b) (w : (gridGraph V δ).Walk b c) :
    toHom (.cons h w) = (Path.Homotopic.Quotient.mk (segPath (p := vpt a) (q := vpt b) h.2)).trans (toHom w) := rfl

lemma toHom_append (w : (gridGraph V δ).Walk a b) (w' : (gridGraph V δ).Walk b c) :
    toHom (w.append w') = (toHom w).trans (toHom w') := by
  induction w with
  | nil => rw [SimpleGraph.Walk.nil_append, toHom_nil, Quotient.refl_trans]
  | cons h w ih => rw [SimpleGraph.Walk.cons_append, toHom_cons, toHom_cons, ih,
      Quotient.trans_assoc]

/-- The points of the path along a walk are on the edges. -/
lemma toPath_mem (w : (gridGraph V δ).Walk a b) (t : unitInterval) (hw : ¬ w.Nil) :
    ∃ c ∈ w.support, ∃ c' ∈ w.support, (gridGraph V δ).Adj c c' ∧
      (toPath w t : E2) ∈ segment ℝ (gp δ c) (gp δ c') := by
  induction w generalizing t with
  | nil => simp at hw
  | @cons a c b h w ih =>
    have hc : c ∈ (SimpleGraph.Walk.cons h w).support :=
      List.mem_cons_of_mem _ w.start_mem_support
    rw [toPath, Path.trans_apply]
    split_ifs with ht
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, c, hc, h, segPath_mem (p := vpt a) (q := vpt c) _ _⟩
    · by_cases hn : w.Nil
      · cases w with
        | nil => exact ⟨a, SimpleGraph.Walk.start_mem_support _, c, hc, h, right_mem_segment ℝ _ _⟩
        | cons => simp at hn
      · obtain ⟨d, hd, d', hd', h1, h2⟩ := ih ⟨2 * (t : ℝ) - 1, _⟩ hn
        exact ⟨d, List.mem_cons_of_mem _ hd, d', List.mem_cons_of_mem _ hd', h1, h2⟩

/-- A non trivial walk has a last edge. -/
lemma exists_snoc (w : (gridGraph V δ).Walk a b) (hw : ¬ w.Nil) :
    ∃ (c : _) (m : (gridGraph V δ).Walk a c) (h : (gridGraph V δ).Adj c b),
      w = m.append (.cons h .nil) := by
  induction w with
  | nil => simp at hw
  | @cons a c b h w ih =>
    by_cases hn : w.Nil
    · cases w with
      | nil => exact ⟨a, .nil, h, rfl⟩
      | cons => simp at hn
    · obtain ⟨d, m, h1, h2⟩ := ih hn
      exact ⟨d, .cons h m, h1, by rw [h2]; rfl⟩

end Walks

/-! ## Corners -/

/-- All the closed paths in `V` have winding number zero around the points out of `V`. -/
def ZeroInc (V : Set E2) : Prop := ∀ (p : V) (σ : Path p p), ∀ k ∉ V,
  HasInc (fun y : V => toC y - toC k) σ 0

lemma mem_segment_grid {δ : ℝ} {c c' : ℤ × ℤ} (h : Nbr c c') {y : E2}
    (hy : y ∈ segment ℝ (gp δ c) (gp δ c')) :
    (y 1 = δ * c.2 ∧ c.2 = c'.2 ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ((c'.1 = c.1 + 1 ∧ y 0 = δ * (c.1 + θ)) ∨
        (c.1 = c'.1 + 1 ∧ y 0 = δ * (c.1 - θ)))) ∨
    (y 0 = δ * c.1 ∧ c.1 = c'.1 ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ((c'.2 = c.2 + 1 ∧ y 1 = δ * (c.2 + θ)) ∨
        (c.2 = c'.2 + 1 ∧ y 1 = δ * (c.2 - θ)))) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  have hs' : s = 1 - t := by linarith
  subst hs'
  simp only [PiLp.add_apply, PiLp.smul_apply, gp_zero, gp_one, smul_eq_mul]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by rw [h1]; ring, h1, t, ht, by linarith, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl ⟨h2, by rw [h2]; push_cast; ring⟩
    · exact Or.inr ⟨h2, by rw [h2]; push_cast; ring⟩
  · right
    refine ⟨by rw [h1]; ring, h1, t, ht, by linarith, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl ⟨h2, by rw [h2]; push_cast; ring⟩
    · exact Or.inr ⟨h2, by rw [h2]; push_cast; ring⟩

/-- An edge that does not contain the vertex `u`, with `x₀ + x₁ ≤ u₀ + u₁` at both endpoints, does
not meet the half line from `k` through `δ u`, for `k` in the square with upper right corner
`δ u`, unless it contains `k`. -/
lemma edge_avoids {δ : ℝ} (hδ : 0 < δ) {c c' u : ℤ × ℤ} (h : Nbr c c') (hc : c ≠ u) (hc' : c' ≠ u)
    (hs : c.1 + c.2 ≤ u.1 + u.2) (hs' : c'.1 + c'.2 ≤ u.1 + u.2) {k y : E2}
    (hk0 : δ * (u.1 - 1) ≤ k 0) (hk0' : k 0 < δ * u.1) (hk1 : δ * (u.2 - 1) ≤ k 1)
    (hk1' : k 1 < δ * u.2) (hy : y ∈ segment ℝ (gp δ c) (gp δ c')) (hyk : y ≠ k) {s : ℝ}
    (hs0 : 0 ≤ s) (h0 : y 0 = k 0 + s * (δ * u.1 - k 0)) (h1 : y 1 = k 1 + s * (δ * u.2 - k 1)) :
    False := by
  have hsR : (c.1 : ℝ) + c.2 ≤ u.1 + u.2 := by exact_mod_cast hs
  have hsR' : (c'.1 : ℝ) + c'.2 ≤ u.1 + u.2 := by exact_mod_cast hs'
  have hspos : 0 < s := by
    rcases hs0.eq_or_lt with rfl | h
    · exact absurd (by ext i; fin_cases i <;> simp [h0, h1]) hyk
    · exact h
  have hsum : y 0 + y 1 ≤ δ * (u.1 + u.2) := by
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
    simp only [PiLp.add_apply, PiLp.smul_apply, gp_zero, gp_one, smul_eq_mul]
    have : p * (δ * c.1) + q * (δ * c'.1) + (p * (δ * c.2) + q * (δ * c'.2)) =
      δ * (p * (c.1 + c.2) + q * (c'.1 + c'.2)) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    have e : p * ((u.1 : ℝ) + u.2) + q * (u.1 + u.2) = u.1 + u.2 := by rw [← add_mul, hpq, one_mul]
    linarith [mul_le_mul_of_nonneg_left hsR hp, mul_le_mul_of_nonneg_left hsR' hq]
  have hs1 : s ≤ 1 := by
    by_contra! hlt
    nlinarith
  rcases hs1.eq_or_lt with rfl | hs1
  · have e0 : y 0 = δ * u.1 := by rw [h0]; ring
    have e1 : y 1 = δ * u.2 := by rw [h1]; ring
    rcases mem_segment_grid h hy with ⟨a1, a2, θ, a3, a4, a5⟩ | ⟨a1, a2, θ, a3, a4, a5⟩
    · have b1 : u.2 = c.2 := by
        have := mul_left_cancel₀ hδ.ne' (e1.symm.trans a1); exact_mod_cast this
      rcases a5 with ⟨a5, a6⟩ | ⟨a5, a6⟩
      · have b2 := mul_left_cancel₀ hδ.ne' (e0.symm.trans a6)
        have b3 : c.1 ≤ u.1 := by exact_mod_cast (by linarith : (c.1 : ℝ) ≤ u.1)
        have b4 : u.1 ≤ c.1 + 1 := by exact_mod_cast (by linarith : (u.1 : ℝ) ≤ c.1 + 1)
        rcases (by omega : u.1 = c.1 ∨ u.1 = c.1 + 1) with b | b
        · exact hc (Prod.ext b.symm b1.symm)
        · exact hc' (Prod.ext (by omega) (by omega))
      · have b2 := mul_left_cancel₀ hδ.ne' (e0.symm.trans a6)
        have b3 : u.1 ≤ c.1 := by exact_mod_cast (by linarith : (u.1 : ℝ) ≤ c.1)
        have b4 : c.1 ≤ u.1 + 1 := by exact_mod_cast (by linarith : (c.1 : ℝ) ≤ u.1 + 1)
        rcases (by omega : u.1 = c.1 ∨ c.1 = u.1 + 1) with b | b
        · exact hc (Prod.ext b.symm b1.symm)
        · exact hc' (Prod.ext (by omega) (by omega))
    · have b1 : u.1 = c.1 := by
        have := mul_left_cancel₀ hδ.ne' (e0.symm.trans a1); exact_mod_cast this
      rcases a5 with ⟨a5, a6⟩ | ⟨a5, a6⟩
      · have b2 := mul_left_cancel₀ hδ.ne' (e1.symm.trans a6)
        have b3 : c.2 ≤ u.2 := by exact_mod_cast (by linarith : (c.2 : ℝ) ≤ u.2)
        have b4 : u.2 ≤ c.2 + 1 := by exact_mod_cast (by linarith : (u.2 : ℝ) ≤ c.2 + 1)
        rcases (by omega : u.2 = c.2 ∨ u.2 = c.2 + 1) with b | b
        · exact hc (Prod.ext b1.symm b.symm)
        · exact hc' (Prod.ext (by omega) (by omega))
      · have b2 := mul_left_cancel₀ hδ.ne' (e1.symm.trans a6)
        have b3 : u.2 ≤ c.2 := by exact_mod_cast (by linarith : (u.2 : ℝ) ≤ c.2)
        have b4 : c.2 ≤ u.2 + 1 := by exact_mod_cast (by linarith : (c.2 : ℝ) ≤ u.2 + 1)
        rcases (by omega : u.2 = c.2 ∨ c.2 = u.2 + 1) with b | b
        · exact hc (Prod.ext b1.symm b.symm)
        · exact hc' (Prod.ext (by omega) (by omega))
  · -- the point is in the interior of the square
    have i0 : δ * (u.1 - 1) < y 0 := by rw [h0]; nlinarith [mul_pos hspos (sub_pos.2 hk0')]
    have i0' : y 0 < δ * u.1 := by rw [h0]; nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 hk0')]
    have i1 : δ * (u.2 - 1) < y 1 := by rw [h1]; nlinarith [mul_pos hspos (sub_pos.2 hk1')]
    have i1' : y 1 < δ * u.2 := by rw [h1]; nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 hk1')]
    rcases mem_segment_grid h hy with ⟨a1, -⟩ | ⟨a1, -⟩
    · rw [a1] at i1 i1'
      have j1 := lt_of_mul_lt_mul_left i1 hδ.le
      have j2 := lt_of_mul_lt_mul_left i1' hδ.le
      have j1' : u.2 - 1 < c.2 := by exact_mod_cast j1
      have j2' : c.2 < u.2 := by exact_mod_cast j2
      omega
    · rw [a1] at i0 i0'
      have j1 := lt_of_mul_lt_mul_left i0 hδ.le
      have j2 := lt_of_mul_lt_mul_left i0' hδ.le
      have j1' : u.1 - 1 < c.1 := by exact_mod_cast j1
      have j2' : c.1 < u.1 := by exact_mod_cast j2
      omega

/-- The difference of the two branches of the logarithm. -/
lemma log_sub_log_neg_of_pos {w : ℂ} (h : 0 < w.im) :
    Complex.log w - Complex.log (-w) = Real.pi * I := by
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast; ring

lemma log_sub_log_neg_of_neg {w : ℂ} (h : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(Real.pi * I) := by
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast; ring

/-- Let `m` be a walk that does not contain `u`, between two different neighbours `a`, `b` of `u`,
such that `x₀ + x₁ ≤ u₀ + u₁` at each vertex. If the closed paths in `V` have winding number zero
around the points out of `V`, then `V` contains the square with upper right corner `u`. -/
lemma square_subset {δ : ℝ} (hδ : 0 < δ) (hV : ZeroInc V) {u a b : {a : ℤ × ℤ // gp δ a ∈ V}}
    (ha : (gridGraph V δ).Adj u a) (hb : (gridGraph V δ).Adj b u) (m : (gridGraph V δ).Walk a b)
    (hab : a ≠ b) (hu : u ∉ m.support) (hs : ∀ c ∈ m.support, c.1.1 + c.1.2 ≤ u.1.1 + u.1.2)
    {k : E2} (hk0 : δ * (u.1.1 - 1) ≤ k 0) (hk0' : k 0 ≤ δ * u.1.1) (hk1 : δ * (u.1.2 - 1) ≤ k 1)
    (hk1' : k 1 ≤ δ * u.1.2) : k ∈ V := by
  by_contra hk
  -- the neighbours
  have hsa := hs a m.start_mem_support
  have hsb := hs b m.end_mem_support
  have hna := ha.1
  have hnb := hb.1
  have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hcases : ((a.1.1 = u.1.1 ∧ a.1.2 = u.1.2 - 1) ∧ (b.1.1 = u.1.1 - 1 ∧ b.1.2 = u.1.2)) ∨
      ((b.1.1 = u.1.1 ∧ b.1.2 = u.1.2 - 1) ∧ (a.1.1 = u.1.1 - 1 ∧ a.1.2 = u.1.2)) := by
    have : ¬ (a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) := fun h => hne (Prod.ext h.1 h.2)
    unfold Nbr at hna hnb
    omega
  -- both edges at `u` are in `V`
  have hD : segment ℝ (gp δ u) (gp δ (u.1.1, u.1.2 - 1)) ⊆ V := by
    rcases hcases with ⟨h, -⟩ | ⟨h, -⟩
    · have : a.1 = (u.1.1, u.1.2 - 1) := Prod.ext h.1 h.2
      rw [← this]; exact ha.2
    · have : b.1 = (u.1.1, u.1.2 - 1) := Prod.ext h.1 h.2
      rw [← this, segment_symm]; exact hb.2
  have hL : segment ℝ (gp δ u) (gp δ (u.1.1 - 1, u.1.2)) ⊆ V := by
    rcases hcases with ⟨-, h⟩ | ⟨-, h⟩
    · have : b.1 = (u.1.1 - 1, u.1.2) := Prod.ext h.1 h.2
      rw [← this, segment_symm]; exact hb.2
    · have : a.1 = (u.1.1 - 1, u.1.2) := Prod.ext h.1 h.2
      rw [← this]; exact ha.2
  have hk0'' : k 0 < δ * u.1.1 := by
    refine lt_of_le_of_ne hk0' fun h => hk (hD ?_)
    refine ⟨1 - (u.1.2 - k 1 / δ), u.1.2 - k 1 / δ, ?_, ?_, by ring, ?_⟩
    · have : (u.1.2 - 1 : ℝ) ≤ k 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
    · have : k 1 / δ ≤ u.1.2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    · ext i; fin_cases i
      · simp [h]; ring
      · simp; field_simp; ring
  have hk1'' : k 1 < δ * u.1.2 := by
    refine lt_of_le_of_ne hk1' fun h => hk (hL ?_)
    refine ⟨1 - (u.1.1 - k 0 / δ), u.1.1 - k 0 / δ, ?_, ?_, by ring, ?_⟩
    · have : (u.1.1 - 1 : ℝ) ≤ k 0 / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
    · have : k 0 / δ ≤ u.1.1 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    · ext i; fin_cases i
      · simp; field_simp; ring
      · simp [h]; ring
  set v := toC (gp δ u) - toC k with hv
  have hvre : v.re = δ * u.1.1 - k 0 := rfl
  have hvim : v.im = δ * u.1.2 - k 1 := rfl
  have hv0 : v ≠ 0 := fun h => by rw [h] at hvre; simp at hvre; linarith
  set W : V → ℂ := fun y => (toC y - toC k) / v with hW
  have hWc : Continuous W := by
    have := continuous_toC
    fun_prop
  have hWv : ∀ y : V, toC y - toC k = W y * v := fun y => (div_mul_cancel₀ _ hv0).symm
  have hW0 : ∀ y : V, W y ≠ 0 := fun y h => by
    have := hWv y
    rw [h, zero_mul] at this
    exact hk (toC_injective (sub_eq_zero.1 this) ▸ y.2)
  -- the sign of the imaginary part of `W`
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.2 hv0
  have hWim : ∀ y : V, (W y).im = (((y : E2) 1 - k 1) * (δ * u.1.1 - k 0) -
      ((y : E2) 0 - k 0) * (δ * u.1.2 - k 1)) / Complex.normSq v := by
    intro y
    simp only [hW, Complex.div_im, hvre, hvim]
    change ((y : E2) 1 - k 1) * _ / _ - ((y : E2) 0 - k 0) * _ / _ = _
    ring
  have hWu : W (vpt u) = 1 := div_self hv0
  -- the logarithm on the two edges at `u`
  have hl1 : ∀ y : V, W y ∈ slitPlane →
      Complex.exp (Complex.log (W y) + Complex.log v) = toC y - toC k := fun y _ => by
    rw [Complex.exp_add, Complex.exp_log (hW0 y), Complex.exp_log hv0, hWv]
  have hl2 : ∀ y : V, -W y ∈ slitPlane →
      Complex.exp (Complex.log (-W y) + Complex.log (-v)) = toC y - toC k := fun y _ => by
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 (hW0 y)),
      Complex.exp_log (neg_ne_zero.2 hv0), neg_mul_neg, hWv]
  have hcl1 : ContinuousOn (fun y => Complex.log (W y) + Complex.log v) {y | W y ∈ slitPlane} :=
    (hWc.continuousOn.clog fun y hy => hy).add continuousOn_const
  have hcl2 : ContinuousOn (fun y => Complex.log (-W y) + Complex.log (-v))
      {y | -W y ∈ slitPlane} :=
    (hWc.neg.continuousOn.clog fun y hy => hy).add continuousOn_const
  have hedge : ∀ c : {a : ℤ × ℤ // gp δ a ∈ V},
      (c.1.1 = u.1.1 ∧ c.1.2 = u.1.2 - 1) ∨ (c.1.1 = u.1.1 - 1 ∧ c.1.2 = u.1.2) →
      ∀ y : V, (y : E2) ∈ segment ℝ (gp δ u) (gp δ c) → W y ∈ slitPlane := by
    rintro c hc y ⟨s, t, hs, ht, hst, hy⟩
    have hs' : s = 1 - t := by linarith
    have y0 : (y : E2) 0 = s * (δ * u.1.1) + t * (δ * c.1.1) := by rw [← hy]; simp
    have y1 : (y : E2) 1 = s * (δ * u.1.2) + t * (δ * c.1.2) := by rw [← hy]; simp
    rcases ht.eq_or_lt with rfl | ht
    · have : y = vpt u := by
        ext1; rw [← hy, hs']; simp [vpt]
      rw [this, hWu]; exact Complex.one_mem_slitPlane
    · right
      rw [hWim]
      refine div_ne_zero ?_ hn.ne'
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [y0, y1, h1, h2, hs']; push_cast
        have := mul_pos (mul_pos ht hδ) (sub_pos.2 hk0'')
        intro h0; nlinarith
      · rw [y0, y1, h1, h2, hs']; push_cast
        have := mul_pos (mul_pos ht hδ) (sub_pos.2 hk1'')
        intro h0; nlinarith
  have hca : (a.1.1 = u.1.1 ∧ a.1.2 = u.1.2 - 1) ∨ (a.1.1 = u.1.1 - 1 ∧ a.1.2 = u.1.2) := by
    rcases hcases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have hcb : (b.1.1 = u.1.1 ∧ b.1.2 = u.1.2 - 1) ∨ (b.1.1 = u.1.1 - 1 ∧ b.1.2 = u.1.2) := by
    rcases hcases with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have hmn : ¬ m.Nil := fun h => hab h.eq
  have hmid : ∀ t, -W (toPath m t) ∈ slitPlane := by
    intro t
    obtain ⟨c, hc, c', hc', h1, h2⟩ := toPath_mem m t hmn
    set y := toPath m t
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨hre, him⟩ := Complex.le_def.1 hle
    simp only [Complex.neg_re, Complex.zero_re, Complex.neg_im, Complex.zero_im] at hre him
    have hWy : W y = ((W y).re : ℂ) := Complex.ext rfl (by simp; linarith)
    have key := hWv y
    rw [hWy] at key
    have k0 := congrArg Complex.re key
    have k1 := congrArg Complex.im key
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hvre, hvim] at k0 k1
    have k0' : (y : E2) 0 - k 0 = (W y).re * (δ * u.1.1 - k 0) := k0
    have k1' : (y : E2) 1 - k 1 = (W y).re * (δ * u.1.2 - k 1) := k1
    exact edge_avoids hδ h1.1 (fun h => hu ((Subtype.ext h : c = u) ▸ hc))
      (fun h => hu ((Subtype.ext h : c' = u) ▸ hc'))
      (hs c hc) (hs c' hc') hk0 hk0'' hk1 hk1'' h2 (fun h => hk (h ▸ y.2))
      (s := (W y).re) (by linarith) (by linarith) (by linarith)
  have i1 := hasInc_of_log hcl1 (fun y hy => hl1 y hy) (segPath (p := vpt u) (q := vpt a) ha.2)
    fun t => hedge a hca _ (segPath_mem (p := vpt u) (q := vpt a) _ t)
  have i2 := hasInc_of_log hcl2 (fun y hy => hl2 y hy) (toPath m) hmid
  have i3 := hasInc_of_log hcl1 (fun y hy => hl1 y hy) (segPath (p := vpt b) (q := vpt u) hb.2)
    fun t => hedge b hcb _ (by
      rw [segment_symm]; exact segPath_mem (p := vpt b) (q := vpt u) _ t)
  have key := (i1.trans (i2.trans i3)).unique (hV _ _ k hk)
  have hsign : ∀ c : {a : ℤ × ℤ // gp δ a ∈ V},
      ((c.1.1 = u.1.1 ∧ c.1.2 = u.1.2 - 1) → (W (vpt c)).im < 0) ∧
      ((c.1.1 = u.1.1 - 1 ∧ c.1.2 = u.1.2) → 0 < (W (vpt c)).im) := by
    intro c
    rw [hWim]
    change (_ → (((δ * c.1.2 : ℝ) - k 1) * _ - ((δ * c.1.1 : ℝ) - k 0) * _) / _ < 0) ∧
      (_ → 0 < (((δ * c.1.2 : ℝ) - k 1) * _ - ((δ * c.1.1 : ℝ) - k 0) * _) / _)
    constructor <;> rintro ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast
    · refine div_neg_of_neg_of_pos ?_ hn
      nlinarith [mul_pos hδ (sub_pos.2 hk0'')]
    · refine div_pos ?_ hn
      nlinarith [mul_pos hδ (sub_pos.2 hk1'')]
  have hπ : (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := log_sub_log_neg_of_neg ((hsign a).1 h1)
    have e2 := log_sub_log_neg_of_pos ((hsign b).2 h2)
    exact hπ (by linear_combination (-1 / 2 : ℂ) * key + e1 / 2 - e2 / 2)
  · have e1 := log_sub_log_neg_of_neg ((hsign b).1 h1)
    have e2 := log_sub_log_neg_of_pos ((hsign a).2 h2)
    exact hπ (by linear_combination (1 / 2 : ℂ) * key + e1 / 2 - e2 / 2)

end Billiard3D

end
