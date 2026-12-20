module

public import Billiard3D.StandardPairs.GridWalks
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Topology.Subpath

/-!
# No holes implies simply connected (for Paper `eq:hole-free-ind`)

`homotopic_refl_of_zeroInc`: if `V ⊂ ℝ²` is open and the closed paths in `V` have winding number
zero around the points out of `V`, then they are null-homotopic in `V`.

Proof. (i) A closed walk on a grid contained in `V` is null-homotopic (`toHom_closed`), by induction
on its length and on the sum of the coordinates of its vertices: take a vertex `u` with the largest
`x₀ + x₁`; if `u` is visited twice, the walk splits in two shorter ones; if not, either the walk goes
back on the same edge, or it turns and, by `square_subset`, it can be pushed across a square.
(ii) A closed path is homotopic to a closed walk on a fine grid (`exists_walk_of_path`).
-/

@[expose] public section

open Set Filter Topology Complex

noncomputable section

namespace Billiard3D

variable {V : Set E2}

/-! ## Closed walks are null-homotopic -/

lemma convex_box (p q r s : ℝ) : Convex ℝ {y : E2 | (p ≤ y 0 ∧ y 0 ≤ q) ∧ r ≤ y 1 ∧ y 1 ≤ s} := by
  have h0 := (convex_Icc p q).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    E2 →L[ℝ] ℝ).toLinearMap
  have h1 := (convex_Icc r s).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    E2 →L[ℝ] ℝ).toLinearMap
  exact h0.inter h1

/-- Two classes of paths in a convex subset of `V`. -/
lemma mk_eq_of_convex {C : Set E2} (hC : Convex ℝ C) (hCV : C ⊆ V) {p q : V} {γ γ' : Path p q}
    (h : ∀ t, (γ t : E2) ∈ C) (h' : ∀ t, (γ' t : E2) ∈ C) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk γ' :=
  Path.Homotopic.Quotient.eq.2 (homotopic_of_convex hC hCV h h')

lemma trans_mem {C : Set E2} {p q r : V} {γ : Path p q} {γ' : Path q r}
    (h : ∀ t, (γ t : E2) ∈ C) (h' : ∀ t, (γ' t : E2) ∈ C) (t : unitInterval) :
    ((γ.trans γ') t : E2) ∈ C := by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- The weight that decreases when a corner is pushed across a square. -/
def wt {δ : ℝ} (A B : ℤ) (c : {a : ℤ × ℤ // gp δ a ∈ V}) : ℕ :=
  (c.1.1 - A).toNat + (c.1.2 - B).toNat

open Path.Homotopic in
lemma toHom_closed {δ : ℝ} (hδ : 0 < δ) (hV : ZeroInc V) (A B : ℤ) : ∀ (n m : ℕ)
    (v : {a : ℤ × ℤ // gp δ a ∈ V}) (w : (gridGraph V δ).Walk v v), w.length ≤ n →
    (w.support.tail.map (wt A B)).sum ≤ m → (∀ c ∈ w.support, A ≤ c.1.1 ∧ B ≤ c.1.2) →
    toHom w = Quotient.refl _ := by
  classical
  intro n
  induction n with
  | zero =>
    intro m v w hw _ _
    cases w with
    | nil => rfl
    | cons => simp at hw
  | succ n ih =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro v w hlen hwt hbox
  -- it suffices to consider the walks that start from a vertex with the largest `x₀ + x₁`
  have key : ∀ (u : {a : ℤ × ℤ // gp δ a ∈ V}) (w : (gridGraph V δ).Walk u u),
      w.length ≤ n + 1 → (w.support.tail.map (wt A B)).sum ≤ m →
      (∀ c ∈ w.support, A ≤ c.1.1 ∧ B ≤ c.1.2) →
      (∀ c ∈ w.support, c.1.1 + c.1.2 ≤ u.1.1 + u.1.2) → toHom w = Quotient.refl _ := by
    clear hlen hwt hbox w v
    intro u w hlen hwt hbox hmax
    cases w with
    | nil => rfl
    | @cons _ a _ ha p =>
    have hpn : ¬ p.Nil := fun h => ha.ne h.eq.symm
    obtain ⟨b, mid, hb, rfl⟩ := exists_snoc p hpn
    have hsupp : ∀ c ∈ mid.support,
        c ∈ (SimpleGraph.Walk.cons ha (mid.append (.cons hb .nil))).support := fun c hc => by
      simp [SimpleGraph.Walk.support_append, hc]
    have hlen' : mid.length + 2 ≤ n + 1 := by simpa using hlen
    rw [toHom_cons, toHom_append, toHom_cons, toHom_nil, Quotient.trans_refl]
    by_cases hab : a = b
    · subst hab
      rw [ih _ _ mid (by omega) le_rfl fun c hc => hbox c (hsupp c hc), Quotient.refl_trans,
        ← Quotient.mk_trans, ← Quotient.mk_refl]
      exact mk_eq_of_convex (convex_segment _ _) ha.2
        (trans_mem (segPath_mem (p := vpt u) (q := vpt a) _) (segPath_mem_convex
          (p := vpt a) (q := vpt u) (convex_segment _ _) _ (right_mem_segment ℝ _ _)
            (left_mem_segment ℝ _ _)))
        fun t => left_mem_segment ℝ _ _
    by_cases hu : u ∈ mid.support
    · have e := mid.take_spec hu
      have h1 := ih _ _ (.cons ha (mid.takeUntil u hu)) (by
          have := mid.length_takeUntil_le_length hu
          simp only [SimpleGraph.Walk.length_cons]; omega) le_rfl (fun c hc => by
          rcases List.mem_cons.1 (by simpa using hc) with rfl | hc
          · exact hbox _ (SimpleGraph.Walk.start_mem_support _)
          · exact hbox c (hsupp c (mid.support_takeUntil_subset_support hu hc)))
      have h2 := ih _ _ ((mid.dropUntil u hu).append (.cons hb .nil)) (by
          have := mid.length_dropUntil_le_length hu
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil]; omega) le_rfl (fun c hc => by
          rw [SimpleGraph.Walk.support_append] at hc
          rcases List.mem_append.1 hc with hc | hc
          · exact hbox c (hsupp c (mid.support_dropUntil_subset_support hu hc))
          · have : c = u := by simpa using hc
            subst this
            exact hbox _ (SimpleGraph.Walk.start_mem_support _))
      rw [toHom_cons] at h1
      rw [toHom_append, toHom_cons, toHom_nil, Quotient.trans_refl] at h2
      rw [← e, toHom_append, Quotient.trans_assoc, h2, Quotient.trans_refl, h1]
    -- push the corner `u` across the square
    have hQ : {y : E2 | (δ * (u.1.1 - 1) ≤ y 0 ∧ y 0 ≤ δ * u.1.1) ∧
        δ * (u.1.2 - 1) ≤ y 1 ∧ y 1 ≤ δ * u.1.2} ⊆ V := fun y hy =>
      square_subset hδ hV ha hb mid hab hu (fun c hc => hmax c (hsupp c hc)) hy.1.1 hy.1.2
        hy.2.1 hy.2.2
    set Q := {y : E2 | (δ * (u.1.1 - 1) ≤ y 0 ∧ y 0 ≤ δ * u.1.1) ∧
        δ * (u.1.2 - 1) ≤ y 1 ∧ y 1 ≤ δ * u.1.2} with hQdef
    have hQc : Convex ℝ Q := convex_box _ _ _ _
    have hgpQ : ∀ c : ℤ × ℤ, (c.1 = u.1.1 ∨ c.1 = u.1.1 - 1) → (c.2 = u.1.2 ∨ c.2 = u.1.2 - 1) →
        gp δ c ∈ Q := by
      rintro c (h1 | h1) (h2 | h2) <;>
        simp only [hQdef, mem_ofPred_eq, gp_zero, gp_one, h1, h2] <;> push_cast <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    have hna := ha.1
    have hnb := hb.1
    have hsa := hmax a (hsupp a mid.start_mem_support)
    have hsb := hmax b (hsupp b mid.end_mem_support)
    have hne : ¬ (a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) := fun h =>
      hab (Subtype.ext (Prod.ext h.1 h.2))
    have hba := hbox a (hsupp a mid.start_mem_support)
    have hbb := hbox b (hsupp b mid.end_mem_support)
    let d : {a : ℤ × ℤ // gp δ a ∈ V} :=
      ⟨(u.1.1 - 1, u.1.2 - 1), hQ (hgpQ _ (Or.inr rfl) (Or.inr rfl))⟩
    have hdQ : gp δ d ∈ Q := hgpQ _ (Or.inr rfl) (Or.inr rfl)
    have huQ : gp δ u ∈ Q := hgpQ _ (Or.inl rfl) (Or.inl rfl)
    have haQ : gp δ a ∈ Q := hgpQ _ (by unfold Nbr at hna; omega) (by unfold Nbr at hna; omega)
    have hbQ : gp δ b ∈ Q := hgpQ _ (by unfold Nbr at hnb; omega) (by unfold Nbr at hnb; omega)
    have hda : (gridGraph V δ).Adj d a :=
      ⟨by unfold Nbr at *; simp only [d]; omega, (hQc.segment_subset hdQ haQ).trans hQ⟩
    have hbd : (gridGraph V δ).Adj b d :=
      ⟨by unfold Nbr at *; simp only [d]; omega, (hQc.segment_subset hbQ hdQ).trans hQ⟩
    have hlt : ((SimpleGraph.Walk.cons hda (mid.append (.cons hbd .nil))).support.tail.map
        (wt A B)).sum < m := by
      have h1 : ((SimpleGraph.Walk.cons ha (mid.append (.cons hb .nil))).support.tail.map
        (wt A B)).sum = (mid.support.map (wt A B)).sum + wt A B u := by
          simp [SimpleGraph.Walk.support_append]
      have h2 : ((SimpleGraph.Walk.cons hda (mid.append (.cons hbd .nil))).support.tail.map
        (wt A B)).sum = (mid.support.map (wt A B)).sum + wt A B d := by
          simp [SimpleGraph.Walk.support_append]
      have h3 : wt A B d < wt A B u := by
        unfold Nbr at hna hnb
        simp only [wt, d]
        omega
      omega
    have h1 := ihm _ hlt _ (.cons hda (mid.append (.cons hbd .nil))) (by simpa using hlen) le_rfl
      (fun c hc => by
        have : c = d ∨ c ∈ mid.support := by
          simpa [SimpleGraph.Walk.support_append, or_comm, or_assoc] using hc
        rcases this with rfl | hc
        · unfold Nbr at hna hnb
          simp only [d]; omega
        · exact hbox c (hsupp c hc))
    rw [toHom_cons, toHom_append, toHom_cons, toHom_nil, Quotient.trans_refl] at h1
    have hud : segment ℝ (gp δ u) (gp δ d) ⊆ V := (hQc.segment_subset huQ hdQ).trans hQ
    have hdu : segment ℝ (gp δ d) (gp δ u) ⊆ V := (hQc.segment_subset hdQ huQ).trans hQ
    have e1 : Path.Homotopic.Quotient.mk (segPath (p := vpt u) (q := vpt a) ha.2) =
        (Path.Homotopic.Quotient.mk (segPath (p := vpt u) (q := vpt d) hud)).trans
          (Path.Homotopic.Quotient.mk (segPath (p := vpt d) (q := vpt a) hda.2)) := by
      rw [← Quotient.mk_trans]
      exact mk_eq_of_convex hQc hQ (segPath_mem_convex hQc _ huQ haQ)
        (trans_mem (segPath_mem_convex hQc _ huQ hdQ) (segPath_mem_convex hQc _ hdQ haQ))
    have e2 : Path.Homotopic.Quotient.mk (segPath (p := vpt b) (q := vpt u) hb.2) =
        (Path.Homotopic.Quotient.mk (segPath (p := vpt b) (q := vpt d) hbd.2)).trans
          (Path.Homotopic.Quotient.mk (segPath (p := vpt d) (q := vpt u) hdu)) := by
      rw [← Quotient.mk_trans]
      exact mk_eq_of_convex hQc hQ (segPath_mem_convex hQc _ hbQ huQ)
        (trans_mem (segPath_mem_convex hQc _ hbQ hdQ) (segPath_mem_convex hQc _ hdQ huQ))
    have e3 : (Path.Homotopic.Quotient.mk (segPath (p := vpt u) (q := vpt d) hud)).trans
          (Path.Homotopic.Quotient.mk (segPath (p := vpt d) (q := vpt u) hdu)) = Quotient.refl _ := by
      rw [← Quotient.mk_trans, ← Quotient.mk_refl]
      exact mk_eq_of_convex hQc hQ (trans_mem (segPath_mem_convex hQc _ huQ hdQ)
        (segPath_mem_convex hQc _ hdQ huQ)) fun t => huQ
    rw [e1, e2, ← e3]
    simp only [← Quotient.trans_assoc] at h1 ⊢
    congr 1
    simp only [Quotient.trans_assoc] at h1 ⊢
    rw [h1, Quotient.trans_refl]
  obtain ⟨u, hu, hmax⟩ := w.support.toFinset.exists_max_image (fun c => c.1.1 + c.1.2)
    ⟨v, by simp⟩
  rw [List.mem_toFinset] at hu
  have h1 := key u (w.rotate u hu) (by simpa using hlen)
    ((((w.support_rotate u hu).perm.map _).sum_eq).le.trans hwt)
    (fun c hc => hbox c ((w.mem_support_rotate_iff u hu).1 hc))
    (fun c hc => hmax c (by simpa using (w.mem_support_rotate_iff u hu).1 hc))
  rw [SimpleGraph.Walk.rotate, toHom_append] at h1
  have e := w.take_spec hu
  rw [← e, toHom_append]
  set T := toHom (w.takeUntil u hu)
  set D := toHom (w.dropUntil u hu)
  calc T.trans D = (T.trans D).trans (T.trans T.symm) := by
        rw [Quotient.trans_symm, Quotient.trans_refl]
    _ = T.trans ((D.trans T).trans T.symm) := by simp only [Quotient.trans_assoc]
    _ = Quotient.refl _ := by rw [h1, Quotient.refl_trans, Quotient.trans_symm]

/-! ## Loops are homotopic to closed walks -/

open Path.Homotopic

lemma exists_walk_step {δ : ℝ} {C : Set E2} (hC : Convex ℝ C) (hCV : C ⊆ V)
    {a b : {a : ℤ × ℤ // gp δ a ∈ V}} (h : a.1 = b.1 ∨ Nbr a.1 b.1) (ha : gp δ a ∈ C)
    (hb : gp δ b ∈ C) : ∃ w : (gridGraph V δ).Walk a b, ∀ γ : Path (vpt a) (vpt b),
      (∀ t, (γ t : E2) ∈ C) → Path.Homotopic.Quotient.mk γ = toHom w := by
  rcases h with h | h
  · obtain rfl : a = b := Subtype.ext h
    exact ⟨.nil, fun γ hγ => mk_eq_of_convex (γ' := Path.refl _) hC hCV hγ fun _ => ha⟩
  · have hab : (gridGraph V δ).Adj a b := ⟨h, (hC.segment_subset ha hb).trans hCV⟩
    refine ⟨.cons hab .nil, fun γ hγ => ?_⟩
    rw [toHom_cons, toHom_nil, Quotient.trans_refl]
    exact mk_eq_of_convex hC hCV hγ (segPath_mem_convex hC _ ha hb)

lemma exists_walk_diag {δ : ℝ} {C : Set E2} (hC : Convex ℝ C) (hCV : C ⊆ V)
    {a b : {a : ℤ × ℤ // gp δ a ∈ V}} (h1 : |a.1.1 - b.1.1| ≤ 1) (h2 : |a.1.2 - b.1.2| ≤ 1)
    (ha : gp δ a ∈ C) (hb : gp δ b ∈ C) (hab : gp δ (b.1.1, a.1.2) ∈ C) :
    ∃ w : (gridGraph V δ).Walk a b, ∀ γ : Path (vpt a) (vpt b),
      (∀ t, (γ t : E2) ∈ C) → Path.Homotopic.Quotient.mk γ = toHom w := by
  rw [abs_le] at h1 h2
  let c : {a : ℤ × ℤ // gp δ a ∈ V} := ⟨(b.1.1, a.1.2), hCV hab⟩
  obtain ⟨w, hw⟩ := exists_walk_step (a := a) (b := c) hC hCV (by
    by_cases h : a.1.1 = b.1.1
    · exact Or.inl (Prod.ext h rfl)
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      change b.1.1 = a.1.1 + 1 ∨ a.1.1 = b.1.1 + 1
      omega) ha hab
  obtain ⟨w', hw'⟩ := exists_walk_step (a := c) (b := b) hC hCV (by
    by_cases h : a.1.2 = b.1.2
    · exact Or.inl (Prod.ext rfl h)
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      change b.1.2 = a.1.2 + 1 ∨ a.1.2 = b.1.2 + 1
      omega) hab hb
  refine ⟨w.append w', fun γ hγ => ?_⟩
  have s1 := (hC.segment_subset ha hab).trans hCV
  have s2 := (hC.segment_subset hab hb).trans hCV
  rw [toHom_append, ← hw (segPath (p := vpt a) (q := vpt c) s1) (segPath_mem_convex hC _ ha hab),
    ← hw' (segPath (p := vpt c) (q := vpt b) s2) (segPath_mem_convex hC _ hab hb),
    ← Quotient.mk_trans]
  exact mk_eq_of_convex hC hCV hγ (trans_mem (segPath_mem_convex hC _ ha hab)
    (segPath_mem_convex hC _ hab hb))

/-- The point of the grid next to `y`. -/
def rd (δ : ℝ) (y : E2) : ℤ × ℤ := (⌊y 0 / δ⌋, ⌊y 1 / δ⌋)

lemma abs_rd_sub {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |δ * (⌊t / δ⌋ : ℝ) - t| ≤ δ := by
  have h1 := Int.floor_le (t / δ)
  have h2 := Int.lt_floor_add_one (t / δ)
  rw [le_div_iff₀ hδ] at h1
  rw [div_lt_iff₀ hδ] at h2
  rw [abs_le]; constructor <;> nlinarith

lemma abs_floor_sub {δ : ℝ} (hδ : 0 < δ) {s t : ℝ} (h : |s - t| < δ) :
    |⌊s / δ⌋ - ⌊t / δ⌋| ≤ 1 := by
  rw [abs_lt] at h
  have e : s / δ - t / δ = (s - t) / δ := by ring
  have h1 : s / δ - t / δ < 1 := by rw [e, div_lt_one hδ]; exact h.2
  have h2 : -1 < s / δ - t / δ := by rw [e, lt_div_iff₀ hδ]; linarith
  have a1 := Int.floor_le (s / δ)
  have a2 := Int.lt_floor_add_one (s / δ)
  have b1 := Int.floor_le (t / δ)
  have b2 := Int.lt_floor_add_one (t / δ)
  rw [abs_le]
  constructor
  · have : (⌊t / δ⌋ : ℝ) < ⌊s / δ⌋ + 2 := by linarith
    have : ⌊t / δ⌋ < ⌊s / δ⌋ + 2 := by exact_mod_cast this
    omega
  · have : (⌊s / δ⌋ : ℝ) < ⌊t / δ⌋ + 2 := by linarith
    have : ⌊s / δ⌋ < ⌊t / δ⌋ + 2 := by exact_mod_cast this
    omega

lemma mem_ball_of_abs {x y : E2} {r : ℝ} (hr : 0 < r) (h0 : |y 0 - x 0| ≤ r / 4)
    (h1 : |y 1 - x 1| ≤ r / 4) : y ∈ Metric.ball x r := by
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  have := abs_nonneg (y 0 - x 0)
  have := abs_nonneg (y 1 - x 1)
  nlinarith

lemma abs_apply_sub_le (x y : E2) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) i

lemma rd_mem_ball {δ : ℝ} (hδ : 0 < δ) (x : E2) : gp δ (rd δ x) ∈ Metric.ball x (8 * δ) :=
  mem_ball_of_abs (by positivity) ((abs_rd_sub hδ _).trans (by linarith))
    ((abs_rd_sub hδ _).trans (by linarith))

/-- Two points of `V` at distance less than `δ` are joined through the grid, in a small ball. -/
lemma exists_walk_near {δ : ℝ} (hδ : 0 < δ) {x y : V} (hB : Metric.ball (x : E2) (8 * δ) ⊆ V)
    (hd : dist (x : E2) y < δ) {e e' : {a : ℤ × ℤ // gp δ a ∈ V}} (he : e.1 = rd δ x)
    (he' : e'.1 = rd δ y) : ∃ w : (gridGraph V δ).Walk e e',
      ∀ (α : Path (vpt e) x) (β : Path x y) (γ : Path (vpt e') y),
        (∀ s, (α s : E2) ∈ Metric.ball (x : E2) (8 * δ)) →
        (∀ s, (β s : E2) ∈ Metric.ball (x : E2) (8 * δ)) →
        (∀ s, (γ s : E2) ∈ Metric.ball (x : E2) (8 * δ)) →
        (Path.Homotopic.Quotient.mk α).trans (.mk β) = (toHom w).trans (.mk γ) := by
  have hC := convex_ball (x : E2) (8 * δ)
  have hd0 := (abs_apply_sub_le (x : E2) y 0).trans_lt hd
  have hd1 := (abs_apply_sub_le (x : E2) y 1).trans_lt hd
  have r1 := abs_rd_sub hδ ((x : E2) 1)
  have s0 := abs_rd_sub hδ ((y : E2) 0)
  have s1 := abs_rd_sub hδ ((y : E2) 1)
  have he1 : e.1.1 = ⌊(x : E2) 0 / δ⌋ := by rw [he]; rfl
  have he2 : e.1.2 = ⌊(x : E2) 1 / δ⌋ := by rw [he]; rfl
  have he1' : e'.1.1 = ⌊(y : E2) 0 / δ⌋ := by rw [he']; rfl
  have he2' : e'.1.2 = ⌊(y : E2) 1 / δ⌋ := by rw [he']; rfl
  have b0 : |δ * (e'.1.1 : ℝ) - (x : E2) 0| ≤ 8 * δ / 4 := by
    have := abs_sub_le (δ * (e'.1.1 : ℝ)) ((y : E2) 0) ((x : E2) 0)
    rw [abs_sub_comm ((y : E2) 0)] at this
    rw [← he1'] at s0; linarith
  have b1 : |δ * (e'.1.2 : ℝ) - (x : E2) 1| ≤ 8 * δ / 4 := by
    have := abs_sub_le (δ * (e'.1.2 : ℝ)) ((y : E2) 1) ((x : E2) 1)
    rw [abs_sub_comm ((y : E2) 1)] at this
    rw [← he2'] at s1; linarith
  have b2 : |δ * (e.1.2 : ℝ) - (x : E2) 1| ≤ 8 * δ / 4 := by rw [← he2] at r1; linarith
  have m1 : gp δ e ∈ Metric.ball (x : E2) (8 * δ) := by rw [he]; exact rd_mem_ball hδ _
  have m2 : gp δ e' ∈ Metric.ball (x : E2) (8 * δ) := mem_ball_of_abs (by positivity) b0 b1
  have m3 : gp δ (e'.1.1, e.1.2) ∈ Metric.ball (x : E2) (8 * δ) :=
    mem_ball_of_abs (by positivity) b0 b2
  obtain ⟨w, hw⟩ := exists_walk_diag (a := e) (b := e') hC hB
    (by rw [he1, he1']; exact abs_floor_sub hδ hd0) (by rw [he2, he2']; exact abs_floor_sub hδ hd1)
    m1 m2 m3
  refine ⟨w, fun α β γ hα hβ hγ => ?_⟩
  have s1 := (hC.segment_subset m1 m2).trans hB
  rw [← hw (segPath (p := vpt e) (q := vpt e') s1) (segPath_mem_convex hC _ m1 m2),
    ← Quotient.mk_trans, ← Quotient.mk_trans]
  exact mk_eq_of_convex hC hB (trans_mem hα hβ)
    (trans_mem (segPath_mem_convex hC _ m1 m2) hγ)

/-- A path in `V`, up to homotopy, follows a walk on a fine grid. -/
lemma exists_walk_of_path {δ : ℝ} (hδ : 0 < δ) {p q : V} (ω : Path p q)
    (hball : ∀ t, Metric.ball (ω t : E2) (8 * δ) ⊆ V) (t : ℕ → unitInterval) (ht0 : t 0 = 0)
    (htm : Monotone t)
    (hts : ∀ i, ∀ s ∈ Icc (t i) (t (i + 1)), dist (ω (t i) : E2) (ω s) < δ)
    (a₀ : {a : ℤ × ℤ // gp δ a ∈ V}) (ha₀ : a₀.1 = rd δ (ω 0))
    (g0 : segment ℝ (ω 0 : E2) (gp δ a₀) ⊆ V) :
    ∀ i, ∀ (e : {a : ℤ × ℤ // gp δ a ∈ V}) (_ : e.1 = rd δ (ω (t i))),
      ∃ w : (gridGraph V δ).Walk a₀ e, ∀ (γ : Path (vpt e) (ω (t i))),
        (∀ s, (γ s : E2) ∈ Metric.ball (ω (t i) : E2) (8 * δ)) →
        Path.Homotopic.Quotient.mk (ω.subpath 0 (t i)) =
          ((Path.Homotopic.Quotient.mk (segPath (p := ω 0) (q := vpt a₀) g0)).trans (toHom w)).trans
            (.mk γ) := by
  have hr : 0 < 8 * δ := by positivity
  intro i
  induction i with
  | zero =>
    rw [ht0]
    intro e he
    obtain rfl : e = a₀ := Subtype.ext (by rw [he, ha₀])
    refine ⟨.nil, fun γ hγ => ?_⟩
    rw [toHom_nil, Quotient.trans_refl, ← Quotient.mk_trans]
    refine mk_eq_of_convex (convex_ball _ _) (hball 0) (fun s => ?_) (trans_mem (fun s => ?_) hγ)
    · rw [Path.subpath_self]; exact Metric.mem_ball_self hr
    · exact segPath_mem_convex (p := ω 0) (q := vpt _) (convex_ball _ _) _ (Metric.mem_ball_self hr)
        (by change gp δ e.1 ∈ _; rw [ha₀]; exact rd_mem_ball hδ _) s
  | succ i ih =>
    intro e he
    have h12 : t i ≤ t (i + 1) := htm (Nat.le_succ i)
    let e' : {a : ℤ × ℤ // gp δ a ∈ V} := ⟨rd δ (ω (t i)), hball _ (rd_mem_ball hδ _)⟩
    obtain ⟨w, hw⟩ := ih e' rfl
    have hd := hts i _ (right_mem_Icc.2 h12)
    obtain ⟨w', hw'⟩ := exists_walk_near hδ (hball (t i)) hd (e := e') (e' := e) rfl he
    refine ⟨w.append w', fun γ hγ => ?_⟩
    have m1 : gp δ e' ∈ Metric.ball (ω (t i) : E2) (8 * δ) := rd_mem_ball hδ _
    have m2 : gp δ e ∈ Metric.ball (ω (t (i + 1)) : E2) (8 * δ) := by
      rw [he]; exact rd_mem_ball hδ _
    have m2' : gp δ e ∈ Metric.ball (ω (t i) : E2) (8 * δ) := by
      have h1 := mem_ball_of_abs (x := ω (t (i + 1))) (y := gp δ (rd δ (ω (t (i + 1)))))
        (r := 4 * δ) (by positivity) ((abs_rd_sub hδ _).trans (by linarith))
        ((abs_rd_sub hδ _).trans (by linarith))
      rw [← he, Metric.mem_ball] at h1
      rw [Metric.mem_ball]
      rw [dist_comm] at hd
      linarith [dist_triangle (gp δ e) (ω (t (i + 1)) : E2) (ω (t i))]
    have m3 : (ω (t (i + 1)) : E2) ∈ Metric.ball (ω (t i) : E2) (8 * δ) := by
      rw [Metric.mem_ball, dist_comm]; linarith
    have hC := convex_ball (ω (t i) : E2) (8 * δ)
    have hC' := convex_ball (ω (t (i + 1)) : E2) (8 * δ)
    have s1 := (hC.segment_subset m1 (Metric.mem_ball_self hr)).trans (hball (t i))
    have s2 := (hC'.segment_subset m2 (Metric.mem_ball_self hr)).trans (hball (t (i + 1)))
    have k1 := hw (segPath (p := vpt e') (q := ω (t i)) s1)
      (segPath_mem_convex hC _ m1 (Metric.mem_ball_self hr))
    have k2 := hw' (segPath (p := vpt e') (q := ω (t i)) s1) (ω.subpath (t i) (t (i + 1)))
      (segPath (p := vpt e) (q := ω (t (i + 1))) s2)
      (segPath_mem_convex hC _ m1 (Metric.mem_ball_self hr)) (fun s => by
        have h1 : (ω.subpath (t i) (t (i + 1))) s ∈ range (ω.subpath (t i) (t (i + 1))) :=
          mem_range_self s
        rw [Path.range_subpath_of_le _ _ _ h12] at h1
        obtain ⟨s', hs', h1⟩ := h1
        rw [← h1, Metric.mem_ball, dist_comm]
        linarith [hts i s' hs']) (segPath_mem_convex hC _ m2' m3)
    have k3 : Path.Homotopic.Quotient.mk γ = .mk (segPath (p := vpt e) (q := ω (t (i + 1))) s2) :=
      mk_eq_of_convex hC' (hball (t (i + 1))) hγ
        (segPath_mem_convex hC' _ m2 (Metric.mem_ball_self hr))
    rw [← Path.Homotopic.mk_subpath_trans_mk_subpath ω 0 (t i) (t (i + 1)), k1, k3, toHom_append]
    simp only [Quotient.trans_assoc]
    rw [k2]

/-- A uniform subdivision for a path. -/
lemma exists_subdivision {p q : V} (ω : Path p q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : ℕ → unitInterval) (n : ℕ), t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ i, ∀ s ∈ Icc (t i) (t (i + 1)), dist (ω (t i) : E2) (ω s) < δ := by
  have huc : UniformContinuous fun t => (ω t : E2) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp ω.continuous)
  obtain ⟨η, hη, hωη⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (n + 1 : ℝ)), n + 1, ?_, ?_,
    fun i j hij => monotone_projIcc _ (by gcongr), fun i s hs => hωη ?_⟩
  · simp only [Nat.cast_zero, zero_div]; exact projIcc_left _
  · have : ((n + 1 : ℕ) : ℝ) / (n + 1 : ℝ) = 1 := by push_cast; field_simp
    simp only [this]; exact projIcc_right _
  · generalize ht : (projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / (n + 1 : ℝ))) = a at *
    generalize ht' : (projIcc (0 : ℝ) 1 zero_le_one (((i + 1 : ℕ) : ℝ) / (n + 1 : ℝ))) = b at *
    have h1 : dist a s ≤ dist a b := by
      have k1 : (a : ℝ) ≤ s := Subtype.coe_le_coe.2 (ht ▸ hs.1)
      have k2 : (s : ℝ) ≤ b := Subtype.coe_le_coe.2 (ht' ▸ hs.2)
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_sub_comm (a : ℝ), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    change dist (projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / (n + 1 : ℝ))) s < η
    rw [ht]
    refine h1.trans_lt ?_
    rw [← ht, ← ht']
    refine lt_of_le_of_lt ((LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul _ _) ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have : (i : ℝ) / (n + 1) - ((i + 1 : ℕ) : ℝ) / (n + 1) = -(1 / ((n : ℝ) + 1)) := by
      push_cast; ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
    exact hn

lemma exists_lower_bound {δ : ℝ} (l : List {a : ℤ × ℤ // gp δ a ∈ V}) :
    ∃ A B : ℤ, ∀ c ∈ l, A ≤ c.1.1 ∧ B ≤ c.1.2 := by
  induction l with
  | nil => exact ⟨0, 0, by simp⟩
  | cons c l ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨min A c.1.1, min B c.1.2, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨min_le_right _ _, min_le_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h d hd).1, (min_le_left _ _).trans (h d hd).2⟩

lemma mk_eq_refl_aux {δ : ℝ} (hδ : 0 < δ) (hV : ZeroInc V) {p x y : V} (hx : p = x) (hy : p = y)
    (hB : Metric.ball (p : E2) (8 * δ) ⊆ V) (a₀ : {a : ℤ × ℤ // gp δ a ∈ V})
    (ha₀ : a₀.1 = rd δ p) (g0 : segment ℝ (x : E2) (gp δ a₀) ⊆ V) (ρ : Path x y)
    (w : (gridGraph V δ).Walk a₀ a₀) (hw : ∀ (γ : Path (vpt a₀) y),
        (∀ s, (γ s : E2) ∈ Metric.ball (y : E2) (8 * δ)) → Path.Homotopic.Quotient.mk ρ =
          ((Path.Homotopic.Quotient.mk (segPath (p := x) (q := vpt a₀) g0)).trans (toHom w)).trans
            (.mk γ)) : Path.Homotopic.Quotient.mk (ρ.cast hx hy) = Quotient.refl p := by
  subst hx hy
  have hpB : (p : E2) ∈ Metric.ball (p : E2) (8 * δ) := Metric.mem_ball_self (by positivity)
  have haB : gp δ a₀ ∈ Metric.ball (p : E2) (8 * δ) := by rw [ha₀]; exact rd_mem_ball hδ _
  have g1 := ((convex_ball _ _).segment_subset haB hpB).trans hB
  have h1 := hw (segPath (p := vpt a₀) (q := p) g1) (segPath_mem_convex (convex_ball _ _) _ haB hpB)
  obtain ⟨A, B, hAB⟩ := exists_lower_bound w.support
  rw [toHom_closed hδ hV A B _ _ _ w le_rfl le_rfl hAB, Quotient.trans_refl] at h1
  change Path.Homotopic.Quotient.mk ρ = _
  rw [h1, ← Quotient.mk_trans, ← Quotient.mk_refl]
  exact mk_eq_of_convex (convex_ball _ _) hB (trans_mem (segPath_mem_convex (convex_ball _ _) _
      hpB haB) (segPath_mem_convex (convex_ball _ _) _ haB hpB)) fun s => hpB

/-- A neighbourhood of a path in the open set `V` is contained in `V`. -/
lemma exists_ball_subset (hVo : IsOpen V) {p q : V} (ω : Path p q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, Metric.ball (ω t : E2) (8 * δ) ⊆ V := by
  have hc : Continuous fun t => (ω t : E2) := continuous_subtype_val.comp ω.continuous
  have hsub : range (fun t => (ω t : E2)) ⊆ V := range_subset_iff.2 fun t => (ω t).2
  obtain ⟨r, hr, hrV⟩ := (isCompact_range hc).exists_thickening_subset_open hVo hsub
  have h8 : 8 * (r / 8) = r := by ring
  refine ⟨r / 8, by positivity, fun t => ?_⟩
  have := (Metric.ball_subset_thickening (mem_range_self t) r).trans hrV
  rwa [← h8] at this

/-- If the closed paths in the open set `V` have winding number zero around the points out of `V`,
then they are null-homotopic in `V`. -/
theorem homotopic_refl_of_zeroInc (hVo : IsOpen V) (hV : ZeroInc V) {p : V} (ω : Path p p) :
    ω.Homotopic (Path.refl p) := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset hVo ω
  have hr : 0 < 8 * δ := mul_pos (by norm_num) hδ
  obtain ⟨t, n, ht0, ht1, htm, hts⟩ := exists_subdivision ω hδ
  have hpV : Metric.ball (p : E2) (8 * δ) ⊆ V := by have := hball 0; rwa [ω.source] at this
  let a₀ : {a : ℤ × ℤ // gp δ a ∈ V} := ⟨rd δ p, hpV (rd_mem_ball hδ _)⟩
  have g0 : segment ℝ (ω 0 : E2) (gp δ a₀) ⊆ V := by
    rw [ω.source]
    exact ((convex_ball _ _).segment_subset (Metric.mem_ball_self hr) (rd_mem_ball hδ _)).trans hpV
  have ha : a₀.1 = rd δ (ω 0) := by rw [ω.source]
  have ha' : a₀.1 = rd δ (ω 1) := by rw [ω.target]
  have main : ∃ w : (gridGraph V δ).Walk a₀ a₀, ∀ (γ : Path (vpt a₀) (ω 1)),
      (∀ s, (γ s : E2) ∈ Metric.ball (ω 1 : E2) (8 * δ)) →
        Path.Homotopic.Quotient.mk (ω.subpath 0 1) =
          ((Path.Homotopic.Quotient.mk (segPath (p := ω 0) (q := vpt a₀) g0)).trans (toHom w)).trans
            (.mk γ) := by
    have := exists_walk_of_path hδ ω hball t ht0 htm hts a₀ ha g0 n
    rw [ht1] at this
    exact this a₀ ha'
  obtain ⟨w, hw⟩ := main
  have h1 := mk_eq_refl_aux hδ hV ω.source.symm ω.target.symm hpV a₀ rfl g0 (ω.subpath 0 1) w hw
  have e : (ω.subpath 0 1).cast ω.source.symm ω.target.symm = ω := by
    rw [Path.subpath_zero_one]; ext s; rfl
  rw [e] at h1
  exact Path.Homotopic.Quotient.eq.1 h1

end Billiard3D

end
