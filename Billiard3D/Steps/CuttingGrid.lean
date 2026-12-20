module

public import Billiard3D.StandardPairs.BoundaryDensity
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# The grids of Paper `sec:tang_boundary`: planar part

* `gridSq a l m`: the squares of the straight grid with side `l` and offset `a`.
* `topLayer A f c = {ζ ∈ A : f(ζ) > c_0}`, `layer A f c k = {ζ ∈ A : c_{k+1} < f(ζ) < c_k}`.
* `straightPieces a l A`: the nonempty sets `Q ∩ A`, `Q` a square of the straight grid;
  `tangPieces`: the nonempty sets `Q ∩ 𝕃_k`, `k ≥ -1`.
* `IsCutting A 𝒮`: the sets of `𝒮` are nonempty, open, pairwise disjoint subsets of `A` and cover `A` up
  to a Lebesgue null set. `isCutting_straight`, `isCutting_tang`.
* `components 𝒮`: the connected components of the sets of `𝒮`; `IsCutting.components`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory

noncomputable section

namespace Billiard3D

/-! ## Cells of the line -/

lemma cell_or {w : ℝ} (hw : 0 < w) (b x : ℝ) :
    (∃ j : ℤ, x = b + j * w) ∨ ∃ j : ℤ, b + j * w < x ∧ x < b + (j + 1) * w := by
  have h1 := Int.floor_le ((x - b) / w)
  have h2 := Int.lt_floor_add_one ((x - b) / w)
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  rcases h1.eq_or_lt with h | h
  · exact Or.inl ⟨_, by linarith⟩
  · exact Or.inr ⟨_, by linarith, by linarith⟩

lemma cell_unique {w b x : ℝ} (hw : 0 < w) {j k : ℤ} (hj : b + j * w < x ∧ x < b + (j + 1) * w)
    (hk : b + k * w < x ∧ x < b + (k + 1) * w) : j = k := by
  have h1 : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith [hj.1, hk.2]) hw.le
  have h2 : (k : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith [hk.1, hj.2]) hw.le
  have h3 : j < k + 1 := by exact_mod_cast h1
  have h4 : k < j + 1 := by exact_mod_cast h2
  omega

/-! ## The grids -/

/-- **Paper `txt:5.4` (part 4 of 5: the squares of the grid)** The open square `Q` of the straight grid, with side `l` and
offset `a`, of index `m ∈ ℤ²`. -/
def gridSq (a : E2) (l : ℝ) (m : ℤ × ℤ) : Set E2 :=
  {ζ | (a 0 + m.1 * l < ζ 0 ∧ ζ 0 < a 0 + (m.1 + 1) * l) ∧
    (a 1 + m.2 * l < ζ 1 ∧ ζ 1 < a 1 + (m.2 + 1) * l)}

/-- **Paper `txt:5.4` (part 2 of 5: the layer `𝕃_{-1}`)** `𝕃_{-1} = {ζ ∈ A : f(ζ) > c_0}`. In the paper
`A = D'_c` and `f = cos φ ∘ Υ`. -/
def topLayer (A : Set E2) (f : E2 → ℝ) (c : ℕ → ℝ) : Set E2 := {ζ ∈ A | c 0 < f ζ}

/-- **Paper `txt:5.4` (part 3 of 5: the layers `𝕃_k`, `k ≥ 0`)** `𝕃_k = {ζ ∈ A : c_{k+1} < f(ζ) < c_k}`. The
sequence `c_k` of Paper `eq:layers` is `IsLayerSeq`. -/
def layer (A : Set E2) (f : E2 → ℝ) (c : ℕ → ℝ) (k : ℕ) : Set E2 :=
  {ζ ∈ A | c (k + 1) < f ζ ∧ f ζ < c k}

/-- The nonempty sets `Q ∩ A`, with `Q` a square of the straight grid. -/
def straightPieces (a : E2) (l : ℝ) (A : Set E2) : Set (Set E2) :=
  {S | S.Nonempty ∧ ∃ m, S = gridSq a l m ∩ A}

/-- The nonempty sets `Q ∩ 𝕃_k`, `k ≥ -1`, with `Q` a square of the straight grid. -/
def tangPieces (A : Set E2) (f : E2 → ℝ) (c : ℕ → ℝ) (a : E2) (l : ℝ) : Set (Set E2) :=
  {S | S.Nonempty ∧ ∃ k m, S = gridSq a l m ∩ layer A f c k} ∪ straightPieces a l (topLayer A f c)

/-! ## The size of the squares -/

lemma norm_sub_le_of_mem_gridSq {a ζ ζ' : E2} {l : ℝ} {m : ℤ × ℤ} (h : ζ ∈ gridSq a l m)
    (h' : ζ' ∈ gridSq a l m) : ‖ζ' - ζ‖ ≤ √2 * l := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h'
  have hl : 0 < l := by nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_E2, mul_pow, Real.sq_sqrt zero_le_two]
  have e0 : (ζ' - ζ) 0 = ζ' 0 - ζ 0 := rfl
  have e1 : (ζ' - ζ) 1 = ζ' 1 - ζ 1 := rfl
  rw [e0, e1]
  have h1 : (ζ' 0 - ζ 0) ^ 2 ≤ l ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h2 : (ζ' 1 - ζ 1) ^ 2 ≤ l ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-! ## Null sets -/

/-- A line has zero Lebesgue measure. -/
lemma volume_level {v : E2} (hv : ‖v‖ = 1) (b : ℝ) : volume {ζ : E2 | ⟪ζ, v⟫ = b} = 0 := by
  have h1 : rot90 (-rot90 v) = v := by ext i; fin_cases i <;> simp
  have h2 : ‖-rot90 v‖ = 1 := by
    have : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_E2, norm_sq_E2]; simp; ring
    rw [norm_neg, ← hv]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have h := volume_line (x := b • v) h2
  rw [h1] at h
  have e : {ζ : E2 | ⟪ζ, v⟫ = b} = {y : E2 | ⟪y - b • v, v⟫ = 0} := by
    ext ζ
    simp only [mem_ofPred_eq]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    constructor <;> intro h <;> linarith
  rw [e, h]

lemma volume_coord (i : Fin 2) (b : ℝ) : volume {ζ : E2 | ζ i = b} = 0 := by
  have h := volume_level (v := EuclideanSpace.single i (1 : ℝ)) (by simp) b
  simpa [EuclideanSpace.inner_single_right] using h

/-- The lines of the straight grid are Lebesgue null. -/
lemma volume_gridLines (a : E2) (l : ℝ) :
    volume {ζ : E2 | (∃ j : ℤ, ζ 0 = a 0 + j * l) ∨ ∃ j : ℤ, ζ 1 = a 1 + j * l} = 0 := by
  have : {ζ : E2 | (∃ j : ℤ, ζ 0 = a 0 + j * l) ∨ ∃ j : ℤ, ζ 1 = a 1 + j * l} =
      (⋃ j : ℤ, {ζ : E2 | ζ 0 = a 0 + j * l}) ∪ ⋃ j : ℤ, {ζ : E2 | ζ 1 = a 1 + j * l} := by
    ext ζ; simp
  rw [this]
  exact measure_union_null (measure_iUnion_null fun j => volume_coord _ _)
    (measure_iUnion_null fun j => volume_coord _ _)

/-! ## Cuttings -/

/-- `𝒮` is a family of nonempty, open, pairwise disjoint subsets of `A`, that cover `A` up to a
Lebesgue null set. -/
structure IsCutting (A : Set E2) (𝒮 : Set (Set E2)) : Prop where
  nonempty : ∀ S ∈ 𝒮, S.Nonempty
  isOpen : ∀ S ∈ 𝒮, IsOpen S
  subset : ∀ S ∈ 𝒮, S ⊆ A
  disjoint : 𝒮.PairwiseDisjoint id
  null : volume (A \ ⋃₀ 𝒮) = 0

lemma IsCutting.countable {A : Set E2} {𝒮 : Set (Set E2)} (h : IsCutting A 𝒮) : 𝒮.Countable :=
  h.disjoint.countable_of_isOpen h.isOpen h.nonempty

lemma isOpen_gridSq (a : E2) (l : ℝ) (m : ℤ × ℤ) : IsOpen (gridSq a l m) := by
  have h0 : Continuous fun ζ : E2 => ζ 0 := by fun_prop
  have h1 : Continuous fun ζ : E2 => ζ 1 := by fun_prop
  exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))

theorem isCutting_straight {A : Set E2} (hA : IsOpen A) {l : ℝ} (hl : 0 < l) (a : E2) :
    IsCutting A (straightPieces a l A) := by
  refine ⟨fun S hS => hS.1, ?_, ?_, ?_, ?_⟩
  · rintro S ⟨-, m, rfl⟩; exact (isOpen_gridSq a l m).inter hA
  · rintro S ⟨-, m, rfl⟩; exact inter_subset_right
  · rintro S ⟨-, m, rfl⟩ S' ⟨-, m', rfl⟩ hne
    refine disjoint_left.2 fun ζ h h' => hne ?_
    have : m = m' := Prod.ext (cell_unique hl h.1.1 h'.1.1) (cell_unique hl h.1.2 h'.1.2)
    rw [this]
  · refine measure_mono_null (fun ζ hζ => ?_) (volume_gridLines a l)
    by_contra hcon
    simp only [mem_ofPred_eq, not_or] at hcon
    have h0 := (cell_or hl (a 0) (ζ 0)).resolve_left hcon.1
    have h1 := (cell_or hl (a 1) (ζ 1)).resolve_left hcon.2
    obtain ⟨j, hj⟩ := h0
    obtain ⟨j', hj'⟩ := h1
    have hm : ζ ∈ gridSq a l (j, j') ∩ A := ⟨⟨hj, hj'⟩, hζ.1⟩
    exact hζ.2 ⟨_, ⟨⟨ζ, hm⟩, _, rfl⟩, hm⟩

section Tang

variable {A : Set E2} {f : E2 → ℝ} {c : ℕ → ℝ}

lemma isOpen_topLayer (hA : IsOpen A) (hf : ContinuousOn f A) : IsOpen (topLayer A f c) :=
  hf.isOpen_inter_preimage hA isOpen_Ioi

lemma isOpen_layer (hA : IsOpen A) (hf : ContinuousOn f A) (k : ℕ) : IsOpen (layer A f c k) :=
  hf.isOpen_inter_preimage hA isOpen_Ioo

/-- A point with `f > 0` is in a layer or on one of the level curves `{f = c_k}`. -/
lemma layer_or (hc0 : Tendsto c atTop (𝓝 0)) {ζ : E2} (hζ : ζ ∈ A) (hf : 0 < f ζ) :
    ζ ∈ topLayer A f c ∨ (∃ k, f ζ = c k) ∨ ∃ k, ζ ∈ layer A f c k := by
  classical
  have hex : ∃ n, c n < f ζ := (hc0.eventually (gt_mem_nhds hf)).exists
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have h1 : c n < f ζ := hn ▸ Nat.find_spec hex
  cases n with
  | zero => exact Or.inl ⟨hζ, h1⟩
  | succ k =>
    have h2 : f ζ ≤ c k := not_lt.1 (Nat.find_min hex (by omega))
    rcases h2.eq_or_lt with h | h
    · exact Or.inr (Or.inl ⟨k, h⟩)
    · exact Or.inr (Or.inr ⟨k, hζ, h1, h⟩)

lemma layer_unique (hc : StrictAnti c) {ζ : E2} {k k' : ℕ} (h : ζ ∈ layer A f c k)
    (h' : ζ ∈ layer A f c k') : k = k' := by
  have h1 := hc.lt_iff_gt.1 (h.2.1.trans h'.2.2)
  have h2 := hc.lt_iff_gt.1 (h'.2.1.trans h.2.2)
  omega

theorem isCutting_tang (hA : IsOpen A) (hf : ContinuousOn f A) (hf0 : ∀ ζ ∈ A, 0 < f ζ)
    (hc : StrictAnti c) (hc0 : Tendsto c atTop (𝓝 0))
    (hnull : ∀ k, volume {ζ ∈ A | f ζ = c k} = 0) (a : E2) {l : ℝ} (hl : 0 < l) :
    IsCutting A (tangPieces A f c a l) := by
  have hs := isCutting_straight (isOpen_topLayer (c := c) hA hf) hl a
  have hs' := fun k => isCutting_straight (isOpen_layer (c := c) hA hf k) hl a
  have hdisj : ∀ k, Disjoint (layer A f c k) (topLayer A f c) := fun k =>
    disjoint_left.2 fun ζ h h' => absurd (h.2.2.trans_le (hc.antitone (Nat.zero_le k))) h'.2.not_gt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro S (hS | hS) <;> exact hS.1
  · rintro S (⟨hn, k, m, rfl⟩ | hS)
    · exact (hs' k).isOpen _ ⟨hn, m, rfl⟩
    · exact hs.isOpen S hS
  · rintro S (⟨-, k, m, rfl⟩ | hS)
    · exact fun ζ hζ => hζ.2.1
    · exact (hs.subset S hS).trans fun ζ hζ => hζ.1
  · rintro S (⟨hn, k, m, rfl⟩ | hS) S' (⟨hn', k', m', rfl⟩ | hS') hne
    · refine disjoint_left.2 fun ζ h h' => hne ?_
      obtain rfl := layer_unique hc h.2 h'.2
      rw [show m = m' from Prod.ext (cell_unique hl h.1.1 h'.1.1) (cell_unique hl h.1.2 h'.1.2)]
    · exact (hdisj k).mono inter_subset_right (hs.subset S' hS')
    · exact ((hdisj k').mono inter_subset_right (hs.subset S hS)).symm
    · exact hs.disjoint hS hS' hne
  · have hn : volume ((topLayer A f c \ ⋃₀ straightPieces a l (topLayer A f c)) ∪
        ((⋃ k, {ζ ∈ A | f ζ = c k}) ∪ ⋃ k, layer A f c k \ ⋃₀ straightPieces a l (layer A f c k))) = 0 :=
      measure_union_null hs.null (measure_union_null (measure_iUnion_null hnull)
        (measure_iUnion_null fun k => (hs' k).null))
    refine measure_mono_null (fun ζ hζ => ?_) hn
    rcases layer_or (c := c) hc0 hζ.1 (hf0 ζ hζ.1) with h | ⟨k, h⟩ | ⟨k, h⟩
    · exact Or.inl ⟨h, fun ⟨S, hS, hm⟩ => hζ.2 ⟨S, Or.inr hS, hm⟩⟩
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨k, hζ.1, h⟩))
    · refine Or.inr (Or.inr (mem_iUnion.2 ⟨k, h, ?_⟩))
      rintro ⟨S, ⟨hS, m, rfl⟩, hm⟩
      exact hζ.2 ⟨_, Or.inl ⟨hS, k, m, rfl⟩, hm⟩

end Tang

/-! ## Connected components -/

/-- The connected components of the sets of `𝒮`. -/
def components (𝒮 : Set (Set E2)) : Set (Set E2) :=
  {U | ∃ S ∈ 𝒮, ∃ ζ ∈ S, U = connectedComponentIn S ζ}

lemma isConnected_of_mem_components {𝒮 : Set (Set E2)} {U : Set E2} (hU : U ∈ components 𝒮) :
    IsConnected U ∧ ∃ S ∈ 𝒮, U ⊆ S := by
  obtain ⟨S, hS, ζ, hζ, rfl⟩ := hU
  exact ⟨isConnected_connectedComponentIn_iff.2 hζ, S, hS, connectedComponentIn_subset S ζ⟩

lemma sUnion_components (𝒮 : Set (Set E2)) : ⋃₀ components 𝒮 = ⋃₀ 𝒮 := by
  ext ζ
  constructor
  · rintro ⟨U, hU, hm⟩
    obtain ⟨-, S, hS, hsub⟩ := isConnected_of_mem_components hU
    exact ⟨S, hS, hsub hm⟩
  · rintro ⟨S, hS, hm⟩
    exact ⟨_, ⟨S, hS, ζ, hm, rfl⟩, mem_connectedComponentIn hm⟩

/-- The connected components of the pieces are again a cutting. -/
theorem IsCutting.components {A : Set E2} {𝒮 : Set (Set E2)} (h : IsCutting A 𝒮) :
    IsCutting A (components 𝒮) := by
  refine ⟨fun U hU => (isConnected_of_mem_components hU).1.nonempty, ?_, fun U hU => ?_, ?_, ?_⟩
  · rintro U ⟨S, hS, ζ, -, rfl⟩
    exact (h.isOpen S hS).connectedComponentIn
  · obtain ⟨-, S, hS, hsub⟩ := isConnected_of_mem_components hU
    exact hsub.trans (h.subset S hS)
  · rintro U ⟨S, hS, ζ, hζ, rfl⟩ U' ⟨S', hS', ζ', hζ', rfl⟩ hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    have e : S = S' := by
      by_contra hSS
      exact disjoint_left.1 (h.disjoint hS hS' hSS) (connectedComponentIn_subset _ _ hx)
        (connectedComponentIn_subset _ _ hx')
    subst e
    rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']
  · rw [sUnion_components]; exact h.null

end Billiard3D

end
