module

public import Billiard3D.StandardPairs.GridLoops
public import Billiard3D.StandardPairs.StandardPair

/-!
# Hole-free sets (Paper, Section "Standard pairs and standard families")

* `windingNumber ω z`: the winding number of the closed path `ω` around `z`;
* `holeFree_iff_windingNumber`: Paper `eq:hole-free-ind`;
* `HoleFree.inter`, `HoleFree.image`, `HoleFree.sublevel`, `holeFree_operations`: Paper `lem:hole-free`.
-/

@[expose] public section

open Set Filter Topology Complex

noncomputable section

namespace Billiard3D

variable {V : Set E2}

/-! ## Winding numbers -/

lemma toC_add (x y : E2) : toC (x + y) = toC x + toC y := by apply Complex.ext <;> simp [toC]
lemma toC_sub (x y : E2) : toC (x - y) = toC x - toC y := by apply Complex.ext <;> simp [toC]
lemma toC_smul (r : ℝ) (x : E2) : toC (r • x) = r * toC x := by apply Complex.ext <;> simp [toC]

lemma HasInc.mul {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {p q : X} {γ : Path p q}
    {c c' : ℂ} (h : HasInc f γ c) (h' : HasInc g γ c') :
    HasInc (fun x => f x * g x) γ (c + c') := by
  obtain ⟨z, l, hl⟩ := h
  obtain ⟨z', l', hl'⟩ := h'
  refine ⟨z + z', ⟨⟨fun t => l t + l' t, by fun_prop⟩, by simp, by simp; ring⟩, fun t => ?_⟩
  change Complex.exp (l t + l' t) = _
  rw [Complex.exp_add, hl, hl']

/-- The logarithm has an increment along each path that avoids `z`. -/
lemma exists_hasInc {p q : E2} (ω : Path p q) {z : E2} (hz : ∀ t, ω t ≠ z) :
    ∃ c, HasInc (fun y => toC y - toC z) ω c := by
  have hs : IsSimplyConnected (univ : Set ℝ) :=
    (Homeomorph.Set.univ ℝ).toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
  have hc : Continuous fun t : ℝ => toC (ω.extend t) - toC z :=
    (continuous_toC.comp ω.continuous_extend).sub continuous_const
  obtain ⟨H, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ
    hc.continuousOn (by
      rintro ⟨t, -, ht⟩
      exact hz _ (toC_injective (sub_eq_zero.1 ht)))
  refine ⟨H 1 - H 0, H 0, ⟨⟨fun t => H t, (continuousOn_univ.1 h1).comp continuous_subtype_val⟩,
    by simp, by simp⟩, fun t => ?_⟩
  have := h2 (mem_univ (t : ℝ))
  simpa using this

/-- The winding number `Ind_ω(z)` of the closed path `ω` around `z ∉ ω*`: the increment along `ω`
of a continuous logarithm of `ω - z`, divided by `2πi` (zero if `z` is in the range of `ω`). -/
def windingNumber {p : E2} (ω : Path p p) (z : E2) : ℂ :=
  open Classical in
  if h : ∃ c, HasInc (fun y => toC y - toC z) ω c then h.choose / (2 * Real.pi * I) else 0

lemma windingNumber_eq {p : E2} {ω : Path p p} {z : E2} {c : ℂ}
    (h : HasInc (fun y => toC y - toC z) ω c) : windingNumber ω z = c / (2 * Real.pi * I) := by
  have h' : ∃ c, HasInc (fun y => toC y - toC z) ω c := ⟨c, h⟩
  rw [windingNumber, dite_eq_left h', h'.choose_spec.unique h]

/-- A check of the definitions, not used in the proofs. The winding number is an integer. -/
lemma exists_windingNumber_eq_int {p : E2} (ω : Path p p) {z : E2} (hz : ∀ t, ω t ≠ z) :
    ∃ n : ℤ, windingNumber ω z = n := by
  obtain ⟨c, hc⟩ := exists_hasInc ω hz
  have h' := hc
  obtain ⟨w, h, hh⟩ := h'
  have h1 := hh 0
  have h2 := hh 1
  simp only [Path.source, Path.target] at h1 h2
  have h3 : Complex.exp c = 1 := by
    have e : c = w + c - w := by ring
    rw [e, Complex.exp_sub, h1, h2, div_self]
    rw [← h1]; exact Complex.exp_ne_zero _
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
  refine ⟨n, ?_⟩
  have := Complex.two_pi_I_ne_zero
  rw [windingNumber_eq hc, hn, mul_div_assoc, div_self this, mul_one]

lemma windingNumber_eq_zero_iff {p : E2} {ω : Path p p} {z : E2} (hz : ∀ t, ω t ≠ z) :
    windingNumber ω z = 0 ↔ HasInc (fun y => toC y - toC z) ω 0 := by
  obtain ⟨c, hc⟩ := exists_hasInc ω hz
  rw [windingNumber_eq hc, div_eq_zero_iff, or_iff_left Complex.two_pi_I_ne_zero]
  constructor
  · rintro rfl; exact hc
  · exact fun h => hc.unique h

lemma zeroInc_iff : ZeroInc V ↔ ∀ (p : E2) (ω : Path p p), (∀ t, ω t ∈ V) → ∀ z ∉ V,
    windingNumber ω z = 0 := by
  constructor
  · intro h p ω hω z hz
    rw [windingNumber_eq_zero_iff fun t ht => hz (by rw [← ht]; exact hω t)]
    have hp : p ∈ V := ω.source ▸ hω 0
    exact h ⟨p, hp⟩ ⟨⟨fun t => ⟨ω t, hω t⟩, by fun_prop⟩, by ext1; simp, by ext1; simp⟩ z hz
  · intro h p ω k hk
    have := (windingNumber_eq_zero_iff (ω := ω.map continuous_subtype_val)
      fun t ht => hk (by rw [← ht]; exact (ω t).2)).1 (h p _ (fun t => (ω t).2) k hk)
    exact this

/-- A hole-free open set contains no path with non zero winding number around an outer point. -/
lemma HoleFree.zeroInc (hVo : IsOpen V) (hV : HoleFree V) : ZeroInc V := by
  intro p ω k hk
  set U := connectedComponentIn V p with hU
  have hUV : U ⊆ V := connectedComponentIn_subset V p
  obtain ⟨l, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp (hV p p.2)
    hVo.connectedComponentIn (g := fun y => toC y - toC k)
    (continuous_toC.sub continuous_const).continuousOn (by
      rintro ⟨y, hy, h0⟩
      exact hk (toC_injective (sub_eq_zero.1 h0) ▸ hUV hy))
  have hωU : ∀ t, (ω t : E2) ∈ U := by
    have hr : IsPreconnected (range fun t => (ω t : E2)) :=
      isPreconnected_range (continuous_subtype_val.comp ω.continuous)
    have := hr.subset_connectedComponentIn (x := (p : E2)) ⟨0, by simp⟩
      (range_subset_iff.2 fun t => (ω t).2)
    exact fun t => this (mem_range_self t)
  have := hasInc_of_log (X := V) (f := fun y => toC y - toC k) (S := Subtype.val ⁻¹' U)
    (l := fun y => l y) (h1.comp continuous_subtype_val.continuousOn fun y hy => hy)
    (fun y hy => h2 hy) ω hωU
  rwa [sub_self] at this

/-- An open set in which the closed paths have winding number zero around the outer points is
hole-free. -/
lemma holeFree_of_zeroInc (hVo : IsOpen V) (hV : ZeroInc V) : HoleFree V := by
  intro x hx
  set U := connectedComponentIn V x with hU
  have hUV : U ⊆ V := connectedComponentIn_subset V x
  have hUo : IsOpen U := hVo.connectedComponentIn
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  refine ⟨hUo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hx),
    fun p ω hω => ?_⟩
  have hp : p ∈ U := ω.source ▸ hω 0
  let ω' : Path (⟨p, hUV hp⟩ : V) ⟨p, hUV hp⟩ :=
    ⟨⟨fun t => ⟨ω t, hUV (hω t)⟩, by fun_prop⟩, by ext1; simp, by ext1; simp⟩
  obtain ⟨F⟩ := homotopic_refl_of_zeroInc hVo hV ω'
  refine ⟨F.map ⟨Subtype.val, continuous_subtype_val⟩, fun t => ?_⟩
  have hr : IsPreconnected (range fun t => (F t : E2)) :=
    isPreconnected_range (continuous_subtype_val.comp F.continuous)
  have hpr : p ∈ range fun t => (F t : E2) := ⟨(0, 0), by simp⟩
  have := hr.subset_connectedComponentIn hpr (range_subset_iff.2 fun t => (F t).2)
  rw [← connectedComponentIn_eq hp] at this
  exact this (mem_range_self t)

/-- **Paper `eq:hole-free-ind`** An open set `V ⊂ ℝ²` is hole-free (its components are simply
connected) if and only if `Ind_ω(z) = 0` for each closed path `ω` in `V` and each `z ∉ V`. -/
theorem holeFree_iff_windingNumber (hV : IsOpen V) : HoleFree V ↔
    ∀ (p : E2) (ω : Path p p), (∀ t, ω t ∈ V) → ∀ z ∉ V, windingNumber ω z = 0 := by
  rw [← zeroInc_iff]
  exact ⟨fun h => h.zeroInc hV, holeFree_of_zeroInc hV⟩

/-! ## The operations that preserve hole-free sets -/

lemma HoleFree.inter {V' : Set E2} (hV : IsOpen V) (hV' : IsOpen V') (h : HoleFree V)
    (h' : HoleFree V') : HoleFree (V ∩ V') := by
  rw [holeFree_iff_windingNumber (hV.inter hV')]
  rw [holeFree_iff_windingNumber hV] at h
  rw [holeFree_iff_windingNumber hV'] at h'
  intro p ω hω z hz
  by_cases hzV : z ∈ V
  · exact h' p ω (fun t => (hω t).2) z fun hz' => hz ⟨hzV, hz'⟩
  · exact h p ω (fun t => (hω t).1) z hzV

/-- The image of a hole-free set under a homeomorphism is hole-free. -/
lemma HoleFree.image {V' : Set E2} (e : V ≃ₜ V') (h : HoleFree V) : HoleFree V' := by
  intro y hy
  set x := e.symm ⟨y, hy⟩ with hx
  have h1 := h x x.2
  rw [connectedComponentIn_eq_image x.2, Topology.IsEmbedding.subtypeVal.isSimplyConnected_image] at h1
  rw [connectedComponentIn_eq_image hy, Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
  have h2 : connectedComponent (⟨y, hy⟩ : V') = e '' connectedComponent x := by
    have hy' : e x = ⟨y, hy⟩ := e.apply_symm_apply _
    refine subset_antisymm (fun z hz => ?_) ?_
    · have h3 := e.symm.continuous.image_connectedComponent_subset (⟨y, hy⟩ : V')
      exact ⟨e.symm z, h3 (mem_image_of_mem _ hz), e.apply_symm_apply z⟩
    · rw [← hy']; exact e.continuous.image_connectedComponent_subset x
  rw [h2, e.isSimplyConnected_image]
  exact h1

lemma HasInc.congr {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {p q : X} {γ : Path p q}
    {c : ℂ} (h : HasInc f γ c) (hfg : ∀ t, f (γ t) = g (γ t)) : HasInc g γ c := by
  obtain ⟨z, l, hl⟩ := h
  exact ⟨z, l, fun t => (hl t).trans (hfg t)⟩

/-- If `y ∉ [z,z']`, then `(y - z) / (y - z')` is not a real number `≤ 0`. -/
lemma div_mem_slitPlane {y z z' : E2} (h : y ∉ segment ℝ z z') :
    (toC y - toC z) / (toC y - toC z') ∈ slitPlane := by
  have hz' : toC y - toC z' ≠ 0 := fun h0 => h
    (by rw [toC_injective (sub_eq_zero.1 h0)]; exact right_mem_segment ℝ _ _)
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  set q := (toC y - toC z) / (toC y - toC z') with hq
  have hqr : q = (q.re : ℂ) := Complex.ext rfl (by simpa using him)
  have e : toC y - toC z = (q.re : ℂ) * (toC y - toC z') := by
    rw [← hqr, hq, div_mul_cancel₀ _ hz']
  rw [← toC_sub, ← toC_sub, ← toC_smul] at e
  have e' := toC_injective e
  obtain ⟨r, hr⟩ : ∃ r, r = -q.re := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; simpa using hre
  have hqr' : q.re = -r := by rw [hr, neg_neg]
  have hr1 : (1 + r) ≠ 0 := by positivity
  rw [hqr'] at e'
  have e3 : z + r • z' = (1 + r) • y := by
    have h1 : z = y - (y - z) := by abel
    rw [h1, e']; module
  refine h ⟨1 / (1 + r), r / (1 + r), by positivity, by positivity, by field_simp, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_one, mul_smul, ← smul_add, e3, smul_smul,
    inv_mul_cancel₀ hr1, one_smul]

lemma continuous_toC_sub (z : E2) : Continuous fun y => toC y - toC z :=
  continuous_toC.sub continuous_const

/-- The winding number around `z` is zero if it is zero around `z'` and the segment `[z,z']` does
not meet the path. -/
lemma windingNumber_eq_zero_of_segment {p : E2} {ω : Path p p} {z z' : E2}
    (hs : ∀ t, ω t ∉ segment ℝ z z') (h : windingNumber ω z' = 0) : windingNumber ω z = 0 := by
  have hz : ∀ t, ω t ≠ z := fun t ht => hs t (by rw [ht]; exact left_mem_segment ℝ _ _)
  have hz' : ∀ t, ω t ≠ z' := fun t ht => hs t (by rw [ht]; exact right_mem_segment ℝ _ _)
  rw [windingNumber_eq_zero_iff hz]
  rw [windingNumber_eq_zero_iff hz'] at h
  have hne : ∀ t, toC (ω t) - toC z' ≠ 0 := fun t ht => hz' t (toC_injective (sub_eq_zero.1 ht))
  have hslit : ∀ y ∈ range ω, (toC y - toC z) / (toC y - toC z') ∈ slitPlane := by
    rintro _ ⟨t, rfl⟩
    exact div_mem_slitPlane (hs t)
  have hc : ContinuousOn (fun y => Complex.log ((toC y - toC z) / (toC y - toC z'))) (range ω) :=
    ((continuous_toC_sub z).continuousOn.div (continuous_toC_sub z').continuousOn (by
      rintro _ ⟨t, rfl⟩; exact hne t)).clog hslit
  have h1 := hasInc_of_log (f := fun y => (toC y - toC z) / (toC y - toC z')) hc
    (fun y hy => Complex.exp_log (Complex.slitPlane_ne_zero (hslit y hy))) ω mem_range_self
  rw [sub_self] at h1
  have h2 := h.mul h1
  rw [add_zero] at h2
  exact h2.congr fun t => mul_div_cancel₀ _ (hne t)

/-- The winding number around `z` is zero if a half line from `z` does not meet the path. -/
lemma windingNumber_eq_zero_of_halfLine {p : E2} {ω : Path p p} {z v : E2} (hv : v ≠ 0)
    (hs : ∀ t, ∀ s : ℝ, 0 ≤ s → ω t ≠ z + s • v) : windingNumber ω z = 0 := by
  have hz : ∀ t, ω t ≠ z := fun t ht => hs t 0 le_rfl (by simp [ht])
  rw [windingNumber_eq_zero_iff hz]
  have hv0 : toC v ≠ 0 := fun h => hv (toC_injective (h.trans (by apply Complex.ext <;> simp [toC])))
  have hslit : ∀ y ∈ range ω, (toC y - toC z) / (-toC v) ∈ slitPlane := by
    rintro _ ⟨t, rfl⟩
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨hre, him⟩ := Complex.le_def.1 hle
    set q := (toC (ω t) - toC z) / (-toC v) with hq
    have hqr : q = (q.re : ℂ) := Complex.ext rfl (by simpa using him)
    have e : toC (ω t) = toC z + ((-q.re : ℝ) : ℂ) * toC v := by
      have : toC (ω t) - toC z = q * (-toC v) := by
        rw [hq, div_mul_cancel₀ _ (neg_ne_zero.2 hv0)]
      rw [hqr] at this
      push_cast
      linear_combination this
    rw [← toC_smul, ← toC_add] at e
    exact hs t (-q.re) (by simpa using hre) (toC_injective e)
  have hc : ContinuousOn (fun y => Complex.log ((toC y - toC z) / (-toC v)) + Complex.log (-toC v))
      (range ω) :=
    (((continuous_toC_sub z).div_const _).continuousOn.clog hslit).add continuousOn_const
  have h1 := hasInc_of_log (f := fun y => toC y - toC z) hc (fun y hy => by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit y hy)),
      Complex.exp_log (neg_ne_zero.2 hv0), div_mul_cancel₀ _ (neg_ne_zero.2 hv0)]) ω mem_range_self
  rwa [sub_self] at h1

/-- The sublevel sets of a continuous function on a hole-free open set, strictly increasing along
the segments contained in `V` and parallel to `v`, are hole-free. -/
lemma HoleFree.sublevel (hV : IsOpen V) (h : HoleFree V) {v : E2} (hv : v ≠ 0) {g : E2 → ℝ}
    (hg : ContinuousOn g V)
    (hmono : ∀ x, ∀ s : ℝ, 0 < s → segment ℝ x (x + s • v) ⊆ V → g x < g (x + s • v)) (b : ℝ) :
    HoleFree {x ∈ V | g x < b} := by
  have hopen : IsOpen {x ∈ V | g x < b} := hg.isOpen_inter_preimage hV isOpen_Iio
  rw [holeFree_iff_windingNumber hopen]
  rw [holeFree_iff_windingNumber hV] at h
  intro p ω hω z hz
  by_contra hne
  have hzV : z ∈ V := by
    by_contra hzV
    exact hne (h p ω (fun t => (hω t).1) z hzV)
  have hgz : b ≤ g z := not_lt.1 fun hlt => hz ⟨hzV, hlt⟩
  -- the first point of the path on the half line
  set T : Set ℝ := Ici 0 ∩ (fun s : ℝ => z + s • v) ⁻¹' range ω with hT
  have hTc : IsClosed T := isClosed_Ici.inter
    ((isCompact_range ω.continuous).isClosed.preimage (by fun_prop))
  have hTne : T.Nonempty := by
    by_contra hemp
    refine hne (windingNumber_eq_zero_of_halfLine hv fun t s hs ht => hemp ⟨s, hs, t, ht⟩)
  have hTb : BddBelow T := ⟨0, fun s hs => hs.1⟩
  obtain ⟨hs0, t, ht⟩ := hTc.csInf_mem hTne hTb
  set s₁ := sInf T with hs₁
  have hzω : ∀ t, ω t ≠ z := fun t ht => hz (ht ▸ hω t)
  have hs1 : 0 < s₁ := lt_of_le_of_ne hs0 fun h0 => hzω t (by rw [ht]; simp [← h0])
  have hseg : segment ℝ z (z + s₁ • v) ⊆ V := by
    rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
    have e : c • z + d • (z + s₁ • v) = z + (d * s₁) • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hcd, one_smul, smul_smul]
    rw [e]
    rcases hd.eq_or_lt with rfl | hd0
    · simpa using hzV
    rcases (by linarith : d ≤ 1).eq_or_lt with rfl | hd1
    · rw [one_mul]
      change z + s₁ • v ∈ V
      have : ω t = z + s₁ • v := ht
      rw [← this]; exact (hω t).1
    by_contra hout
    refine hne (windingNumber_eq_zero_of_segment (z' := z + (d * s₁) • v) (fun t' ht' => ?_)
      (h p ω (fun t => (hω t).1) _ hout))
    obtain ⟨c', d', hc', hd', hcd', e'⟩ := ht'
    have e2 : c' • z + d' • (z + (d * s₁) • v) = z + (d' * (d * s₁)) • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hcd', one_smul, smul_smul]
    have hmem : d' * (d * s₁) ∈ T := ⟨by simp only [mem_Ici]; positivity, t', by rw [← e', e2]⟩
    have h1 := csInf_le hTb hmem
    have h2 : d * s₁ < s₁ := by nlinarith
    have h3 : d' * (d * s₁) ≤ d * s₁ :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have h1 := hmono z s₁ hs1 hseg
  have h2 : g (z + s₁ • v) < b := by
    have : ω t = z + s₁ • v := ht
    rw [← this]; exact (hω t).2
  linarith

/-- **Paper `lem:hole-free`** Let `V, V' ⊂ ℝ²` be open and hole-free.
Then `V ∩ V'` is hole-free, and so is the image of `V` under a homeomorphism onto a (open) subset
`V''` of `ℝ²`.
Moreover, let `v` be a unit vector and `g : V → ℝ` a continuous function, strictly increasing along each
segment contained in `V` and parallel to `v`, oriented by `v`. Then, for each `b`, the sets
`{g < b}` and `{g > b}` are hole-free. -/
theorem holeFree_operations {V V' : Set E2} (hV : IsOpen V) (hV' : IsOpen V') (h : HoleFree V)
    (h' : HoleFree V') :
    (HoleFree (V ∩ V') ∧ ∀ V'' : Set E2, (V ≃ₜ V'') → HoleFree V'') ∧
    ∀ (v : E2) (g : E2 → ℝ), ‖v‖ = 1 → ContinuousOn g V →
      (∀ x, ∀ s : ℝ, 0 < s → segment ℝ x (x + s • v) ⊆ V → g x < g (x + s • v)) →
      ∀ b : ℝ, HoleFree {x ∈ V | g x < b} ∧ HoleFree {x ∈ V | b < g x} := by
  refine ⟨⟨h.inter hV hV' h', fun _ e => h.image e⟩, fun v g hv hg hmono b => ?_⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  refine ⟨h.sublevel hV hv0 hg hmono b, ?_⟩
  have := h.sublevel hV (neg_ne_zero.2 hv0) (g := fun x => -g x) hg.neg (fun x s hs hseg => by
    have e : x + s • -v + s • v = x := by module
    have := hmono (x + s • -v) s hs (by rw [e, segment_symm]; exact hseg)
    rw [e] at this
    exact neg_lt_neg this) (-b)
  simpa only [neg_lt_neg_iff] using this

end Billiard3D

end
