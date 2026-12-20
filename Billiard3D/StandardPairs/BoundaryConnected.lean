module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Connected.HausdorffMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Billiard3D.StandardPairs.StandardGraph

/-!
# The boundary of a bounded simply connected plane domain is connected (Paper, `lem:domains` (a))

The paper quotes Rudin (the complement of a bounded simply connected open set is connected) and
Kuratowski (the plane is unicoherent). Here both facts are proved, with the existence of
continuous logarithms of non vanishing functions on simply connected sets:

* `isPreconnected_inter_of_union_eq_univ`: if `A`, `B` are closed and connected and `A ∪ B = ℝ²`,
  then `A ∩ B` is connected;
* `isPreconnected_compl_of_isSimplyConnected`: if `D` is open, bounded and simply connected,
  then `ℝ² \ D` is connected;
* `isConnected_frontier`: `∂D` is connected.

The last section has two facts on the boundary of a bounded open set used for `lem:iso-layer` and
for `𝔰(ℓ) < ∞`: `exists_exit` (each half line from a point of `D` meets `∂D`) and
`volume_layer_le` (the covering argument: `|{ξ ∈ D : dist(ξ, ℝ² \ D) ≤ ε}| ≤ 8π ε ℋ¹(∂D)` if `∂D`
is connected).
-/

@[expose] public section

open Set Filter Topology Complex MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The identification of `ℝ²` with `ℂ`. -/
def toC (x : E2) : ℂ := ⟨x 0, x 1⟩

lemma continuous_toC : Continuous toC := by
  have h : toC = fun x : E2 => (x 0 : ℂ) + (x 1 : ℂ) * I := by
    ext x; simp [toC, Complex.mk_eq_add_mul_I]
  rw [h]; fun_prop

lemma toC_injective : Function.Injective toC := fun x y h => by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma norm_toC (x : E2) : ‖toC x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [toC, Fin.sum_univ_two]

lemma isSimplyConnected_univ : IsSimplyConnected (univ : Set E2) :=
  (Homeomorph.Set.univ E2).toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

/-- A continuous function on `ℝ²` without zeros has a continuous logarithm. -/
lemma exists_log {g : E2 → ℂ} (hg : Continuous g) (h0 : ∀ x, g x ≠ 0) :
    ∃ H : E2 → ℂ, Continuous H ∧ ∀ x, Complex.exp (H x) = g x := by
  obtain ⟨H, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_univ
    isOpen_univ hg.continuousOn (by rintro ⟨x, -, hx⟩; exact h0 x hx)
  exact ⟨H, continuousOn_univ.1 h1, fun x => h2 (mem_univ x)⟩

/-- A continuous function on a connected set whose exponential is `1` is constant. -/
lemma eq_of_exp_eq_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℂ} (hf : ContinuousOn f S) (h1 : ∀ x ∈ S, Complex.exp (f x) = 1) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hc : (range fun n : ℤ => (n : ℂ) * (2 * Real.pi * I)).Countable := countable_range _
  refine hc.isTotallyDisconnected (f '' S) ?_ (hS.image f hf) (mem_image_of_mem f hx)
    (mem_image_of_mem f hy)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 z hz)
  exact ⟨n, hn.symm⟩

/-- The plane is unicoherent. -/
theorem isPreconnected_inter_of_union_eq_univ {A B : Set E2} (hA : IsClosed A) (hB : IsClosed B)
    (hA' : IsPreconnected A) (hB' : IsPreconnected B) (hAB : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  classical
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint (A ∩ B ∩ t) (A ∩ B ∩ t') := by
    rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, hne]
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    ((hA.inter hB).inter ht) ((hA.inter hB).inter ht') hdisj
  -- the function `exp (± iπf)`
  have hglue : ∀ z ∈ A ∩ B,
      Complex.exp (Real.pi * I * f z) = Complex.exp (-(Real.pi * I * f z)) := by
    intro z hz
    rcases hsub hz with h | h
    · simp [hf0 ⟨hz, h⟩]
    · simp [hf1 ⟨hz, h⟩, Complex.exp_neg]
  let g : E2 → ℂ := fun z =>
    if z ∈ A then Complex.exp (Real.pi * I * f z) else Complex.exp (-(Real.pi * I * f z))
  have hgA : ∀ z ∈ A, g z = Complex.exp (Real.pi * I * f z) := fun z hz => ite_eq_left hz
  have hgB : ∀ z ∈ B, g z = Complex.exp (-(Real.pi * I * f z)) := fun z hz => by
    by_cases h : z ∈ A
    · rw [hgA z h, hglue z ⟨h, hz⟩]
    · exact ite_eq_right h
  have hfc : Continuous fun z : E2 => ((f z : ℝ) : ℂ) := Complex.continuous_ofReal.comp f.continuous
  have hg : Continuous g := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact ContinuousOn.congr (by fun_prop) hgA
    · exact ContinuousOn.congr (by fun_prop) hgB
  obtain ⟨H, hH, hHg⟩ := exists_log hg fun z => by
    by_cases h : z ∈ A
    · rw [hgA z h]; exact Complex.exp_ne_zero _
    · have : g z = Complex.exp (-(Real.pi * I * f z)) := ite_eq_right h
      rw [this]; exact Complex.exp_ne_zero _
  have kA : H x - Real.pi * I * f x = H y - Real.pi * I * f y :=
    eq_of_exp_eq_one hA' (f := fun z => H z - Real.pi * I * f z) (by fun_prop)
      (fun z hz => by rw [Complex.exp_sub, hHg, hgA z hz, div_self (Complex.exp_ne_zero _)])
      hx.1 hy.1
  have kB : H x - -(Real.pi * I * f x) = H y - -(Real.pi * I * f y) :=
    eq_of_exp_eq_one hB' (f := fun z => H z - -(Real.pi * I * f z)) (by fun_prop)
      (fun z hz => by rw [Complex.exp_sub, hHg, hgB z hz, div_self (Complex.exp_ne_zero _)])
      hx.2 hy.2
  rw [hf0 ⟨hx, hxt⟩, hf1 ⟨hy, hyt⟩] at kA kB
  simp only [Pi.zero_apply, Pi.one_apply, ofReal_zero, ofReal_one, mul_zero, mul_one, neg_zero,
    sub_zero] at kA kB
  have : (Real.pi : ℂ) * I = 0 := by linear_combination (kA - kB) / 2
  simp [Real.pi_ne_zero] at this

/-- The circle of radius `R`. -/
def circ (R θ : ℝ) : E2 := !₂[R * Real.cos θ, R * Real.sin θ]

lemma continuous_circ (R : ℝ) : Continuous (circ R) := by
  unfold circ; fun_prop

lemma toC_circ (R θ : ℝ) : toC (circ R θ) = R * Complex.exp (θ * I) := by
  apply Complex.ext <;> simp [toC, circ, Complex.exp_re, Complex.exp_im]

lemma norm_circ {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circ R θ‖ = R := by
  rw [← norm_toC, toC_circ, norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp [abs_of_nonneg hR]

/-- There is no continuous logarithm of `z - k` on a circle around `k`. -/
lemma no_log_on_circle {k : E2} {R : ℝ} (hk : ‖k‖ < R) {H : E2 → ℂ} (hH : Continuous H)
    (h : ∀ θ, Complex.exp (H (circ R θ)) = toC (circ R θ) - toC k) : False := by
  have hR : 0 < R := (norm_nonneg k).trans_lt hk
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set w : ℝ → ℂ := fun θ => 1 - toC k * Complex.exp (-(θ * I)) / R with hw
  have hslit : ∀ θ, w θ ∈ Complex.slitPlane := by
    intro θ
    left
    have : ‖toC k * Complex.exp (-(θ * I)) / R‖ < 1 := by
      rw [norm_div, norm_mul, norm_toC, ← neg_mul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, div_lt_one hR]
      exact hk
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (toC k * Complex.exp (-(θ * I)) / R))).2
    simp only [hw, Complex.sub_re, Complex.one_re]
    linarith
  have hwc : Continuous w := by fun_prop
  have hfac : ∀ θ : ℝ, toC (circ R θ) - toC k = R * Complex.exp (θ * I) * w θ := by
    intro θ
    have : Complex.exp (θ * I) * Complex.exp (-(θ * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [toC_circ, hw]
    field_simp
    linear_combination toC k * this
  have key := eq_of_exp_eq_one (S := (univ : Set ℝ)) isPreconnected_univ
    (f := fun θ => H (circ R θ) - θ * I - Complex.log R - Complex.log (w θ)) (by
      refine Continuous.continuousOn ?_
      have h1 : Continuous fun θ => Complex.log (w θ) := hwc.clog hslit
      have h2 := hH.comp (continuous_circ R)
      have h3 : Continuous fun θ : ℝ => (θ : ℂ) * I := by fun_prop
      exact ((h2.sub h3).sub continuous_const).sub h1)
    (fun θ _ => by
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, h, hfac, Complex.exp_log hRC,
        Complex.exp_log (Complex.slitPlane_ne_zero (hslit θ))]
      have := Complex.slitPlane_ne_zero (hslit θ)
      have := Complex.exp_ne_zero (θ * I)
      field_simp) (mem_univ 0) (mem_univ (2 * Real.pi))
  have e1 : circ R (2 * Real.pi) = circ R 0 := by simp [circ]
  have e2 : w (2 * Real.pi) = w 0 := by
    have : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * I)) = 1 := by
      rw [Complex.exp_neg]; push_cast; rw [Complex.exp_two_pi_mul_I, inv_one]
    simp only [hw, this]; simp
  simp only [e1, e2] at key
  have : ((2 * Real.pi : ℝ) : ℂ) * I = 0 := by
    linear_combination key + (by simp : ((0 : ℝ) : ℂ) * I = 0)
  simp [Real.pi_ne_zero] at this

/-- The complement of a bounded simply connected open set is connected. -/
theorem isPreconnected_compl_of_isSimplyConnected {D : Set E2} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hs : IsSimplyConnected D) : IsPreconnected Dᶜ := by
  classical
  -- it suffices to exclude a separation `K ∪ L` in which `L` contains a large circle
  have main : ∀ K L : Set E2, IsClosed K → IsClosed L → Disjoint K L → K ∪ L = Dᶜ →
      ∀ k ∈ K, ∀ R, ‖k‖ < R → (∀ θ, circ R θ ∈ L) → False := by
    intro K L hK hL hKL hun k hk R hkR hcirc
    obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hK hL hKL
    have hkD : k ∉ D := by
      have : k ∈ Dᶜ := hun ▸ Or.inl hk
      exact this
    obtain ⟨h, hhc, hhe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hD
      (g := fun z => toC z - toC k) (continuous_toC.sub continuous_const).continuousOn (by
        rintro ⟨z, hz, hz0⟩
        exact hkD (toC_injective (sub_eq_zero.1 hz0) ▸ hz))
    let ψ : ℝ → ℝ := fun s => max 0 (min 1 (3 * s - 1))
    have hψ : Continuous ψ := by fun_prop
    have hψ0 : ∀ s < 1 / 3, ψ s = 0 := fun s hs' =>
      max_eq_left ((min_le_right _ _).trans (by linarith))
    have hψ1 : ∀ s > 2 / 3, ψ s = 1 := fun s hs' => by
      have : min 1 (3 * s - 1) = 1 := min_eq_left (by linarith)
      simp [ψ, this]
    let Φ : E2 → ℂ := fun z => if z ∈ D then Complex.exp (ψ (χ z) * h z)
      else if χ z < 1 / 2 then 1 else toC z - toC k
    have hΦD : ∀ z ∈ D, Φ z = Complex.exp (ψ (χ z) * h z) := fun z hz => ite_eq_left hz
    have hΦK : ∀ z, χ z < 1 / 3 → Φ z = 1 := by
      intro z hz
      by_cases hzD : z ∈ D
      · rw [hΦD z hzD, hψ0 _ hz]; simp
      · simp only [Φ, ite_eq_right hzD]; rw [ite_eq_left (by linarith)]
    have hΦL : ∀ z, 2 / 3 < χ z → Φ z = toC z - toC k := by
      intro z hz
      by_cases hzD : z ∈ D
      · rw [hΦD z hzD, hψ1 _ hz]
        simpa using hhe hzD
      · simp only [Φ, ite_eq_right hzD]; rw [ite_eq_right (by linarith)]
    have hcase : ∀ z ∉ D, z ∈ K ∨ z ∈ L := fun z hz => by
      have : z ∈ K ∪ L := hun ▸ hz
      exact this
    have hΦc : Continuous Φ := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hzD : z ∈ D
      · have h1 : ContinuousAt (fun z => Complex.exp (ψ (χ z) * h z)) z := by
          have := hhc.continuousAt (hD.mem_nhds hzD)
          have h2 : ContinuousAt (fun z => ((ψ (χ z) : ℝ) : ℂ)) z :=
            (Complex.continuous_ofReal.comp (hψ.comp χ.continuous)).continuousAt
          exact (h2.mul this).cexp
        exact h1.congr (by filter_upwards [hD.mem_nhds hzD] with y hy using (hΦD y hy).symm)
      · rcases hcase z hzD with hz | hz
        · have : {y | χ y < 1 / 3} ∈ 𝓝 z :=
            (isOpen_lt χ.continuous continuous_const).mem_nhds (by simp [hχ0 hz])
          exact (continuousAt_const (y := (1 : ℂ))).congr
            (by filter_upwards [this] with y hy using (hΦK y hy).symm)
        · have : {y | 2 / 3 < χ y} ∈ 𝓝 z :=
            (isOpen_lt continuous_const χ.continuous).mem_nhds (by
              simp only [mem_ofPred_eq, hχ1 hz, Pi.one_apply]; norm_num)
          exact (continuous_toC.sub continuous_const).continuousAt.congr
            (by filter_upwards [this] with y hy using (hΦL y hy).symm)
    obtain ⟨H, hH, hHe⟩ := exists_log hΦc fun z => by
      by_cases hzD : z ∈ D
      · rw [hΦD z hzD]; exact Complex.exp_ne_zero _
      · rcases hcase z hzD with hz | hz
        · rw [hΦK z (by simp [hχ0 hz])]; exact one_ne_zero
        · rw [hΦL z (by simp only [hχ1 hz, Pi.one_apply]; norm_num)]
          intro h0
          exact (disjoint_left.1 hKL hk) (toC_injective (sub_eq_zero.1 h0) ▸ hz)
    refine no_log_on_circle hkR hH fun θ => ?_
    rw [hHe, hΦL _ (by simp only [hχ1 (hcirc θ), Pi.one_apply]; norm_num)]
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hK := hD.isClosed_compl.inter ht
  have hL := hD.isClosed_compl.inter ht'
  have hdisj : Disjoint (Dᶜ ∩ t) (Dᶜ ∩ t') := by
    rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, hne]
  have hun : Dᶜ ∩ t ∪ Dᶜ ∩ t' = Dᶜ := by
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hsub
  obtain ⟨r, hr⟩ := hb.exists_norm_le
  set R := max r (max ‖x‖ ‖y‖) + 1 with hRdef
  have hrR : r < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hxR : ‖x‖ < R := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hyR : ‖y‖ < R := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hxR.le
  have hcD : range (circ R) ⊆ Dᶜ := by
    rintro _ ⟨θ, rfl⟩ hmem
    have := hr _ hmem
    rw [norm_circ hR0] at this
    linarith
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (continuous_circ R)) _ _ hK hL (hcD.trans hun.ge)
    (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact main _ _ hL hK hdisj.symm (by rw [union_comm, hun]) y ⟨hy, hyt⟩ R hyR
      fun θ => h (mem_range_self θ)
  · exact main _ _ hK hL hdisj hun x ⟨hx, hxt⟩ R hxR fun θ => h (mem_range_self θ)

/-- Paper `lem:domains` (a) (the whole lemma is `domains` in `Domains.lean`). The boundary of a bounded, simply connected open
set `D ⊂ ℝ²` is connected. The paper quotes Rudin and Kuratowski; the proof here is self-contained. -/
theorem isConnected_frontier {D : Set E2} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hs : IsSimplyConnected D) : IsConnected (frontier D) := by
  constructor
  · rw [nonempty_frontier_iff]
    refine ⟨hs.nonempty, fun h => ?_⟩
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ E2 hb
  · rw [frontier_eq_closure_inter_closure, hD.isClosed_compl.closure_eq]
    refine isPreconnected_inter_of_union_eq_univ isClosed_closure hD.isClosed_compl
      hs.isPathConnected.isConnected.isPreconnected.closure
      (isPreconnected_compl_of_isSimplyConnected hD hb hs) ?_
    exact eq_univ_of_univ_subset ((union_compl_self D).ge.trans
      (union_subset_union_left _ subset_closure))

/-! ## Half lines and layers -/

/-- A connected set that meets the open set `D` and is not contained in it meets `∂D`. -/
lemma exists_mem_frontier {D S : Set E2} (hD : IsOpen D) (hS : IsPreconnected S) {x y : E2}
    (hx : x ∈ S) (hxD : x ∈ D) (hy : y ∈ S) (hyD : y ∉ D) : ∃ z ∈ S, z ∈ frontier D := by
  by_contra! hne
  have hsub : S ⊆ D ∪ (closure D)ᶜ := fun z hz => by
    by_cases h : z ∈ D
    · exact Or.inl h
    · refine Or.inr fun hc => hne z hz ?_
      rw [hD.frontier_eq]; exact ⟨hc, h⟩
  have hdisj : Disjoint D (closure D)ᶜ := disjoint_compl_right.mono_left subset_closure
  exact hyD (hS.subset_left_of_subset_union hD isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hx, hxD⟩ hy)

/-- Each half line from a point of the bounded open set `D` meets `∂D`. -/
lemma exists_exit {D : Set E2} (hD : IsOpen D) (hb : Bornology.IsBounded D) {ξ w : E2}
    (hξ : ξ ∈ D) (hw : w ≠ 0) : ∃ s : ℝ, 0 ≤ s ∧ ξ + s • w ∈ frontier D := by
  obtain ⟨r, hr⟩ := hb.exists_norm_le
  have hw' := norm_pos_iff.2 hw
  have hS : IsPreconnected ((fun s : ℝ => ξ + s • w) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  set t : ℝ := (|r| + ‖ξ‖ + 1) / ‖w‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hout : ξ + t • w ∉ D := fun hmem => by
    have h1 := hr _ hmem
    have h2 := norm_sub_norm_le (t • w) (-ξ)
    rw [norm_neg, sub_neg_eq_add, add_comm (t • w), norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
      ht, div_mul_cancel₀ _ hw'.ne'] at h2
    linarith [le_abs_self r]
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ := exists_mem_frontier hD hS ⟨0, self_mem_Ici, by simp⟩ hξ
    ⟨t, ht0, rfl⟩ hout
  exact ⟨s, hs, hz⟩

/-- The area of the layer of width `ε` along the boundary of a bounded open set with connected
boundary is at most `8π ε ℋ¹(∂D)` (proof of Paper `lem:iso-layer`). -/
theorem volume_layer_le {D : Set E2} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hne : D.Nonempty) (hconn : IsPreconnected (frontier D)) (hfin : μH[1] (frontier D) < ∞)
    {ε : ℝ} (hε : 0 < ε) :
    volume {ξ | ξ ∈ D ∧ Metric.infDist ξ Dᶜ ≤ ε} ≤
      ENNReal.ofReal (8 * Real.pi * ε) * μH[1] (frontier D) := by
  classical
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hw : (EuclideanSpace.single 0 1 : E2) ≠ 0 := by simp
  obtain ⟨s₀, -, hx₀⟩ := exists_exit hD hb hξ₀ hw
  set x₀ := ξ₀ + s₀ • (EuclideanSpace.single 0 1 : E2)
  have hbf : Bornology.IsBounded (frontier D) := hb.closure.subset frontier_subset_closure
  have hπ := Real.pi_pos
  by_cases hfar : ∀ x ∈ frontier D, ∃ y ∈ frontier D, ε / 2 ≤ dist x y
  · -- each disk of radius `ε/2` contains a part of the boundary of length at least `ε/2`
    have hdisk : ∀ x ∈ frontier D,
        ENNReal.ofReal (ε / 2) ≤ μH[1] (frontier D ∩ Metric.eball x (ENNReal.ofReal (ε / 2))) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hfar x hx
      refine hconn.le_hausdorffMeasure_of_le_edist hx hy ?_
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy
    -- a separated set has at most `2 ℋ¹(∂D) / ε` elements
    let Sep : Finset E2 → Prop := fun s =>
      (∀ x ∈ s, x ∈ frontier D) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y
    have hcard : ∀ s, Sep s → s.card * ENNReal.ofReal (ε / 2) ≤ μH[1] (frontier D) := by
      intro s hs
      calc s.card * ENNReal.ofReal (ε / 2) = ∑ _x ∈ s, ENNReal.ofReal (ε / 2) := by simp
        _ ≤ ∑ x ∈ s, μH[1] (frontier D ∩ Metric.eball x (ENNReal.ofReal (ε / 2))) :=
            Finset.sum_le_sum fun x hx => hdisk x (hs.1 x hx)
        _ = μH[1] (⋃ x ∈ s, frontier D ∩ Metric.eball x (ENNReal.ofReal (ε / 2))) := by
            refine (measure_biUnion_finset (fun x hx y hy hxy => ?_) fun x _ =>
              isClosed_frontier.measurableSet.inter Metric.isOpen_eball.measurableSet).symm
            refine Disjoint.mono inter_subset_right inter_subset_right
              (Metric.eball_disjoint ?_)
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, edist_dist]
            exact ENNReal.ofReal_le_ofReal (hs.2 x hx y hy hxy)
        _ ≤ μH[1] (frontier D) := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt
      (ENNReal.ofReal_pos.2 (half_pos hε)).ne' hfin.ne
    have hbdd : ∀ n ∈ {n | ∃ s, Sep s ∧ s.card = n}, n ≤ N := by
      rintro _ ⟨s, hs, rfl⟩
      by_contra! hlt
      refine absurd ((hcard s hs).trans_lt hN) (not_lt.2 ?_)
      gcongr
    -- a maximal separated set
    obtain ⟨s, hs, hsc⟩ := Nat.sSup_mem (s := {n | ∃ s, Sep s ∧ s.card = n})
      ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩ ⟨N, hbdd⟩
    have hcov : ∀ x ∈ frontier D, ∃ y ∈ s, dist x y < ε := by
      intro x hx
      by_contra! hno
      have hxs : x ∉ s := fun h => by have := hno x h; rw [dist_self] at this; linarith
      have hs' : Sep (insert x s) := by
        refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
        · rcases Finset.mem_insert.1 hy with rfl | h
          · exact hx
          · exact hs.1 y h
        · rcases Finset.mem_insert.1 hy with rfl | h <;>
            rcases Finset.mem_insert.1 hz with rfl | h'
          · exact absurd rfl hyz
          · exact hno z h'
          · rw [dist_comm]; exact hno y h
          · exact hs.2 y h z h' hyz
      have := le_csSup (⟨N, hbdd⟩ : BddAbove {n | ∃ s, Sep s ∧ s.card = n}) ⟨_, hs', rfl⟩
      rw [Finset.card_insert_of_notMem hxs, ← hsc] at this
      omega
    -- the disks of radius `2ε` cover the layer
    have hsub : {ξ | ξ ∈ D ∧ Metric.infDist ξ Dᶜ ≤ ε} ⊆ ⋃ x ∈ s, Metric.ball x (2 * ε) := by
      rintro ξ ⟨hξ, hξε⟩
      have hcne : (Dᶜ).Nonempty := ⟨x₀, fun h => by
        rw [hD.frontier_eq] at hx₀; exact hx₀.2 h⟩
      obtain ⟨y, hy, hdy⟩ := hD.isClosed_compl.exists_infDist_eq_dist hcne ξ
      obtain ⟨z, hz, hzf⟩ := exists_mem_frontier hD (convex_segment ξ y).isPreconnected
        (left_mem_segment ℝ ξ y) hξ (right_mem_segment ℝ ξ y) hy
      have h1 : dist ξ z ≤ dist ξ y := by
        have := dist_add_dist_of_mem_segment hz
        linarith [dist_nonneg (x := z) (y := y)]
      obtain ⟨x, hx, hxz⟩ := hcov z hzf
      refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
      rw [Metric.mem_ball]
      linarith [dist_triangle ξ z x]
    calc volume {ξ | ξ ∈ D ∧ Metric.infDist ξ Dᶜ ≤ ε}
        ≤ ∑ x ∈ s, volume (Metric.ball x (2 * ε)) :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = s.card * ENNReal.ofReal (4 * Real.pi * ε ^ 2) := by
          rw [Finset.sum_congr rfl fun x _ => ?_, Finset.sum_const, nsmul_eq_mul]
          rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (8 * Real.pi * ε) * (s.card * ENNReal.ofReal (ε / 2)) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ _ := by gcongr; exact hcard s hs
  · -- the boundary, hence `D`, is contained in a small disk
    push Not at hfar
    obtain ⟨x, hx, hxε⟩ := hfar
    set d := Metric.diam (frontier D)
    have hdε : d ≤ ε := by
      refine Metric.diam_le_of_forall_dist_le hε.le fun y hy z hz => ?_
      have h1 := hxε y hy
      have h2 := hxε z hz
      linarith [dist_triangle_left y z x]
    have hdH : ENNReal.ofReal d ≤ μH[1] (frontier D) :=
      ENNReal.ofReal_toReal_le.trans hconn.ediam_le_hausdorffMeasure
    have hsub : D ⊆ Metric.closedBall x d := by
      intro ξ hξ
      have hxξ : ξ - x ≠ 0 := fun h => by
        rw [sub_eq_zero.1 h] at hξ
        rw [hD.frontier_eq] at hx
        exact hx.2 hξ
      obtain ⟨s, hs, hsf⟩ := exists_exit hD hb hξ hxξ
      have h1 := Metric.dist_le_diam_of_mem hbf hsf hx
      have h2 : ξ + s • (ξ - x) - x = (1 + s) • (ξ - x) := by module
      rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine le_trans ?_ h1
      nlinarith [norm_nonneg (ξ - x)]
    have hd0 : 0 ≤ d := Metric.diam_nonneg
    calc volume {ξ | ξ ∈ D ∧ Metric.infDist ξ Dᶜ ≤ ε}
        ≤ volume (Metric.closedBall x d) := measure_mono fun ξ hξ => hsub hξ.1
      _ = ENNReal.ofReal (Real.pi * d) * ENNReal.ofReal d := by
          rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hd0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (8 * Real.pi * ε) * μH[1] (frontier D) := by
          gcongr
          nlinarith

end Billiard3D

end
