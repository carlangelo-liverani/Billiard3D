module

public import Billiard3D.WStep.DirectionsAligned

/-!
# The cuts of the straight grid (Paper `lem:cut-contribution`, the offset)

* `gridLines a l`: the union of the lines `{ζ₁ ∈ a₁ + lℤ}` and `{ζ₂ ∈ a₂ + lℤ}`.
* `lintegral_lines`: `∫_0^l (∑_j ∫_{ζ_k = s + jl} f dℋ¹) ds = ∫ f`, by Fubini's theorem.
* `exists_grid_offset`: if `∫ f ≤ 1` there is `a ∈ [0,l)²` with `∫_{gridLines a l} f dℋ¹ ≤ 2/l`.
* `Table.grid_cuts`, `Table.grid_cuts_one`: the choice of the offset in Paper `lem:cut-contribution`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- The lines of the straight grid with side `l` and offset `a`. -/
def gridLines (a : E2) (l : ℝ) : Set E2 :=
  {ζ | (∃ j : ℤ, ζ 0 = a 0 + j * l) ∨ ∃ j : ℤ, ζ 1 = a 1 + j * l}

/-- The integral on the line `{ζ_k = c}`. `p` is a parametrization of the plane such that `p(c,·)` is an
isometry on this line. -/
lemma lintegral_line {p : ℝ × ℝ → E2} (hp : ∀ c, Isometry fun y => p (c, y)) {k : Fin 2}
    (hr : ∀ c, range (fun y => p (c, y)) = {ζ | ζ k = c}) {f : E2 → ℝ≥0∞} (hf : Measurable f)
    (c : ℝ) : ∫⁻ ζ in {ζ : E2 | ζ k = c}, f ζ ∂μH[1] = ∫⁻ y, f (p (c, y)) := by
  rw [← hr c, ← (hp c).map_hausdorffMeasure (Or.inl zero_le_one), hausdorffMeasure_real,
    lintegral_map hf (hp c).continuous.measurable]

/-- `∫_0^l ∑_j G(s + jl) ds = ∫_ℝ G`. -/
lemma lintegral_tsum_translate {G : ℝ → ℝ≥0∞} (hG : Measurable G) {l : ℝ} (hl : 0 < l) :
    ∫⁻ s in Ico 0 l, ∑' j : ℤ, G (s + j * l) = ∫⁻ c, G c := by
  have hGj : ∀ j : ℤ, Measurable fun s => G (s + j * l) := fun j =>
    hG.comp (measurable_id.add_const _)
  rw [lintegral_tsum fun j => (hGj j).aemeasurable]
  have hU : ⋃ j : ℤ, Ico (j * l) (j * l + l) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌊x / l⌋, ?_, ?_⟩
    · have := Int.floor_le (x / l); rwa [le_div_iff₀ hl] at this
    · have := Int.lt_floor_add_one (x / l); rw [div_lt_iff₀ hl] at this; linarith
  have hd : Pairwise (Function.onFun Disjoint fun j : ℤ => Ico ((j : ℝ) * l) (j * l + l)) := by
    intro j j' hne
    refine disjoint_left.2 fun x h h' => hne ?_
    have h1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right (by linarith [h.1, h'.2]) hl.le
    have h2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith [h'.1, h.2]) hl.le
    have h3 : j < j' + 1 := by exact_mod_cast h1
    have h4 : j' < j + 1 := by exact_mod_cast h2
    omega
  rw [← setLIntegral_univ G, ← hU, lintegral_iUnion (fun j => measurableSet_Ico) hd]
  refine tsum_congr fun j => ?_
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_right_eq_self ((Ico ((j : ℝ) * l) (j * l + l)).indicator G) (j * l)]
  refine lintegral_congr fun s => ?_
  have : s ∈ Ico 0 l ↔ s + j * l ∈ Ico ((j : ℝ) * l) (j * l + l) := by
    simp only [mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hs : s ∈ Ico 0 l
  · rw [indicator_of_mem hs, indicator_of_mem (this.1 hs)]
  · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs (this.2 h)]

/-- The choice of one offset by averaging: there is `s ∈ [0,l)` such that the integral of `f` on the lines
`{ζ_k ∈ s + lℤ}` is at most `l⁻¹ ∫ f`. -/
lemma exists_offset {p : ℝ × ℝ → E2} (hpm : MeasurePreserving p) (hp : ∀ c, Isometry fun y => p (c, y))
    {k : Fin 2} (hr : ∀ c, range (fun y => p (c, y)) = {ζ | ζ k = c}) {f : E2 → ℝ≥0∞}
    (hf : Measurable f) {l : ℝ} (hl : 0 < l) :
    ∃ s ∈ Ico 0 l, ∫⁻ ζ in {ζ : E2 | ∃ j : ℤ, ζ k = s + j * l}, f ζ ∂μH[1] ≤
      (∫⁻ ζ, f ζ) / ENNReal.ofReal l := by
  have hfp : Measurable (f ∘ p) := hf.comp hpm.measurable
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun c => ∫⁻ y, f (p (c, y)) := ⟨_, rfl⟩
  have hGm : Measurable G := hG ▸ hfp.lintegral_prod_right'
  have e1 : ∫⁻ c, G c = ∫⁻ ζ, f ζ := by
    rw [← hpm.lintegral_comp hf, hG]
    exact (lintegral_prod _ hfp.aemeasurable).symm
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ≥0∞, H = fun s => ∑' j : ℤ, G (s + j * l) := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hH]; exact Measurable.tsum fun j => hGm.comp (measurable_id.add_const _)
  have hv : volume (Ico 0 l) = ENNReal.ofReal l := by rw [Real.volume_Ico, sub_zero]
  obtain ⟨s, hs, hle⟩ := exists_le_setLAverage (μ := volume) (s := Ico 0 l)
    (by rw [hv]; exact (ENNReal.ofReal_pos.2 hl).ne') (by rw [hv]; exact ENNReal.ofReal_ne_top)
    hHm.aemeasurable
  refine ⟨s, hs, ?_⟩
  rw [setLAverage_eq, hv, hH, lintegral_tsum_translate hGm hl, e1] at hle
  refine le_trans ?_ hle
  have : {ζ : E2 | ∃ j : ℤ, ζ k = s + j * l} = ⋃ j : ℤ, {ζ : E2 | ζ k = s + j * l} := by ext; simp
  rw [this]
  refine (lintegral_iUnion_le _ _).trans_eq (tsum_congr fun j => ?_)
  rw [lintegral_line hp hr hf, hG]

/-- If `∫ f ≤ 1` there is an offset `a ∈ [0,l)²` for which the integral of `f` on the lines of the straight
grid is at most `2 l⁻¹`. -/
theorem exists_grid_offset {f : E2 → ℝ≥0∞} (hf : Measurable f) (h1 : ∫⁻ ζ, f ζ ≤ 1) {l : ℝ}
    (hl : 0 < l) : ∃ a : E2, (a 0 ∈ Ico 0 l ∧ a 1 ∈ Ico 0 l) ∧
      ∫⁻ ζ in gridLines a l, f ζ ∂μH[1] ≤ ENNReal.ofReal (2 * l⁻¹) := by
  have m0 : MeasurePreserving (fun q : ℝ × ℝ => (!₂[q.1, q.2] : E2)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have m1 : MeasurePreserving (fun q : ℝ × ℝ => (!₂[q.2, q.1] : E2)) :=
    m0.comp Measure.measurePreserving_swap
  have i0 : ∀ c : ℝ, Isometry fun y : ℝ => (!₂[c, y] : E2) := fun c =>
    Isometry.of_dist_eq fun x y => by simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
      Real.sqrt_sq_eq_abs]
  have i1 : ∀ c : ℝ, Isometry fun y : ℝ => (!₂[y, c] : E2) := fun c =>
    Isometry.of_dist_eq fun x y => by simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
      Real.sqrt_sq_eq_abs]
  have r0 : ∀ c : ℝ, range (fun y : ℝ => (!₂[c, y] : E2)) = {ζ | ζ 0 = c} := fun c => by
    ext ζ
    constructor
    · rintro ⟨y, rfl⟩; simp
    · intro h; refine ⟨ζ 1, ?_⟩
      ext i; fin_cases i
      · simpa using (show ζ 0 = c from h).symm
      · simp
  have r1 : ∀ c : ℝ, range (fun y : ℝ => (!₂[y, c] : E2)) = {ζ | ζ 1 = c} := fun c => by
    ext ζ
    constructor
    · rintro ⟨y, rfl⟩; simp
    · intro h; refine ⟨ζ 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simpa using (show ζ 1 = c from h).symm
  obtain ⟨s, hs, ks⟩ := exists_offset m0 i0 r0 hf hl
  obtain ⟨s', hs', ks'⟩ := exists_offset m1 i1 r1 hf hl
  refine ⟨!₂[s, s'], ⟨by simpa using hs, by simpa using hs'⟩, ?_⟩
  have e : gridLines !₂[s, s'] l =
      {ζ : E2 | ∃ j : ℤ, ζ 0 = s + j * l} ∪ {ζ : E2 | ∃ j : ℤ, ζ 1 = s' + j * l} := by
    ext ζ; simp [gridLines]
  rw [e]
  refine (lintegral_union_le _ _ _).trans ((add_le_add ks ks').trans ?_)
  have hl' : (∫⁻ ζ, f ζ) / ENNReal.ofReal l ≤ ENNReal.ofReal l⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hl, ← one_div]
    exact ENNReal.div_le_div_right h1 _
  refine (add_le_add hl' hl').trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

namespace Table

variable {T : Table} {P : Params} {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ}
  {Ds : Set E2} {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {K : ℝ}

/-- The density Paper `eq:density1` on `𝓕^u_G(D_*)`: it is a Borel function, and its mass is the mass of
`D_*`. -/
lemma ChartStep.mass (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) :
    MeasurableSet (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds) ∧
    Measurable ((T.Fu ℓ.toStdGraph t R ξ₀ '' Ds).indicator fun y =>
      ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y)) ∧
    ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' Ds, ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) =
      ∫⁻ ξ in Ds, ENNReal.ofReal (ℓ.ρ ξ) := by
  classical
  obtain ⟨hinj, hopen, hY⟩ := inverse_of_expanding h.st.isOpen
    (fun x hx => h.st.contDiffAt_Fu (R := R) (ξ₀ := ξ₀) hx) (inv_pos.2 (P.νe_pos P.a_pos))
    fun x hx y hy => h.expansion_bound hx hy
  refine ⟨hopen.measurableSet, ?_, ?_⟩
  · rw [← piecewise_eq_indicator]
    refine ContinuousOn.measurable_piecewise (ENNReal.continuous_ofReal.comp_continuousOn ?_)
      continuousOn_const hopen.measurableSet
    refine ContinuousOn.mul ?_ fun y hy => ?_
    · refine (h.st.gen.continuousOn_ρ.mono h.st.subset).comp
        (fun y hy => (hY y hy).continuousAt.continuousWithinAt) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [(h.abs_det_Ups hξ).1]; exact hξ
    · exact (continuous_abs.continuousAt.comp (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hY y hy).continuousAt_fderiv one_ne_zero))).continuousWithinAt
  · rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h.st.isOpen.measurableSet
      (fun x hx => (h.hasFDerivAt_Fu hx).hasFDerivWithinAt) hinj]
    refine setLIntegral_congr_fun h.st.isOpen.measurableSet fun ξ hξ => ?_
    have hd := abs_pos.2 (h.det_ne_zero hξ)
    simp only [imPair]
    rw [(h.abs_det_Ups hξ).1, (h.abs_det_Ups hξ).2, ← ENNReal.ofReal_mul hd.le]
    congr 1; field_simp

/-- The straight grid in the proof of Paper `lem:cut-contribution`, in type N. Let `l₀ = δ/(2√2)`. Let `D_1` and `D_2` be
two disjoint sets `D_*` of Paper `sec:graph`, for the same step and the same chart, and let `A_1 ⊂ 𝓕^u_G(D_1)`,
`A_2 ⊂ 𝓕^u_G(D_2)` be Borel sets. In type N, `D_1 = D_c`, `D_2 = D_f`, `A_1 = D'_c`, `A_2 = D'_f`; in types F
and T, `D_1 = D`, `A_1 = 𝓕^u_G(D)` (see `grid_cuts_one`). Then there is an offset `a ∈ [0,l₀)²` such that the
total weight of the lines of the straight grid inside `A_1` and `A_2`, computed with the density Paper
`eq:density1`, is at most `2 l₀⁻¹ = 4√2 δ⁻¹`. -/
theorem grid_cuts {D₁ D₂ A₁ A₂ : Set E2} {K₁ K₂ : ℝ} (h₁ : T.ChartStep P ℓ t i z D₁ ξ₀ R K₁)
    (h₂ : T.ChartStep P ℓ t i z D₂ ξ₀ R K₂) (hd : Disjoint D₁ D₂) (m₁ : MeasurableSet A₁)
    (m₂ : MeasurableSet A₂) (s₁ : A₁ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' D₁)
    (s₂ : A₂ ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' D₂) :
    2 * (P.δ / (2 * √2))⁻¹ = 4 * √2 * P.δ⁻¹ ∧
    ∃ a : E2, (a 0 ∈ Ico 0 (P.δ / (2 * √2)) ∧ a 1 ∈ Ico 0 (P.δ / (2 * √2))) ∧
      ∫⁻ y in A₁ ∩ gridLines a (P.δ / (2 * √2)), ENNReal.ofReal ((T.imPair t R ξ₀ D₁ ℓ).ρ y) ∂μH[1] +
      ∫⁻ y in A₂ ∩ gridLines a (P.δ / (2 * √2)), ENNReal.ofReal ((T.imPair t R ξ₀ D₂ ℓ).ρ y) ∂μH[1] ≤
        ENNReal.ofReal (4 * √2 * P.δ⁻¹) := by
  have hδ := P.δ_pos
  have e : 2 * (P.δ / (2 * √2))⁻¹ = 4 * √2 * P.δ⁻¹ := by field_simp; norm_num
  refine ⟨e, ?_⟩
  -- the densities on `A_1` and `A_2`
  have key : ∀ {D A : Set E2} {K : ℝ}, T.ChartStep P ℓ t i z D ξ₀ R K → MeasurableSet A →
      A ⊆ T.Fu ℓ.toStdGraph t R ξ₀ '' D →
      Measurable (A.indicator fun y => ENNReal.ofReal ((T.imPair t R ξ₀ D ℓ).ρ y)) ∧
      ∫⁻ y, A.indicator (fun y => ENNReal.ofReal ((T.imPair t R ξ₀ D ℓ).ρ y)) y ≤
        ∫⁻ ξ in D, ENNReal.ofReal (ℓ.ρ ξ) := fun {D A K} h m s => by
    obtain ⟨-, k2, k3⟩ := h.mass
    constructor
    · have := k2.indicator m
      rwa [indicator_indicator, inter_eq_self_of_subset_left s] at this
    · rw [lintegral_indicator m, ← k3]
      exact lintegral_mono_set s
  obtain ⟨f1, g1⟩ := key h₁ m₁ s₁
  obtain ⟨f2, g2⟩ := key h₂ m₂ s₂
  have hmass : ∫⁻ y, (A₁.indicator (fun y => ENNReal.ofReal ((T.imPair t R ξ₀ D₁ ℓ).ρ y)) y +
      A₂.indicator (fun y => ENNReal.ofReal ((T.imPair t R ξ₀ D₂ ℓ).ρ y)) y) ≤ 1 := by
    rw [lintegral_add_left f1]
    refine (add_le_add g1 g2).trans ?_
    rw [← lintegral_union h₂.st.isOpen.measurableSet hd]
    refine (lintegral_mono_set (union_subset h₁.st.subset h₂.st.subset)).trans ?_
    have hg := h₁.st.gen
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_ρ, hg.integral_one,
      ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem hg.graph.measurableSet] with ξ hξ using (hg.ρ_pos ξ hξ).le
  obtain ⟨a, ha, hle⟩ := exists_grid_offset (f1.add f2) hmass (l := P.δ / (2 * √2)) (by positivity)
  refine ⟨a, ha, ?_⟩
  rw [← e]
  refine le_trans (le_of_eq ?_) hle
  simp only [Pi.add_apply]
  rw [lintegral_add_left f1, lintegral_indicator m₁, lintegral_indicator m₂,
    Measure.restrict_restrict m₁, Measure.restrict_restrict m₂]

/-- The straight grid in the proof of Paper `lem:cut-contribution`, in types F and T: one set `D_*`. -/
theorem grid_cuts_one (h : T.ChartStep P ℓ t i z Ds ξ₀ R K) :
    ∃ a : E2, (a 0 ∈ Ico 0 (P.δ / (2 * √2)) ∧ a 1 ∈ Ico 0 (P.δ / (2 * √2))) ∧
      ∫⁻ y in T.Fu ℓ.toStdGraph t R ξ₀ '' Ds ∩ gridLines a (P.δ / (2 * √2)),
        ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y) ∂μH[1] ≤ ENNReal.ofReal (4 * √2 * P.δ⁻¹) := by
  have hδ := P.δ_pos
  obtain ⟨k1, k2, k3⟩ := h.mass
  have hg := h.st.gen
  have hmass : ∫⁻ y, (T.Fu ℓ.toStdGraph t R ξ₀ '' Ds).indicator
      (fun y => ENNReal.ofReal ((T.imPair t R ξ₀ Ds ℓ).ρ y)) y ≤ 1 := by
    rw [lintegral_indicator k1, k3]
    refine (lintegral_mono_set h.st.subset).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_ρ, hg.integral_one,
      ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem hg.graph.measurableSet] with ξ hξ using (hg.ρ_pos ξ hξ).le
  obtain ⟨a, ha, hle⟩ := exists_grid_offset k2 hmass (l := P.δ / (2 * √2)) (by positivity)
  refine ⟨a, ha, ?_⟩
  rw [lintegral_indicator k1, Measure.restrict_restrict k1] at hle
  refine hle.trans_eq ?_
  congr 1; field_simp; norm_num

end Table

end Billiard3D
