module

public import Billiard3D.WStep.ChildCuts

/-!
# The old and the new boundary of a child (Paper `eq:old-new`, `eq:child-weight`)

For a child `U` that comes from `D_* = Ds`, let `V = V_U = Υ(U)` and let `F = F_U` be the extension of `𝓕^u_G`,
in the chart of `U`, to the closure of `V`.

* `Table.pOld`, `Table.pOldDir`, `Table.pNew`: the weights `P_U^{old}`, `P_{U,u}^{old}`, `P_U^{new}`.
* `Table.SideStep.child_data`: the standard pair `ℓ_U` and its boundary functionals, computed on `∂V`.
* `Table.SideStep.child_weight_le`: Paper `eq:child-weight`.
* `Table.SideStep.W_le`: its sum over the children, with Paper `eq:new-weight` for the new boundary.
* `Table.ChartExt.norm_ratio_le`: bounds for `‖DF t̂‖ / |det DF|` pass from `D_*` to its closure.
-/

@[expose] public section

open RealInnerProductSpace Gradient Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace Billiard3D

/-- If `V ⊂ D_*` is open, then `∂V = (∂V ∩ ∂D_*) ∪ (∂V ∩ D_*)`. -/
lemma lintegral_frontier_split {V Ds : Set E2} (hV : V ⊆ Ds) (hD : IsOpen Ds) (f : E2 → ℝ≥0∞) :
    ∫⁻ x in frontier V, f x ∂μH[1] = ∫⁻ x in frontier V ∩ frontier Ds, f x ∂μH[1] +
      ∫⁻ x in frontier V ∩ Ds, f x ∂μH[1] := by
  rw [← lintegral_union (isClosed_frontier.measurableSet.inter hD.measurableSet)]
  · congr 2
    rw [← inter_union_distrib_left, hD.frontier_eq, sdiff_union_self, eq_comm, inter_eq_left]
    exact fun x hx => .inl (closure_mono hV (frontier_subset_closure hx))
  · refine disjoint_left.2 fun x h1 h2 => ?_
    have := h1.2
    rw [hD.frontier_eq] at this
    exact this.2 h2.2

namespace Table

variable {T : Table} {P : Params} {ℓ₀ ℓ : StdPair} {s t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ₀ : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {𝒟 : T.CutData P} {𝒮 : Set (Set E2)}

/-- A bound for `‖DF t̂‖ / |det DF|` on `D_*` passes to `S`. -/
lemma ChartExt.norm_ratio_le {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds ξ₀ R F)
    (h : T.StarStep P ℓ t i z Ds) {u : E2} {g : ℝ} {x : E2} (hx : x ∈ T.starCl ℓ.toStdGraph t i z Ds)
    (hle : ∀ y ∈ Ds, ‖fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y u‖ /
      |(fderiv ℝ (T.Fu ℓ.toStdGraph t R ξ₀) y).det| ≤ g) :
    ‖fderiv ℝ F x u‖ / |(fderiv ℝ F x).det| ≤ g := by
  obtain ⟨q, hq⟩ : ∃ q, q = fderiv ℝ F x u := ⟨_, rfl⟩
  obtain ⟨v, hv1, hv⟩ : ∃ v : E2, ‖v‖ ≤ 1 ∧ |⟪q, v⟫| = ‖q‖ := by
    rcases eq_or_ne q 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have h1 := norm_ne_zero_iff.2 h0
      refine ⟨‖q‖⁻¹ • q, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ h1, abs_norm]
  have := hF.ratio_le h (u := u) (v := v) hx (g := fun _ => g) continuousAt_const fun y hy =>
    (div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv1)) (abs_nonneg _)).trans (hle y hy)
  rwa [← hq, hv, hq] at this

/-- The chart of the child `U`, based at `ξ_U = Υ(ζ_U) ∈ D_*`, is a reference chart. -/
lemma SideStep.child_ref (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (U : components 𝒮) : T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U) ∈ Ds ∧
    T.RefStep P ℓ t i z Ds (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) := by
  have k := (h.child_dom U rfl).2.1 (mem_image_of_mem _ (ch.base_mem U))
  exact ⟨k, h.ref.st, h.ref.small, h.ref.st.subset k, ch.rot_eq U⟩

/-- The weight of the child `U` in `W(Φ_t ℓ)`: the pair `ℓ_U` can be replaced by a standard pair `ℓ'`, whose
boundary functionals are computed on `∂V`, `V = Υ(U)`, in the chart of the child. -/
lemma SideStep.child_data (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) (U : components 𝒮) {V : Set E2} (hV : V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) F) :
    ∃ ℓ', P.IsGenStdPair ℓ' ∧
      w.pairW ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U) = w.pairW ℓ' ∧
      ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
          ENNReal.ofReal ℓ'.bdry =
        ∫⁻ x in frontier V, ENNReal.ofReal (ℓ.ρbar x) *
          cwt F (Billiard3D.unitNormal (frontier V)) x ∂μH[1] ∧
      ∀ u : E2, ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
          ENNReal.ofReal (ℓ'.dirBdry u) =
        ∫⁻ x in frontier V, ENNReal.ofReal (ℓ.ρbar x) *
          cwtDir F (Billiard3D.unitNormal (frontier V)) u x ∂μH[1] := by
  obtain ⟨-, ℓ', hs, hg⟩ := children_densities h.hZ h.hc h.hδ h.h₀ h.hr₀ h.hd h.hℓ h.ref h.hS ch U
  obtain ⟨-, v2, -, v4, v5⟩ := h.child_dom U hV
  subst hV
  have hg' := hg.isGen.toIsGenStdPair
  obtain ⟨k1, k2⟩ := h.ref.st.child_weight v4 v2 v5 (mem_image_of_mem _ (ch.base_mem U))
    (ch.rot_eq U) hF hs hg'
  exact ⟨ℓ', hg', (hs.pairW_eq w).symm, k1, k2⟩

/-! ## The weights of the old and of the new boundary -/

/-- **Paper `eq:old-new`** (part 1 of 3) `P_U^{old} = ∫_{∂V ∩ ∂D_*} ρ ‖T_U t̂‖ / |det T_U| dℋ¹`, with `V = V_U`,
`T_U = DF`. The integral is on `∂V ∩ ∂D_*` as in the paper: on `∂V` one has `h < 0` if the points of `D_*` collide. -/
def pOld (ℓ : StdPair) (Ds V : Set E2) (F : E2 → E2) : ℝ≥0∞ :=
  ∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) *
    cwt F (Billiard3D.unitNormal (frontier V)) x ∂μH[1]

/-- **Paper `eq:old-new`** (part 2 of 3) `P_{U,u}^{old} = ∫_{∂V ∩ ∂D_*} ρ |⟨n̂, T_U⁻¹ u⟩| dℋ¹`. The integrand is
written as `|⟨T_U t̂, u^⊥⟩| / |det T_U|`, which is the same number. -/
def pOldDir (ℓ : StdPair) (Ds V : Set E2) (F : E2 → E2) (u : E2) : ℝ≥0∞ :=
  ∫⁻ x in frontier V ∩ frontier Ds, ENNReal.ofReal (ℓ.ρbar x) *
    cwtDir F (Billiard3D.unitNormal (frontier V)) u x ∂μH[1]

/-- **Paper `eq:old-new`** (part 3 of 3) `P_U^{new} = ∫_{∂V ∩ D_*} ρ ‖T_U t̂‖ / |det T_U| dℋ¹`. -/
def pNew (ℓ : StdPair) (Ds V : Set E2) (F : E2 → E2) : ℝ≥0∞ :=
  ∫⁻ x in frontier V ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
    cwt F (Billiard3D.unitNormal (frontier V)) x ∂μH[1]

/-- **Paper `eq:child-weight`** (first claim of Paper `lem:child-weight`) For each child `U` that comes from `D_*`
and each unit vector `u`, `p_U W(ℓ_U) ≤ P_U^{old} + Λ P_{U,u}^{old} + (1 + Λ) P_U^{new}`. -/
theorem SideStep.child_weight_le (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) (U : components 𝒮) {V : Set E2} (hV : V = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : E2 → E2} (hF : T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) F) {u : E2} (hu : ‖u‖ = 1) :
    ENNReal.ofReal ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) *
        ENNReal.ofReal (w.pairW ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).pair U)) ≤
      pOld ℓ Ds V F + ENNReal.ofReal w.Λ * pOldDir ℓ Ds V F u +
        ENNReal.ofReal (1 + w.Λ) * pNew ℓ Ds V F := by
  obtain ⟨ℓ', g1, g2, g3, g4⟩ := h.child_data ch w U hV hF
  obtain ⟨-, v2, -, -, -⟩ := h.child_dom U hV
  have hDo := h.ref.st.isOpen
  have hK0 : 0 ≤ w.Λ := w.Λ_pos.le
  rw [g2]
  generalize ((sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).p U) = p at g3 g4 ⊢
  have hN2 : ∫⁻ x in frontier V ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
      cwtDir F (Billiard3D.unitNormal (frontier V)) u x ∂μH[1] ≤ pNew ℓ Ds V F :=
    lintegral_mono fun x => mul_le_mul_right (cwtDir_le_cwt hu x) _
  calc ENNReal.ofReal p * ENNReal.ofReal (w.pairW ℓ')
      ≤ ENNReal.ofReal p * ENNReal.ofReal ℓ'.bdry +
          ENNReal.ofReal w.Λ * (ENNReal.ofReal p * ENNReal.ofReal (ℓ'.dirBdry u)) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul hK0, ← mul_add, ← ENNReal.ofReal_add g1.bdry_nonneg
          (mul_nonneg hK0 (g1.dirBdry_nonneg u))]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (w.pairW_le_add g1 hu)) _
    _ = (pOld ℓ Ds V F + ENNReal.ofReal w.Λ * pOldDir ℓ Ds V F u) +
          (pNew ℓ Ds V F + ENNReal.ofReal w.Λ * ∫⁻ x in frontier V ∩ Ds, ENNReal.ofReal (ℓ.ρbar x) *
            cwtDir F (Billiard3D.unitNormal (frontier V)) u x ∂μH[1]) := by
        rw [g3, g4, lintegral_frontier_split v2 hDo, lintegral_frontier_split v2 hDo, pOld, pOldDir, pNew]
        ring
    _ ≤ (pOld ℓ Ds V F + ENNReal.ofReal w.Λ * pOldDir ℓ Ds V F u) +
          (pNew ℓ Ds V F + ENNReal.ofReal w.Λ * pNew ℓ Ds V F) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_add zero_le_one hK0, ENNReal.ofReal_one]; ring

/-- The sum of Paper `eq:child-weight` over the children that come from `D_*`, with a unit vector `v_U` for each
child, and with Paper `eq:new-weight` for the new boundary. -/
theorem SideStep.W_le (h : T.SideStep P ℓ₀ s ℓ t i z Ds ξ₀ R 𝒟 𝒮) (ch : T.Charts ℓ t Ds ξ₀ R 𝒮)
    (w : WParams) {V : components 𝒮 → Set E2} (hV : ∀ U, V U = T.Ups ℓ.toStdGraph t R ξ₀ Ds '' U)
    {F : components 𝒮 → E2 → E2} (hF : ∀ U, T.ChartExt P ℓ t i z Ds
      (T.Ups ℓ.toStdGraph t R ξ₀ Ds (ch.base U)) (ch.rot U) (F U))
    {v : components 𝒮 → E2} (hv : ∀ U, ‖v U‖ = 1)
    (hq : (1 - T.Cp P.toTableConst P.b ^ 2 * P.δ) ^ (-(1 / 2) : ℝ) ≤ 21 / 20) :
    (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w ≤
      ∑' U, (pOld ℓ Ds (V U) (F U) + ENNReal.ofReal w.Λ * pOldDir ℓ Ds (V U) (F U) (v U)) +
        ENNReal.ofReal ((1 + w.Λ) * (21 / 10)) * T.cutW ℓ t Ds ξ₀ R 𝒮 := by
  have hκ := w.one_add_Λ_pos.le
  calc (sideColl h.ref (h.hδ.trans (min_le_left _ _)) h.hS ch).W w
      ≤ ∑' U, (pOld ℓ Ds (V U) (F U) + ENNReal.ofReal w.Λ * pOldDir ℓ Ds (V U) (F U) (v U) +
          ENNReal.ofReal (1 + w.Λ) * pNew ℓ Ds (V U) (F U)) :=
        tsum_le_tsum fun U => h.child_weight_le ch w U (hV U) (hF U) (hv U)
    _ = ∑' U, (pOld ℓ Ds (V U) (F U) + ENNReal.ofReal w.Λ * pOldDir ℓ Ds (V U) (F U) (v U)) +
          ENNReal.ofReal (1 + w.Λ) * ∑' U, pNew ℓ Ds (V U) (F U) := by
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        refine add_le_add_right ((mul_le_mul_right (h.sum_new ch hV hF) _).trans ?_) _
        rw [← mul_assoc, ← ENNReal.ofReal_mul hκ]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith) hκ)) _

end Table

end Billiard3D
