module

public import Billiard3D.Coupling.Coupling
public import Billiard3D.Coupling.PartnerMap

/-!
# Initial couplings (Paper `def:initial`)

* `Table.etaV`: the constant `η_v` of Paper `lem:partner-map`.
* `Table.IsInitialCoupling`: the couples of pairs from which the couplings that we follow in time start.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

/-- The constant `η_v` of Paper `lem:partner-map`: it depends only on the table and on the cone. -/
def etaV (T : Table) (P : Params) : ℝ := (partner_map T P.toTableConst P.a_pos P.b_pos).choose

lemma etaV_pos (T : Table) (P : Params) : 0 < T.etaV P :=
  (partner_map T P.toTableConst P.a_pos P.b_pos).choose_spec.choose_spec.1

/-- Paper `lem:partner-map` with the constant `etaV`. -/
lemma partner_map_etaV (T : Table) (P : Params) : ∃ C, 1 ≤ C ∧ ∀ ℓ ℓ' : StdPair, T.Adm P →
    T.IsPair P ℓ → T.IsPair P ℓ' → ∀ (S : Set E2) (V : E2 → E2) (u : E2 → ℝ) (M m : ℝ),
      S ⊆ ℓ.D → (∀ ξ ∈ S, T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) (V ξ) (u ξ)) →
      (∀ ξ ∈ S, ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ T.etaV P) →
      (∀ ξ ∈ S, ∀ ζ ∈ S, ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ T.etaV P) →
      (∀ ξ ∈ S, ℓ.ρ ξ ≤ M) → 0 < m → (∀ ξ ∈ ℓ'.D, m ≤ ℓ'.ρ ξ) → ∀ A : Set E2,
      ℓ.chartMeas {ξ ∈ S | V ξ ∈ A} ≤ ENNReal.ofReal (C * (M / m)) * ℓ'.chartMeas A := by
  obtain ⟨hC, h⟩ := (partner_map T P.toTableConst P.a_pos P.b_pos).choose_spec.choose_spec.2
  exact ⟨_, hC, fun ℓ ℓ' hT => h P ℓ ℓ' rfl rfl rfl hT⟩

/-- **Paper `def:initial`** `(ℓ,ℓ',𝔮_0)` is an initial coupling, with constants `K₀`, `η`, `e` (Paper: `ē`).
The function `𝔮_0` is given in the chart of `ℓ`, as a function `q` on `D`, and the partner of the point
`ξ` is the point `V ξ` of `ℓ'`, reached by the flight time `u ξ`. The supremum of `𝔮_0` on `ℓ^♭` is
`sSup (q '' D)`. -/
structure IsInitialCoupling (T : Table) (P : Params) (K₀ η e : ℝ) (ℓ ℓ' : StdPair) (q : E2 → ℝ)
    (V : E2 → E2) (u : E2 → ℝ) : Prop where
  /-- `𝔮_0` has values in `[0,1]` and is not identically zero. -/
  mem_Icc : ∀ ξ ∈ ℓ.D, 0 ≤ q ξ ∧ q ξ ≤ 1
  ne_zero : ∃ ξ ∈ ℓ.D, 0 < q ξ
  /-- The points with `𝔮_0 > 0` have partners, with `𝔥 ≤ η`. -/
  partner : ∀ ξ ∈ ℓ.D, 0 < q ξ →
    T.IsPartner P.sf ℓ'.toStdGraph (T.xf P.sf ℓ.toStdGraph ξ) (V ξ) (u ξ) ∧
      T.gapB P ℓ.toStdGraph ℓ'.toStdGraph ξ (V ξ) (u ξ) ≤ η
  /-- (i) -/
  bdry : ℓ.bdry ≤ K₀ * P.δ⁻¹ ∧ ℓ'.bdry ≤ K₀ * P.δ⁻¹
  /-- (ii) -/
  sup_le : sSup (q '' ℓ.D) ≤ K₀ * ∫ ξ, q ξ ∂ℓ.chartMeas
  holder : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, |q ξ - q ζ| ≤ e ^ (-(2 * P.bet * P.γ)) * sSup (q '' ℓ.D) *
    ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ^ P.γ
  /-- (iii) -/
  gap : ∀ ξ ∈ ℓ.D, 0 < q ξ → ‖ℓ.vel ξ - ℓ'.vel (V ξ)‖ ≤ e ∧
    ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ'.toStdGraph (V ξ)‖ ≤ e ^ (2 * P.bet)
  push : ∀ A : Set E2, MeasurableSet A → ℓ.chartMeas {ξ ∈ ℓ.D | 0 < q ξ ∧ V ξ ∈ A} ≤
    ENNReal.ofReal K₀ * ℓ'.chartMeas A
  /-- (iv) -/
  diam : ∀ ξ ∈ ℓ.D, ∀ ζ ∈ ℓ.D, 0 < q ξ → 0 < q ζ →
    ‖T.xf P.sf ℓ.toStdGraph ξ - T.xf P.sf ℓ.toStdGraph ζ‖ ≤ T.etaV P

namespace IsInitialCoupling

variable {T : Table} {P : Params} {K₀ η e : ℝ} {ℓ ℓ' : StdPair} {q : E2 → ℝ} {V : E2 → E2}
  {u : E2 → ℝ}

lemma le_sup (h : T.IsInitialCoupling P K₀ η e ℓ ℓ' q V u) {ξ : E2} (hξ : ξ ∈ ℓ.D) :
    q ξ ≤ sSup (q '' ℓ.D) :=
  le_csSup ⟨1, by rintro _ ⟨ζ, hζ, rfl⟩; exact (h.mem_Icc ζ hζ).2⟩ ⟨ξ, hξ, rfl⟩

lemma sup_pos (h : T.IsInitialCoupling P K₀ η e ℓ ℓ' q V u) : 0 < sSup (q '' ℓ.D) := by
  obtain ⟨ξ, hξ, h0⟩ := h.ne_zero
  exact h0.trans_le (h.le_sup hξ)

end IsInitialCoupling

end Table

end Billiard3D
