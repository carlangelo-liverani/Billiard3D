module

public import Billiard3D.Setting.BilliardMeasure

/-!
# The mixing of the billiard map (Paper `rem:mixing`), as a hypothesis
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The billiard map is mixing for `μ`. Paper `rem:mixing` quotes this from the literature; here it is a
hypothesis.
Sets of the torus are periodic sets of the lift. -/
def Table.Mixing (T : Table) : Prop :=
  ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B → IsPeriodic A → IsPeriodic B →
    Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B))

end Billiard3D
