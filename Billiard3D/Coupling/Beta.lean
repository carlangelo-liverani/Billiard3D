module

public import Billiard3D.StandardPairs.StandardPair

/-!
# The exponent `β` of the paper §9
-/

@[expose] public section

noncomputable section

namespace Billiard3D

/-- `β = γ/(2+2γ)`. -/
def Params.bet (P : Params) : ℝ := P.γ / (2 + 2 * P.γ)

end Billiard3D
