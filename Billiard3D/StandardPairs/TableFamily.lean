module

public import Billiard3D.StandardPairs.TableParams
public import Billiard3D.StandardPairs.StandardFamily

/-!
# Standard families of a table

`Params.IsStdFamily` does not know the table, so it cannot say that the leaves are in `Ω₀`. Here we
add this condition, as `Params.IsStdPairOf` does for the pairs.

* `Params.IsGenFamilyOf P T 𝒢`: the set `𝓕₊` of the paper, for the table `T`.
* `Params.IsStdFamilyOf P T w B 𝒢`: the set `𝓕` of Paper `def:standard-family`, for the table `T`.
-/

@[expose] public section

noncomputable section

namespace Billiard3D

namespace Params

/-- The set `𝓕₊` of the generalized standard families of the table `T`: the pairs are generalized
standard pairs of `T` (`Params.IsGenStdPairOf`) and the weights have sum `1`. -/
structure IsGenFamilyOf (P : Params) (T : Table) (𝒢 : Coll) : Prop extends P.IsGenFamily 𝒢 where
  inConfig : ∀ i, (𝒢.pair i).InConfig T

/-- **Paper `def:standard-family`** The set `𝓕` of the standard families of the table `T`, for `B`:
the families `𝒢 ∈ 𝓕₊` whose pairs are standard pairs of `T` (`Params.IsStdPairOf`: in particular
`𝔾(D) ⊂ Ω₀`) and with `W(𝒢) ≤ δ⁻¹ B`; see `Params.isStdFamilyOf_iff`. (the paper has `B > 0`; if `B ≤ 0`
the set is empty, since `W > 0`.) -/
structure IsStdFamilyOf (P : Params) (T : Table) (w : WParams) (B : ℝ) (𝒢 : Coll) : Prop
    extends P.IsStdFamily w B 𝒢 where
  inConfig : ∀ i, (𝒢.pair i).InConfig T

variable {P : Params} {T : Table} {w : WParams} {B : ℝ} {𝒢 : Coll}

/-- A check of the definitions, not used in the proofs. -/
lemma IsStdFamilyOf.isGen (h : P.IsStdFamilyOf T w B 𝒢) : P.IsGenFamilyOf T 𝒢 :=
  ⟨h.toIsGenFamily, h.inConfig⟩

lemma IsStdFamilyOf.pair_std (h : P.IsStdFamilyOf T w B 𝒢) (i : 𝒢.ι) :
    P.IsStdPairOf T (𝒢.pair i) :=
  ⟨h.std i, h.inConfig i⟩

/-- A check of the definitions, not used in the proofs. `𝒢 ∈ 𝓕` if and only if the weights have sum `1`, the pairs are standard pairs of the table and
`W(𝒢) ≤ δ⁻¹ B`. -/
theorem isStdFamilyOf_iff : P.IsStdFamilyOf T w B 𝒢 ↔
    HasSum 𝒢.p 1 ∧ (∀ i, P.IsStdPairOf T (𝒢.pair i)) ∧ 𝒢.W w ≤ ENNReal.ofReal (P.δ⁻¹ * B) :=
  ⟨fun h => ⟨h.hasSum, h.pair_std, h.W_le⟩, fun h =>
    ⟨⟨⟨fun i => (h.2.1 i).isGen.toIsGenStdPair, h.1⟩, fun i => (h.2.1 i).toIsStdPair, h.2.2⟩,
      fun i => (h.2.1 i).inConfig⟩⟩

end Params

end Billiard3D

end
