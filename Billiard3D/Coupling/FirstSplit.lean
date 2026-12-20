module

public import Billiard3D.Coupling.CountsCore

/-!
# The field `split` of `Table.Evolution`

It holds for the families of Paper `lem:counts`, obtained by replacing each pair with the family of
`Table.one_collision`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params}

/-- The property in the field `split` of `Evolution`: `𝒢` is the family of the descendants of `𝒢h`
after `k` collisions. -/
def IsSplit (T : Table) (P : Params) (k : ℕ) (𝒢h 𝒢 : Coll) : Prop :=
  ∃ π : 𝒢.ι → 𝒢h.ι, (∀ j, T.IsAncestor P k (𝒢h.pair (π j)) (𝒢.pair j)) ∧
    (∀ i, (Measure.sum fun j : {j // π j = i} =>
        ENNReal.ofReal (𝒢.p j) • T.flatMeas P.sf (𝒢.pair j)) =
      ENNReal.ofReal (𝒢h.p i) • Measure.map (T.Fb P.sf)^[k] (T.flatMeas P.sf (𝒢h.pair i))) ∧
    ∀ j j', π j = π j' → j ≠ j' → ∀ ξ ∈ (𝒢.pair j).D, ∀ ζ ∈ (𝒢.pair j').D,
      T.xf P.sf (𝒢.pair j).toStdGraph ξ ≠ T.xf P.sf (𝒢.pair j').toStdGraph ζ

/-- A family is the family of its descendants after `0` collisions. -/
lemma isSplit_refl (𝒢 : Coll) : T.IsSplit P 0 𝒢 𝒢 := by
  refine ⟨id, fun j => isAncestor_refl _, fun i => Measure.ext fun A hA => ?_,
    fun _ _ h h' => absurd h h'⟩
  rw [Measure.sum_apply _ hA, Function.iterate_zero, Measure.map_id]
  exact tsum_eq_single (⟨i, rfl⟩ : {j : 𝒢.ι // id j = i}) fun j hj => absurd (Subtype.ext j.2) hj

/-- One more collision: each pair is replaced by its descendants. -/
theorem IsSplit.bind (hT : T.Adm P) {k : ℕ} {𝒢h 𝒢 : Coll} (h : T.IsSplit P k 𝒢h 𝒢)
    (hph : ∀ i, T.IsPair P (𝒢h.pair i)) (hp : ∀ i, T.IsPair P (𝒢.pair i)) {O : 𝒢.ι → Coll}
    (hO : ∀ i, T.flatMeasColl P.sf (O i) = Measure.map (T.Fb P.sf) (T.flatMeas P.sf (𝒢.pair i)))
    (hanc : ∀ i j, T.IsAncestor P 1 (𝒢.pair i) ((O i).pair j))
    (hdis : ∀ i, T.DisjFlat P (O i)) :
    T.IsSplit P (k + 1) 𝒢h (𝒢.bind O) := by
  obtain ⟨π, h1, h2, h3⟩ := h
  have := 𝒢.countable
  have iter : ∀ (i : 𝒢h.ι) (k : ℕ),
      AEMeasurable (T.Fb P.sf)^[k] (T.flatMeas P.sf (𝒢h.pair i)) ∧
      ∀ᵐ x ∂(Measure.map (T.Fb P.sf)^[k] (T.flatMeas P.sf (𝒢h.pair i))), x ∈ T.Sigma P.sf :=
    fun i k => by
      induction k with
      | zero =>
        rw [Function.iterate_zero, Measure.map_id]
        exact ⟨aemeasurable_id, (hph i).ae_sigma hT⟩
      | succ k ih =>
        obtain ⟨b1, b2⟩ := hT.aemeasurable_Fb ih.2
        rw [Function.iterate_succ', ← AEMeasurable.map_map_of_aemeasurable b1 ih.1]
        exact ⟨b1.comp_aemeasurable ih.1, b2⟩
  refine ⟨fun x => π x.1, fun x => (h1 x.1).trans hT.const (hanc x.1 x.2), fun i => ?_, ?_⟩
  rotate_left
  · rintro ⟨x, x'⟩ ⟨y, y'⟩ hxy hne ξ hξ ζ hζ he
    by_cases hx : x = y
    · subst hx
      exact hdis x x' y' (fun e => hne (by rw [e])) ξ hξ ζ hζ he
    · obtain ⟨_, -, o1⟩ := hanc x x'
      obtain ⟨_, -, o2⟩ := hanc y y'
      obtain ⟨ξ', hξ', -, e1⟩ := o1 ξ hξ
      obtain ⟨ζ', hζ', -, e2⟩ := o2 ζ hζ
      exact h3 x y hxy hx ξ' hξ' ζ' hζ'
        ((hp x).eq_of_iterate₂ hT (hp y) hξ' hζ' (k := 1) (e1.symm.trans (he.trans e2)))
  have hae : ∀ᵐ x ∂(Measure.sum fun j : {j // π j = i} =>
      ENNReal.ofReal (𝒢.p j) • T.flatMeas P.sf (𝒢.pair j)), x ∈ T.Sigma P.sf := by
    rw [Measure.ae_sum_iff]
    exact fun j => Measure.ae_smul_measure ((hp j).ae_sigma hT) _
  have e : ENNReal.ofReal (𝒢h.p i) •
      Measure.map (T.Fb P.sf)^[k + 1] (T.flatMeas P.sf (𝒢h.pair i)) =
      Measure.sum fun j : {j // π j = i} =>
        ENNReal.ofReal (𝒢.p j) • T.flatMeasColl P.sf (O j) := by
    rw [Function.iterate_succ', ← AEMeasurable.map_map_of_aemeasurable
      (hT.aemeasurable_Fb (iter i k).2).1 (iter i k).1,
      ← Measure.map_smul _ (hT.aemeasurable_Fb (iter i k).2).1, ← h2 i,
      Measure.map_sum (hT.aemeasurable_Fb hae).1]
    refine congrArg _ (funext fun j => ?_)
    rw [Measure.map_smul _ (hT.aemeasurable_Fb ((hp j).ae_sigma hT)).1, hO]
  rw [e]
  refine Measure.ext fun A hA => ?_
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  have es := (Equiv.subtypeSigmaEquiv (fun j => (O j).ι) fun j => π j = i).symm.tsum_eq
    fun x => (ENNReal.ofReal ((𝒢.bind O).p x.1) • T.flatMeas P.sf ((𝒢.bind O).pair x.1)) A
  refine es.symm.trans ?_
  rw [CompleteLattice.summable.tsum_sigma' fun _ => CompleteLattice.summable]
  refine tsum_congr fun j => ?_
  rw [smul_apply, flatMeasColl, Measure.sum_apply _ hA, smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  show ENNReal.ofReal (𝒢.p j * (O j).p l) * T.flatMeas P.sf ((O j).pair l) A =
    ENNReal.ofReal (𝒢.p j) * (ENNReal.ofReal ((O j).p l) * T.flatMeas P.sf ((O j).pair l) A)
  rw [ENNReal.ofReal_mul (𝒢.p_pos _).le, mul_assoc]

end Table

end Billiard3D
