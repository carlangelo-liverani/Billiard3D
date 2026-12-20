module

public import Billiard3D.Statement.Observables
public import Billiard3D.CLT.Lorentz

/-!
# The definitions on the torus and those on the lift: the Lorentz gas

* `Table.position_eq`: the formula of `Challenge.lean` for the position is the billiard flow of the library;
* `Table.diffusion_eq`: the diffusion matrix;
* `Table.liouville_ac`: the Liouville measure.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace SinaiBilliard

open Billiard3D (lattice lattice_apply tshift)

namespace Table

variable {T : Table}

lemma collisionTime_piS (x : E3 × E3) (n : ℕ) : T.collisionTime (piS x) n = T.toLib.cTime x n := by
  rw [Billiard3D.Table.cTime_eq_sum, collisionTime]
  exact Finset.sum_congr rfl fun k _ => by rw [iterate_billiardMap_piS, freeFlight_piS]

lemma exists_NCol (hT : T.toLib.FiniteHorizon) {x : E3 × E3} (hx : ‖x.2‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, T.toLib.NCol x t n := by
  classical
  obtain ⟨τmin, hg⟩ := T.toLib.exists_gapBound hT
  have hc : ∀ k, T.toLib.HasCol (T.toLib.F^[k] x) := fun k =>
    hasCol_toLib hT (Billiard3D.Table.norm_iterate_F_snd hx k)
  have hex : ∃ m, t < T.toLib.cTime x m := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τmin)
    exact ⟨n + 1, ((div_lt_iff₀ hg.1).1 hn).trans_le (hg.le_cTime hx n fun k _ => hc k)⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ m < Nat.find hex, ¬ t < T.toLib.cTime x m := fun m hm => Nat.find_min hex hm
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  rw [← hm] at h1 h2
  cases m with
  | zero => exact absurd h1 (not_lt.2 ht)
  | succ m =>
    refine ⟨m, fun k _ => hc k, not_lt.1 (h2 m (Nat.lt_succ_self m)), fun h => ?_⟩
    rw [Billiard3D.Table.cTime] at h1
    linarith [h.2]

lemma iterate_F_fst {x : E3 × E3} (hc : ∀ k, T.toLib.HasCol (T.toLib.F^[k] x)) (n : ℕ) :
    (T.toLib.F^[n] x).1 =
      x.1 + ∑ k ∈ Finset.range n, T.toLib.tau1 (T.toLib.F^[k] x) • (T.toLib.F^[k] x).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Billiard3D.Table.F, Billiard3D.Table.post_fst (hc n), ih,
      Finset.sum_range_succ, add_assoc]

theorem position_eq (hT : T.toLib.FiniteHorizon) {x : E3 × E3} (hx : ‖x.2‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    T.position t x = (T.toLib.flow t x).1 := by
  have hc : ∀ k, T.toLib.HasCol (T.toLib.F^[k] x) := fun k =>
    hasCol_toLib hT (Billiard3D.Table.norm_iterate_F_snd hx k)
  obtain ⟨n, hn⟩ := exists_NCol hT hx ht
  have hmono := Billiard3D.Table.cTime_mono (T := T.toLib) x
  have h1 : T.toLib.cTime x n ≤ t := hn.2.1
  have h2 : t < T.toLib.cTime x (n + 1) := by
    have := hn.2.2
    rw [Billiard3D.Table.ColBy, not_and] at this
    have := this (hc n)
    rw [Billiard3D.Table.cTime]
    linarith
  have e : T.position t x = x.1 + ∑' k : ℕ, (min t (T.toLib.cTime x (k + 1)) -
      min t (T.toLib.cTime x k)) • (T.toLib.F^[k] x).2 := by
    have h := fun k => iterate_billiardMap_piS (T := T) k x
    have h' := fun k => collisionTime_piS (T := T) x k
    simp only [piS] at h h'
    simp only [position, h, h']
  rw [e, hn.flow_eq.2, tsum_eq_sum (s := Finset.range (n + 1)), Finset.sum_range_succ]
  · show _ = (T.toLib.F^[n] x).1 + _
    rw [iterate_F_fst hc n, add_assoc, min_eq_left h2.le, min_eq_right h1]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [min_eq_right ((hmono hk).trans h1), min_eq_right ((hmono hk.le).trans h1), Billiard3D.Table.cTime,
      add_sub_cancel_left]
  · intro k hk
    have hk : n + 1 ≤ k := by simpa using hk
    rw [min_eq_left (h2.le.trans (hmono hk)), min_eq_left (h2.le.trans (hmono (hk.trans k.le_succ))),
      sub_self, zero_smul]

theorem diffusion_eq (hT : T.FiniteHorizon) : T.diffusion = T.toLib.diffusion := by
  have h1 : AEStronglyMeasurable T.freeFlight T.mu := measurable_freeFlight.aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun x : State => T.freeFlight x • x.2) T.mu :=
    (measurable_freeFlight.smul measurable_snd).aestronglyMeasurable
  rw [diffusion, Billiard3D.Table.diffusion, integral_mu h1, covariance_eq hT h2]
  simp only [freeFlight_piS]
  rfl

theorem liouville_ac : T.liouville ≪ T.toLib.liouville := by
  refine Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono (fun q hq => ?_) le_rfl)) Measure.AbsolutelyContinuous.rfl
  rw [Billiard3D.Table.mem_config_iff]
  intro i z
  by_contra! h
  obtain ⟨u, hu, h1⟩ := (exists_ctr_iff (T := T) (i := i) (q := q)
    (P := fun u => ‖u‖ < T.radius i)).2 ⟨z, h⟩
  exact hq i u hu.le h1

end Table

end SinaiBilliard
