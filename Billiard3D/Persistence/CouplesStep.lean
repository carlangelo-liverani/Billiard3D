module

public import Billiard3D.Persistence.Couples
public import Billiard3D.Persistence.LossCore
public import Billiard3D.Persistence.UpdateGaps

/-!
# The couples after one collision: definition, gaps, injectivity (for Paper `prop:persistence`)

From the functions `q i j` of `Table.Couples` one gets those of the next level: the update of
`q i j` (Paper `def:update`) is restricted to the points of the piece `U` whose partner is in the piece
`U'`, and multiplied by the cutoffs near the boundaries of `U` and of `U'`.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Billiard3D

/-- The cutoff `min{1, r⁻¹ dist(ξ, ∂D)}` near the boundary of a pair, in the chart. -/
def StdPair.edge (ℓ : StdPair) (r : ℝ) (ξ : E2) : ℝ := min 1 (r⁻¹ * Metric.infDist ξ ℓ.Dᶜ)

namespace StdPair

variable {ℓ : StdPair} {r : ℝ} {ξ ζ : E2}

lemma edge_nonneg (hr : 0 < r) : 0 ≤ ℓ.edge r ξ :=
  le_min zero_le_one (mul_nonneg (inv_pos.2 hr).le Metric.infDist_nonneg)

lemma edge_le_one : ℓ.edge r ξ ≤ 1 := min_le_left _ _

lemma edge_le : ℓ.edge r ξ ≤ r⁻¹ * Metric.infDist ξ ℓ.Dᶜ := min_le_right _ _

lemma edge_eq_one (hr : 0 < r) (hξ : ξ ∈ ℓ.D) (h : ξ ∉ ℓ.layer r) : ℓ.edge r ξ = 1 := by
  have h1 : r < Metric.infDist ξ ℓ.Dᶜ := not_le.1 fun k => h ⟨hξ, k⟩
  refine min_eq_left ?_
  rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact h1.le

lemma edge_lip (hr : 0 < r) : |ℓ.edge r ξ - ℓ.edge r ζ| ≤ r⁻¹ * ‖ξ - ζ‖ := by
  have hr' := inv_pos.2 hr
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_pos hr']
  refine mul_le_mul_of_nonneg_left ?_ hr'.le
  rw [← dist_eq_norm, abs_le]
  constructor
  · have := Metric.infDist_le_infDist_add_dist (s := ℓ.Dᶜ) (x := ζ) (y := ξ)
    rw [dist_comm] at this; linarith
  · have := Metric.infDist_le_infDist_add_dist (s := ℓ.Dᶜ) (x := ξ) (y := ζ)
    linarith

end StdPair

namespace Table

variable {T : Table} {P : Params} {𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll} {e h H Hp M M' C C₀ : ℝ}

/-- The update of `q i j`. -/
def Couples.hat (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (C : ℝ) (i : 𝒢.ι) (j : 𝒢'.ι) : E2 → ℝ :=
  T.update P C e h H (𝒢.pair i) (𝒢'.pair j) (K.q i j) (K.V i j) (K.u i j)

/-- What Paper `lem:update` gives for each couple; `V₁ i j` is the partner map after the collision,
read in the pair `j`. -/
structure Couples.Hat (K : T.Couples P 𝒢 𝒢' e h H Hp M M') (C C₀ : ℝ)
    (V₁ : 𝒢.ι → 𝒢'.ι → E2 → E2) (u₁ : 𝒢.ι → 𝒢'.ι → E2 → ℝ) : Prop where
  partner : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.hat C i j ξ → T.IsPartner₁ P.sf (𝒢'.pair j).toStdGraph
    (T.Fb P.sf (T.xf P.sf (𝒢.pair i).toStdGraph ξ)) (V₁ i j ξ) (u₁ i j ξ)
  u_le : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.hat C i j ξ → |u₁ i j ξ| ≤ C * e ^ (1 - P.bet)
  gaps : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.hat C i j ξ → T.GapsAfter P C₀ (e ^ P.bet) (𝒢.pair i)
    (𝒢'.pair j) ξ (K.V i j ξ) (K.u i j ξ) (V₁ i j ξ) (u₁ i j ξ)
  key : ∀ i j, ∀ ξ ∈ (𝒢.pair i).D, 0 < K.hat C i j ξ →
    ∃ ξh ∈ (𝒢.pair i).D, 0 < K.q i j ξh ∧ V₁ i j ξ = K.V i j ξh ∧ ∃ L₁ L₂ : E2 →L[ℝ] E2,
      HasFDerivWithinAt (V₁ i j) L₁ {ξ ∈ (𝒢.pair i).D | 0 < K.hat C i j ξ} ξ ∧ L₁.det ≠ 0 ∧
      HasFDerivAt (K.V i j) L₂ ξh ∧ L₂.det ≠ 0 ∧ K.hat C i j ξ * ((𝒢.pair i).ρ ξ / |L₁.det|) ≤
        K.q i j ξh * ((𝒢.pair i).ρ ξh / |L₂.det|)
  dens : ∀ i j, ∀ A : Set E2, MeasurableSet A →
    (𝒢.pair i).chartMeas {ξ ∈ (𝒢.pair i).D | 0 < K.hat C i j ξ ∧ V₁ i j ξ ∈ A} ≤
      ENNReal.ofReal (Real.exp (dbar P C e h)) *
        (𝒢.pair i).chartMeas {ξ ∈ (𝒢.pair i).D | 0 < K.q i j ξ ∧ K.V i j ξ ∈ A}
  inj : ∀ i j, InjOn (V₁ i j) {ξ ∈ (𝒢.pair i).D | 0 < K.hat C i j ξ}
  injV : ∀ i j, InjOn (K.V i j) {ξ ∈ (𝒢.pair i).D | 0 < K.q i j ξ}
  push : ∀ i j, ∀ A : Set E2, MeasurableSet A →
    ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | V₁ i j ξ ∈ A},
        ENNReal.ofReal (K.hat C i j ξ) ∂(𝒢.pair i).chartMeas ≤
      ∫⁻ ξ in {ξ ∈ (𝒢.pair i).D | K.V i j ξ ∈ A},
        ENNReal.ofReal (K.q i j ξ) ∂(𝒢.pair i).chartMeas

/-- Paper `lem:update`, for all the couples. -/
theorem Couples.exists_hat (T : Table) (P₀ : Params) : ∃ C₀ ≥ 1, ∀ C ≥ C₀, ∃ δ₀ > 0, ∀ P : Params,
    P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ∀ (𝒢 𝒢' : Coll), (∀ i, T.IsPair P (𝒢.pair i)) →
    (∀ j, T.IsPair P (𝒢'.pair j)) → ∀ (e h H Hp M M' : ℝ) (K : T.Couples P 𝒢 𝒢' e h H Hp M M'),
    0 < e → e ≤ 1 → C * e ^ (1 - 3 * P.bet) ≤ 1 → ∃ V₁ u₁, K.Hat C C₀ V₁ u₁ := by
  obtain ⟨C₁, hC₁, h1⟩ := update_hat T P₀
  obtain ⟨C₂, hC₂, h2⟩ := update_coupling T P₀
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun C hC => ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := h1 C ((le_max_left _ _).trans hC)
  obtain ⟨δ₂, hδ₂, h2⟩ := h2 C ((le_max_right _ _).trans hC)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hδ hT 𝒢 𝒢' hg hg' e h H Hp M M' K he he1 hCe => ?_⟩
  have k1 := fun i j => h1 P hP (hδ.trans (min_le_left _ _)) hT _ _ (hg i) (hg' j) _ _ _ e h H he
    he1 hCe (K.part i j)
  have k2 := fun i j => (h2 P hP (hδ.trans (min_le_right _ _)) hT _ _ (hg i) (hg' j) _ _ _ e h H he
    he1 hCe (K.part i j)).1
  choose! V₁ u₁ a1 a2 a3 using k2
  have a := fun i j => (k1 i j).2 (V₁ i j) (u₁ i j) fun ξ hξ h0 => ⟨a1 i j ξ hξ h0, a2 i j ξ hξ h0⟩
  have hc0 : 0 < e ^ P.bet := Real.rpow_pos_of_pos he _
  exact ⟨V₁, u₁, a1, a2, fun i j ξ hξ h0 => (a3 i j ξ hξ h0).mono (le_max_right _ _) hc0,
    fun i j => (a i j).1, fun i j => (a i j).2.1, fun i j => (a i j).2.2.1,
    fun i j => (a i j).2.2.2.1, fun i j => (a i j).2.2.2.2⟩

/-- The data for the step from one level to the next one. -/
structure Step (T : Table) (P : Params) (𝒢 𝒢' 𝒢₁ 𝒢₁' : Coll) (e h H Hp M M' C C₀ : ℝ) where
  adm : T.Adm P
  e_pos : 0 < e
  e_le : e ≤ 1
  h_nonneg : 0 ≤ h
  C_ge : 1 ≤ C
  K : T.Couples P 𝒢 𝒢' e h H Hp M M'
  V₁ : 𝒢.ι → 𝒢'.ι → E2 → E2
  u₁ : 𝒢.ι → 𝒢'.ι → E2 → ℝ
  hat : K.Hat C C₀ V₁ u₁
  π : 𝒢₁.ι → 𝒢.ι
  Y : 𝒢₁.ι → E2 → E2
  gen : T.Gen P 𝒢 𝒢₁ π Y
  π' : 𝒢₁'.ι → 𝒢'.ι
  Y' : 𝒢₁'.ι → E2 → E2
  gen' : T.Gen P 𝒢' 𝒢₁' π' Y'

namespace Step

variable (S : T.Step P 𝒢 𝒢' 𝒢₁ 𝒢₁' e h H Hp M M' C C₀) {U U₁ U₂ : 𝒢₁.ι} {U' U'' : 𝒢₁'.ι}
  {w ζ w' w'' : E2} {r : ℝ}

/-- The update on the piece `U`, for the pair of `𝒢'` that contains `U'`. -/
def f (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (w : E2) : ℝ := S.K.hat C (S.π U) (S.π' U') (S.Y U w)

/-- The partner of the point `w` of the piece `U` is the point `w'` of the piece `U'`. -/
def Rel (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (w w' : E2) : Prop :=
  w' ∈ (𝒢₁'.pair U').D ∧ S.Y' U' w' = S.V₁ (S.π U) (S.π' U') (S.Y U w)

/-- The update is positive and the partner is in the piece `U'`. -/
def Good (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (w : E2) : Prop := 0 < S.f U U' w ∧ ∃ w', S.Rel U U' w w'

open Classical in
/-- The partner map of the next level. -/
def V (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (w : E2) : E2 :=
  if h : ∃ w', S.Rel U U' w w' then h.choose else 0

/-- The flight times of the next level. -/
def u (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (w : E2) : ℝ := S.u₁ (S.π U) (S.π' U') (S.Y U w)

open Classical in
/-- The functions of the next level. -/
def q (r : ℝ) (U : 𝒢₁.ι) (U' : 𝒢₁'.ι) (w : E2) : ℝ :=
  if S.Good U U' w then
    (𝒢₁.pair U).edge r w * (𝒢₁'.pair U').edge r (S.V U U' w) * S.f U U' w else 0

variable {S}

lemma Good.rel (hg : S.Good U U' w) : S.Rel U U' w (S.V U U' w) := by
  have : S.V U U' w = hg.2.choose := dite_eq_left hg.2
  rw [this]; exact hg.2.choose_spec

lemma Rel.unique (h1 : S.Rel U U' w w') (h2 : S.Rel U U' w w'') : w' = w'' :=
  (S.gen'.inj S.adm rfl h1.1 h2.1 (h1.2.trans h2.2.symm)).2

lemma Rel.V_eq (h1 : S.Rel U U' w w') : S.V U U' w = w' := by
  have h2 : ∃ w', S.Rel U U' w w' := ⟨w', h1⟩
  have : S.V U U' w = h2.choose := dite_eq_left h2
  rw [this]; exact h2.choose_spec.unique h1

variable (S)

lemma hat_le (i : 𝒢.ι) (j : 𝒢'.ι) {ξ : E2} (hξ : ξ ∈ (𝒢.pair i).D) :
    0 ≤ S.K.hat C i j ξ ∧ S.K.hat C i j ξ ≤ S.K.q i j ξ := by
  have k := loss_a_aux (dbar_nonneg (P := P) (by linarith [S.C_ge]) S.e_pos S.h_nonneg)
    (cutoff_nonneg (T := T) (P := P) (ℓ := 𝒢.pair i)
      (X := T.badSet P C e (𝒢.pair i) (𝒢'.pair j) (S.K.q i j) (S.K.V i j) (S.K.u i j)) (ξ := ξ)
      (Real.rpow_pos_of_pos S.e_pos (2 * P.bet)))
    cutoff_le_one ((S.K.part i j).nonneg ξ hξ)
    (epsStar_nonneg (P := P) (by linarith [S.C_ge]) S.e_pos (S.K.part i j).holder_nonneg)
  exact ⟨k.1, k.2.1⟩

lemma f_nonneg (hw : w ∈ (𝒢₁.pair U).D) : 0 ≤ S.f U U' w := (S.hat_le _ _ (S.gen.mem hw)).1

lemma f_le (hw : w ∈ (𝒢₁.pair U).D) : S.f U U' w ≤ S.K.q (S.π U) (S.π' U') (S.Y U w) :=
  (S.hat_le _ _ (S.gen.mem hw)).2

lemma q_nonneg (hr : 0 < r) (hw : w ∈ (𝒢₁.pair U).D) : 0 ≤ S.q r U U' w := by
  unfold q
  split_ifs
  · exact mul_nonneg (mul_nonneg (StdPair.edge_nonneg hr) (StdPair.edge_nonneg hr)) (S.f_nonneg hw)
  · exact le_rfl

lemma q_le (hr : 0 < r) (hw : w ∈ (𝒢₁.pair U).D) : S.q r U U' w ≤ S.f U U' w := by
  unfold q
  split_ifs
  · exact mul_le_of_le_one_left (S.f_nonneg hw)
      ((mul_le_of_le_one_left (StdPair.edge_nonneg hr) StdPair.edge_le_one).trans
        StdPair.edge_le_one)
  · exact S.f_nonneg hw

lemma good_of_pos (h0 : 0 < S.q r U U' w) : S.Good U U' w := by
  unfold q at h0
  split_ifs at h0 with hg
  · exact hg
  · exact absurd h0 (lt_irrefl _)

variable {S}

/-- The partner in the piece `U'`. -/
lemma Good.partner (hw : w ∈ (𝒢₁.pair U).D) (hg : S.Good U U' w) :
    T.IsPartner P.sf (𝒢₁'.pair U').toStdGraph (T.xf P.sf (𝒢₁.pair U).toStdGraph w) (S.V U U' w)
      (S.u U U' w) := by
  have hR := hg.rel
  have k := S.hat.partner _ _ _ (S.gen.mem hw) hg.1
  refine ⟨hR.1, k.abs_le, ?_⟩
  rw [S.gen'.xf_eq hR.1, hR.2, S.gen.xf_eq hw]
  exact k.pos

/-- A partner in the piece `U'` is the one given by the update. -/
lemma rel_of_partner (hw : w ∈ (𝒢₁.pair U).D) (h0 : 0 < S.f U U' w) {v : ℝ}
    (hp : T.IsPartner P.sf (𝒢₁'.pair U').toStdGraph (T.xf P.sf (𝒢₁.pair U).toStdGraph w) w' v) :
    S.Rel U U' w w' := by
  refine ⟨hp.mem, ?_⟩
  have k := S.hat.partner _ _ _ (S.gen.mem hw) h0
  refine partner₁_unique S.adm (S.gen'.pairs _) (u := v) ⟨S.gen'.mem hp.mem, hp.abs_le, ?_⟩ k
  rw [← S.gen'.xf_eq hp.mem, ← S.gen.xf_eq hw]
  exact hp.pos

/-- The supports of the functions of the couples with the same `U` are disjoint. -/
lemma Good.disj (hw : w ∈ (𝒢₁.pair U).D) (h1 : S.Good U U' w) (h2 : S.Good U U'' w) : U' = U'' := by
  have hj : S.π' U' = S.π' U'' := S.K.disj _ _ _ _ (S.gen.mem hw)
    (h1.1.trans_le (S.f_le hw)) (h2.1.trans_le (S.f_le hw))
  obtain ⟨w', a1, a2⟩ := h1.2
  obtain ⟨w'', b1, b2⟩ := h2.2
  exact (S.gen'.inj S.adm hj a1 b1 (by rw [a2, b2, hj])).1

/-- The partner maps of the couples with the same `U'` are injective, also together. -/
lemma Good.inj (hw : w ∈ (𝒢₁.pair U₁).D) (hζ : ζ ∈ (𝒢₁.pair U₂).D) (h1 : S.Good U₁ U' w)
    (h2 : S.Good U₂ U' ζ) (he : S.V U₁ U' w = S.V U₂ U' ζ) : U₁ = U₂ ∧ w = ζ := by
  have a1 := h1.rel.2
  have a2 := h2.rel.2
  rw [he, a2] at a1
  obtain ⟨x, x1, x2, x3, -⟩ := S.hat.key _ _ _ (S.gen.mem hw) h1.1
  obtain ⟨y, y1, y2, y3, -⟩ := S.hat.key _ _ _ (S.gen.mem hζ) h2.1
  have hi : S.π U₁ = S.π U₂ := S.K.inj _ _ _ x x1 y y1 x2 y2 (x3.symm.trans (a1.symm.trans y3))
  have e : S.Y U₁ w = S.Y U₂ ζ := by
    have m1 := S.gen.mem hw
    have m2 := S.gen.mem hζ
    have p1 := h1.1
    have p2 := h2.1
    unfold f at p1 p2
    rw [← hi] at a1 m2 p2
    exact S.hat.inj _ _ ⟨m1, p1⟩ ⟨m2, p2⟩ a1.symm
  exact S.gen.inj S.adm hi hw hζ e

/-- The gaps after the collision. -/
lemma Good.gaps (hw : w ∈ (𝒢₁.pair U).D) (hg : S.Good U U' w) :
    ∃ e' h', 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ h' ∧ h' ≤ h ∧
      ‖(𝒢₁.pair U).vel w - (𝒢₁'.pair U').vel (S.V U U' w)‖ ≤ (1 + 1 / 2 * P.τmin * P.a)⁻¹ * e' +
        C₀ * (h' * e' + (e' / e ^ P.bet) ^ (1 + P.γ) + e' ^ 2 / (e ^ P.bet) ^ 3) ∧
      T.gapB P (𝒢₁.pair U).toStdGraph (𝒢₁'.pair U').toStdGraph w (S.V U U' w) (S.u U U' w) ≤
        (1 + 1 / 2 * P.τmin * P.a)⁻¹ * h' + C₀ * (e' / e ^ P.bet + (e' / e ^ P.bet) ^ P.γ) := by
  have hT := S.adm
  have hR := hg.rel
  have hY := S.gen.mem hw
  have hq := hg.1.trans_le (S.f_le hw)
  have hp := S.K.part (S.π U) (S.π' U')
  obtain ⟨ℓ'', ζ, i, v, hk, g1, g2, g3, g4, -, g6, g7⟩ := S.hat.gaps _ _ _ hY hg.1
  refine ⟨_, _, norm_nonneg _, hp.gap_le _ hY hq, opN_nonneg _, hp.gapB_le _ hY hq, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) g6
    congr 1
    have e1 : (𝒢₁.pair U).vel w = (T.xf P.sf (𝒢₁.pair U).toStdGraph w).2 := rfl
    have e2 : (𝒢₁'.pair U').vel (S.V U U' w) =
      (T.xf P.sf (𝒢₁'.pair U').toStdGraph (S.V U U' w)).2 := rfl
    have e3 : ℓ''.vel ζ = (T.xf P.sf ℓ''.toStdGraph ζ).2 := rfl
    rw [e1, e2, e3, g4, S.gen.xf_eq hw, S.gen'.xf_eq hR.1, hR.2]
  · refine le_trans (le_of_eq ?_) g7
    -- the curvature at the point of `U`
    have b1 : T.Bf P.sf (𝒢₁.pair U).toStdGraph w =
        Bnext P.sf hk (T.Bf P.sf (𝒢.pair (S.π U)).toStdGraph (S.Y U w)) :=
      (S.gen.back U w hw).2.2.1.unique (.succ .zero hk)
    -- the curvature at the partner
    have b2 : T.Bf P.sf (𝒢₁'.pair U').toStdGraph (S.V U U' w) = T.Bf P.sf ℓ''.toStdGraph ζ := by
      obtain ⟨X, hX⟩ := g2.chain hT (S.gen'.pairs _) g1
      obtain ⟨x1, x2, x3, -⟩ := hX ζ g3.mem
      have h1 := S.gen'.back U' _ hR.1
      have h2 := S.gen'.mem hR.1
      have ex : X ζ = S.Y' U' (S.V U U' w) := by
        refine (S.gen'.pairs _).eq_of_xf_eq hT x1 h2 ?_
        refine (S.gen'.pairs _).eq_of_iterate hT (k := 1) x1 h2 (x2.symm.trans ?_)
        rw [g4, ← hR.2]; rfl
      rw [ex] at x3
      exact h1.2.2.1.unique x3
    unfold gapB
    rw [b1, b2]
    rfl

end Step

end Table

end Billiard3D
