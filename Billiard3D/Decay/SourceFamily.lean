module

public import Billiard3D.Decay.SourcePieces
public import Billiard3D.Decay.Classes
public import Billiard3D.Decay.ConvexDomain

/-!
# The source fronts and the classes `𝒰_r` (proof of Paper `lem:sources`)

* `Table.cls_of_map`: if `(𝓕_♭)_* ν ∈ 𝒰_r` then `ν ∈ 𝒰_{r+2}`;
* `Table.mem_cls_of_first`: a weighted family of pairs before their first collision;
* `cap_piece`: the properties of one piece of a source front;
* `srcE`, `srcE_mem`, `srcE_holder`: its density.
-/

@[expose] public section

open RealInnerProductSpace Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Billiard3D

namespace Table

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc r : ℕ} {C₀ B : ℝ}

lemma cls_of_map (hT : T.Adm P) (hev : T.Evolves P w k₀ C₀) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀)
    (hB : 2 * C₀ ≤ B) (hN : k₀ ≤ Nc) {ν : Measure (E3 × E3)} (hν : ∀ᵐ x ∂ν, x ∈ T.Sigma P.sf)
    (h : Measure.map (T.Fb P.sf) ν ∈ T.cls P w B Nc r) : ν ∈ T.cls P w B Nc (r + 2) := by
  obtain ⟨h1, h2, 𝒢, h3, h4, h5⟩ := h
  obtain ⟨𝒜, rfl, hE⟩ := hev 𝒢 h3.toIsGenFamily h4
  have hm := (hT.aemeasurable_Fb hν).1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).1 h1, hν, 𝒜 (2 * Nc - 1),
    hE.isStdFamily hk₀ hC₀ hB h3 (by omega), hE.pairs _, ?_⟩
  have e : (r + 2) * Nc = 1 + (r * Nc + (2 * Nc - 1)) := by
    have : 1 ≤ Nc := hk₀.trans hN
    rw [add_mul]; omega
  rw [e, hT.map_iterate_add hν, Function.iterate_one, hT.map_iterate_add h2, h5]
  exact (hE.meas _).symm

/-- The conclusion of the second statement of Paper `lem:regular`. -/
def RegularB (T : Table) (P : Params) (w : WParams) (B CR : ℝ) : Prop :=
  ∀ 𝒢 : Coll, P.IsGenFamily 𝒢 → (∀ i, T.IsPair P (𝒢.pair i)) →
    ∀ (d : 𝒢.ι → E2 → ℝ) (A H ε m : ℝ), 1 ≤ A → 1 ≤ H → 0 < ε → ε ≤ 1 →
      𝒢.W w ≤ ENNReal.ofReal (A * P.δ⁻¹) →
      (∀ i, ∀ ξ ∈ (𝒢.pair i).D, ε ≤ d i ξ ∧ d i ξ ≤ 1) →
      (∀ i, ∀ ξ ∈ (𝒢.pair i).D, ∀ ζ ∈ (𝒢.pair i).D, |d i ξ - d i ζ| ≤
        H * ‖T.xf P.sf (𝒢.pair i).toStdGraph ξ - T.xf P.sf (𝒢.pair i).toStdGraph ζ‖ ^ P.γ) →
      HasSum (fun i => 𝒢.p i * (𝒢.pair i).wt (d i)) m →
      ∀ Nc r : ℕ, CR * (1 + Real.log (A * H / (ε * m))) ≤ ((r * Nc : ℕ) : ℝ) →
        (ENNReal.ofReal m⁻¹ • Measure.sum fun i =>
          ENNReal.ofReal (𝒢.p i) • T.flatW P (𝒢.pair i) (d i)) ∈ T.cls P w B Nc r

/-- A weighted family of pairs before their first collision. -/
theorem mem_cls_of_first (hT : T.Adm P) (hev : T.Evolves P w k₀ C₀) (hk₀ : 1 ≤ k₀) (hC₀ : 0 < C₀)
    (hB : 2 * C₀ ≤ B) (hN : k₀ ≤ Nc) {CR : ℝ} (hCR : 0 < CR) (hreg : T.RegularB P w B CR)
    {J : Type} [Fintype J] {ℓ : J → StdPair} {q : J → ℝ} (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1)
    (hpre : ∀ j, T.IsPre P (ℓ j)) (hinj : ∀ j, InjOn (T.xf P.sf (ℓ j).toStdGraph) (ℓ j).D)
    {𝒜 : J → Coll} (a1 : ∀ j, P.IsGenFamily (𝒜 j)) (a2 : ∀ j i, T.IsPair P ((𝒜 j).pair i))
    (a3 : ∀ j, T.flatMeasColl P.sf (𝒜 j) = Measure.map (T.Fb P.sf) (T.flatMeas P.sf (ℓ j)))
    {X : ∀ j, (𝒜 j).ι → E2 → E2} (hX : ∀ j i, ∀ ζ ∈ ((𝒜 j).pair i).D, X j i ζ ∈ (ℓ j).D ∧
      T.xf P.sf ((𝒜 j).pair i).toStdGraph ζ =
        T.Fb P.sf (T.xf P.sf (ℓ j).toStdGraph (X j i ζ)))
    {e : J → E3 × E3 → ℝ} (he : ∀ j, Measurable (e j)) {A H ε : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : ∑ j, ENNReal.ofReal (q j) * (𝒜 j).W w ≤ ENNReal.ofReal (A * P.δ⁻¹))
    (hb : ∀ j, ∀ ξ ∈ (ℓ j).D, ε ≤ e j (T.xf P.sf (ℓ j).toStdGraph ξ) ∧
      e j (T.xf P.sf (ℓ j).toStdGraph ξ) ≤ 1)
    (hdH : ∀ j i, ∀ ξ ∈ ((𝒜 j).pair i).D, ∀ ζ ∈ ((𝒜 j).pair i).D,
      |e j (T.xf P.sf (ℓ j).toStdGraph (X j i ξ)) - e j (T.xf P.sf (ℓ j).toStdGraph (X j i ζ))| ≤
        H * ‖T.xf P.sf ((𝒜 j).pair i).toStdGraph ξ -
          T.xf P.sf ((𝒜 j).pair i).toStdGraph ζ‖ ^ P.γ)
    (hr : CR * (1 + Real.log (A * H / (ε * ε))) ≤ ((r * Nc : ℕ) : ℝ)) :
    ∃ m > 0, (ENNReal.ofReal m⁻¹ • Measure.sum fun j => ENNReal.ofReal (q j) •
      T.flatW P (ℓ j) fun ξ => e j (T.xf P.sf (ℓ j).toStdGraph ξ)) ∈ T.cls P w B Nc (r + 2) := by
  classical
  have hKf := P.one_le_Kf
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Coll, 𝒢 = (⟨J, q, ℓ, hq⟩ : Coll).bind 𝒜 := ⟨_, rfl⟩
  have hg : P.IsGenFamily ((⟨J, q, ℓ, hq⟩ : Coll).bind 𝒜) :=
    Params.IsGenFamily.bind ⟨fun j => (hpre j).std.toIsGenStdPair, by
      rw [← hq1]; exact hasSum_fintype q⟩ a1
  have hp : ∀ x : Σ j, (𝒜 j).ι, T.IsPair P ((𝒜 x.1).pair x.2) := fun x => a2 x.1 x.2
  have hd : ∀ (x : Σ j, (𝒜 j).ι), ∀ ξ ∈ ((𝒜 x.1).pair x.2).D,
      ε ≤ e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ξ)) ∧
      e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ξ)) ≤ 1 := fun x ξ hξ =>
    hb _ _ (hX x.1 x.2 ξ hξ).1
  -- the mass
  have hw0 : ∀ x : Σ j, (𝒜 j).ι, ((𝒜 x.1).pair x.2).Weight P
      (fun ζ => e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ζ))) ε (H * P.Kf ^ P.γ) := fun x =>
    ⟨hε, by positivity, fun ξ hξ => (hd x ξ hξ).1, fun ξ hξ => (hd x ξ hξ).2, fun ξ hξ ζ hζ => by
      refine (hdH x.1 x.2 ξ hξ ζ hζ).trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by linarith) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (((hp x).hasPast hT).norm_xf_sub_le hT (hp x).std.isGen hξ hζ) P.γ_pos.le) (by linarith)⟩
  have hwt : ∀ x : Σ j, (𝒜 j).ι, ε ≤ ((𝒜 x.1).pair x.2).wt
      (fun ζ => e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ζ))) ∧ ((𝒜 x.1).pair x.2).wt
      (fun ζ => e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ζ))) ≤ 1 := fun x =>
    (hw0 x).wt_mem (hp x).std.isGen.toIsGenStdPair
  have hgs : HasSum (fun x : Σ j, (𝒜 j).ι => q x.1 * (𝒜 x.1).p x.2) 1 := hg.hasSum
  have hp0 : ∀ x : Σ j, (𝒜 j).ι, 0 < q x.1 * (𝒜 x.1).p x.2 := fun x =>
    mul_pos (hq _) ((𝒜 x.1).p_pos _)
  have hsm : Summable fun x : Σ j, (𝒜 j).ι => q x.1 * (𝒜 x.1).p x.2 * ((𝒜 x.1).pair x.2).wt
      (fun ζ => e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ζ))) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hp0 x).le (hε.le.trans (hwt x).1))
      (fun x => mul_le_of_le_one_right (hp0 x).le (hwt x).2) hgs.summable
  obtain ⟨m, hm⟩ := hsm
  have hmε : ε ≤ m := by
    have := hasSum_le (fun x => mul_le_mul_of_nonneg_left (hwt x).1 (hp0 x).le)
      (hgs.mul_right ε) hm
    rwa [one_mul] at this
  have hm0 : 0 < m := hε.trans_le hmε
  have key := hreg _ hg hp (fun x : Σ j, (𝒜 j).ι => fun ζ =>
    e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ζ))) A H ε m hA hH hε hε1
    (by rw [Coll.W_bind, tsum_fintype]; exact hW) hd (fun x => hdH x.1 x.2) hm Nc r (by
      refine le_trans ?_ hr
      have h1 : A * H / (ε * m) ≤ A * H / (ε * ε) := by gcongr
      have h2 : 0 < A * H / (ε * m) := by positivity
      have h3 := Real.log_le_log h2 h1
      exact mul_le_mul_of_nonneg_left (by linarith) hCR.le)
  refine ⟨m, hm0, cls_of_map hT hev hk₀ hC₀ hB hN (Measure.ae_smul_measure ?_ _) ?_⟩
  · rw [Measure.ae_sum_iff]
    refine fun j => Measure.ae_smul_measure ?_ _
    rw [(hpre j).flatW_eq (he j)]
    exact (withDensity_absolutelyContinuous _ _).ae_le ((hpre j).ae_sigma hT)
  · convert key using 1
    have hae : ∀ j, ∀ᵐ x ∂(T.flatW P (ℓ j) fun ξ => e j (T.xf P.sf (ℓ j).toStdGraph ξ)),
        x ∈ T.Sigma P.sf := fun j => by
      rw [(hpre j).flatW_eq (he j)]
      exact (withDensity_absolutelyContinuous _ _).ae_le ((hpre j).ae_sigma hT)
    have hae' : ∀ᵐ x ∂(Measure.sum fun j => ENNReal.ofReal (q j) • T.flatW P (ℓ j) fun ξ =>
        e j (T.xf P.sf (ℓ j).toStdGraph ξ)), x ∈ T.Sigma P.sf := by
      rw [Measure.ae_sum_iff]
      exact fun j => Measure.ae_smul_measure (hae j) _
    rw [Measure.map_smul _ (hT.aemeasurable_Fb hae').1]
    congr 1
    rw [Measure.map_sum (hT.aemeasurable_Fb hae').1]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    refine Eq.trans (tsum_congr fun j => ?_) (_root_.tsum_sigma' fun x : Σ j, (𝒜 j).ι =>
      (ENNReal.ofReal (q x.1 * (𝒜 x.1).p x.2) • T.flatW P ((𝒜 x.1).pair x.2) fun ζ =>
        e x.1 (T.xf P.sf (ℓ x.1).toStdGraph (X x.1 x.2 ζ))) s).symm
    rw [Measure.map_smul _ (hT.aemeasurable_Fb (hae j)).1,
      (hpre j).push hT (hinj j) (a2 j) (a3 j) (hX j) (he j), smul_apply, smul_eq_mul,
      Measure.sum_apply _ hs, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.ofReal_mul (hq j).le, mul_assoc]

end Table

/-! ## One piece of a source front -/

/-- The properties of a piece of the source front. -/
theorem cap_piece {T : Table} {P : Params} (hT : T.Adm P) (hZ : 2 * P.sf⁻¹ ≤ P.Z)
    (hδ : (2 * P.δ) ^ (1 - P.γ) ≤ P.sf / 2) {d : ℝ} (hd : 0 < d) {i : Fin T.k}
    (hds : 2 * T.radius i * d + d ^ 2 ≤ P.sf ^ 2) {n : E3} (hn : ‖n‖ = 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (hη2 : 4 * P.sf * η ≤ P.δ) {R : E3 ≃ₗᵢ[ℝ] E3} {H : Set (E3 × ℝ)}
    (hH : H.Finite) (hk : ∀ x ∈ H, 0 ≤ x.2) (hR : R e3 ∈ hemis H)
    (hQ : ∀ p ∈ hemis H, T.srcCos d i < ⟪n, p⟫ ∧ (‖p‖ = 1 → ‖p - R e3‖ ≤ η)) :
    T.IsPre P (capPair P.sf (T.ctr i 0 + (T.radius i + d) • n) R (capDom P.sf R (hemis H))) ∧
    InjOn (T.xf P.sf (capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R
      (capDom P.sf R (hemis H)))) (capDom P.sf R (hemis H)) ∧
    (∀ ξ ∈ capDom P.sf R (hemis H),
      T.xf P.sf (capGraph P.sf (T.ctr i 0 + (T.radius i + d) • n) R (capDom P.sf R (hemis H))) ξ =
        T.srcPt P.sf d i n (capVel P.sf R ξ) ∧ ‖capVel P.sf R ξ‖ = 1 ∧
      capVel P.sf R ξ ∈ T.srcDir d i n ∧ 1 / 2 ≤ ⟪R e3, capVel P.sf R ξ⟫ ∧
      ‖capVel P.sf R ξ - R e3‖ ≤ η) ∧
    0 < volume.real (capDom P.sf R (hemis H)) ∧
    (capPair P.sf (T.ctr i 0 + (T.radius i + d) • n) R (capDom P.sf R (hemis H))).bdry ≤
      (volume.real (capDom P.sf R (hemis H)))⁻¹ * (2 * Real.pi * (P.sf * η)) := by
  have hs := P.sf_pos
  have hδ0 := P.δ_pos
  obtain ⟨z, hz⟩ : ∃ z, z = T.ctr i 0 + (T.radius i + d) • n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = capDom P.sf R (hemis H) := ⟨_, rfl⟩
  have hDb : ∀ ξ ∈ D, ‖ξ‖ ≤ P.sf * η := fun ξ hξ =>
    norm_le_of_mem_capDom (fun p hp => (hQ p hp).2) (hD ▸ hξ)
  have hDs : ∀ ξ ∈ D, ‖ξ‖ < P.sf := fun ξ hξ => by rw [hD] at hξ; exact hξ.1
  have hconv : Convex ℝ D := hD ▸ capDom_convex hk hR
  have hopen : IsOpen D := hD ▸ isOpen_capDom (isOpen_hemis hH)
  have h0 : (0 : E2) ∈ D := hD ▸ zero_mem_capDom hs hR
  have hball : D ⊆ closedBall 0 (P.sf * η) := fun ξ hξ => by
    rw [mem_closedBall_zero_iff]; exact hDb ξ hξ
  obtain ⟨c1, c2, c3, c4⟩ := convex_domain hconv hopen ⟨0, h0⟩ (by positivity) hball
  have hRe : ‖R e3‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_e3]
  have hvol : 0 < volume.real D := ENNReal.toReal_pos (hopen.measure_pos volume ⟨0, h0⟩).ne'
    c1.isBounded.measure_lt_top.ne
  have hv : ∀ ξ ∈ D, ‖capVel P.sf R ξ‖ = 1 ∧ capVel P.sf R ξ ∈ T.srcDir d i n ∧
      1 / 2 ≤ ⟪R e3, capVel P.sf R ξ⟫ ∧ ‖capVel P.sf R ξ - R e3‖ ≤ η := fun ξ hξ => by
    have h1 := norm_capVel (R := R) (hDs ξ hξ)
    have h2 : capVel P.sf R ξ ∈ hemis H := by rw [hD] at hξ; exact hξ.2
    have h3 := (hQ _ h2).2 h1
    refine ⟨h1, (T.mem_srcDir_iff hd hn h1).2 (hQ _ h2).1, ?_, h3⟩
    have h4 : ‖capVel P.sf R ξ - R e3‖ ^ 2 = 2 - 2 * ⟪R e3, capVel P.sf R ξ⟫ := by
      rw [@norm_sub_sq_real, h1, hRe, real_inner_comm]; ring
    nlinarith [norm_nonneg (capVel P.sf R ξ - R e3)]
  have hvel : ∀ ξ ∈ D, (capGraph P.sf z R D).vel ξ = capVel P.sf R ξ := fun ξ hξ =>
    (capVel_eq (hDs ξ hξ)).symm
  have hgr : P.IsGraph P.a₀ (capGraph P.sf z R D) :=
    Cap.isGraph hZ c1 c2 c3 h0 (ρ := P.sf * η) (by nlinarith) (by nlinarith) hDb hδ
  obtain ⟨r1, r2, r3⟩ := Table.Cap.isReady (T := T) (R := R) (D := D) hT.const hd hds hn hDs
    fun ξ hξ => by rw [← hz, hvel ξ hξ]; exact (hv ξ hξ).2.1
  rw [← hz] at r1 r2 r3
  have hin : P.IsInitialPairOf T (capPair P.sf z R D) :=
    ⟨⟨hgr.mono P.aplus_le, capPair_density hvol⟩, r2⟩
  have hstd : P.IsStdPairOf T (capPair P.sf z R D) :=
    Params.isStdPairOf_iff.2 ⟨Params.ΓplusOf_subset_ΓOf ⟨hgr.mono P.aplus_le, r2⟩, capPair_density hvol⟩
  have hxf : ∀ ξ ∈ D, T.xf P.sf (capGraph P.sf z R D) ξ =
      T.srcPt P.sf d i n (capVel P.sf R ξ) := fun ξ hξ => by rw [r3 ξ hξ, hvel ξ hξ]
  rw [← hz, ← hD]
  refine ⟨⟨hstd, _, 0, hin, r1, .refl⟩, fun ξ hξ ζ hζ h => ?_,
    fun ξ hξ => ⟨hxf ξ hξ, hv ξ hξ⟩, hvol,
      capPair_bdry_le (by positivity) hstd.toIsGenStdPair hvol ?_⟩
  · rw [hxf ξ hξ, hxf ζ hζ] at h
    have h1 : capVel P.sf R ξ = capVel P.sf R ζ := congrArg Prod.snd h
    rw [← capCoord_capVel (R := R) hs ξ, h1, capCoord_capVel hs]
  · exact c4

/-! ## The density -/

/-- `d_{z,j}` of the paper, as a function of the point `x = (q,p)` of `Σ_♭`; `v = p_G`. -/
def srcE (g : E3 × E3 → ℝ) (n v : E3) (L : ℝ) (x : E3 × E3) : ℝ :=
  g x * ⟪n, x.2⟫ * (⟪v, x.2⟫)⁻¹ * (2 * L)⁻¹

lemma measurable_srcE {g : E3 × E3 → ℝ} (hg : Measurable g) (n v : E3) (L : ℝ) :
    Measurable (srcE g n v L) := by
  have h1 : Measurable fun x : E3 × E3 => ⟪n, x.2⟫ := by fun_prop
  have h2 : Measurable fun x : E3 × E3 => ⟪v, x.2⟫ := by fun_prop
  exact ((hg.mul h1).mul h2.inv).mul_const _

lemma srcE_mem {g : E3 × E3 → ℝ} {n v : E3} {L c : ℝ} {x : E3 × E3} (hL : 1 ≤ L) (hn : ‖n‖ = 1)
    (hv : ‖v‖ = 1) (hx : ‖x.2‖ = 1) (hg : L⁻¹ ≤ g x ∧ g x ≤ L) (hc : 0 < c) (h1 : c ≤ ⟪n, x.2⟫)
    (h2 : 1 / 2 ≤ ⟪v, x.2⟫) : c / (2 * L ^ 2) ≤ srcE g n v L x ∧ srcE g n v L x ≤ 1 := by
  have a1 : ⟪n, x.2⟫ ≤ 1 := by have := real_inner_le_norm n x.2; rwa [hn, hx, one_mul] at this
  have a2 : ⟪v, x.2⟫ ≤ 1 := by have := real_inner_le_norm v x.2; rwa [hv, hx, one_mul] at this
  have hL0 : 0 < L := by linarith
  have hv0 : 0 < ⟪v, x.2⟫ := by linarith
  have a3 : 1 ≤ (⟪v, x.2⟫)⁻¹ := (one_le_inv₀ hv0).2 a2
  have a4 : (⟪v, x.2⟫)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hv0 two_pos]; linarith
  have hg0 : 0 < g x := (inv_pos.2 hL0).trans_le hg.1
  constructor
  · calc c / (2 * L ^ 2) = L⁻¹ * c * 1 * (2 * L)⁻¹ := by field_simp
      _ ≤ _ := by
        have p1 := mul_le_mul hg.1 h1 hc.le hg0.le
        have p2 := mul_le_mul p1 a3 zero_le_one (mul_nonneg hg0.le (hc.le.trans h1))
        exact mul_le_mul_of_nonneg_right p2 (by positivity)
  · calc srcE g n v L x ≤ L * 1 * 2 * (2 * L)⁻¹ := by
          unfold srcE; gcongr; exacts [hc.le.trans h1, hg.2]
      _ = 1 := by field_simp

lemma srcE_holder {g : E3 × E3 → ℝ} {n v : E3} {L K : ℝ} {x y : E3 × E3} (hL : 1 ≤ L)
    (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x.2‖ = 1) (hy : ‖y.2‖ = 1)
    (_hgx : L⁻¹ ≤ g x ∧ g x ≤ L) (hgy : L⁻¹ ≤ g y ∧ g y ≤ L) (hgl : |g x - g y| ≤ L * ‖x - y‖)
    (hxy : ‖x - y‖ ≤ K * √‖x.2 - y.2‖) (hnx : 0 ≤ ⟪n, x.2⟫) (hny : 0 ≤ ⟪n, y.2⟫)
    (h2x : 1 / 2 ≤ ⟪v, x.2⟫) (h2y : 1 / 2 ≤ ⟪v, y.2⟫) :
    |srcE g n v L x - srcE g n v L y| ≤ (K + 6) * √‖x.2 - y.2‖ := by
  have hL0 : 0 < L := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = ‖x.2 - y.2‖ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = √t := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have hu0 : 0 ≤ u := hu ▸ Real.sqrt_nonneg _
  have hu2 : u ^ 2 = t := by rw [hu, Real.sq_sqrt ht0]
  have ht2 : t ≤ 2 := by
    rw [ht]; exact (norm_sub_le _ _).trans (by rw [hx, hy]; norm_num)
  have hu1 : u ≤ 2 := by nlinarith
  have htu : t ≤ 2 * u := by nlinarith
  rw [← ht, ← hu] at hxy ⊢
  have i1 : ∀ e : E3, ‖e‖ = 1 → |⟪e, x.2⟫ - ⟪e, y.2⟫| ≤ 2 * u := fun e he => by
    rw [← inner_sub_right]
    have := abs_real_inner_le_norm e (x.2 - y.2)
    rw [he, one_mul, ← ht] at this
    exact this.trans htu
  have b1 := i1 n hn
  have b2 := i1 v hv
  have a1 : ⟪n, x.2⟫ ≤ 1 := by have := real_inner_le_norm n x.2; rwa [hn, hx, one_mul] at this
  have a2 : ⟪n, y.2⟫ ≤ 1 := by have := real_inner_le_norm n y.2; rwa [hn, hy, one_mul] at this
  have hvx : 0 < ⟪v, x.2⟫ := by linarith
  have hvy : 0 < ⟪v, y.2⟫ := by linarith
  have c1 : (⟪v, x.2⟫)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hvx two_pos]; linarith
  have c2 : (⟪v, y.2⟫)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hvy two_pos]; linarith
  have c3 : |(⟪v, x.2⟫)⁻¹ - (⟪v, y.2⟫)⁻¹| ≤ 8 * u := by
    have e : (⟪v, x.2⟫)⁻¹ - (⟪v, y.2⟫)⁻¹ =
        (⟪v, x.2⟫)⁻¹ * (⟪v, y.2⟫)⁻¹ * (⟪v, y.2⟫ - ⟪v, x.2⟫) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    calc _ ≤ 2 * 2 * (2 * u) := by gcongr
      _ = 8 * u := by ring
  have d1 : |g x - g y| ≤ L * (K * u) := hgl.trans (by gcongr)
  have hgy0 : 0 < g y := (inv_pos.2 hL0).trans_le hgy.1
  obtain ⟨a, ha⟩ : ∃ a, a = g x := ⟨_, rfl⟩
  have e : srcE g n v L x - srcE g n v L y = ((g x - g y) * ⟪n, x.2⟫ * (⟪v, x.2⟫)⁻¹ +
      g y * (⟪n, x.2⟫ - ⟪n, y.2⟫) * (⟪v, x.2⟫)⁻¹ +
      g y * ⟪n, y.2⟫ * ((⟪v, x.2⟫)⁻¹ - (⟪v, y.2⟫)⁻¹)) * (2 * L)⁻¹ := by
    unfold srcE; ring
  have hLKu : 0 ≤ L * (K * u) := (abs_nonneg _).trans d1
  have f1 : |(g x - g y) * ⟪n, x.2⟫ * (⟪v, x.2⟫)⁻¹| ≤ L * (K * u) * 1 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hnx, abs_of_pos (inv_pos.2 hvx)]
    gcongr
  have f2 : |g y * (⟪n, x.2⟫ - ⟪n, y.2⟫) * (⟪v, x.2⟫)⁻¹| ≤ L * (2 * u) * 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hgy0, abs_of_pos (inv_pos.2 hvx)]
    gcongr; exact hgy.2
  have f3 : |g y * ⟪n, y.2⟫ * ((⟪v, x.2⟫)⁻¹ - (⟪v, y.2⟫)⁻¹)| ≤ L * 1 * (8 * u) := by
    rw [abs_mul, abs_mul, abs_of_pos hgy0, abs_of_nonneg hny]
    gcongr; exact hgy.2
  rw [e, abs_mul, abs_of_pos (inv_pos.2 (by linarith : 0 < 2 * L))]
  calc _ ≤ (L * (K * u) * 1 * 2 + L * (2 * u) * 2 + L * 1 * (8 * u)) * (2 * L)⁻¹ := by
        gcongr
        exact (abs_add_three _ _ _).trans (add_le_add (add_le_add f1 f2) f3)
    _ = _ := by field_simp; ring

end Billiard3D
