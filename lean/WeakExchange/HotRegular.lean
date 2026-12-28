-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointMarginalCost
public import WeakExchange.JointCharges
public import WeakExchange.JointBoxCost
public import WeakExchange.HotCubesPrice
public import WeakExchange.GluePriceWeights
public import WeakExchange.GluePriceSea
public import WeakExchange.GluePriceExchange
import Mathlib

@[expose] public section

noncomputable section

/-!
# Regular full-cell cancellation for Sections 13.2 and 14.2

Proves the regular `E`-full cell cancellation for `HotCubes.cellCollarExcess` and
`JointState.Side.localCost` in Sections 13.2 and 14.2:
1. **Exact equivalence between `JointState` local box costs and `HotCubes.cellCollarExcess`**:
   identifies `JointState.boxSpatial` (with `b = freeRate d l`) with
   `HotCubes.cellSeaExcess` (at `δ_sea = 0`, `ρ_cap = seaCap d μ`) plus
   `HotCubes.cellExchangeExcess`, and `JointState.Side.localCost` with
   `s.mass ω * HotCubes.cellCollarExcess`;
2. **Core regular full-cell cancellation**:
   on any regular cell (`K.box z_K ⊆ away d (2 * R) 𝔑` and `2 ≤ w * |n'(x) + p|` for
   `x ∈ K.box z_K ∩ Iᶜ` with `u(x) ≥ 3 ζ`), cancels the `-a φ²` bulk term of
   `targetBulkEnergy` on `Y_K = K.box z_K ∩ away d (4 * ζ * R) I` against the `-a ψ₁²` sea
   term and `+a` exchange term via `GluePrice.keepWeight_sq_add_seaWeightOne_sq_eq_one`,
   bounds interior gradients at order `O(1 / w²)` and the single-step upper face slice at
   volume `O((1 / R) w^{d - 1})`, and charges the missing near-surface strip
   `(K.box z_K ∩ Iᶜ) \ Y_K` (`u < 4 ζ`, where `ψ₁ = 0`) to the plane-bounded shell
   `GluePrice.vol_rescaledShell_cube_le`, obtaining `O((1 + A) w^{d - 2})`;
3. **Section 13.2 and Section 14.2 regular full-cell collar excess bounds**:
   combines Lemma 12.3 (`cellHoleExcess ≤ targetBulkEnergy + w^{d - 2}`) with the core
   cancellation to bound `HotCubes.cellCollarExcess` (both unmodified Section 13.2 weights and
   modified Section 14.2 weights outside the hot neighborhood, as well as
   `JointState.Side.localCost`) by `O((1 + A) w^{d - 2})`, and sums over regular full cells in
   a surface `q`-cube via `GluePrice.card_activeCells_cube_le` to obtain
   `O(A (1 + A) s₁^{d - 1} / w)`.
-/

namespace WeakExchange.HotRegular

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Exact bridge between `JointState` box charges and `HotCubes.cellCollarExcess` -/

section JointBridge

variable {d : Dim} {L : ℕ} [NeZero L]

lemma activeBoxes_eq_activeCells {R w : ℝ} (K : Cells d L R w) (W : Region d L) :
    JointState.activeBoxes K W = HotCubes.activeCells K W := rfl

lemma seaPartGradConst_eq_seaThetaGradConst (d : Dim) :
    GluePrice.seaPartGradConst d = HotCubes.seaThetaGradConst d := rfl

lemma selectFree_eq_antiferroCells (R w : ℝ) (W N : Region d L) (P : Finset (Region d L)) :
    JointState.selectFree R w W N P = HotCubes.antiferroCells R w W N P := by
  ext D
  simp only [JointState.selectFree, HotCubes.antiferroCells, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun ⟨_, h⟩ y hy => ?_⟩
  · intro y hyD
    have hy2 : y ∈ thicken d 2 D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, y, hyD,
        by simp [GluePrice.torusMaxDist_self']⟩
    exact Finset.mem_compl.mpr (h y hy2).1
  · intro y hy2
    obtain ⟨h1, h2, h3, h4⟩ := h y hy2
    exact Finset.mem_inter.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h1, h3, h4⟩⟩
  · obtain ⟨hyN, hyS⟩ := Finset.mem_inter.mp (h hy)
    obtain ⟨hyWc, h3, h4⟩ := Finset.mem_filter.mp hyS
    exact ⟨Finset.mem_compl.mp hyWc, hyN, h3, h4⟩

lemma freeBand_eq_antiferroCells_biUnion (R w : ℝ) (W N : Region d L)
    (P : Finset (Region d L)) :
    JointState.freeBand R w W N P = (HotCubes.antiferroCells R w W N P).biUnion id := by
  unfold JointState.freeBand
  rw [selectFree_eq_antiferroCells]

/-- Explicit numerical bound `seaCap d μ ≤ 64` whenever `|μ - κ_d| ≤ 1`, together with the
finite-torus mode density comparison `R^d * seaModeDensity d L R μ ≤ seaCap d μ` from
`GluePrice.seaModeDensity_le`. -/
lemma seaCap_le_sixty_four (d : Dim) {μ : ℝ} (hμ : |μ - kappaConst d| ≤ 1) :
    JointState.seaCap d μ ≤ 64 := by
  have hκ25 : kappaConst d ≤ 25 := kappaConst_le_twenty_five d
  have hμ36 : μ ≤ 36 := by linarith [(abs_le.mp hμ).2]
  have hsqrt6 : Real.sqrt μ ≤ 6 := by
    calc Real.sqrt μ ≤ Real.sqrt (6 ^ 2) := Real.sqrt_le_sqrt (by norm_num; exact hμ36)
      _ = 6 := Real.sqrt_sq (by norm_num)
  have hbase4 : (Real.sqrt μ + 2) / 2 ≤ 4 := by linarith
  have hbase_nn : 0 ≤ (Real.sqrt μ + 2) / 2 := by positivity
  have hd3 : d.toNat ≤ 3 := by cases d <;> decide
  unfold JointState.seaCap
  calc ((Real.sqrt μ + 2) / 2) ^ d.toNat
      ≤ (4 : ℝ) ^ d.toNat := pow_le_pow_left₀ hbase_nn hbase4 _
    _ ≤ (4 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hd3
    _ = 64 := by norm_num

lemma mul_seaModeDensity_le_seaCap (d : Dim) (L : ℕ) [NeZero L] {R μ : ℝ}
    (hR : 0 < R) (hRL : R ≤ (L : ℝ)) (hμ : 0 ≤ μ) :
    R ^ d.toNat * GluePrice.seaModeDensity d L R μ ≤ JointState.seaCap d μ := by
  have h := GluePrice.seaModeDensity_le d L hR hRL hμ
  have hRd : 0 < R ^ d.toNat := pow_pos hR _
  unfold JointState.seaCap
  rwa [le_div_iff₀ hRd, mul_comm] at h

/-- Exact algebraic equality between `JointState.boxSpatial` (at `b = freeRate d l`) and
`HotCubes.cellSeaExcess` (at `δ_sea = 0`, `ρ_cap = seaCap d μ`) plus
`HotCubes.cellExchangeExcess`. -/
theorem boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess
    {R w : ℝ} (hR : 1 ≤ R) (hw : 2 ≤ w) (K : Cells d L R w)
    (l : ℕ) (μ : ℝ) {u : Spinor} (hu : sq2 u = 1)
    (W N : Region d L) (P : Finset (Region d L))
    {n : Sites d L → Fin 3 → ℝ} (hn : ∀ z, GluePrice.vecNormSq (n z) = 1)
    (z : Sites d L) :
    let p_dir := blochVec u
    let ψ₁ := GluePrice.seaWeightOne R w p_dir W N n
    let n_turn := GluePrice.turnedDirOne R w u W n
    let 𝒜 := HotCubes.antiferroCells R w W N P
    JointState.boxSpatial K μ (JointState.freeRate d l) u W N P n z =
      HotCubes.cellSeaExcess K 0 (JointState.seaCap d μ) W ψ₁ n_turn z +
        HotCubes.cellExchangeExcess K l W 𝒜 z := by
  intro p_dir ψ₁ n_turn 𝒜
  have hR0 : 0 < R := by linarith
  let E_K : Region d L := K.box z ∩ Wᶜ
  let S_K : Region d L := JointState.slice W K z
  let A_tot : Region d L := 𝒜.biUnion id
  have hS_sub_E : S_K ⊆ E_K := fun x hx => by
    obtain ⟨hxK, hxO⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hxK, (Finset.mem_filter.mp hxO).1⟩
  have hA_sub_Wc : A_tot ⊆ Wᶜ := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hD).2.1 hxD
  have hKA_eq_EA : K.box z ∩ JointState.freeBand R w W N P = E_K ∩ A_tot := by
    rw [freeBand_eq_antiferroCells_biUnion]
    ext x
    simp only [E_K, A_tot, Finset.mem_inter]
    exact ⟨fun ⟨hxK, hxA⟩ => ⟨⟨hxK, hA_sub_Wc hxA⟩, hxA⟩,
      fun ⟨⟨hxK, _⟩, hxA⟩ => ⟨hxK, hxA⟩⟩
  have hmiss_eq : ∑ x ∈ S_K, (1 - (ψ₁ x) ^ 2) = ∑ x ∈ E_K, (1 - (ψ₁ x) ^ 2) := by
    refine Finset.sum_subset hS_sub_E fun x hxE hxnotS => ?_
    obtain ⟨hxK, hxWc⟩ := Finset.mem_inter.mp hxE
    have hgt : ¬ GluePrice.rescaledDist R W x ≤ 5 * w := fun hle =>
      hxnotS (Finset.mem_inter.mpr ⟨hxK, Finset.mem_filter.mpr ⟨hxWc, hle⟩⟩)
    have hψ1 : ψ₁ x = 1 :=
      GluePrice.seaWeightOne_of_four_w_add_one_le p_dir N n (by linarith)
    rw [hψ1]; norm_num
  have hbond_eq : ∀ a : Fin d.toNat,
      (∑ x ∈ S_K, JointState.sideBond R w u W N n x (x + Pi.single a 1)) =
        ∑ x ∈ E_K, JointState.sideBond R w u W N n x (x + Pi.single a 1) := by
    intro a
    refine Finset.sum_subset hS_sub_E fun x hxE hxnotS => ?_
    have hxK := (Finset.mem_inter.mp hxE).1
    have hx_not_outer : x ∉ JointState.outerBand R w W := fun h =>
      hxnotS (Finset.mem_inter.mpr ⟨hxK, h⟩)
    exact JointState.sideBond_support hR hw hu N hn a x hx_not_outer
  have hsum_bonds :
      (∑ a : Fin d.toNat, ∑ x ∈ S_K, JointState.sideBond R w u W N n x (x + Pi.single a 1)) =
        ∑ a : Fin d.toNat, ∑ x ∈ E_K, JointState.sideBond R w u W N n x (x + Pi.single a 1) :=
    Finset.sum_congr rfl fun a _ => hbond_eq a
  have hcard_split : (E_K.card : ℝ) =
      ((E_K \ A_tot).card : ℝ) + ((E_K ∩ A_tot).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter E_K A_tot).symm
  have hsum_one_sub : ∑ x ∈ E_K, (1 - (ψ₁ x) ^ 2) =
      (E_K.card : ℝ) - ∑ x ∈ E_K, (ψ₁ x) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold JointState.boxSpatial JointState.freeRate HotCubes.cellSeaExcess
    HotCubes.cellExchangeExcess vol
  dsimp only [S_K, E_K, A_tot, ψ₁, n_turn, p_dir] at hKA_eq_EA hmiss_eq hsum_one_sub hcard_split hsum_bonds ⊢
  rw [hKA_eq_EA, hmiss_eq, hsum_one_sub, hcard_split, hsum_bonds]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d.toNat)))]
  have hgrad_congr :
      (∑ x ∈ E_K,
        ((-exchangeDensity d.toNat + 0) * (ψ₁ x) ^ 2 +
          JointState.seaCap d μ * ∑ a : Fin d.toNat,
            let y := x + Pi.single a 1
            (R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
              (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
                (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
              (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
                (if 4 * w ≤ GluePrice.rescaledDist R W x ∧
                    4 * w ≤ GluePrice.rescaledDist R W y
                  then 0 else HotCubes.seaThetaGradConst d / w ^ 2)))) =
      -exchangeDensity d.toNat * (∑ x ∈ E_K, (ψ₁ x) ^ 2) +
        JointState.seaCap d μ * ∑ x ∈ E_K, ∑ a : Fin d.toNat,
          JointState.sideBond R w u W N n x (x + Pi.single a 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [add_zero, Finset.mul_sum]
    · rw [← Finset.mul_sum]
      refine congrArg (JointState.seaCap d μ * ·)
        (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_)
      unfold JointState.sideBond JointState.seaBondTerm
      dsimp only [ψ₁, n_turn, p_dir]
      split_ifs <;> rfl
  rw [hgrad_congr]
  have hRd_ne : (R ^ d.toNat : ℝ) ≠ 0 := (pow_pos hR0 _).ne'
  field_simp [hRd_ne]
  ring

section SideBridge

local instance instDecidableEqSitesHotReg {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {R w ς τ : ℝ} {kc : ℕ} {W : Region d L}
  {P : Finset (Region d L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma nonfull_eq_origNonFullRegion (s : JointState.Side W τ P ι κ)
    (K : Cells d L R w) (η : ℝ) (ω : JointState.ReadSpace W τ P ι) :
    s.nonfull K η ω = HotCubes.origNonFullRegion K η W (s.pair ω) := by
  ext x
  simp only [JointState.Side.nonfull, HotCubes.origNonFullRegion, HotCubes.origNonFullCells,
    activeBoxes_eq_activeCells, Finset.mem_biUnion, Finset.mem_filter]

lemma smoothedGradEnergy_sub_smoothedMass_subset {α : Type*} [Fintype α]
    {R μ : ℝ} {D₁ Y_K : Region d L} (hsub : D₁ ⊆ Y_K)
    (φ : Sites d L → ℝ) (G : Matrix (Orb d L) α ℂ)
    (hvanish : ∀ x ∈ Y_K, x ∉ D₁ →
      φ x = 0 ∧ ∀ a : Fin d.toNat, φ (x + Pi.single a 1) = 0) :
    smoothedGradEnergy d R D₁ (scalarSiteDiag d L φ * G) -
        μ * smoothedMass d D₁ (scalarSiteDiag d L φ * G) =
      smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) -
        μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G) := by
  have hgrad :
      smoothedGradEnergy d R D₁ (scalarSiteDiag d L φ * G) =
        smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) := by
    unfold smoothedGradEnergy
    refine congrArg (R ^ 2 * ·) (Finset.sum_congr rfl fun a _ => ?_)
    refine Finset.sum_subset hsub fun x hxY hxnotD => ?_
    obtain ⟨h0, h1⟩ := hvanish x hxY hxnotD
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [HotCubes.scalarSiteDiag_mul_apply, HotCubes.scalarSiteDiag_mul_apply, h0, h1 a]
    simp
  have hmass :
      smoothedMass d D₁ (scalarSiteDiag d L φ * G) =
        smoothedMass d Y_K (scalarSiteDiag d L φ * G) := by
    unfold smoothedMass
    refine Finset.sum_subset hsub fun x hxY hxnotD => ?_
    obtain ⟨h0, _⟩ := hvanish x hxY hxnotD
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [HotCubes.scalarSiteDiag_mul_apply, h0]
    simp
  rw [hgrad, hmass]

/-- Exact equality between `s.measuredPrice` on `K.box z ∩ deepSites R w ζ W` and
`s.mass ω * HotCubes.cellHoleExcess` on `K.box z ∩ away d (4 * ζ * R) W` (since `keepWeight`
vanishes identically for `u ≥ 2 * w`, hence on `{u > 5 * w}` and its `1`-step neighbors). -/
theorem measuredPrice_deepSites_eq_mass_mul_cellHoleExcess
    (s : JointState.Side W τ P ι κ)
    {ζ μ η : ℝ} (hR : 1 ≤ R) (hw : 1 ≤ w) (hζ : 0 < ζ)
    (kc : ℕ) (K : Cells d L R w) (ω : JointState.ReadSpace W τ P ι) (z : Sites d L) :
    s.measuredPrice ς kc ω (K.box z ∩ JointState.deepSites R w ζ W) (s.retention K η ω) R μ =
      s.mass ω *
        HotCubes.cellHoleExcess K ζ μ W (s.normalized ς kc ω) (s.retention K η ω) z := by
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  let φ := s.retention K η ω
  let D₁ : Region d L := K.box z ∩ JointState.deepSites R w ζ W
  let Y_K : Region d L := K.box z ∩ away d (4 * ζ * R) W
  have hD_sub_Y : D₁ ⊆ Y_K := by
    intro x hx
    obtain ⟨hxK, hxD⟩ := Finset.mem_inter.mp hx
    have haway := JointState.deep_away s.nonempty hR0 hxD
    rw [compl_compl] at haway
    exact Finset.mem_inter.mpr ⟨hxK, haway⟩
  have hvanish : ∀ x ∈ Y_K, x ∉ D₁ →
      φ x = 0 ∧ ∀ a : Fin d.toNat, φ (x + Pi.single a 1) = 0 := by
    intro x hxY hxnotD
    obtain ⟨hxK, hxAway⟩ := Finset.mem_inter.mp hxY
    have hx_notW : x ∉ W := fun hxW => by
      have h := (Finset.mem_filter.mp hxAway).2 x hxW
      rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h
      nlinarith
    have hu4ζ : 4 * ζ ≤ GluePrice.rescaledDist R W x := by
      rw [GluePrice.rescaledDist, le_div_iff₀ hR0]
      obtain ⟨v, hvW, hveq⟩ := GluePrice.exists_mem_distSet_eq x s.nonempty
      rw [← hveq]
      exact (Finset.mem_filter.mp hxAway).2 v hvW
    have hdepth_eq : JointState.depth R W x = GluePrice.rescaledDist R W x :=
      JointState.depth_eq s.nonempty R x
    have hu_gt5w : 5 * w < GluePrice.rescaledDist R W x := by
      by_contra hle
      push Not at hle
      apply hxnotD
      refine Finset.mem_inter.mpr ⟨hxK, Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr hx_notW, ?_, ?_⟩⟩
      · rwa [hdepth_eq]
      · rwa [hdepth_eq]
    refine ⟨GluePrice.keepWeight_of_two_w_le hw0 _ (by linarith), fun a => ?_⟩
    let y := x + Pi.single a 1
    have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
    have hdu := GluePrice.abs_rescaledDist_sub_le hR0 W y x
    rw [GluePrice.torusMaxDist_comm' y x] at hdu
    have h1R : (torusMaxDist x y : ℝ) / R ≤ 1 :=
      (div_le_one hR0).mpr ((show (torusMaxDist x y : ℝ) ≤ 1 by exact_mod_cast hxy).trans hR)
    have huy : 2 * w ≤ GluePrice.rescaledDist R W y := by linarith [(abs_le.mp hdu).1]
    exact GluePrice.keepWeight_of_two_w_le hw0 _ huy
  rw [JointState.Side.measuredPrice, s.measuredGrad_eq ς kc ω D₁ φ hR0.le,
    s.measuredMass_eq ς kc ω D₁ φ, mul_left_comm μ, ← mul_sub]
  unfold HotCubes.cellHoleExcess
  rw [smoothedGradEnergy_sub_smoothedMass_subset hD_sub_Y φ (s.normalized ς kc ω) hvanish]

/-- **Exact bridge from `JointState.Side.localCost` to `HotCubes.cellCollarExcess`**:
for `1 ≤ R`, `2 ≤ w`, `0 < ζ`, `0 < ς`, and unit sea spinor `u`, the per-box charge
`s.localCost` in `JointCharges.Side.cost_le` equals `s.mass ω` times
`HotCubes.cellCollarExcess` at `δ_sea = 0` and `ρ_cap = seaCap d μ`. -/
theorem localCost_eq_mass_mul_cellCollarExcess
    (s : JointState.Side W τ P ι κ)
    {ζ μ η : ℝ} (l kc : ℕ) (hR : 1 ≤ R) (hw : 2 ≤ w) (hζ : 0 < ζ) (hς : 0 < ς)
    {u : Spinor} (hu : sq2 u = 1) (K : Cells d L R w)
    (ω : JointState.ReadSpace W τ P ι) (z : Sites d L) :
    let N := s.nonfull K η ω
    let n' := s.dir ς kc ω
    let φ := s.retention K η ω
    let ψ₁ := GluePrice.seaWeightOne R w (blochVec u) W N n'
    let n_turn := GluePrice.turnedDirOne R w u W n'
    let 𝒜 := HotCubes.antiferroCells R w W N P
    s.localCost ς ζ μ η (JointState.freeRate d l) kc u K ω z =
      s.mass ω *
        HotCubes.cellCollarExcess K l ζ μ 0 (JointState.seaCap d μ) W
          (s.normalized ς kc ω) φ ψ₁ n_turn 𝒜 z := by
  intro N n' φ ψ₁ n_turn 𝒜
  unfold JointState.Side.localCost HotCubes.cellCollarExcess
  rw [measuredPrice_deepSites_eq_mass_mul_cellHoleExcess s hR (by linarith) hζ kc K ω z,
    boxSpatial_eq_cellSeaExcess_add_cellExchangeExcess hR hw K l μ hu W N P
      (s.dir_unit hς kc ω) z]
  ring

/-- **Bridge from `JointState.Side.cost` (`JointMarginalCost`) via `JointCharges.Side.cost_le`
to `HotCubes.cellCollarExcess` over `HotCubes.activeCells`**:
decomposes the one-sided marginal cost `s.cost` into the near-surface strip `R ^ 2 * s.strip` plus
`s.mass ω` times the sum of `HotCubes.cellCollarExcess` over `HotCubes.activeCells K W`. -/
theorem cost_le_strip_add_sum_cellCollarExcess
    (s : JointState.Side W τ P ι κ) (I J : Region d L)
    {ζ μ η : ℝ} (l kc : ℕ) (hμ : 0 ≤ μ) (hR : 1 ≤ R) (hw : 2 ≤ w)
    (hζ_pos : 0 < ζ) (hζ_le : 4 * ζ + 1 / R ≤ 1) (hς : 0 < ς)
    {u : Spinor} (hu : sq2 u = 1) (K : Cells d L R w)
    (hD : JointState.deepSites R w ζ W ⊆ JointState.layer I J)
    (he : JointState.layer I J ⊆ Wᶜ)
    (ω : JointState.ReadSpace W τ P ι) :
    let N := s.nonfull K η ω
    let n' := s.dir ς kc ω
    let φ := s.retention K η ω
    let ψ₁ := GluePrice.seaWeightOne R w (blochVec u) W N n'
    let n_turn := GluePrice.turnedDirOne R w u W n'
    let 𝒜 := HotCubes.antiferroCells R w W N P
    s.cost I J R w ς μ (JointState.freeRate d l) kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      R ^ 2 * s.strip R ζ ς kc ω +
        s.mass ω * ∑ z ∈ HotCubes.activeCells K W,
          HotCubes.cellCollarExcess K l ζ μ 0 (JointState.seaCap d μ) W
            (s.normalized ς kc ω) φ ψ₁ n_turn 𝒜 z := by
  intro N n' φ ψ₁ n_turn 𝒜
  refine (s.cost_le K ω hμ hR hw hζ_le hς hu kc hD he η (JointState.freeRate d l)).trans_eq ?_
  rw [activeBoxes_eq_activeCells, Finset.mul_sum]
  refine congrArg (R ^ 2 * s.strip R ζ ς kc ω + ·) (Finset.sum_congr rfl fun z _ => ?_)
  exact localCost_eq_mass_mul_cellCollarExcess s l kc hR hw hζ_pos hς hu K ω z

end SideBridge

end JointBridge

/-! ## Section 2: Core regular full-cell bulk cancellation and missing-strip shell bound -/

section CoreCancellation

variable {d : Dim} {L : ℕ} [NeZero L]

/-- A cell `z_K` is **regular** with respect to `(R, w, ζ, p_dir, I, 𝔑, n')` if:
1. no site of `𝔑` lies within scaled distance `2` (`2 * R` in lattice units) of `K.box z_K`, and
2. on `K.box z_K ∩ Iᶜ ∩ {u ≥ 3 ζ}`, the direction `n'` avoids `-p_dir` by `w |n'(x) + p_dir| ≥ 2`. -/
def IsRegularCell {R w : ℝ} (K : Cells d L R w) (ζ : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) (z_K : Sites d L) : Prop :=
  K.box z_K ⊆ away d (2 * R) 𝔑 ∧
    ∀ x ∈ K.box z_K, x ∉ I → 3 * ζ ≤ GluePrice.rescaledDist R I x →
      2 ≤ w * GluePrice.vecNorm (n' x + p_dir)

lemma isRegularCell_of_gt_two_div_w {R w : ℝ} (hw : 0 < w)
    (K : Cells d L R w) (ζ : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) {z_K : Sites d L}
    (hfar : ∀ x ∈ K.box z_K, ∀ v ∈ 𝔑, 2 * R ≤ (torusMaxDist x v : ℝ))
    (halign : ∀ x ∈ K.box z_K, x ∉ I → 3 * ζ ≤ GluePrice.rescaledDist R I x →
      2 / w < GluePrice.vecNorm (n' x + p_dir)) :
    IsRegularCell K ζ p_dir I 𝔑 n' z_K := by
  refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfar x hx⟩,
    fun x hx hxI hu => ?_⟩
  have h := (div_lt_iff₀ hw).mp (halign x hx hxI hu)
  linarith

lemma isRegularCell_of_notMem_cubeZpCells {R w : ℝ} (hw : 0 < w)
    (K : Cells d L R w) (q : ℕ) (ζ : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ) {z_Q z_K : Sites d L}
    (hact : z_K ∈ HotCubes.cubeActiveCells K q I z_Q)
    (hnot_zp : z_K ∉ HotCubes.cubeZpCells K q ζ p_dir I n' z_Q)
    (hfar : K.box z_K ⊆ away d (2 * R) 𝔑) :
    IsRegularCell K ζ p_dir I 𝔑 n' z_K := by
  refine ⟨hfar, fun x hx hxI hu => ?_⟩
  have hgt : 2 / w < GluePrice.vecNorm (n' x + p_dir) := by
    by_contra hle
    push Not at hle
    exact hnot_zp (Finset.mem_filter.mpr ⟨hact, x, hx, hxI, hu, hle⟩)
  linarith [(div_lt_iff₀ hw).mp hgt]

/-- On a regular cell `z_K`, `gWeight = 1` on `K.box z_K`, and on
`Y_K = K.box z_K ∩ away d (4 * ζ * R) I` (`0 < R`, `0 < w`, `0 < ζ`, `I.Nonempty` or
`3 * ζ * R ≤ L`), `gpWeight = 1` and `keepWeight² + seaWeightOne² = 1` via
`GluePrice.keepWeight_sq_add_seaWeightOne_sq_eq_one`. -/
theorem regularCell_weights_eq_one {R w ζ : ℝ} (hR : 0 < R) (hw : 0 < w) (hζ : 0 < ζ)
    (K : Cells d L R w) (p_dir : Fin 3 → ℝ) {I 𝔑 : Region d L}
    (hIL : I.Nonempty ∨ 3 * ζ * R ≤ (L : ℝ))
    (n' : Sites d L → Fin 3 → ℝ) {z_K : Sites d L}
    (hreg : IsRegularCell K ζ p_dir I 𝔑 n' z_K) :
    (∀ x ∈ K.box z_K, GluePrice.gWeight R 𝔑 x = 1) ∧
    (∀ x ∈ K.box z_K ∩ away d (4 * ζ * R) I,
      GluePrice.gpWeight w p_dir n' x = 1 ∧
      (GluePrice.keepWeight R w I 𝔑 x) ^ 2 +
        (GluePrice.seaWeightOne R w p_dir I 𝔑 n' x) ^ 2 = 1) := by
  have hg_box : ∀ x ∈ K.box z_K, GluePrice.gWeight R 𝔑 x = 1 := fun x hx =>
    GluePrice.gWeight_eq_one_of_far hR (Finset.mem_filter.mp (hreg.1 hx)).2
  refine ⟨hg_box, fun x hxY => ?_⟩
  obtain ⟨hxK, hxAway⟩ := Finset.mem_inter.mp hxY
  have hx_notI : x ∉ I := fun hxI => by
    have h := (Finset.mem_filter.mp hxAway).2 x hxI
    rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h
    nlinarith
  have hu3ζ : 3 * ζ ≤ GluePrice.rescaledDist R I x := by
    rw [GluePrice.rescaledDist, le_div_iff₀ hR]
    rcases hIL with hIne | hL3
    · obtain ⟨v, hvI, hveq⟩ := GluePrice.exists_mem_distSet_eq x hIne
      rw [← hveq]
      have h4 := (Finset.mem_filter.mp hxAway).2 v hvI
      linarith
    · by_cases hIne : I.Nonempty
      · obtain ⟨v, hvI, hveq⟩ := GluePrice.exists_mem_distSet_eq x hIne
        rw [← hveq]
        have h4 := (Finset.mem_filter.mp hxAway).2 v hvI
        linarith
      · simp only [GluePrice.distSet, hIne, ↓reduceDIte]
        exact hL3
  have hgpx : GluePrice.gpWeight w p_dir n' x = 1 :=
    GluePrice.gpWeight_eq_one_of_ge (hreg.2 x hxK hx_notI hu3ζ)
  exact ⟨hgpx, GluePrice.keepWeight_sq_add_seaWeightOne_sq_eq_one hw (hg_box x hxK) hgpx⟩

/-- On any cell `z_K` with `K.box z_K ⊆ away d (2 * R) 𝔑` (`0 < R`), no antiferromagnetic
non-full partition cell meets `K.box z_K ∩ Iᶜ`, so `cellExchangeExcess` is `a * vol(K.box z_K ∩ Iᶜ)`. -/
lemma regularCell_exchangeExcess_eq {R w : ℝ} (hR : 0 < R)
    (K : Cells d L R w) (l : ℕ) (I 𝔑 : Region d L)
    (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hfar : K.box z_K ⊆ away d (2 * R) 𝔑) :
    let 𝒜 := HotCubes.antiferroCells R w I 𝔑 P_cells
    (K.box z_K ∩ Iᶜ) ∩ 𝒜.biUnion id = ∅ ∧
      HotCubes.cellExchangeExcess K l I 𝒜 z_K =
        exchangeDensity d.toNat * vol d R (K.box z_K ∩ Iᶜ) := by
  intro 𝒜
  have hemp : (K.box z_K ∩ Iᶜ) ∩ 𝒜.biUnion id = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hxK, _⟩, D, hD, hxD⟩
    have hx2 : x ∈ thicken d 2 D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hxD,
        by simp [GluePrice.torusMaxDist_self']⟩
    have hx_𝔑 := (Finset.mem_inter.mp ((Finset.mem_filter.mp hD).2.2 hx2)).1
    have h2R := (Finset.mem_filter.mp (hfar hxK)).2 x hx_𝔑
    rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h2R
    linarith
  refine ⟨hemp, ?_⟩
  have hsdiff : (K.box z_K ∩ Iᶜ) \ 𝒜.biUnion id = K.box z_K ∩ Iᶜ := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
    exact hemp
  unfold HotCubes.cellExchangeExcess vol
  dsimp only
  rw [hsdiff, hemp, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, add_zero]

/-- Upper face slice of `K.box z_K` in direction `a` where `x + e_a` exits `K.box z_K`. -/
def upperFaceSlice {R w : ℝ} (K : Cells d L R w) (a : Fin d.toNat) (z_K : Sites d L) :
    Region d L :=
  (K.box z_K).filter fun x => x + Pi.single a 1 ∉ K.box z_K

/-- Every cell `K : Cells d L R w` has `(upperFaceSlice K a z_K).card ≤ K.k ^ (d - 1)`. -/
lemma card_upperFaceSlice_le {R w : ℝ} (K : Cells d L R w) (a : Fin d.toNat)
    (z_K : Sites d L) :
    (upperFaceSlice K a z_K).card ≤ K.k ^ (d.toNat - 1) := by
  have hkL : K.k ≤ L := Nat.le_of_dvd (NeZero.pos L) K.divides
  rcases hkL.eq_or_lt with hkeq | hklt
  · have hemp : upperFaceSlice K a z_K = ∅ := by
      ext x
      simp only [upperFaceSlice, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hnot⟩
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      rw [hkeq]
      exact ZMod.val_lt _
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · let p₀ : ZMod L := z_K a + ((K.k - 1 : ℕ) : ZMod L)
    have hsub : upperFaceSlice K a z_K ⊆ (cube K.k z_K).filter fun x => x a = p₀ := by
      intro x hx
      obtain ⟨hxK, hy_notK⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxK, ?_⟩
      have hxa_lt : (x a - z_K a).val < K.k := (Finset.mem_filter.mp hxK).2 a
      by_contra hne
      have hxa_ne : (x a - z_K a).val ≠ K.k - 1 := by
        intro hv
        apply hne
        dsimp only [p₀]
        rw [← hv, ZMod.natCast_zmod_val]
        abel
      have hxa_lt1 : (x a - z_K a).val + 1 < K.k := by omega
      apply hy_notK
      let step : Sites d L := Pi.single a 1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      by_cases hja : j = a
      · subst hja
        have heq : (x + step) j - z_K j =
            (((x j - z_K j).val + 1 : ℕ) : ZMod L) := by
          dsimp only [step]
          simp only [Pi.add_apply, Pi.single_eq_same]
          calc x j + 1 - z_K j = (x j - z_K j) + 1 := by abel
            _ = (((x j - z_K j).val : ℕ) : ZMod L) + 1 := by rw [ZMod.natCast_zmod_val]
            _ = (((x j - z_K j).val + 1 : ℕ) : ZMod L) := by push_cast; rfl
        rw [heq, ZMod.val_natCast_of_lt (hxa_lt1.trans hklt)]
        exact hxa_lt1
      · change ((x + (Pi.single a 1 : Sites d L)) j - z_K j).val < K.k
        rw [Pi.add_apply, Pi.single_eq_of_ne hja, add_zero]
        exact (Finset.mem_filter.mp hxK).2 j
    exact (Finset.card_le_card hsub).trans (GluePrice.card_cube_slice_le K.pos hkL z_K a p₀)

lemma vol_upperFaceSlice_le {R w : ℝ} (hR : 0 < R) (K : Cells d L R w)
    (a : Fin d.toNat) (z_K : Sites d L) :
    vol d R (upperFaceSlice K a z_K) ≤ (1 / R) * (w / 4) ^ (d.toNat - 1) := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hcard : ((upperFaceSlice K a z_K).card : ℝ) ≤ (K.k : ℝ) ^ (d.toNat - 1) := by
    exact_mod_cast card_upperFaceSlice_le K a z_K
  have hRd : R ^ d.toNat = R * R ^ (d.toNat - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ, mul_comm]
  have hk_le : (K.k : ℝ) / R ≤ w / 4 := (div_le_iff₀ hR).mpr (by linarith [K.size.2])
  unfold vol
  calc ((upperFaceSlice K a z_K).card : ℝ) / R ^ d.toNat
      ≤ (K.k : ℝ) ^ (d.toNat - 1) / R ^ d.toNat :=
        div_le_div_of_nonneg_right hcard (pow_nonneg hR.le _)
    _ = (1 / R) * ((K.k : ℝ) / R) ^ (d.toNat - 1) := by
        rw [hRd, div_pow]
        have hR_ne := hR.ne'
        have hRd1_ne : R ^ (d.toNat - 1) ≠ 0 := pow_ne_zero _ hR_ne
        field_simp [hR_ne, hRd1_ne]
    _ ≤ (1 / R) * (w / 4) ^ (d.toNat - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_le _) (by positivity)

/-- Missing near-surface exterior strip `(K.box z_K ∩ Iᶜ) \ (K.box z_K ∩ away d (4 * ζ * R) I)`
where `targetBulkEnergy` is absent (`u(x) < 4 ζ`). -/
def missingStrip {R w : ℝ} (K : Cells d L R w) (ζ : ℝ) (I : Region d L)
    (z_K : Sites d L) : Region d L :=
  (K.box z_K ∩ Iᶜ) \ (K.box z_K ∩ away d (4 * ζ * R) I)

/-- On `missingStrip K ζ I z_K` (`0 < R`, `0 < w`, `4 * ζ + 1 / R ≤ w`), `0 ≤ u(x) ≤ 4 * ζ` and
`seaWeightOne` vanishes identically both at `x` and at every `1`-step neighbor `x + e_a`. -/
lemma missingStrip_subset_and_sea_zero {R w ζ : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hζw : 4 * ζ + 1 / R ≤ w) (K : Cells d L R w)
    (p_dir : Fin 3 → ℝ) (I 𝔑 : Region d L) (n' : Sites d L → Fin 3 → ℝ)
    (z_K : Sites d L) :
    missingStrip K ζ I z_K ⊆
      ((K.box z_K).filter fun x =>
        x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4 * ζ) ∧
    ∀ x ∈ missingStrip K ζ I z_K,
      GluePrice.seaWeightOne R w p_dir I 𝔑 n' x = 0 ∧
      ∀ a : Fin d.toNat, GluePrice.seaWeightOne R w p_dir I 𝔑 n' (x + Pi.single a 1) = 0 := by
  have hsub : missingStrip K ζ I z_K ⊆
      ((K.box z_K).filter fun x =>
        x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4 * ζ) := by
    intro x hx
    obtain ⟨hxEK, hx_notY⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxK, hxIc⟩ := Finset.mem_inter.mp hxEK
    have hx_notI : x ∉ I := Finset.mem_compl.mp hxIc
    have hex_v : ∃ v ∈ I, (torusMaxDist x v : ℝ) < 4 * ζ * R := by
      by_contra hall
      push Not at hall
      exact hx_notY (Finset.mem_inter.mpr ⟨hxK, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩⟩)
    obtain ⟨v, hvI, hxv⟩ := hex_v
    have hu_le : GluePrice.rescaledDist R I x ≤ 4 * ζ := by
      rw [GluePrice.rescaledDist, div_le_iff₀ hR]
      exact ((show (GluePrice.distSet x I : ℝ) ≤ (torusMaxDist x v : ℝ) by
        exact_mod_cast GluePrice.distSet_le_of_mem x hvI).trans hxv.le)
    exact Finset.mem_filter.mpr ⟨hxK, hx_notI, GluePrice.rescaledDist_nonneg hR I x, hu_le⟩
  refine ⟨hsub, fun x hx => ?_⟩
  have hu4ζ : GluePrice.rescaledDist R I x ≤ 4 * ζ := (Finset.mem_filter.mp (hsub hx)).2.2.2
  have h1R_nn : 0 ≤ 1 / R := by positivity
  refine ⟨GluePrice.seaWeightOne_of_le_w hw p_dir 𝔑 n' (hu4ζ.trans (by linarith)), fun a => ?_⟩
  let y := x + Pi.single a 1
  have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
  have hdu := GluePrice.abs_rescaledDist_sub_le hR I y x
  rw [GluePrice.torusMaxDist_comm' y x] at hdu
  have hdu1 : GluePrice.rescaledDist R I y - GluePrice.rescaledDist R I x ≤ 1 / R :=
    ((abs_le.mp hdu).2).trans (div_le_div_of_nonneg_right (by exact_mod_cast hxy) hR.le)
  exact GluePrice.seaWeightOne_of_le_w hw p_dir 𝔑 n' (by linarith)

/-- **Charging the missing strip to the plane-bounded shell**:
by `GluePrice.vol_rescaledShell_cube_le`, the scaled volume of `missingStrip K ζ I z_K`
is bounded by `2 * d * 3^d * A * (4 * ζ + 2 / R) * (w / 4)^{d - 1}`. -/
theorem vol_missingStrip_le {q : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w ζ A : ℝ} (hR : 0 < R) (hw : 0 < w) (_hζ : 0 ≤ ζ)
    (hζw : 4 * ζ + 1 / R ≤ w) (hwq : w * R ≤ (q : ℝ))
    (K : Cells d L R w) {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (z_K : Sites d L) :
    vol d R (missingStrip K ζ I z_K) ≤
      2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
        (4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1) := by
  have hsub := (missingStrip_subset_and_sea_zero hR hw hζw K (0 : Fin 3 → ℝ) I ∅
    (fun _ => 0) z_K).1
  have hmkq : K.k ≤ q := by
    have hwR_nn : 0 ≤ w * R := mul_nonneg hw.le hR.le
    have h1 : (K.k : ℝ) ≤ (q : ℝ) := K.size.2.trans ((by linarith : w * R / 4 ≤ w * R).trans hwq)
    exact_mod_cast h1
  have h4ζq : 4 * ζ * R ≤ (q : ℝ) := by
    have h1 : 4 * ζ ≤ w := by linarith [show 0 ≤ 1 / R by positivity]
    exact (mul_le_mul_of_nonneg_right h1 hR.le).trans hwq
  have hv := GluePrice.vol_rescaledShell_cube_le hqL h2q K.pos hmkq hR le_rfl
    (by linarith : (0 : ℝ) ≤ 4 * ζ) h4ζq hplanes z_K
  have hvol_mono : vol d R (missingStrip K ζ I z_K) ≤
      vol d R ((cube K.k z_K).filter fun x =>
        x ∉ I ∧ 0 ≤ GluePrice.rescaledDist R I x ∧ GluePrice.rescaledDist R I x ≤ 4 * ζ) := by
    unfold vol
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (pow_nonneg hR.le _)
  have hmk_le : ((K.k : ℝ) / R) ^ (d.toNat - 1) ≤ (w / 4) ^ (d.toNat - 1) :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR).mpr (by linarith [K.size.2])) _
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  calc vol d R (missingStrip K ζ I z_K)
      ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
          (4 * ζ - 0 + 2 / R) * ((K.k : ℝ) / R) ^ (d.toNat - 1) := hvol_mono.trans hv
    _ ≤ 2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
          (4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1) := by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left hmk_le (by positivity)

/-- Turned-direction step bound `R |n_turn(x + e_a) - n_turn(x)| ≤ 412 / w` on any active sea bond
with `R |n'(x + e_a) - n'(x)| ≤ 3 / w³` (`2 ≤ R`, `2 ≤ w`). -/
lemma turnedDirOne_step_le_of_spin_step
    {R w : ℝ} (hR : 2 ≤ R) (hw : 2 ≤ w)
    {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1) (I 𝔑 : Region d L)
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ z, GluePrice.vecNormSq (n' z) = 1)
    {x : Sites d L} (a : Fin d.toNat)
    (hψ_ne : GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' x ≠ 0 ∨
      GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' (x + Pi.single a 1) ≠ 0)
    (hstep : R * GluePrice.vecNorm (n' (x + Pi.single a 1) - n' x) ≤ 3 / w ^ 3) :
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    R * GluePrice.vecNorm (n_turn (x + Pi.single a 1) - n_turn x) ≤ 412 / w := by
  intro n_turn
  let p_dir := blochVec χ_sea
  let y := x + Pi.single a 1
  have hR_pos : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
  have hxyR : (torusMaxDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  by_cases huy3w : 3 * w ≤ GluePrice.rescaledDist R I y
  · have ht := GluePrice.turnedDirOne_diff_le_of_three_w hR_pos hw0 hχ_sea I hn' huy3w
      (by have : (torusMaxDist x y : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr (hxyR.trans hR1)
          linarith)
    rw [GluePrice.vecNorm_sub_comm]
    calc R * GluePrice.vecNorm (n_turn x - n_turn y)
        ≤ R * ((Real.pi / w) * ((torusMaxDist x y : ℝ) / R)) :=
          mul_le_mul_of_nonneg_left ht hR_pos.le
      _ ≤ Real.pi / w := by
          have hdiv : (torusMaxDist x y : ℝ) / R ≤ 1 / R :=
            div_le_div_of_nonneg_right hxyR hR_pos.le
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Real.pi / w)) hR_pos.le
          have heq : R * ((Real.pi / w) * (1 / R)) = Real.pi / w := by field_simp [hR_pos.ne']
          linarith
      _ ≤ 412 / w := div_le_div_of_nonneg_right (by linarith) hw0.le
  · by_cases hux3w : 3 * w ≤ GluePrice.rescaledDist R I x
    · have hyx_lt : ((torusMaxDist y x : ℝ) / R) < w := by
        rw [GluePrice.torusMaxDist_comm']
        have : (torusMaxDist x y : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr (hxyR.trans hR1)
        linarith
      have ht := GluePrice.turnedDirOne_diff_le_of_three_w hR_pos hw0 hχ_sea I hn' hux3w hyx_lt
      calc R * GluePrice.vecNorm (n_turn y - n_turn x)
          ≤ R * ((Real.pi / w) * ((torusMaxDist y x : ℝ) / R)) :=
            mul_le_mul_of_nonneg_left ht hR_pos.le
        _ ≤ Real.pi / w := by
            rw [GluePrice.torusMaxDist_comm']
            have hdiv : (torusMaxDist x y : ℝ) / R ≤ 1 / R :=
              div_le_div_of_nonneg_right hxyR hR_pos.le
            have hm := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Real.pi / w)) hR_pos.le
            have heq : R * ((Real.pi / w) * (1 / R)) = Real.pi / w := by field_simp [hR_pos.ne']
            linarith
        _ ≤ 412 / w := div_le_div_of_nonneg_right (by linarith) hw0.le
    · have hux4w : GluePrice.rescaledDist R I x ≤ 4 * w := by linarith
      have huy4w : GluePrice.rescaledDist R I y ≤ 4 * w := by linarith
      have hgp_ne : GluePrice.gpWeight w p_dir n' x ≠ 0 ∨
          GluePrice.gpWeight w p_dir n' y ≠ 0 := by
        rcases hψ_ne with h1 | h2
        · refine Or.inl fun hgp0 => h1 ?_
          unfold GluePrice.seaWeightOne
          rw [ite_eq_left hux4w, hgp0, mul_zero]
        · refine Or.inr fun hgp0 => h2 ?_
          unfold GluePrice.seaWeightOne
          rw [ite_eq_left huy4w, hgp0, mul_zero]
      have hn'_step : GluePrice.vecNorm (n' y - n' x) ≤ 1 / (2 * w) := by
        have h1 : GluePrice.vecNorm (n' y - n' x) ≤ (3 / w ^ 3) / R :=
          (le_div_iff₀ hR_pos).mpr (by linarith [hstep])
        have h2 : (3 / w ^ 3) / R ≤ 1 / (2 * w) := by
          rw [div_le_div_iff₀ hR_pos (by positivity : 0 < 2 * w),
            div_mul_eq_mul_div, div_le_iff₀ (pow_pos hw0 3)]
          have hw2 : (4 : ℝ) ≤ w ^ 2 := by nlinarith
          have hRw2 : (8 : ℝ) ≤ R * w ^ 2 := by nlinarith
          have hmul_w : 6 * w ≤ (R * w ^ 2) * w :=
            mul_le_mul_of_nonneg_right (by linarith) hw0.le
          have hcub : 1 * R * w ^ 3 = (R * w ^ 2) * w := by ring
          linarith
        exact h1.trans h2
      have hdiff_add : |GluePrice.vecNorm (n' y + p_dir) - GluePrice.vecNorm (n' x + p_dir)| ≤
          1 / (2 * w) := by
        have hsub : (n' y + p_dir) - (n' x + p_dir) = n' y - n' x := by abel
        exact (GluePrice.abs_vecNorm_sub_le _ _).trans (hsub ▸ hn'_step)
      have hhalf_w : 1 / (2 * w) + 1 / (2 * w) = 1 / w := by
        field_simp [hw0.ne']; ring
      have hpos_2w : 0 < 1 / (2 * w) := by positivity
      have hgap_both : 1 / (2 * w) ≤ GluePrice.vecNorm (n' x + p_dir) ∧
          1 / (2 * w) ≤ GluePrice.vecNorm (n' y + p_dir) := by
        rcases hgp_ne with hgpx | hgpy
        · have h1 : 1 / w < GluePrice.vecNorm (n' x + p_dir) := by
            rw [div_lt_iff₀ hw0, mul_comm]
            exact GluePrice.one_lt_mul_vecNorm_of_gpWeight_pos hgpx
          exact ⟨by linarith, by linarith [(abs_le.mp hdiff_add).1]⟩
        · have h1 : 1 / w < GluePrice.vecNorm (n' y + p_dir) := by
            rw [div_lt_iff₀ hw0, mul_comm]
            exact GluePrice.one_lt_mul_vecNorm_of_gpWeight_pos hgpy
          exact ⟨by linarith [(abs_le.mp hdiff_add).2], by linarith⟩
      have hgap_diff := GluePrice.turnedDirOne_diff_le_of_antipodal_gap hR_pos hw0 hχ_sea I
        hn' hpos_2w hgap_both.2 hgap_both.1
      have hm := mul_le_mul_of_nonneg_left hgap_diff hR_pos.le
      have hdist_le : R * ((Real.pi / w) * ((torusMaxDist y x : ℝ) / R)) ≤ 4 / w := by
        rw [GluePrice.torusMaxDist_comm']
        have hdiv : (torusMaxDist x y : ℝ) / R ≤ 1 / R :=
          div_le_div_of_nonneg_right hxyR hR_pos.le
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Real.pi / w)) hR_pos.le
        have heq : R * ((Real.pi / w) * (1 / R)) = Real.pi / w := by field_simp [hR_pos.ne']
        exact (h1.trans_eq heq).trans (div_le_div_of_nonneg_right hpi4 hw0.le)
      have h68 : R * ((68 / (1 / (2 * w))) * GluePrice.vecNorm (n' y - n' x)) ≤ 408 / w := by
        have heq1 : R * ((68 / (1 / (2 * w))) * GluePrice.vecNorm (n' y - n' x)) =
            (136 * w) * (R * GluePrice.vecNorm (n' y - n' x)) := by
          field_simp [hw0.ne']; ring
        rw [heq1]
        calc (136 * w) * (R * GluePrice.vecNorm (n' y - n' x))
            ≤ (136 * w) * (3 / w ^ 3) := mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 408 / w ^ 2 := by field_simp [hw0.ne']; ring
          _ ≤ 408 / w := by
              rw [div_le_div_iff₀ (pow_pos hw0 2) hw0]
              nlinarith
      calc R * GluePrice.vecNorm (n_turn y - n_turn x)
          ≤ R * ((Real.pi / w) * ((torusMaxDist y x : ℝ) / R)) +
              R * ((68 / (1 / (2 * w))) * GluePrice.vecNorm (n' y - n' x)) := by linarith
        _ ≤ 4 / w + 408 / w := add_le_add hdist_le h68
        _ = 412 / w := by ring

/-- Single-axis gradient bound on an interior regular site `x ∈ Y_K`: splits into `O(1 / w²)` on
interior steps `x + e_a ∈ K.box z_K` plus an indicator on `upperFaceSlice K a z_K`. -/
private lemma regularCell_axis_grad_le
    {R w ρ_cap : ℝ} (hR : 2 ≤ R) (hw : 2 ≤ w) (hρ_nn : 0 ≤ ρ_cap)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    (I 𝔑 : Region d L) {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ z, GluePrice.vecNormSq (n' z) = 1)
    {z_K x : Sites d L} (hxK : x ∈ K.box z_K)
    (hg_box : ∀ u ∈ K.box z_K, GluePrice.gWeight R 𝔑 u = 1)
    (hgpx : GluePrice.gpWeight w (blochVec χ_sea) n' x = 1)
    (a : Fin d.toNat)
    (hspin_a : GluePrice.rescaledDist R I x ≤ 5 * w →
      (GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' x ≠ 0 ∨
        GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' (x + Pi.single a 1) ≠ 0) →
      R * GluePrice.vecNorm (n' (x + Pi.single a 1) - n' x) ≤ 3 / w ^ 3) :
    let p_dir := blochVec χ_sea
    let φ := GluePrice.keepWeight R w I 𝔑
    let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let y := x + Pi.single a 1
    rhoStarConst d * (R * (φ y - φ x)) ^ 2 +
      ρ_cap *
        (R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
          (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
          (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
            (if 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y
              then 0 else HotCubes.seaThetaGradConst d / w ^ 2)) ≤
      (4 + ρ_cap * (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d)) / w ^ 2 +
        (if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0) := by
  intro p_dir φ ψ₁ n_turn y
  have hR_pos : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hρ1 : rhoStarConst d ≤ 1 := (Sec1.rhoStar_lt_one d).le
  have hgx : GluePrice.gWeight R 𝔑 x = 1 := hg_box x hxK
  have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
  have hyx : torusMaxDist y x ≤ 1 := by rw [GluePrice.torusMaxDist_comm']; exact hxy
  have hφ_bd : rhoStarConst d * (R * (φ y - φ x)) ^ 2 ≤
      4 / w ^ 2 + (if x ∈ upperFaceSlice K a z_K then 4 else 0) := by
    by_cases hyK : y ∈ K.box z_K
    · have hnot_sl : x ∉ upperFaceSlice K a z_K := fun hm =>
        (Finset.mem_filter.mp hm).2 hyK
      rw [ite_eq_right hnot_sl, add_zero]
      have hlip := GluePrice.keepWeight_lipschitz_good hR_pos hw0 I 𝔑 hyx
        (hg_box y hyK) hgx
      have h2w : Real.pi / (2 * w) ≤ 2 / w := by
        rw [div_le_div_iff₀ (by positivity) hw0]
        nlinarith [Real.pi_lt_four]
      have h1 : |R * (φ y - φ x)| ≤ 2 / w := by
        rw [abs_mul, abs_of_pos hR_pos]
        exact hlip.trans h2w
      have hsq : (R * (φ y - φ x)) ^ 2 ≤ 4 / w ^ 2 := by
        rw [← sq_abs (R * _)]
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
      exact (mul_le_mul hρ1 hsq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hsl : x ∈ upperFaceSlice K a z_K := Finset.mem_filter.mpr ⟨hxK, hyK⟩
      rw [ite_eq_left hsl]
      have hlip := GluePrice.keepWeight_lipschitz_global hR_pos hw I 𝔑 hyx
      have h1 : |R * (φ y - φ x)| ≤ 2 := by
        rw [abs_mul, abs_of_pos hR_pos]; exact hlip
      have hsq : (R * (φ y - φ x)) ^ 2 ≤ 4 := by
        rw [← sq_abs (R * _)]
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by norm_num)
      have hmul := (mul_le_mul hρ1 hsq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hnn : 0 ≤ 4 / w ^ 2 := by positivity
      linarith
  let seaAxis : ℝ :=
    R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
      (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
        (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
      (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
        (if 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y
          then 0 else HotCubes.seaThetaGradConst d / w ^ 2)
  have hsea_bd : seaAxis ≤
      (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d) / w ^ 2 +
        (if x ∈ upperFaceSlice K a z_K then 16 else 0) := by
    by_cases hfar5 : 5 * w < GluePrice.rescaledDist R I x
    · have hdu := GluePrice.abs_rescaledDist_sub_le hR_pos I y x
      rw [GluePrice.torusMaxDist_comm' y x] at hdu
      have h1R : (torusMaxDist x y : ℝ) / R ≤ 1 :=
        (div_le_one hR_pos).mpr ((show (torusMaxDist x y : ℝ) ≤ 1 by exact_mod_cast hxy).trans hR1)
      have hux41 : 4 * w + 1 ≤ GluePrice.rescaledDist R I x := by linarith
      have huy41 : 4 * w + 1 ≤ GluePrice.rescaledDist R I y := by linarith [(abs_le.mp hdu).1]
      have hψx1 : ψ₁ x = 1 := GluePrice.seaWeightOne_of_four_w_add_one_le p_dir 𝔑 n' hux41
      have hψy1 : ψ₁ y = 1 := GluePrice.seaWeightOne_of_four_w_add_one_le p_dir 𝔑 n' huy41
      have hntx : n_turn x = p_dir :=
        GluePrice.turnedDirOne_of_three_w_le hw0 hχ_sea hn' (by linarith)
      have hnty : n_turn y = p_dir :=
        GluePrice.turnedDirOne_of_three_w_le hw0 hχ_sea hn' (by linarith)
      have hdeep : 4 * w ≤ GluePrice.rescaledDist R I x ∧
          4 * w ≤ GluePrice.rescaledDist R I y := ⟨by linarith, by linarith⟩
      have h0 : seaAxis = 0 := by
        dsimp only [seaAxis]
        rw [hψx1, hψy1, hntx, hnty, ite_eq_left hdeep, sub_self]
        simp [GluePrice.vecNormSq]
      rw [h0]
      have := HotCubes.seaThetaGradConst_pos d
      have hif_nn : 0 ≤ (if x ∈ upperFaceSlice K a z_K then (16 : ℝ) else 0) := by
        split_ifs <;> norm_num
      positivity
    · push Not at hfar5
      by_cases hψ0 : ψ₁ x = 0 ∧ ψ₁ y = 0
      · have h0 : seaAxis = 0 := by
          dsimp only [seaAxis]; rw [hψ0.1, hψ0.2]; ring
        rw [h0]
        have := HotCubes.seaThetaGradConst_pos d
        have hif_nn : 0 ≤ (if x ∈ upperFaceSlice K a z_K then (16 : ℝ) else 0) := by
          split_ifs <;> norm_num
        positivity
      · have hψ_ne : ψ₁ x ≠ 0 ∨ ψ₁ y ≠ 0 := by tauto
        have hstep := hspin_a hfar5 hψ_ne
        have hnt := turnedDirOne_step_le_of_spin_step hR hw hχ_sea I 𝔑 hn' a hψ_ne hstep
        have hψx := GluePrice.seaWeightOne_mem_Icc R w p_dir I 𝔑 n' x
        have hψy := GluePrice.seaWeightOne_mem_Icc R w p_dir I 𝔑 n' y
        have hturn_term :
            (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
              (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) ≤
            (412 : ℝ) ^ 2 / w ^ 2 := by
          have hnt_sq : R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x) ≤ (412 / w) ^ 2 := by
            rw [← GluePrice.sq_vecNorm]
            have h1 := pow_le_pow_left₀
              (mul_nonneg hR_pos.le (GluePrice.vecNorm_nonneg _)) hnt 2
            simpa [mul_pow] using h1
          have hsum2 : (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) ≤ 1 := by
            nlinarith [hψx.1, hψx.2, hψy.1, hψy.2]
          calc (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
                (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x))
              ≤ 1 * (412 / w) ^ 2 :=
                mul_le_mul hsum2 hnt_sq
                  (mul_nonneg (sq_nonneg R) (GluePrice.vecNormSq_nonneg _)) zero_le_one
            _ = (412 : ℝ) ^ 2 / w ^ 2 := by ring
        have htheta_term :
            (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
              (if 4 * w ≤ GluePrice.rescaledDist R I x ∧
                  4 * w ≤ GluePrice.rescaledDist R I y
                then 0 else HotCubes.seaThetaGradConst d / w ^ 2) ≤
            HotCubes.seaThetaGradConst d / w ^ 2 := by
          have hhalf : (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) ≤ 1 := by
            nlinarith [hψx.1, hψx.2, hψy.1, hψy.2]
          have hth : (if 4 * w ≤ GluePrice.rescaledDist R I x ∧
                4 * w ≤ GluePrice.rescaledDist R I y
              then (0 : ℝ) else HotCubes.seaThetaGradConst d / w ^ 2) ≤
              HotCubes.seaThetaGradConst d / w ^ 2 := by
            split_ifs
            · exact div_nonneg (HotCubes.seaThetaGradConst_pos d).le (sq_nonneg w)
            · exact le_rfl
          exact (mul_le_mul hhalf hth
            (by split_ifs <;>
              [exact le_rfl;
               exact div_nonneg (HotCubes.seaThetaGradConst_pos d).le (sq_nonneg w)])
            zero_le_one).trans_eq (one_mul _)
        have hψ_grad : R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 ≤
            16 / w ^ 2 + (if x ∈ upperFaceSlice K a z_K then 16 else 0) := by
          by_cases hyK : y ∈ K.box z_K
          · have hnot_sl : x ∉ upperFaceSlice K a z_K := fun hm =>
              (Finset.mem_filter.mp hm).2 hyK
            rw [ite_eq_right hnot_sl, add_zero]
            have hlip := GluePrice.seaWeightOne_lipschitz_good hR_pos hw0 p_dir I 𝔑 n'
              hxy hgx (hg_box y hyK) hgpx
            have h4w : R * |ψ₁ y - ψ₁ x| ≤ 4 / w := by
              rw [abs_sub_comm]
              have hpi_le : Real.pi / (2 * w) ≤ 2 / w := by
                rw [div_le_div_iff₀ (by positivity) hw0]
                nlinarith [Real.pi_lt_four]
              have hnw : R * w * GluePrice.vecNorm (n' x - n' y) ≤ 2 / w := by
                rw [GluePrice.vecNorm_sub_comm]
                calc R * w * GluePrice.vecNorm (n' y - n' x)
                    = w * (R * GluePrice.vecNorm (n' y - n' x)) := by ring
                  _ ≤ w * (3 / w ^ 3) := mul_le_mul_of_nonneg_left hstep hw0.le
                  _ = 3 / w ^ 2 := by field_simp [hw0.ne']
                  _ ≤ 2 / w := by
                      rw [div_le_div_iff₀ (pow_pos hw0 2) hw0]
                      nlinarith
              calc R * |ψ₁ x - ψ₁ y|
                  ≤ Real.pi / (2 * w) + R * w * GluePrice.vecNorm (n' x - n' y) := hlip
                _ ≤ 2 / w + 2 / w := add_le_add hpi_le hnw
                _ = 4 / w := by ring
            have hsq := pow_le_pow_left₀ (by positivity) h4w 2
            rw [mul_pow, sq_abs] at hsq
            exact hsq.trans_eq (by ring)
          · have hsl : x ∈ upperFaceSlice K a z_K := Finset.mem_filter.mpr ⟨hxK, hyK⟩
            rw [ite_eq_left hsl]
            have hlip := GluePrice.seaWeightOne_lipschitz_global hR_pos hw p_dir I 𝔑 n' hyx
            have h4 : R * |ψ₁ y - ψ₁ x| ≤ 4 := by
              have hw3 : R * w * GluePrice.vecNorm (n' y - n' x) ≤ 1 := by
                calc R * w * GluePrice.vecNorm (n' y - n' x)
                    = w * (R * GluePrice.vecNorm (n' y - n' x)) := by ring
                  _ ≤ w * (3 / w ^ 3) := mul_le_mul_of_nonneg_left hstep hw0.le
                  _ = 3 / w ^ 2 := by field_simp [hw0.ne']
                  _ ≤ 1 := by rw [div_le_one (pow_pos hw0 2)]; nlinarith
              linarith
            have hsq : R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 ≤ 16 := by
              have hp := pow_le_pow_left₀ (by positivity) h4 2
              rw [mul_pow, sq_abs] at hp
              exact hp.trans_eq (by ring)
            have hnn : 0 ≤ 16 / w ^ 2 := by positivity
            linarith
        dsimp only [seaAxis]
        calc R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 + _ + _
            ≤ (16 / w ^ 2 + (if x ∈ upperFaceSlice K a z_K then 16 else 0)) +
                (412 : ℝ) ^ 2 / w ^ 2 + HotCubes.seaThetaGradConst d / w ^ 2 := by
              linarith [hψ_grad, hturn_term, htheta_term]
          _ = (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d) / w ^ 2 +
                (if x ∈ upperFaceSlice K a z_K then 16 else 0) := by ring
  have hρ_sea := mul_le_mul_of_nonneg_left hsea_bd hρ_nn
  have hif_eq : (if x ∈ upperFaceSlice K a z_K then (4 : ℝ) else 0) +
      ρ_cap * (if x ∈ upperFaceSlice K a z_K then (16 : ℝ) else 0) =
      if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0 := by
    split_ifs <;> ring
  change rhoStarConst d * (R * (φ y - φ x)) ^ 2 + ρ_cap * seaAxis ≤ _
  calc rhoStarConst d * (R * (φ y - φ x)) ^ 2 + ρ_cap * seaAxis
      ≤ (4 / w ^ 2 + (if x ∈ upperFaceSlice K a z_K then 4 else 0)) +
          ρ_cap * ((16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d) / w ^ 2 +
            (if x ∈ upperFaceSlice K a z_K then 16 else 0)) :=
        add_le_add hφ_bd hρ_sea
    _ = (4 + ρ_cap * (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d)) / w ^ 2 +
          ((if x ∈ upperFaceSlice K a z_K then (4 : ℝ) else 0) +
            ρ_cap * (if x ∈ upperFaceSlice K a z_K then (16 : ℝ) else 0)) := by ring
    _ = (4 + ρ_cap * (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d)) / w ^ 2 +
          (if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0) := by rw [hif_eq]

/-- **Quantitative regular full-cell cancellation theorem**:
on any regular cell `z_K`, `targetBulkEnergy` on `Y_K = K.box z_K ∩ away d (4 * ζ * R) I`
cancels against `HotCubes.cellSeaExcess` and `HotCubes.cellExchangeExcess` on `K.box z_K ∩ Iᶜ`
via `GluePrice.keepWeight_sq_add_seaWeightOne_sq_eq_one`, leaving only:
* `δ_sea * vol d R (K.box z_K ∩ Iᶜ)` from the finite-size sea pressure defect,
* `O(1 / w²) * vol d R (K.box z_K ∩ Iᶜ)` from the interior slow gradients of `φ, ψ₁, n_turn, θ_k`,
* `O((1 / R) w^{d - 1})` from the single-step upper face slices `upperFaceSlice K a z_K`, and
* `O(A (4 ζ + 2 / R) w^{d - 1})` from charging `missingStrip K ζ I z_K` to the shell. -/
theorem regularCell_targetBulk_add_sea_add_exchange_le
    {q l : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w ζ δ_sea ρ_cap A : ℝ}
    (hR : 2 ≤ R) (hw : 2 ≤ w) (hζ_pos : 0 < ζ)
    (hζw : 4 * ζ + 1 / R ≤ w) (hwq : w * R ≤ (q : ℝ))
    (hδ_nn : 0 ≤ δ_sea) (hρ_nn : 0 ≤ ρ_cap)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑 : Region d L} (hIL : I.Nonempty ∨ 3 * ζ * R ≤ (L : ℝ))
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ z, GluePrice.vecNormSq (n' z) = 1)
    (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hreg : IsRegularCell K ζ (blochVec χ_sea) I 𝔑 n' z_K)
    (hspin_step : ∀ x ∈ K.box z_K ∩ Iᶜ, GluePrice.rescaledDist R I x ≤ 5 * w →
      ∀ a : Fin d.toNat,
        (GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' x ≠ 0 ∨
          GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' (x + Pi.single a 1) ≠ 0) →
        R * GluePrice.vecNorm (n' (x + Pi.single a 1) - n' x) ≤ 3 / w ^ 3) :
    let p_dir := blochVec χ_sea
    let Y_K := K.box z_K ∩ away d (4 * ζ * R) I
    let E_K := K.box z_K ∩ Iᶜ
    let φ := GluePrice.keepWeight R w I 𝔑
    let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let 𝒜 := HotCubes.antiferroCells R w I 𝔑 P_cells
    targetBulkEnergy d R φ Y_K +
        HotCubes.cellSeaExcess K δ_sea ρ_cap I ψ₁ n_turn z_K +
        HotCubes.cellExchangeExcess K l I 𝒜 z_K ≤
      δ_sea * vol d R E_K +
        ((d.toNat : ℝ) *
            (4 + ρ_cap * (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d)) / w ^ 2) *
          vol d R E_K +
        ((d.toNat : ℝ) * (4 + 16 * ρ_cap)) * ((1 / R) * (w / 4) ^ (d.toNat - 1)) +
        (4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) *
          ((4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1)) := by
  intro p_dir Y_K E_K φ ψ₁ n_turn 𝒜
  have hR_pos : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have ha_pos := Sec1.exchangeDensity_pos d
  have ha_le : exchangeDensity d.toNat ≤ 2 * (d.toNat : ℝ) := by
    have h := Sec1.exchangeDensity_le_two_dim d
    have hd_eq : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
    linarith
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have hYK_sub_EK : Y_K ⊆ E_K := by
    intro x hx
    obtain ⟨hxK, hxAway⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨hxK, Finset.mem_compl.mpr fun hxI => ?_⟩
    have h := (Finset.mem_filter.mp hxAway).2 x hxI
    rw [GluePrice.torusMaxDist_self', Nat.cast_zero] at h
    nlinarith
  obtain ⟨hg_box, hYK_part⟩ := regularCell_weights_eq_one hR_pos hw0 hζ_pos K p_dir hIL n' hreg
  obtain ⟨_, hex_eq⟩ := regularCell_exchangeExcess_eq hR_pos K l I 𝔑 P_cells hreg.1
  obtain ⟨_, hstrip_sea0⟩ :=
    missingStrip_subset_and_sea_zero hR_pos hw0 hζw K p_dir I 𝔑 n' z_K
  let tbPt (x : Sites d L) : ℝ :=
    if x ∈ Y_K then
      -exchangeDensity d.toNat * (φ x) ^ 2 +
        rhoStarConst d * ∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2
    else 0
  have htb_eq : targetBulkEnergy d R φ Y_K = (∑ x ∈ E_K, tbPt x) / R ^ d.toNat := by
    unfold targetBulkEnergy
    congr 1
    dsimp only [tbPt]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hYK_sub_EK]
  let seaAxis (x : Sites d L) (a : Fin d.toNat) : ℝ :=
    let y := x + Pi.single a 1
    R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
      (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
        (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
      (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
        (if 4 * w ≤ GluePrice.rescaledDist R I x ∧ 4 * w ≤ GluePrice.rescaledDist R I y
          then 0 else HotCubes.seaThetaGradConst d / w ^ 2)
  let seaPt (x : Sites d L) : ℝ :=
    (-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
      ρ_cap * ∑ a : Fin d.toNat, seaAxis x a
  have hex_sum : HotCubes.cellExchangeExcess K l I 𝒜 z_K =
      (∑ _x ∈ E_K, exchangeDensity d.toNat) / R ^ d.toNat := by
    rw [hex_eq]
    unfold vol
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp only [E_K]
    ring
  let C_grad : ℝ :=
    (d.toNat : ℝ) * (4 + ρ_cap * (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d))
  have hC_grad_nn : 0 ≤ C_grad := by
    have := HotCubes.seaThetaGradConst_pos d; dsimp only [C_grad]; positivity
  have hpt : ∀ x ∈ E_K,
      tbPt x + seaPt x + exchangeDensity d.toNat ≤
        δ_sea + C_grad / w ^ 2 +
          (∑ a : Fin d.toNat, if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0) +
          (if x ∈ missingStrip K ζ I z_K then exchangeDensity d.toNat else 0) := by
    intro x hxEK
    have hxK := (Finset.mem_inter.mp hxEK).1
    have hslice_nn : 0 ≤ ∑ a : Fin d.toNat,
        if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0 :=
      Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
    have hstrip_nn : 0 ≤ (if x ∈ missingStrip K ζ I z_K then exchangeDensity d.toNat else 0) := by
      split_ifs <;> [exact ha_pos.le; exact le_rfl]
    by_cases hxYK : x ∈ Y_K
    · obtain ⟨hgpx, hpart_eq⟩ := hYK_part x hxYK
      have hψx := GluePrice.seaWeightOne_mem_Icc R w p_dir I 𝔑 n' x
      have hψx_sq : (ψ₁ x) ^ 2 ≤ 1 := by nlinarith [hψx.1, hψx.2]
      have hbulk_cancel :
          -exchangeDensity d.toNat * (φ x) ^ 2 +
            (-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
            exchangeDensity d.toNat ≤ δ_sea := by
        have hid : -exchangeDensity d.toNat * (φ x) ^ 2 +
            (-exchangeDensity d.toNat + δ_sea) * (ψ₁ x) ^ 2 +
            exchangeDensity d.toNat =
          -exchangeDensity d.toNat * ((φ x) ^ 2 + (ψ₁ x) ^ 2 - 1) +
            δ_sea * (ψ₁ x) ^ 2 := by ring
        rw [hid, hpart_eq, sub_self, mul_zero, zero_add]
        exact mul_le_of_le_one_right hδ_nn hψx_sq
      have hsum_axes :
          ∑ a : Fin d.toNat,
            (rhoStarConst d * (R * (φ (x + Pi.single a 1) - φ x)) ^ 2 + ρ_cap * seaAxis x a) ≤
          C_grad / w ^ 2 +
            ∑ a : Fin d.toNat, if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0 := by
        refine (Finset.sum_le_sum fun a _ =>
          regularCell_axis_grad_le hR hw hρ_nn K hχ_sea I 𝔑 hn' hxK hg_box hgpx a
            (fun h5 => hspin_step x hxEK h5 a)).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_div_assoc]
      have hsplit_sum :
          ∑ a : Fin d.toNat,
            (rhoStarConst d * (R * (φ (x + Pi.single a 1) - φ x)) ^ 2 +
              ρ_cap * seaAxis x a) =
          rhoStarConst d * ∑ a : Fin d.toNat, (R * (φ (x + Pi.single a 1) - φ x)) ^ 2 +
            ρ_cap * ∑ a : Fin d.toNat, seaAxis x a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [tbPt, seaPt]
      rw [ite_eq_left hxYK]
      linarith [hbulk_cancel, hsum_axes, hsplit_sum, hstrip_nn]
    · have hx_strip : x ∈ missingStrip K ζ I z_K := Finset.mem_sdiff.mpr ⟨hxEK, hxYK⟩
      obtain ⟨hψ0, hψ1⟩ := hstrip_sea0 x hx_strip
      change ψ₁ x = 0 at hψ0
      change ∀ a : Fin d.toNat, ψ₁ (x + Pi.single a 1) = 0 at hψ1
      have htb0 : tbPt x = 0 := ite_eq_right hxYK
      have hsea0 : seaPt x = 0 := by
        dsimp only [seaPt, seaAxis]
        have hs0 : ∑ a : Fin d.toNat,
            (let y := x + Pi.single a 1
            R ^ 2 * (ψ₁ y - ψ₁ x) ^ 2 +
              (1 / 6 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
                (R ^ 2 * GluePrice.vecNormSq (n_turn y - n_turn x)) +
              (1 / 2 : ℝ) * ((ψ₁ x) ^ 2 + (ψ₁ y) ^ 2) *
                (if 4 * w ≤ GluePrice.rescaledDist R I x ∧
                    4 * w ≤ GluePrice.rescaledDist R I y
                  then 0 else HotCubes.seaThetaGradConst d / w ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          dsimp only
          rw [hψ0, hψ1 a]
          ring
        rw [hs0, hψ0]
        ring
      rw [htb0, hsea0, ite_eq_left hx_strip]
      have hCg_div_nn : 0 ≤ C_grad / w ^ 2 := div_nonneg hC_grad_nn (sq_nonneg w)
      linarith [hδ_nn, hCg_div_nn, hslice_nn]
  have hind_vol : ∀ (T : Region d L) (c : ℝ), 0 ≤ c →
      (∑ x ∈ E_K, if x ∈ T then c else 0) / R ^ d.toNat ≤ c * vol d R T := by
    intro T c hc
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm _ c]
    unfold vol; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
        (pow_nonneg hR_pos.le _)) hc
  rw [htb_eq, hex_sum]
  unfold HotCubes.cellSeaExcess
  change (∑ x ∈ E_K, tbPt x) / R ^ d.toNat +
      (∑ x ∈ E_K, seaPt x) / R ^ d.toNat +
      (∑ _x ∈ E_K, exchangeDensity d.toNat) / R ^ d.toNat ≤ _
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (pow_nonneg hR_pos.le _)).trans ?_
  simp only [Finset.sum_add_distrib, add_div]
  have hc1 : (∑ _x ∈ E_K, δ_sea) / R ^ d.toNat = δ_sea * vol d R E_K := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]; rfl
  have hc2 : (∑ _x ∈ E_K, (C_grad / w ^ 2)) / R ^ d.toNat =
      (C_grad / w ^ 2) * vol d R E_K := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]; rfl
  have hfaces :
      (∑ x ∈ E_K, ∑ a : Fin d.toNat,
          if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0) / R ^ d.toNat ≤
        ((d.toNat : ℝ) * (4 + 16 * ρ_cap)) * ((1 / R) * (w / 4) ^ (d.toNat - 1)) := by
    rw [Finset.sum_comm, Finset.sum_div]
    calc ∑ a : Fin d.toNat,
          (∑ x ∈ E_K, if x ∈ upperFaceSlice K a z_K then 4 + 16 * ρ_cap else 0) / R ^ d.toNat
        ≤ ∑ _a : Fin d.toNat,
            (4 + 16 * ρ_cap) * ((1 / R) * (w / 4) ^ (d.toNat - 1)) :=
          Finset.sum_le_sum fun a _ =>
            (hind_vol (upperFaceSlice K a z_K) (4 + 16 * ρ_cap) (by positivity)).trans
              (mul_le_mul_of_nonneg_left (vol_upperFaceSlice_le hR_pos K a z_K) (by positivity))
      _ = ((d.toNat : ℝ) * (4 + 16 * ρ_cap)) * ((1 / R) * (w / 4) ^ (d.toNat - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hstrip :
      (∑ x ∈ E_K, if x ∈ missingStrip K ζ I z_K then exchangeDensity d.toNat else 0) /
          R ^ d.toNat ≤
        (4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) *
          ((4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1)) := by
    have h1 := (hind_vol (missingStrip K ζ I z_K) (exchangeDensity d.toNat) ha_pos.le).trans
      (mul_le_mul_of_nonneg_left
        (vol_missingStrip_le hqL h2q hR_pos hw0 hζ_pos.le hζw hwq K hplanes z_K) ha_pos.le)
    have h2 : 2 * (d.toNat : ℝ) *
        (2 * (d.toNat : ℝ) * (3 : ℝ) ^ d.toNat * A *
          (4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1)) =
        (4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) *
          ((4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1)) := by ring
    refine h1.trans ?_
    rw [← h2]
    exact mul_le_mul_of_nonneg_right ha_le (by positivity)
  rw [hc1, hc2]
  dsimp only [C_grad]
  linarith [hfaces, hstrip]

/-- Explicit `(d, ρ_cap)`-only constant for the `w^{d - 2}` regular full-cell bulk cancellation. -/
def regularCancelFactor (d : Dim) (ρ_cap : ℝ) : ℝ :=
  1 + (d.toNat : ℝ) * (8 + ρ_cap * (32 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d)) +
    20 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat

lemma regularCancelFactor_pos (d : Dim) {ρ_cap : ℝ} (hρ : 0 ≤ ρ_cap) :
    0 < regularCancelFactor d ρ_cap := by
  have := HotCubes.seaThetaGradConst_pos d
  unfold regularCancelFactor; positivity

lemma regularCancelFactor_mono (d : Dim) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    regularCancelFactor d ρ₁ ≤ regularCancelFactor d ρ₂ := by
  have hc : 0 ≤ (d.toNat : ℝ) * (32 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d) := by
    have := HotCubes.seaThetaGradConst_pos d
    positivity
  have hdiff : regularCancelFactor d ρ₂ - regularCancelFactor d ρ₁ =
      (d.toNat : ℝ) * (32 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d) * (ρ₂ - ρ₁) := by
    unfold regularCancelFactor; ring
  have hnn : 0 ≤ regularCancelFactor d ρ₂ - regularCancelFactor d ρ₁ := by
    rw [hdiff]; exact mul_nonneg hc (sub_nonneg.mpr h)
  linarith

/-- Explicit dimension-only constant for `targetBulkEnergy + cellSeaExcess + cellExchangeExcess`
on a regular cell when `ρ_cap ≤ 64` (covering `ρ_cap = seaCap d μ` for `|μ - κ_d| ≤ 1`). -/
def regularBulkCancelConst (d : Dim) : ℝ :=
  regularCancelFactor d 64

lemma regularBulkCancelConst_pos (d : Dim) : 0 < regularBulkCancelConst d :=
  regularCancelFactor_pos d (by norm_num)

/-- **`O((1 + A) w^{d - 2})` regular full-cell cancellation corollary** (at `ζ = c₀ / w`):
when `0 < c₀ ≤ 1 / 4`, `2 / (c₀ / w) ≤ R`, and `δ_sea * (w / 4)^d ≤ w^{d - 2}`, every term in
`regularCell_targetBulk_add_sea_add_exchange_le` scales as `w^{d - 2}` (`w` in 3D, `1` in 2D). -/
theorem regularCell_targetBulk_add_sea_add_exchange_le_pow
    {q l : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w c₀ δ_sea ρ_cap A : ℝ}
    (hw : 2 ≤ w) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hR_ζ : 2 / (c₀ / w) ≤ R) (hwq : w * R ≤ (q : ℝ))
    (hδ_nn : 0 ≤ δ_sea) (hδ_vol : δ_sea * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hρ_nn : 0 ≤ ρ_cap)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑 : Region d L} (hIL : I.Nonempty ∨ 3 * (c₀ / w) * R ≤ (L : ℝ))
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    {n' : Sites d L → Fin 3 → ℝ} (hn' : ∀ z, GluePrice.vecNormSq (n' z) = 1)
    (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hreg : IsRegularCell K (c₀ / w) (blochVec χ_sea) I 𝔑 n' z_K)
    (hspin_step : ∀ x ∈ K.box z_K ∩ Iᶜ, GluePrice.rescaledDist R I x ≤ 5 * w →
      ∀ a : Fin d.toNat,
        (GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' x ≠ 0 ∨
          GluePrice.seaWeightOne R w (blochVec χ_sea) I 𝔑 n' (x + Pi.single a 1) ≠ 0) →
        R * GluePrice.vecNorm (n' (x + Pi.single a 1) - n' x) ≤ 3 / w ^ 3) :
    let ζ := c₀ / w
    let p_dir := blochVec χ_sea
    let Y_K := K.box z_K ∩ away d (4 * ζ * R) I
    let φ := GluePrice.keepWeight R w I 𝔑
    let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let 𝒜 := HotCubes.antiferroCells R w I 𝔑 P_cells
    targetBulkEnergy d R φ Y_K +
        HotCubes.cellSeaExcess K δ_sea ρ_cap I ψ₁ n_turn z_K +
        HotCubes.cellExchangeExcess K l I 𝒜 z_K ≤
      regularCancelFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2) := by
  intro ζ p_dir Y_K φ ψ₁ n_turn 𝒜
  have hw0 : 0 < w := by linarith
  have hζ_pos : 0 < ζ := div_pos hc₀_pos hw0
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR_ζ
  have hc₀_1 : c₀ ≤ 1 := hc₀_le.trans (by norm_num)
  have h2w_le_R : 2 * w ≤ R := by
    have h1 : 2 * w / c₀ ≤ R := by simpa [ζ, div_div_eq_mul_div] using hR_ζ
    have h2 : 2 * w ≤ 2 * w / c₀ :=
      (le_div_iff₀ hc₀_pos).mpr (mul_le_of_le_one_right (by positivity) hc₀_1)
    exact h2.trans h1
  have hR2 : 2 ≤ R := by linarith
  have h2R_le_ζ : 2 / R ≤ ζ := (div_le_iff₀ hR_pos).mpr
    (by have := (div_le_iff₀ hζ_pos).mp hR_ζ; linarith)
  have hζ_le_eighth : ζ ≤ 1 / 8 := by
    dsimp only [ζ]
    rw [div_le_div_iff₀ hw0 (by norm_num : (0 : ℝ) < 8)]
    linarith
  have h1R_le : 1 / R ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hζw : 4 * ζ + 1 / R ≤ w := by linarith
  have hbase := regularCell_targetBulk_add_sea_add_exchange_le (l := l)
    hqL h2q hR2 hw hζ_pos hζw hwq hδ_nn hρ_nn K hχ_sea hIL hplanes hn' P_cells hreg hspin_step
  let E_K := K.box z_K ∩ Iᶜ
  have hvol_EK : vol d R E_K ≤ (w / 4) ^ d.toNat := by
    have hc : (E_K.card : ℝ) ≤ ((K.box z_K).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    exact (div_le_div_of_nonneg_right hc (pow_nonneg hR_pos.le _)).trans (K.vol_box_le hR_pos z_K)
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hw_split1 : w ^ (d.toNat - 1) = w * w ^ (d.toNat - 2) := by
    rw [← pow_succ', show d.toNat - 2 + 1 = d.toNat - 1 by omega]
  have hw_split2 : w ^ d.toNat = w ^ 2 * w ^ (d.toNat - 2) := by
    rw [← pow_add, show 2 + (d.toNat - 2) = d.toNat by omega]
  have hw4_d1 : (w / 4) ^ (d.toNat - 1) ≤ w * w ^ (d.toNat - 2) :=
    (pow_le_pow_left₀ (by positivity) (by linarith : w / 4 ≤ w) _).trans_eq hw_split1
  have hw4_d : (w / 4) ^ d.toNat ≤ w ^ 2 * w ^ (d.toNat - 2) :=
    (pow_le_pow_left₀ (by positivity) (by linarith : w / 4 ≤ w) _).trans_eq hw_split2
  have ht1 : δ_sea * vol d R E_K ≤ w ^ (d.toNat - 2) :=
    (mul_le_mul_of_nonneg_left hvol_EK hδ_nn).trans hδ_vol
  let C_g := (d.toNat : ℝ) * (4 + ρ_cap * (16 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d))
  have hCg_nn : 0 ≤ C_g := by
    have := HotCubes.seaThetaGradConst_pos d; dsimp only [C_g]; positivity
  have ht2 : (C_g / w ^ 2) * vol d R E_K ≤ C_g * w ^ (d.toNat - 2) := by
    calc (C_g / w ^ 2) * vol d R E_K
        ≤ (C_g / w ^ 2) * (w ^ 2 * w ^ (d.toNat - 2)) :=
          mul_le_mul_of_nonneg_left (hvol_EK.trans hw4_d) (div_nonneg hCg_nn (sq_nonneg w))
      _ = C_g * w ^ (d.toNat - 2) := by field_simp [hw0.ne']
  have h1R_w : (1 / R) * (w / 4) ^ (d.toNat - 1) ≤ w ^ (d.toNat - 2) := by
    have h1Rw : 1 / R ≤ 1 / w :=
      one_div_le_one_div_of_le hw0 (by linarith)
    calc (1 / R) * (w / 4) ^ (d.toNat - 1)
        ≤ (1 / w) * (w * w ^ (d.toNat - 2)) :=
          mul_le_mul h1Rw hw4_d1 (by positivity) (by positivity)
      _ = w ^ (d.toNat - 2) := by field_simp [hw0.ne']
  have ht3 : ((d.toNat : ℝ) * (4 + 16 * ρ_cap)) * ((1 / R) * (w / 4) ^ (d.toNat - 1)) ≤
      ((d.toNat : ℝ) * (4 + 16 * ρ_cap)) * w ^ (d.toNat - 2) :=
    mul_le_mul_of_nonneg_left h1R_w (by positivity)
  have h5ζ_w : (4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1) ≤ 5 * w ^ (d.toNat - 2) := by
    have h5 : 4 * ζ + 2 / R ≤ 5 / w := by
      have h5c : 5 * ζ ≤ 5 / w := by
        dsimp only [ζ]
        rw [mul_div_assoc', div_le_div_iff₀ hw0 hw0]
        nlinarith
      linarith
    calc (4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1)
        ≤ (5 / w) * (w * w ^ (d.toNat - 2)) :=
          mul_le_mul h5 hw4_d1 (by positivity) (by positivity)
      _ = 5 * w ^ (d.toNat - 2) := by field_simp [hw0.ne']
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have ht4 : (4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) *
      ((4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1)) ≤
      (20 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) * w ^ (d.toNat - 2) := by
    have hm := mul_le_mul_of_nonneg_left h5ζ_w
      (by positivity : 0 ≤ 4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A)
    linarith
  refine hbase.trans ?_
  have hw_nn : 0 ≤ w ^ (d.toNat - 2) := pow_nonneg hw0.le _
  have hcoef :
      1 + C_g + (d.toNat : ℝ) * (4 + 16 * ρ_cap) +
        20 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A ≤
      regularCancelFactor d ρ_cap * (1 + A) := by
    unfold regularCancelFactor
    dsimp only [C_g]
    have hX1 : 0 ≤ (d.toNat : ℝ) *
        (8 + ρ_cap * (32 + (412 : ℝ) ^ 2 + HotCubes.seaThetaGradConst d)) := by
      have := HotCubes.seaThetaGradConst_pos d; positivity
    have hX2 : 0 ≤ 20 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat := by positivity
    nlinarith [hA_nn, hX1, hX2]
  calc δ_sea * vol d R E_K + (C_g / w ^ 2) * vol d R E_K +
        ((d.toNat : ℝ) * (4 + 16 * ρ_cap)) * ((1 / R) * (w / 4) ^ (d.toNat - 1)) +
        (4 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) *
          ((4 * ζ + 2 / R) * (w / 4) ^ (d.toNat - 1))
      ≤ (1 + C_g + (d.toNat : ℝ) * (4 + 16 * ρ_cap) +
          20 * (d.toNat : ℝ) ^ 2 * (3 : ℝ) ^ d.toNat * A) * w ^ (d.toNat - 2) := by
        linarith
    _ ≤ regularCancelFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2) :=
        mul_le_mul_of_nonneg_right hcoef hw_nn

end CoreCancellation

/-! ## Section 3: Section 13.2 regular full-cell cancellation (`cellCollarExcess` and `localCost`) -/

section Section13RegularFullCell

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Explicit `(d, ρ_cap)`-only constant for `HotCubes.cellCollarExcess` on a regular `E`-full cell
(adding `1` for the `+ w^{d - 2}` term from Lemma 12.3). -/
def regularFullCellFactor (d : Dim) (ρ_cap : ℝ) : ℝ :=
  1 + regularCancelFactor d ρ_cap

lemma regularFullCellFactor_pos (d : Dim) {ρ_cap : ℝ} (hρ : 0 ≤ ρ_cap) :
    0 < regularFullCellFactor d ρ_cap := by
  have := regularCancelFactor_pos d hρ
  unfold regularFullCellFactor; positivity

lemma regularFullCellFactor_mono (d : Dim) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    regularFullCellFactor d ρ₁ ≤ regularFullCellFactor d ρ₂ := by
  have h1 := regularCancelFactor_mono d h
  unfold regularFullCellFactor; linarith

/-- Explicit dimension-only constant for `HotCubes.cellCollarExcess` and `JointState.Side.localCost`
on a regular `E`-full cell (`ρ_cap ≤ 64`, covering `ρ_cap = seaCap d μ` for `|μ - κ_d| ≤ 1`). -/
def regularFullCellConst (d : Dim) : ℝ :=
  regularFullCellFactor d 64

lemma regularFullCellConst_pos (d : Dim) : 0 < regularFullCellConst d :=
  regularFullCellFactor_pos d (by norm_num)

/-- Derives the active sea spin-step bound `R |n'(x + e_a) - n'(x)| ≤ 3 / w³` on `K.box z_K ∩ Iᶜ`
from the Lemma 12.3 interior spin estimate on `away d R (K.large z_K)ᶜ ∩ away d (3 * ζ * R) I`. -/
lemma spinStep_of_eFull_est
    {R w ζ : ℝ} (hw : 2 ≤ w) (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ 1 / 4) (hR_ζ : 2 / ζ ≤ R)
    (K : Cells d L R w) (p_dir : Fin 3 → ℝ) (I 𝔑 : Region d L)
    (N : Sites d L → Fin 3 → ℝ) {z_K : Sites d L}
    (hspin_est : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * ζ * R) I,
      (∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x)) ≤ (w ^ 3)⁻¹ ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (N x)) :
    let n' := fun x => GluePrice.unitDir p_dir (N x)
    ∀ x ∈ K.box z_K ∩ Iᶜ, ∀ a : Fin d.toNat,
      (GluePrice.seaWeightOne R w p_dir I 𝔑 n' x ≠ 0 ∨
        GluePrice.seaWeightOne R w p_dir I 𝔑 n' (x + Pi.single a 1) ≠ 0) →
      R * GluePrice.vecNorm (n' (x + Pi.single a 1) - n' x) ≤ 3 / w ^ 3 := by
  intro n' x hxEK a hψ_ne
  let y := x + Pi.single a 1
  have hw0 : 0 < w := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR_ζ
  have hR2 : 2 ≤ R := by
    have : 2 ≤ R * ζ := (div_le_iff₀ hζ_pos).mp hR_ζ
    nlinarith
  have hxK := (Finset.mem_inter.mp hxEK).1
  have hxy : torusMaxDist x y ≤ 1 := GluePrice.torusMaxDist_add_single_le_one x a
  have hxyR : (torusMaxDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
  have h1R_half : 1 / R ≤ 1 / 2 :=
    (div_le_div_iff₀ hR_pos zero_lt_two).mpr (by linarith)
  have hu_gt_w : w < GluePrice.rescaledDist R I x ∨ w < GluePrice.rescaledDist R I y := by
    rcases hψ_ne with h1 | h2
    · refine Or.inl ?_
      by_contra hle; push Not at hle
      exact h1 (GluePrice.seaWeightOne_of_le_w hw0 p_dir 𝔑 n' hle)
    · refine Or.inr ?_
      by_contra hle; push Not at hle
      exact h2 (GluePrice.seaWeightOne_of_le_w hw0 p_dir 𝔑 n' hle)
  have hdu := GluePrice.abs_rescaledDist_sub_le hR_pos I y x
  rw [GluePrice.torusMaxDist_comm' y x] at hdu
  have hdu1 : |GluePrice.rescaledDist R I y - GluePrice.rescaledDist R I x| ≤ 1 / R :=
    hdu.trans (div_le_div_of_nonneg_right hxyR hR_pos.le)
  have hux_3ζ : 3 * ζ ≤ GluePrice.rescaledDist R I x := by
    rcases hu_gt_w with h1 | h2 <;> linarith [(abs_le.mp hdu1).1, (abs_le.mp hdu1).2]
  have huy_3ζ : 3 * ζ ≤ GluePrice.rescaledDist R I y := by
    rcases hu_gt_w with h1 | h2 <;> linarith [(abs_le.mp hdu1).1, (abs_le.mp hdu1).2]
  have hawayI_of_u : ∀ z : Sites d L, 3 * ζ ≤ GluePrice.rescaledDist R I z →
      z ∈ away d (3 * ζ * R) I := by
    intro z huz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun v hvI => ?_⟩
    have h1 : 3 * ζ * R ≤ (GluePrice.distSet z I : ℝ) := (le_div_iff₀ hR_pos).mp huz
    exact h1.trans (by exact_mod_cast GluePrice.distSet_le_of_mem z hvI)
  have hx_away19 := K.box_subset_away_large_compl z_K hxK
  have hx_awayB : x ∈ away d R (K.large z_K)ᶜ :=
    away_mono_dist (by nlinarith) _ hx_away19
  have hy_awayB : y ∈ away d R (K.large z_K)ᶜ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun u hu => ?_⟩
    have hxu := (Finset.mem_filter.mp hx_away19).2 u hu
    have htri : (torusMaxDist x u : ℝ) ≤
        (torusMaxDist x y : ℝ) + (torusMaxDist y u : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle x y u
    nlinarith
  obtain ⟨hx_grad, hx_N34⟩ :=
    hspin_est x (Finset.mem_inter.mpr ⟨hx_awayB, hawayI_of_u x hux_3ζ⟩)
  obtain ⟨_, hy_N34⟩ :=
    hspin_est y (Finset.mem_inter.mpr ⟨hy_awayB, hawayI_of_u y huy_3ζ⟩)
  have hgrad_a : euclidNorm3 (scaledGrad a R N x) ≤ (w ^ 3)⁻¹ :=
    (Finset.single_le_sum (f := fun b => euclidNorm3 (scaledGrad b R N x))
      (fun _ _ => euclidNorm3_nonneg _) (Finset.mem_univ a)).trans hx_grad
  have hRN_diff : R * GluePrice.vecNorm (N y - N x) ≤ (w ^ 3)⁻¹ := by
    have h1 : euclidNorm3 (scaledGrad a R N x) = R * euclidNorm3 (N y - N x) := by
      have hsg : scaledGrad a R N x = fun j => R * (N y - N x) j := by
        ext j
        unfold scaledGrad
        dsimp only [y]
        rw [Pi.sub_apply]
      rw [hsg, euclidNorm3_smul, abs_of_pos hR_pos]
    rw [HotCubes.vecNorm_eq_euclidNorm3, ← h1]
    exact hgrad_a
  have h1 := GluePrice.vecNorm_unitDir_sub_le (p := p_dir)
    (by norm_num : (0 : ℝ) < 3 / 4) hy_N34 hx_N34
  calc R * GluePrice.vecNorm (n' y - n' x)
      ≤ R * ((2 / (3 / 4 : ℝ)) * GluePrice.vecNorm (N y - N x)) :=
        mul_le_mul_of_nonneg_left h1 hR_pos.le
    _ = (8 / 3 : ℝ) * (R * GluePrice.vecNorm (N y - N x)) := by ring
    _ ≤ 3 * (w ^ 3)⁻¹ :=
        mul_le_mul (by norm_num) hRN_diff
          (mul_nonneg hR_pos.le (GluePrice.vecNorm_nonneg _)) (by norm_num)
    _ = 3 / w ^ 3 := by ring

/-- **Section 13.2 finite-`R` regular full-cell `HotCubes.cellCollarExcess` bound**:
on any regular `E`-full cell `z_K` where Lemma 12.3 supplies the interior spin and modulated hole
estimates (for any `Cφ ≥ 2`, e.g. `Cφ = 2` or `Cφ = HotCubes.hotKeepLipConst`),
`HotCubes.cellCollarExcess` is bounded by `regularFullCellFactor d ρ_cap * (1 + A) * w^{d - 2}`
(and by `regularFullCellConst d * (1 + A) * w^{d - 2}` whenever `ρ_cap ≤ 64`). -/
theorem regularFullCell_collarExcess_le {α : Type*} [Fintype α]
    {q l : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w ς c₀ μ δ_sea ρ_cap A Cφ : ℝ} {kc : ℕ}
    (hw : 2 ≤ w) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hR_ζ : 2 / (c₀ / w) ≤ R) (hwq : w * R ≤ (q : ℝ))
    (hδ_nn : 0 ≤ δ_sea) (hδ_vol : δ_sea * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hρ_nn : 0 ≤ ρ_cap) (hCφ : 2 ≤ Cφ)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑 : Region d L} (hIL : I.Nonempty ∨ 3 * (c₀ / w) * R ≤ (L : ℝ))
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (n_raw : Sites d L → Fin 3 → ℝ)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Orb d L) α ℂ)
    (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hreg : IsRegularCell K (c₀ / w) (blochVec χ_sea) I 𝔑
      (fun x => GluePrice.unitDir (blochVec χ_sea) (Whitney.whitneyS d L ς kc Iᶜ n_raw x)) z_K)
    (hspin_est : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * (c₀ / w) * R) I,
      (∑ a : Fin d.toNat,
        euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc Iᶜ n_raw) x)) ≤ (w ^ 3)⁻¹ ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc Iᶜ n_raw x))
    (hhole_est :
      let Y_K := K.box z_K ∩ away d (4 * (c₀ / w) * R) I
      let G := smoothedFactor d ς kc Iᶜ M F
      ∀ φ : Sites d L → ℝ,
        (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∀ a : Fin d.toNat, ∀ x ∈ Y_K, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
        smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) -
          μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G) ≤
        targetBulkEnergy d R φ Y_K + w ^ (d.toNat - 2)) :
    let ζ := c₀ / w
    let p_dir := blochVec χ_sea
    let N := Whitney.whitneyS d L ς kc Iᶜ n_raw
    let n' := fun x => GluePrice.unitDir p_dir (N x)
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let G := smoothedFactor d ς kc Iᶜ M F
    let φ := GluePrice.keepWeight R w I 𝔑
    let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
    let 𝒜 := HotCubes.antiferroCells R w I 𝔑 P_cells
    HotCubes.cellCollarExcess K l ζ μ δ_sea ρ_cap I G φ ψ₁ n_turn 𝒜 z_K ≤
      regularFullCellFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2) := by
  intro ζ p_dir N n' n_turn G φ ψ₁ 𝒜
  have hw0 : 0 < w := by linarith
  have hζ_pos : 0 < ζ := div_pos hc₀_pos hw0
  have hζ_le : ζ ≤ 1 / 4 := by
    dsimp only [ζ]
    refine (div_le_self hc₀_pos.le (by linarith)).trans hc₀_le
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR_ζ
  have hn' : ∀ z : Sites d L, GluePrice.vecNormSq (n' z) = 1 :=
    fun z => HotCubes.unitDir_blochVec_normSq hχ_sea (N z)
  have hφ_Icc : ∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1 :=
    fun x => GluePrice.keepWeight_mem_Icc R w I 𝔑 x
  have hφ_lip : ∀ a : Fin d.toNat, ∀ x ∈ K.box z_K ∩ away d (4 * ζ * R) I,
      |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ := by
    intro a x _
    rw [abs_mul, abs_of_pos hR_pos]
    have hyx : torusMaxDist (x + Pi.single a 1) x ≤ 1 := by
      rw [GluePrice.torusMaxDist_comm']
      exact GluePrice.torusMaxDist_add_single_le_one x a
    exact (GluePrice.keepWeight_lipschitz_global hR_pos hw I 𝔑 hyx).trans hCφ
  have hhole := hhole_est φ hφ_Icc hφ_lip
  have hspin_step := spinStep_of_eFull_est hw hζ_pos hζ_le hR_ζ K p_dir I 𝔑 N hspin_est
  have hcancel := regularCell_targetBulk_add_sea_add_exchange_le_pow (l := l)
    hqL h2q hw hc₀_pos hc₀_le hR_ζ hwq hδ_nn hδ_vol hρ_nn
    K hχ_sea hIL hplanes hn' P_cells hreg
    (fun x hxEK _ a hne => hspin_step x hxEK a hne)
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have hw_1A : w ^ (d.toNat - 2) ≤ 1 * (1 + A) * w ^ (d.toNat - 2) := by
    have : (1 : ℝ) ≤ 1 * (1 + A) := by linarith
    exact le_mul_of_one_le_left (pow_nonneg hw0.le _) this
  unfold HotCubes.cellCollarExcess HotCubes.cellHoleExcess regularFullCellFactor
  dsimp only [ζ, p_dir, N, n', n_turn, G, φ, ψ₁, 𝒜] at hhole hcancel ⊢
  linarith [hhole, hcancel, hw_1A]

/-- **Section 13.2 uniform large-`(R, L)` regular full-cell theorem**:
combines `FullCells.lemma_12_3` with `GluePrice.seaBulkDefect_eventually_le` and
`seaCap_le_sixty_four` (`GluePriceSea`) to produce thresholds `(η'₀, δ_μ, R₀)` and `L₀(R, μ)`
under which every regular `E`-full cell has `HotCubes.cellCollarExcess` bounded by
`regularFullCellConst d * (1 + A) * w ^ (d.toNat - 2)` (`= regularFullCellConst .d3 * (1 + A) * w` in 3D). -/
theorem exists_thresholds_regularFullCell_collarExcess_le (d : Dim)
    {w ς c₀ : ℝ} (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) :
    let ζ := c₀ / w
    ∃ (η'₀ δ_μ R₀ : ℝ), 0 < η'₀ ∧ 0 < δ_μ ∧ 1 ≤ R₀ ∧
      ∀ (R μ : ℝ), R₀ ≤ R → |μ - kappaConst d| ≤ δ_μ →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧
          ∀ {L : ℕ} [NeZero L], L₀ ≤ L → 80 * w * R ≤ (L : ℝ) →
            ∀ {q l kc : ℕ}, q ≤ L → 2 * q < L → w * R ≤ (q : ℝ) →
              2 ^ kc ∣ L → ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) →
              ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
              ∀ {η' A : ℝ}, η' ≤ η'₀ →
                ∀ (K : Cells d L R w) {χ_sea : Spinor}, sq2 χ_sea = 1 →
                  ∀ {I 𝔑 : Region d L},
                    (∀ z : Sites d L, ∀ j : Fin d.toNat,
                      ((planes d I (cube q z) j).card : ℝ) ≤ A) →
                    ∀ {ϑ : ℝ → ℝ}, (∀ u : ℝ, (3 / 4 : ℝ) ≤ u → ϑ u = 1) →
                      ∀ (pair : Pair d L) (P_cells : Finset (Region d L)) (z_K : Sites d L),
                        pair.eFull R η' Iᶜ (K.large z_K) →
                        let p_dir := blochVec χ_sea
                        let N := Whitney.whitneyS d L ς kc Iᶜ (fun x => blochVec (pair.χ x))
                        let n' := fun x => GluePrice.unitDir p_dir (N x)
                        IsRegularCell K ζ p_dir I 𝔑 n' z_K →
                        let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
                        let M := fun x => textureMatrix ϑ (N x)
                        let G := smoothedFactor d ς kc Iᶜ M pair.F
                        let φ := GluePrice.keepWeight R w I 𝔑
                        let ψ₁ := GluePrice.seaWeightOne R w p_dir I 𝔑 n'
                        let 𝒜 := HotCubes.antiferroCells R w I 𝔑 P_cells
                        HotCubes.cellCollarExcess K l ζ μ
                            (GluePrice.seaBulkDefect d L R μ) (JointState.seaCap d μ)
                            I G φ ψ₁ n_turn 𝒜 z_K ≤
                          regularFullCellConst d * (1 + A) * w ^ (d.toNat - 2) := by
  intro ζ
  have hw0 : 0 < w := by linarith
  obtain ⟨η'₁, δμ₁, R₁, hη'₁, hδμ₁, hR₁, h12_3⟩ :=
    lemma_12_3 d hw hς₀ hς₁ hc₀_pos hc₀_le (by norm_num : (0 : ℝ) ≤ 2)
  let ε_sea : ℝ := w ^ (d.toNat - 2) / ((w / 4) ^ d.toNat + 1)
  have hε_sea : 0 < ε_sea := by dsimp only [ε_sea]; positivity
  obtain ⟨R₂, δμ₂, hR₂, hδμ₂, hsea_ev⟩ := GluePrice.seaBulkDefect_eventually_le d hε_sea
  let R₀ : ℝ := max (2 / ζ) (max R₁ R₂)
  let δ_μ : ℝ := min 1 (min δμ₁ δμ₂)
  have hR₀_1 : 1 ≤ R₀ := hR₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hδ_pos : 0 < δ_μ := lt_min zero_lt_one (lt_min hδμ₁ hδμ₂)
  refine ⟨η'₁, δ_μ, R₀, hη'₁, hδ_pos, hR₀_1, fun R μ hR hμ => ?_⟩
  have hR_ge2 : R₂ ≤ R := ((le_max_right R₁ R₂).trans (le_max_right _ _)).trans hR
  have hμ_le2 : |μ - kappaConst d| ≤ δμ₂ :=
    hμ.trans ((min_le_right 1 _).trans (min_le_right _ _))
  obtain ⟨L₀, hL₀_1, hL₀_sea⟩ := hsea_ev R μ hR_ge2 hμ_le2
  refine ⟨L₀, hL₀_1, ?_⟩
  intro L _ hLL₀ h80w q l kc hqL h2q hwq hL_kc hac_lo hac_hi η' A hη' K χ_sea hχ_sea
    I 𝔑 hplanes ϑ hϑ₁ pair P_cells z_K hfull p_dir N n' hreg n_turn M G φ ψ₁ 𝒜
  have hR_ζ : 2 / ζ ≤ R := (le_max_left _ _).trans hR
  have hR_ge1 : R₁ ≤ R := ((le_max_left R₁ R₂).trans (le_max_right _ _)).trans hR
  have hμ_le1 : |μ - kappaConst d| ≤ δμ₁ :=
    hμ.trans ((min_le_right 1 _).trans (min_le_left _ _))
  have hμ_1 : |μ - kappaConst d| ≤ 1 := hμ.trans (min_le_left _ _)
  obtain ⟨χ₀, hefull⟩ := HotCubes.isEFull_of_pair_eFull hfull
  have hM_eq : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * ζ * R) (Iᶜ)ᶜ,
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc Iᶜ (fun x => blochVec (pair.χ x)) x) →
      M x = blochProj (unitVec3 (Whitney.whitneyS d L ς kc Iᶜ (fun x => blochVec (pair.χ x)) x)) :=
    fun _ _ h34 => textureMatrix_eq_blochProj_of_ge hϑ₁ h34
  obtain ⟨hspin_full, hhole_full⟩ :=
    h12_3 hR_ge1 h80w hη' hμ_le1 hL_kc hac_lo hac_hi K z_K Iᶜ hefull hM_eq
  have hcompl : away d (3 * ζ * R) (Iᶜ)ᶜ = away d (3 * ζ * R) I := by simp only [compl_compl]
  have hcompl4 : away d (4 * ζ * R) (Iᶜ)ᶜ = away d (4 * ζ * R) I := by simp only [compl_compl]
  have hspin_est : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * ζ * R) I,
      (∑ a : Fin d.toNat, euclidNorm3 (scaledGrad a R N x)) ≤ (w ^ 3)⁻¹ ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (N x) := by
    intro x hx
    rw [← hcompl] at hx
    obtain ⟨h1, h2⟩ := hspin_full x hx
    have hnn := euclidNorm3_nonneg (N x - blochVec χ₀)
    exact ⟨by linarith, h2⟩
  have hδ_nn : 0 ≤ GluePrice.seaBulkDefect d L R μ :=
    GluePrice.seaBulkDefect_nonneg d L R μ
  have hδ_vol : GluePrice.seaBulkDefect d L R μ * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2) := by
    have hdef := hL₀_sea L hLL₀
    have hden_pos : 0 < (w / 4) ^ d.toNat + 1 := by positivity
    calc GluePrice.seaBulkDefect d L R μ * (w / 4) ^ d.toNat
        ≤ ε_sea * ((w / 4) ^ d.toNat + 1) :=
          mul_le_mul hdef (le_add_of_nonneg_right zero_le_one) (by positivity) hε_sea.le
      _ = w ^ (d.toNat - 2) := div_mul_cancel₀ _ hden_pos.ne'
  have hIL : I.Nonempty ∨ 3 * ζ * R ≤ (L : ℝ) := by
    refine Or.inr ?_
    have hζ1 : ζ ≤ 1 := by dsimp only [ζ]; rw [div_le_one hw0]; linarith
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (hR₀_1.trans hR)
    nlinarith
  have hmain := regularFullCell_collarExcess_le (l := l) (Cφ := 2)
    hqL h2q hw hc₀_pos (hc₀_le.trans (by norm_num)) hR_ζ hwq
    hδ_nn hδ_vol (JointState.seaCap_nonneg d μ) le_rfl K hχ_sea hIL hplanes
    (fun x => blochVec (pair.χ x)) M pair.F P_cells hreg hspin_est
    (fun φ hφ hφ_lip => hhole_full (K.box z_K ∩ away d (4 * ζ * R) I)
      (by rw [hcompl4]) φ hφ hφ_lip)
  have hρ64 := seaCap_le_sixty_four d hμ_1
  have hfac_le := regularFullCellFactor_mono d hρ64
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  refine hmain.trans ?_
  unfold regularFullCellConst
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac_le (by linarith)) (pow_nonneg hw0.le _)

section JointSideRegular

local instance instDecidableEqSitesHotRegSide {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {R w ς τ : ℝ} {kc : ℕ} {W : Region d L}
  {P : Finset (Region d L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Section 13.2 regular full-cell bound for `JointState.Side.localCost`**:
using `JointCharges`, `JointBoxCost`, `JointStep`, and `JointFullEnergy`, on any regular `E`-full
box `z_K` of `s : JointState.Side W τ P ι κ`, `s.localCost` is bounded by
`s.mass ω * (regularFullCellConst d * (1 + A) * w ^ (d.toNat - 2))`. -/
theorem exists_thresholds_regularFullCell_localCost_le (d : Dim)
    {w ς c₀ : ℝ} (hw : 24 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς < 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) :
    let ζ := c₀ / w
    ∃ (η₀ δ_μ R₀ : ℝ), 0 < η₀ ∧ 0 < δ_μ ∧ 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → 80 * w * R ≤ (L : ℝ) → η ≤ η₀ → |μ - kappaConst d| ≤ δ_μ →
        ∀ {q l kc : ℕ}, q ≤ L → 2 * q < L → w * R ≤ (q : ℝ) →
          JointState.SpinScales d L R w ς ζ η kc →
          ∀ {W : Region d L} {P : Finset (Region d L)} {τ A : ℝ} {ι κ : Type}
            [Fintype ι] [DecidableEq ι] [Fintype κ]
            (s : JointState.Side W τ P ι κ)
            (K : Cells d L R w) {u : Spinor}, sq2 u = 1 →
            (∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d W (cube q z) j).card : ℝ) ≤ A) →
            ∀ (ω : JointState.ReadSpace W τ P ι) (z_K : Sites d L),
              (s.pair ω).eFull R η Wᶜ (K.large z_K) →
              IsRegularCell K ζ (blochVec u) W (s.nonfull K η ω) (s.dir ς kc ω) z_K →
              s.localCost ς ζ μ η (JointState.freeRate d l) kc u K ω z_K ≤
                s.mass ω * (regularFullCellConst d * (1 + A) * w ^ (d.toNat - 2)) := by
  intro ζ
  have hw2 : 2 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨η₁, δ₁, R₁, hη₁, hδ₁, hR₁, hfull_meas⟩ :=
    JointState.full_measured_price d hw2 hς₀ hς₁.le hc₀_pos hc₀_le
  refine ⟨η₁, min 1 δ₁, max (2 / ζ) R₁, hη₁, lt_min zero_lt_one hδ₁,
    hR₁.trans (le_max_right _ _), ?_⟩
  intro L _ R η μ hR h80w hη hμ q l kc hqL h2q hwq H W P τ A ι κ _ _ _ s K u hu hplanes ω z_K
    hfull hreg
  have hR_ζ : 2 / ζ ≤ R := (le_max_left _ _).trans hR
  have hR_ge1 : R₁ ≤ R := (le_max_right _ _).trans hR
  have hμ_1 : |μ - kappaConst d| ≤ 1 := hμ.trans (min_le_left _ _)
  have hμ_δ : |μ - kappaConst d| ≤ δ₁ := hμ.trans (min_le_right _ _)
  have hζ_pos : 0 < ζ := div_pos hc₀_pos hw0
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos hζ_pos) hR_ζ
  have hR1 : 1 ≤ R := H.hR
  rw [localCost_eq_mass_mul_cellCollarExcess s l kc hR1 hw2 hζ_pos hς₀ hu K ω z_K]
  -- Compare `s.measuredPrice` on `Y_K` via `full_measured_price`:
  let Y_K := K.box z_K ∩ away d (4 * ζ * R) W
  let φ := s.retention K η ω
  have hY_sub : Y_K ⊆ K.box z_K ∩ away d (4 * ζ * R) (Wᶜ)ᶜ := by
    simp only [Y_K, compl_compl]; exact Finset.Subset.rfl
  have hmp_raw := hfull_meas hR_ge1 h80w hη hμ_δ H.divides H.lower H.upper s K ω z_K hfull Y_K hY_sub
  have hmp : s.measuredPrice ς kc ω Y_K φ R μ ≤
      s.mass ω * (targetBulkEnergy d R φ Y_K + w ^ (d.toNat - 2)) := hmp_raw
  have hmp_eq : s.measuredPrice ς kc ω Y_K φ R μ =
      s.mass ω * HotCubes.cellHoleExcess K ζ μ W (s.normalized ς kc ω) φ z_K := by
    rw [JointState.Side.measuredPrice, s.measuredGrad_eq ς kc ω Y_K φ hR_pos.le,
      s.measuredMass_eq ς kc ω Y_K φ, mul_left_comm μ, ← mul_sub]
    rfl
  rw [hmp_eq] at hmp
  -- Spin-step bound on active bonds of `K.box z_K ∩ Wᶜ ∩ {u ≤ 5 w}` via `JointStep.Side.dir_step`:
  have h3ζw : 3 * ζ + 1 / R ≤ w := by
    have hζ_sm : ζ ≤ 1 / 200 := by dsimp only [ζ]; rw [div_le_iff₀ hw0]; linarith
    have h1R : 1 / R ≤ 1 := (div_le_one hR_pos).mpr hR1
    linarith
  have hspin_step : ∀ x ∈ K.box z_K ∩ Wᶜ, GluePrice.rescaledDist R W x ≤ 5 * w →
      ∀ a : Fin d.toNat,
        (GluePrice.seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (s.dir ς kc ω) x ≠ 0 ∨
          GluePrice.seaWeightOne R w (blochVec u) W (s.nonfull K η ω) (s.dir ς kc ω)
            (x + Pi.single a 1) ≠ 0) →
        R * GluePrice.vecNorm (s.dir ς kc ω (x + Pi.single a 1) - s.dir ς kc ω x) ≤
          3 / w ^ 3 := by
    intro x hxEK hu5 a hψ_ne
    have hx_outer : x ∈ JointState.outerBand R w W :=
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxEK).2, hu5⟩
    have hu_gt_w : w < GluePrice.rescaledDist R W x ∨
        w < GluePrice.rescaledDist R W (x + Pi.single a 1) := by
      rcases hψ_ne with h1 | h2
      · refine Or.inl ?_
        by_contra hle; push Not at hle
        exact h1 (GluePrice.seaWeightOne_of_le_w hw0 _ _ _ hle)
      · refine Or.inr ?_
        by_contra hle; push Not at hle
        exact h2 (GluePrice.seaWeightOne_of_le_w hw0 _ _ _ hle)
    have hgx1 : GluePrice.gWeight R (s.nonfull K η ω) x = 1 :=
      GluePrice.gWeight_eq_one_of_far hR_pos
        (Finset.mem_filter.mp (hreg.1 (Finset.mem_inter.mp hxEK).1)).2
    have hg_ne : GluePrice.gWeight R (s.nonfull K η ω) x ≠ 0 ∨
        GluePrice.gWeight R (s.nonfull K η ω) (x + Pi.single a 1) ≠ 0 :=
      Or.inl (by rw [hgx1]; exact one_ne_zero)
    rw [GluePrice.vecNorm_sub_comm]
    exact s.dir_step H K ω h3ζw hx_outer a hu_gt_w hg_ne
  have hcancel := regularCell_targetBulk_add_sea_add_exchange_le_pow (l := l)
    hqL h2q hw2 hc₀_pos (hc₀_le.trans (by norm_num)) hR_ζ hwq
    le_rfl (by simp; positivity) (JointState.seaCap_nonneg d μ)
    K hu (Or.inl s.nonempty) hplanes (s.dir_unit hς₀ kc ω) P hreg hspin_step
  have hρ64 := seaCap_le_sixty_four d hμ_1
  have hfac_le := regularCancelFactor_mono d hρ64
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have hmass_nn : 0 ≤ s.mass ω := JointState.nsqSide_nonneg _
  have hcancel_mass := mul_le_mul_of_nonneg_left hcancel hmass_nn
  have hw_1A : w ^ (d.toNat - 2) ≤ 1 * (1 + A) * w ^ (d.toNat - 2) :=
    le_mul_of_one_le_left (pow_nonneg hw0.le _) (by linarith)
  unfold HotCubes.cellCollarExcess regularFullCellConst regularFullCellFactor
  have hcap_scale :
      regularCancelFactor d (JointState.seaCap d μ) * (1 + A) * w ^ (d.toNat - 2) ≤
        regularCancelFactor d 64 * (1 + A) * w ^ (d.toNat - 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfac_le (by linarith)) (pow_nonneg hw0.le _)
  have hcap_mass := mul_le_mul_of_nonneg_left hcap_scale hmass_nn
  have hw_mass := mul_le_mul_of_nonneg_left hw_1A hmass_nn
  dsimp only [Y_K, φ, JointState.Side.retention] at hmp hcancel_mass ⊢
  linarith [hmp, hcancel_mass, hcap_mass, hw_mass]

end JointSideRegular

end Section13RegularFullCell

/-! ## Section 4: Section 14.2 regular full-cell cancellation outside the hot neighborhood -/

section Section14HotRegularFullCell

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Outside the `10 w R` forced neighborhood of `hotRegion` (`1 ≤ R`, `2 ≤ w`), `globalChiS = 1`
on `thicken d 1 (K.box z_K)`, so `hotKeepWeight` coincides with `keepWeight` wrt `hotNonFullRegion`. -/
theorem globalChiS_eq_one_on_thicken_one_of_disjoint_hot10w
    {R w : ℝ} (hR : 1 ≤ R) (hw : 2 ≤ w)
    (K : Cells d L R w) (q : ℕ) (I 𝔑_orig : Region d L)
    (H_cubes : Finset (Sites d L)) {z_K : Sites d L}
    (hdisj10 : ¬ (K.box z_K ∩ thicken d (10 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty) :
    ∀ x ∈ thicken d 1 (K.box z_K),
      HotCubes.globalChiS R (HotCubes.hotBoundary d R q I H_cubes) x = 1 ∧
      HotCubes.hotKeepWeight K q I 𝔑_orig H_cubes x =
        GluePrice.keepWeight R w I (HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes) x := by
  intro x hx
  have hR0 : 0 < R := by linarith
  obtain ⟨u, huK, hxu⟩ := (Finset.mem_filter.mp hx).2
  let S := HotCubes.hotBoundary d R q I H_cubes
  have hchi : HotCubes.globalChiS R S x = 1 := by
    apply HotCubes.globalChiS_eq_one_of_four_le
    by_cases hSne : S.Nonempty
    · rw [scaledDist_eq_div hSne, le_div_iff₀ hR0]
      obtain ⟨s, hsS, hseq⟩ := exists_mem_siteDist hSne x
      rw [← hseq]
      obtain ⟨w_hot, hw_hot, hsw⟩ :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hsS).2).2
      have huw_gt : 10 * w * R < (torusMaxDist u w_hot : ℝ) := by
        by_contra hle; push Not at hle
        exact hdisj10 ⟨u, Finset.mem_inter.mpr
          ⟨huK, Finset.mem_filter.mpr ⟨Finset.mem_univ u, w_hot, hw_hot, hle⟩⟩⟩
      have htri1 : (torusMaxDist u w_hot : ℝ) ≤
          (torusMaxDist u x : ℝ) + (torusMaxDist x w_hot : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle u x w_hot
      have htri2 : (torusMaxDist x w_hot : ℝ) ≤
          (torusMaxDist x s : ℝ) + (torusMaxDist s w_hot : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle x s w_hot
      rw [GluePrice.torusMaxDist_comm' u x] at htri1
      nlinarith
    · unfold scaledDist
      rw [ite_eq_right hSne]
  refine ⟨hchi, ?_⟩
  unfold HotCubes.hotKeepWeight
  rw [hchi, mul_one]

/-- Exact local reduction of Section 14.2 `HotCubes.cellCollarExcess` outside `thicken d (10 w R)`
of `hotRegion` (`1 ≤ R`, `2 ≤ w`) to the Section 13.2 `cellCollarExcess` with non-full region
`𝔑_hot = HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes`. -/
theorem hotCollarExcess_eq_of_disjoint_hot10w {α : Type*} [Fintype α]
    {R w : ℝ} (hR : 1 ≤ R) (hw : 2 ≤ w)
    (K : Cells d L R w) (l q : ℕ) (ζ μ δ_sea ρ_cap : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n₁ n_turn : Sites d L → Fin 3 → ℝ)
    (G : Matrix (Orb d L) α ℂ) (H_cubes : Finset (Sites d L))
    (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hdisj10 : ¬ (K.box z_K ∩ thicken d (10 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty) :
    let 𝔑_hot := HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes
    HotCubes.cellCollarExcess K l ζ μ δ_sea ρ_cap I G
        (HotCubes.hotKeepWeight K q I 𝔑_orig H_cubes)
        (HotCubes.hotSeaWeightOne K q p_dir I 𝔑_orig n₁ H_cubes)
        n_turn (HotCubes.antiferroCells R w I 𝔑_hot P_cells) z_K =
      HotCubes.cellCollarExcess K l ζ μ δ_sea ρ_cap I G
        (GluePrice.keepWeight R w I 𝔑_hot)
        (GluePrice.seaWeightOne R w p_dir I 𝔑_hot n₁)
        n_turn (HotCubes.antiferroCells R w I 𝔑_hot P_cells) z_K := by
  intro 𝔑_hot
  apply HotCubes.cellCollarExcess_congr
  · intro x hx
    exact (globalChiS_eq_one_on_thicken_one_of_disjoint_hot10w hR hw K q I 𝔑_orig
      H_cubes hdisj10 x hx).2
  · intro _ _
    rfl
  · rfl

/-- Outside `thicken d (12 * w * R) (hotRegion q H_cubes)` (`0 < R`, `2 ≤ w`) — in particular for
every cell in `HotCubes.farHotCells K q I H_cubes` — Section 13.2 regularity wrt `𝔑_orig`
automatically implies `¬ (K.box z_K ∩ thicken d (10 * w * R) (hotRegion)).Nonempty` and
Section 14.2 regularity wrt `HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes`. -/
theorem isRegularCell_hotNonFull_of_disjoint_hot12w
    {R w : ℝ} (hR : 0 < R) (hw : 2 ≤ w)
    (K : Cells d L R w) (q : ℕ) (ζ : ℝ) (p_dir : Fin 3 → ℝ)
    (I 𝔑_orig : Region d L) (n' : Sites d L → Fin 3 → ℝ)
    (H_cubes : Finset (Sites d L)) {z_K : Sites d L}
    (hdisj12 : ¬ (K.box z_K ∩ thicken d (12 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty)
    (hreg_orig : IsRegularCell K ζ p_dir I 𝔑_orig n' z_K) :
    ¬ (K.box z_K ∩ thicken d (10 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty ∧
      IsRegularCell K ζ p_dir I (HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes) n' z_K := by
  have hdisj10 : ¬ (K.box z_K ∩ thicken d (10 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty := by
    intro ⟨u, hu⟩
    obtain ⟨huK, hu10⟩ := Finset.mem_inter.mp hu
    obtain ⟨w_hot, hw_hot, huw⟩ := (Finset.mem_filter.mp hu10).2
    exact hdisj12 ⟨u, Finset.mem_inter.mpr
      ⟨huK, Finset.mem_filter.mpr ⟨Finset.mem_univ u, w_hot, hw_hot, by nlinarith⟩⟩⟩
  refine ⟨hdisj10, ⟨?_, hreg_orig.2⟩⟩
  intro x hxK
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun v hv => ?_⟩
  rcases Finset.mem_union.mp hv with hv_orig | hv_forced
  · exact (Finset.mem_filter.mp (hreg_orig.1 hxK)).2 v hv_orig
  · obtain ⟨z_F, hz_F, hvF⟩ := Finset.mem_biUnion.mp hv_forced
    obtain ⟨_, ⟨u₀, hu₀⟩⟩ := Finset.mem_filter.mp hz_F
    obtain ⟨hu₀F, hu₀10⟩ := Finset.mem_inter.mp hu₀
    obtain ⟨w_hot, hw_hot, hu₀w⟩ := (Finset.mem_filter.mp hu₀10).2
    have hvu₀ : (torusMaxDist v u₀ : ℝ) ≤ w * R / 4 := by
      have h1 : (torusMaxDist v u₀ : ℝ) ≤ (K.k : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_le_of_mem_cube hvF hu₀F
      exact h1.trans K.size.2
    have hxw_gt : 12 * w * R < (torusMaxDist x w_hot : ℝ) := by
      by_contra hle; push Not at hle
      exact hdisj12 ⟨x, Finset.mem_inter.mpr
        ⟨hxK, Finset.mem_filter.mpr ⟨Finset.mem_univ x, w_hot, hw_hot, hle⟩⟩⟩
    have htri1 : (torusMaxDist x w_hot : ℝ) ≤
        (torusMaxDist x v : ℝ) + (torusMaxDist v w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle x v w_hot
    have htri2 : (torusMaxDist v w_hot : ℝ) ≤
        (torusMaxDist v u₀ : ℝ) + (torusMaxDist u₀ w_hot : ℝ) := by
      exact_mod_cast GluePrice.torusMaxDist_triangle v u₀ w_hot
    nlinarith

lemma disjoint_hot12w_of_mem_farHotCells {R w : ℝ} (hR : 0 < R) (hw : 0 < w)
    (K : Cells d L R w) (q : ℕ) (I : Region d L) (H_cubes : Finset (Sites d L))
    {z_K : Sites d L} (hz_K : z_K ∈ HotCubes.farHotCells K q I H_cubes) :
    ¬ (K.box z_K ∩ thicken d (12 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty := by
  have hwR : 0 < w * R := mul_pos hw hR
  intro ⟨u, hu⟩
  obtain ⟨huK, hu12⟩ := Finset.mem_inter.mp hu
  obtain ⟨w_hot, hw_hot, huw⟩ := (Finset.mem_filter.mp hu12).2
  exact (Finset.mem_filter.mp hz_K).2 ⟨u, Finset.mem_inter.mpr
    ⟨huK, Finset.mem_filter.mpr ⟨Finset.mem_univ u, w_hot, hw_hot, by linarith⟩⟩⟩

/-- **Section 14.2 regular full-cell `HotCubes.cellCollarExcess` bound outside `10 w R` of `hotRegion`**:
for any `E`-full cell `z_K` outside `thicken d (10 * w * R) (hotRegion q H_cubes)` that is regular
with respect to `𝔑_hot = HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes`, the modified Section 14.2
`HotCubes.cellCollarExcess` (using `hotKeepWeight`, `hotSeaWeightOne`, and `antiferroCells ... 𝔑_hot`)
is bounded by `regularFullCellFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2)`! -/
theorem hotRegularFullCell_collarExcess_le {α : Type*} [Fintype α]
    {q l : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w ς c₀ μ δ_sea ρ_cap A Cφ : ℝ} {kc : ℕ}
    (hw : 2 ≤ w) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hR_ζ : 2 / (c₀ / w) ≤ R) (hwq : w * R ≤ (q : ℝ))
    (hδ_nn : 0 ≤ δ_sea) (hδ_vol : δ_sea * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hρ_nn : 0 ≤ ρ_cap) (hCφ : 2 ≤ Cφ)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑_orig : Region d L} (hIL : I.Nonempty ∨ 3 * (c₀ / w) * R ≤ (L : ℝ))
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (n_raw : Sites d L → Fin 3 → ℝ)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Orb d L) α ℂ)
    (H_cubes : Finset (Sites d L)) (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hdisj10 : ¬ (K.box z_K ∩ thicken d (10 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty)
    (hreg_hot : IsRegularCell K (c₀ / w) (blochVec χ_sea) I
      (HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes)
      (fun x => GluePrice.unitDir (blochVec χ_sea) (Whitney.whitneyS d L ς kc Iᶜ n_raw x)) z_K)
    (hspin_est : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * (c₀ / w) * R) I,
      (∑ a : Fin d.toNat,
        euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc Iᶜ n_raw) x)) ≤ (w ^ 3)⁻¹ ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc Iᶜ n_raw x))
    (hhole_est :
      let Y_K := K.box z_K ∩ away d (4 * (c₀ / w) * R) I
      let G := smoothedFactor d ς kc Iᶜ M F
      ∀ φ : Sites d L → ℝ,
        (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∀ a : Fin d.toNat, ∀ x ∈ Y_K, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
        smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) -
          μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G) ≤
        targetBulkEnergy d R φ Y_K + w ^ (d.toNat - 2)) :
    let ζ := c₀ / w
    let p_dir := blochVec χ_sea
    let N := Whitney.whitneyS d L ς kc Iᶜ n_raw
    let n' := fun x => GluePrice.unitDir p_dir (N x)
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let G := smoothedFactor d ς kc Iᶜ M F
    let 𝔑_hot := HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes
    let φS := HotCubes.hotKeepWeight K q I 𝔑_orig H_cubes
    let ψ₁S := HotCubes.hotSeaWeightOne K q p_dir I 𝔑_orig n' H_cubes
    let 𝒜S := HotCubes.antiferroCells R w I 𝔑_hot P_cells
    HotCubes.cellCollarExcess K l ζ μ δ_sea ρ_cap I G φS ψ₁S n_turn 𝒜S z_K ≤
      regularFullCellFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2) := by
  intro ζ p_dir N n' n_turn G 𝔑_hot φS ψ₁S 𝒜S
  have hw0 : 0 < w := by linarith
  have hζ_pos : 0 < ζ := div_pos hc₀_pos hw0
  have hR1 : 1 ≤ R := by
    have hc₀_1 : c₀ ≤ 1 := hc₀_le.trans (by norm_num)
    have h1 : 2 * w / c₀ ≤ R := by simpa [ζ, div_div_eq_mul_div] using hR_ζ
    have h2 : 2 * w ≤ 2 * w / c₀ :=
      (le_div_iff₀ hc₀_pos).mpr (mul_le_of_le_one_right (by positivity) hc₀_1)
    linarith
  rw [hotCollarExcess_eq_of_disjoint_hot10w hR1 hw K l q ζ μ δ_sea ρ_cap p_dir
    I 𝔑_orig n' n_turn G H_cubes P_cells hdisj10]
  exact regularFullCell_collarExcess_le hqL h2q hw hc₀_pos hc₀_le hR_ζ hwq
    hδ_nn hδ_vol hρ_nn hCφ K hχ_sea hIL hplanes n_raw M F P_cells hreg_hot hspin_est hhole_est

/-- **Section 14.2 regular full-cell `HotCubes.cellCollarExcess` bound outside `12 w R` of `hotRegion`**:
requires ONLY Section 13.2 regularity wrt `𝔑_orig` (no diameter assumption on `P_cells` needed!). -/
theorem hotRegularFullCell_outside12w_collarExcess_le {α : Type*} [Fintype α]
    {q l : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w ς c₀ μ δ_sea ρ_cap A Cφ : ℝ} {kc : ℕ}
    (hw : 2 ≤ w) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hR_ζ : 2 / (c₀ / w) ≤ R) (hwq : w * R ≤ (q : ℝ))
    (hδ_nn : 0 ≤ δ_sea) (hδ_vol : δ_sea * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hρ_nn : 0 ≤ ρ_cap) (hCφ : 2 ≤ Cφ)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑_orig : Region d L} (hIL : I.Nonempty ∨ 3 * (c₀ / w) * R ≤ (L : ℝ))
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (n_raw : Sites d L → Fin 3 → ℝ)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Orb d L) α ℂ)
    (H_cubes : Finset (Sites d L)) (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hdisj12 : ¬ (K.box z_K ∩ thicken d (12 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty)
    (hreg_orig : IsRegularCell K (c₀ / w) (blochVec χ_sea) I 𝔑_orig
      (fun x => GluePrice.unitDir (blochVec χ_sea) (Whitney.whitneyS d L ς kc Iᶜ n_raw x)) z_K)
    (hspin_est : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * (c₀ / w) * R) I,
      (∑ a : Fin d.toNat,
        euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc Iᶜ n_raw) x)) ≤ (w ^ 3)⁻¹ ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc Iᶜ n_raw x))
    (hhole_est :
      let Y_K := K.box z_K ∩ away d (4 * (c₀ / w) * R) I
      let G := smoothedFactor d ς kc Iᶜ M F
      ∀ φ : Sites d L → ℝ,
        (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∀ a : Fin d.toNat, ∀ x ∈ Y_K, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
        smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) -
          μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G) ≤
        targetBulkEnergy d R φ Y_K + w ^ (d.toNat - 2)) :
    let ζ := c₀ / w
    let p_dir := blochVec χ_sea
    let N := Whitney.whitneyS d L ς kc Iᶜ n_raw
    let n' := fun x => GluePrice.unitDir p_dir (N x)
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let G := smoothedFactor d ς kc Iᶜ M F
    let 𝔑_hot := HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes
    let φS := HotCubes.hotKeepWeight K q I 𝔑_orig H_cubes
    let ψ₁S := HotCubes.hotSeaWeightOne K q p_dir I 𝔑_orig n' H_cubes
    let 𝒜S := HotCubes.antiferroCells R w I 𝔑_hot P_cells
    HotCubes.cellCollarExcess K l ζ μ δ_sea ρ_cap I G φS ψ₁S n_turn 𝒜S z_K ≤
      regularFullCellFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2) := by
  have hw0 : 0 < w := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos (div_pos hc₀_pos hw0)) hR_ζ
  obtain ⟨hdisj10, hreg_hot⟩ := isRegularCell_hotNonFull_of_disjoint_hot12w hR_pos hw
    K q (c₀ / w) (blochVec χ_sea) I 𝔑_orig _ H_cubes hdisj12 hreg_orig
  exact hotRegularFullCell_collarExcess_le hqL h2q hw hc₀_pos hc₀_le hR_ζ hwq
    hδ_nn hδ_vol hρ_nn hCφ K hχ_sea hIL hplanes n_raw M F H_cubes P_cells
    hdisj10 hreg_hot hspin_est hhole_est

/-- **Section 14.2 regular full-cell `HotCubes.cellCollarExcess` bound on `farHotCells` (`> 20 w`)**:
specializes `hotRegularFullCell_outside12w_collarExcess_le` to `z_K ∈ HotCubes.farHotCells K q I H_cubes`. -/
theorem farHotRegularFullCell_collarExcess_le {α : Type*} [Fintype α]
    {q l : ℕ} (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w ς c₀ μ δ_sea ρ_cap A Cφ : ℝ} {kc : ℕ}
    (hw : 2 ≤ w) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hR_ζ : 2 / (c₀ / w) ≤ R) (hwq : w * R ≤ (q : ℝ))
    (hδ_nn : 0 ≤ δ_sea) (hδ_vol : δ_sea * (w / 4) ^ d.toNat ≤ w ^ (d.toNat - 2))
    (hρ_nn : 0 ≤ ρ_cap) (hCφ : 2 ≤ Cφ)
    (K : Cells d L R w) {χ_sea : Spinor} (hχ_sea : sq2 χ_sea = 1)
    {I 𝔑_orig : Region d L} (hIL : I.Nonempty ∨ 3 * (c₀ / w) * R ≤ (L : ℝ))
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (n_raw : Sites d L → Fin 3 → ℝ)
    (M : Sites d L → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Matrix (Orb d L) α ℂ)
    (H_cubes : Finset (Sites d L)) (P_cells : Finset (Region d L)) {z_K : Sites d L}
    (hz_far : z_K ∈ HotCubes.farHotCells K q I H_cubes)
    (hreg_orig : IsRegularCell K (c₀ / w) (blochVec χ_sea) I 𝔑_orig
      (fun x => GluePrice.unitDir (blochVec χ_sea) (Whitney.whitneyS d L ς kc Iᶜ n_raw x)) z_K)
    (hspin_est : ∀ x ∈ away d R (K.large z_K)ᶜ ∩ away d (3 * (c₀ / w) * R) I,
      (∑ a : Fin d.toNat,
        euclidNorm3 (scaledGrad a R (Whitney.whitneyS d L ς kc Iᶜ n_raw) x)) ≤ (w ^ 3)⁻¹ ∧
      (3 / 4 : ℝ) ≤ euclidNorm3 (Whitney.whitneyS d L ς kc Iᶜ n_raw x))
    (hhole_est :
      let Y_K := K.box z_K ∩ away d (4 * (c₀ / w) * R) I
      let G := smoothedFactor d ς kc Iᶜ M F
      ∀ φ : Sites d L → ℝ,
        (∀ x : Sites d L, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∀ a : Fin d.toNat, ∀ x ∈ Y_K, |R * (φ (x + Pi.single a 1) - φ x)| ≤ Cφ) →
        smoothedGradEnergy d R Y_K (scalarSiteDiag d L φ * G) -
          μ * smoothedMass d Y_K (scalarSiteDiag d L φ * G) ≤
        targetBulkEnergy d R φ Y_K + w ^ (d.toNat - 2)) :
    let ζ := c₀ / w
    let p_dir := blochVec χ_sea
    let N := Whitney.whitneyS d L ς kc Iᶜ n_raw
    let n' := fun x => GluePrice.unitDir p_dir (N x)
    let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
    let G := smoothedFactor d ς kc Iᶜ M F
    let 𝔑_hot := HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes
    let φS := HotCubes.hotKeepWeight K q I 𝔑_orig H_cubes
    let ψ₁S := HotCubes.hotSeaWeightOne K q p_dir I 𝔑_orig n' H_cubes
    let 𝒜S := HotCubes.antiferroCells R w I 𝔑_hot P_cells
    HotCubes.cellCollarExcess K l ζ μ δ_sea ρ_cap I G φS ψ₁S n_turn 𝒜S z_K ≤
      regularFullCellFactor d ρ_cap * (1 + A) * w ^ (d.toNat - 2) := by
  have hw0 : 0 < w := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos two_pos (div_pos hc₀_pos hw0)) hR_ζ
  exact hotRegularFullCell_outside12w_collarExcess_le hqL h2q hw hc₀_pos hc₀_le hR_ζ hwq
    hδ_nn hδ_vol hρ_nn hCφ K hχ_sea hIL hplanes n_raw M F H_cubes P_cells
    (disjoint_hot12w_of_mem_farHotCells hR_pos hw0 K q I H_cubes hz_far)
    hreg_orig hspin_est hhole_est

/-- **Section 14.2 uniform large-`(R, L)` regular full-cell theorem outside the hot neighborhood**:
combines `FullCells.lemma_12_3` and `GluePrice.seaBulkDefect_eventually_le` (`GluePriceSea`) so
that for every `R ≥ R₀`, `|μ - κ_d| ≤ δ_μ`, and `L ≥ L₀`, every regular `E`-full cell outside
`thicken d (12 * w * R) (hotRegion q H_cubes)` (in particular every regular `E`-full cell in
`farHotCells K q I H_cubes`) has modified Section 14.2 `HotCubes.cellCollarExcess` bounded by
`regularFullCellConst d * (1 + A) * w ^ (d.toNat - 2)`. -/
theorem exists_thresholds_hotRegularFullCell_collarExcess_le (d : Dim)
    {w ς c₀ : ℝ} (hw : 2 ≤ w) (hς₀ : 0 < ς) (hς₁ : ς ≤ 1)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100) :
    let ζ := c₀ / w
    ∃ (η'₀ δ_μ R₀ : ℝ), 0 < η'₀ ∧ 0 < δ_μ ∧ 1 ≤ R₀ ∧
      ∀ (R μ : ℝ), R₀ ≤ R → |μ - kappaConst d| ≤ δ_μ →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧
          ∀ {L : ℕ} [NeZero L], L₀ ≤ L → 80 * w * R ≤ (L : ℝ) →
            ∀ {q l kc : ℕ}, q ≤ L → 2 * q < L → w * R ≤ (q : ℝ) →
              2 ^ kc ∣ L → ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) →
              ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
              ∀ {η' A : ℝ}, η' ≤ η'₀ →
                ∀ (K : Cells d L R w) {χ_sea : Spinor}, sq2 χ_sea = 1 →
                  ∀ {I 𝔑_orig : Region d L} (H_cubes : Finset (Sites d L)),
                    (∀ z : Sites d L, ∀ j : Fin d.toNat,
                      ((planes d I (cube q z) j).card : ℝ) ≤ A) →
                    ∀ {ϑ : ℝ → ℝ}, (∀ u : ℝ, (3 / 4 : ℝ) ≤ u → ϑ u = 1) →
                      ∀ (pair : Pair d L) (P_cells : Finset (Region d L)) (z_K : Sites d L),
                        ¬ (K.box z_K ∩
                          thicken d (12 * w * R) (HotCubes.hotRegion q H_cubes)).Nonempty →
                        pair.eFull R η' Iᶜ (K.large z_K) →
                        let p_dir := blochVec χ_sea
                        let N := Whitney.whitneyS d L ς kc Iᶜ (fun x => blochVec (pair.χ x))
                        let n' := fun x => GluePrice.unitDir p_dir (N x)
                        IsRegularCell K ζ p_dir I 𝔑_orig n' z_K →
                        let n_turn := GluePrice.turnedDirOne R w χ_sea I n'
                        let M := fun x => textureMatrix ϑ (N x)
                        let G := smoothedFactor d ς kc Iᶜ M pair.F
                        let 𝔑_hot := HotCubes.hotNonFullRegion K q I 𝔑_orig H_cubes
                        let φS := HotCubes.hotKeepWeight K q I 𝔑_orig H_cubes
                        let ψ₁S := HotCubes.hotSeaWeightOne K q p_dir I 𝔑_orig n' H_cubes
                        let 𝒜S := HotCubes.antiferroCells R w I 𝔑_hot P_cells
                        HotCubes.cellCollarExcess K l ζ μ
                            (GluePrice.seaBulkDefect d L R μ) (JointState.seaCap d μ)
                            I G φS ψ₁S n_turn 𝒜S z_K ≤
                          regularFullCellConst d * (1 + A) * w ^ (d.toNat - 2) := by
  intro ζ
  obtain ⟨η'₀, δ_μ, R₀, hη'₀, hδ_μ, hR₀, hsec13⟩ :=
    exists_thresholds_regularFullCell_collarExcess_le d hw hς₀ hς₁ hc₀_pos hc₀_le
  refine ⟨η'₀, δ_μ, R₀, hη'₀, hδ_μ, hR₀, fun R μ hR hμ => ?_⟩
  obtain ⟨L₀, hL₀, hmain⟩ := hsec13 R μ hR hμ
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hLL₀ h80w q l kc hqL h2q hwq hL_kc hac_lo hac_hi η' A hη' K χ_sea hχ_sea
    I 𝔑_orig H_cubes hplanes ϑ hϑ₁ pair P_cells z_K hdisj12 hfull p_dir N n' hreg_orig
    n_turn M G 𝔑_hot φS ψ₁S 𝒜S
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
  obtain ⟨hdisj10, hreg_hot⟩ := isRegularCell_hotNonFull_of_disjoint_hot12w hR_pos hw
    K q ζ p_dir I 𝔑_orig n' H_cubes hdisj12 hreg_orig
  rw [hotCollarExcess_eq_of_disjoint_hot10w hR1 hw K l q ζ μ
    (GluePrice.seaBulkDefect d L R μ) (JointState.seaCap d μ) p_dir
    I 𝔑_orig n' n_turn G H_cubes P_cells hdisj10]
  exact hmain hLL₀ h80w hqL h2q hwq hL_kc hac_lo hac_hi hη' K hχ_sea hplanes hϑ₁
    pair P_cells z_K hfull hreg_hot

/-- **Summation of regular full-cell excesses over a surface cube `cube q z_Q`**:
combining the `O((1 + A) w^{d - 2})` per-cell bound with `GluePrice.card_activeCells_cube_le`
(`O(A ((q / R) / w)^{d - 1})`) cancels `w^{d - 2} / w^{d - 1} = 1 / w`, giving the Lemma 13.2 /
Lemma 14.2 `(C / w) s₁^{d - 1}` price term (`(C / w) s₁²` in 3D). -/
theorem cubeRegularFullCells_sum_le
    {q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L) (h2q : 2 * q < L)
    {R w A C_cell : ℝ} (hR : 2 ≤ R) (hw : 1 ≤ w) (h6wq : 6 * w * R ≤ (q : ℝ))
    (hC_nn : 0 ≤ C_cell)
    (K : Cells d L R w) {I : Region d L}
    (hplanes : ∀ z : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q z) j).card : ℝ) ≤ A)
    (z_Q : Sites d L)
    (RegCells : Finset (Sites d L))
    (hsub : RegCells ⊆ HotCubes.cubeActiveCells K q I z_Q)
    {f : Sites d L → ℝ}
    (hf : ∀ z_K ∈ RegCells, f z_K ≤ C_cell * (1 + A) * w ^ (d.toNat - 2)) :
    ∑ z_K ∈ RegCells, f z_K ≤
      ((GluePrice.activeCellsConst d * C_cell * A * (1 + A)) / w) *
        ((q : ℝ) / R) ^ (d.toNat - 1) := by
  have hw0 : 0 < w := by linarith
  have hj₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  have hA_nn : 0 ≤ A := (Nat.cast_nonneg _).trans (hplanes 0 hj₀)
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hcard_reg : (RegCells.card : ℝ) ≤
      GluePrice.activeCellsConst d * A * (((q : ℝ) / R) / w) ^ (d.toNat - 1) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (GluePrice.card_activeCells_cube_le hq hqL h2q hR hw h6wq K hplanes z_Q)
  have hw_exp : (((q : ℝ) / R) / w) ^ (d.toNat - 1) * w ^ (d.toNat - 2) =
      ((q : ℝ) / R) ^ (d.toNat - 1) / w := by
    have hw_d1 : w ^ (d.toNat - 1) = w ^ (d.toNat - 2) * w := by
      rw [← pow_succ, show d.toNat - 2 + 1 = d.toNat - 1 by omega]
    rw [div_pow, hw_d1]
    have hwd2_ne : w ^ (d.toNat - 2) ≠ 0 := pow_ne_zero _ hw0.ne'
    field_simp [hw0.ne', hwd2_ne]
  calc ∑ z_K ∈ RegCells, f z_K
      ≤ ∑ _z_K ∈ RegCells, (C_cell * (1 + A) * w ^ (d.toNat - 2)) := Finset.sum_le_sum hf
    _ = (RegCells.card : ℝ) * (C_cell * (1 + A) * w ^ (d.toNat - 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (GluePrice.activeCellsConst d * A * (((q : ℝ) / R) / w) ^ (d.toNat - 1)) *
          (C_cell * (1 + A) * w ^ (d.toNat - 2)) :=
        mul_le_mul_of_nonneg_right hcard_reg (by positivity)
    _ = (GluePrice.activeCellsConst d * C_cell * A * (1 + A)) *
          ((((q : ℝ) / R) / w) ^ (d.toNat - 1) * w ^ (d.toNat - 2)) := by ring
    _ = ((GluePrice.activeCellsConst d * C_cell * A * (1 + A)) / w) *
          ((q : ℝ) / R) ^ (d.toNat - 1) := by
        rw [hw_exp]; ring

end Section14HotRegularFullCell

end WeakExchange.HotRegular
