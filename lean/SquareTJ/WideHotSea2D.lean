-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideHotWave2D
public import SquareTJ.WideFull2D
import Mathlib

/-!
# Sea and exchange energy of the hot trial state (`SquareTJ.WideHotSea2D`)

Averages of the sea price and of the exchange energy of the free cells, for a collar whose
non-full regions may contain additional cells.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Hot

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops mass_eq pair_eq)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label ip Cfg)
open HubbardTexture (sq2)
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesWideHotSea2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {L : ℕ} [NeZero L] {R w ς ζ τ η μ : ℝ} {kc : ℕ} {I J : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

/-- The collar whose non-full regions are measured by the readings of both sides. -/
def collar (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') {u : Spinor} (hu : sq2 u = 1)
    (gap : Wide R (2 * w) I J) : WideCollarData R w ς ζ kc s r where
  hR := A.hR
  hw := by linarith [A.hw]
  hς := A.hς
  small := A.small
  divides := A.divides
  gap := gap
  u := u
  hu := hu
  N := s.nonfull K η
  N' := r.nonfull K' η
  hN := s.mNonfull K η
  hN' := r.mNonfull K' η

/-- Forcing additional non-full cells only shrinks the set on which the direction is controlled. -/
lemma variation (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w)
    (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') {u : Spinor} (hu : sq2 u = 1)
    (hg : Wide R (2 * w) I J) (hwR : 64 ≤ w * R) (q : ℕ) (H : Region .d2 L)
    (F F' : Finset (Region .d2 L)) (ω : ReadPair I J τ P P' ι ι') :
    ((forced (collar A K K' s r hu hg) K q H).profileFor F F').smallVariation ω := by
  refine (forced (collar A K K' s r hu hg) K q H).patch_variation F F' A.hw hwR ω ?_
    (wide_slow_on_2d r A K' ω.2)
  intro x y hx
  exact wide_slow_on_2d s A K ω.1 x y (fun h => hx (Finset.mem_union_left _ h))

set_option maxHeartbeats 1600000 in
/-- Integrability of the one-sided prices and the averaged sea and volume terms. -/
theorem sea_average (C : WideCollarData R w ς ζ kc s r) {F F' : Finset (Region .d2 L)} {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l + 2 ≤ L)
    (hb : Boxes l F) (hb' : Boxes l F')
    (hF : (F : Set (Region .d2 L)).PairwiseDisjoint id)
    (hF' : (F' : Set (Region .d2 L)).PairwiseDisjoint id) (hτ : 0 < τ)
    (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave) (hμ : 0 ≤ μ) (hRL : R ≤ L)
    (hwR : 64 ≤ w * R) (hwL : w * R ≤ 32 * L) (sep : Separated R w I J)
    (hv : ∀ ω, (C.profileFor F F').smallVariation ω) :
    let ν := readMeasure I τ P ι
    let ρ := readMeasure J τ P' ι'
    let G := glue C F F' μ
    Integrable (sideWidePrice (WideCollarData.right C) I J R w ς ζ μ kc) ρ ∧
    Integrable (G.seaPrice μ) (ν.prod ρ) ∧
    Integrable (sideWideExtra s R w ς ζ μ (freeRate .d2 l) C.u C.N F) ν ∧
    Integrable (sideWideExtra r R w ς ζ μ (freeRate .d2 l) C.u C.N' F') ρ ∧
    (∀ ω, freeRate .d2 l * (G.free ω).card ≤
      freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) ∧
    (∫ ω, G.seaPrice μ ω ∂ν.prod ρ) +
        (exchangeDensity 2 * (layer I J).card -
          freeRate .d2 l * (∫ ω, G.freeCount ω ∂ν.prod ρ)) / R ^ 2 ≤
      (∫ ω, sideWideExtra s R w ς ζ μ (freeRate .d2 l) C.u C.N F ω ∂ν) +
      (∫ ω, sideWideExtra r R w ς ζ μ (freeRate .d2 l) C.u C.N' F' ω ∂ρ) +
      bulkError R μ I J := by
  intro ν ρ G
  have := readMeasure_sigma I τ P ι
  have := readMeasure_sigma J τ P' ι'
  let A := C.profileFor F F'
  have hfree : ∀ ω, freeRate .d2 l * (A.free ω).card ≤
      freeRegionSinglets (A.free ω) (A.free ω) (A.state ω) := fun ω =>
    freeBands_lower hl hL s.nonempty r.nonempty C.gap hb hb' hF hF'
      (C.N ω.1) (C.N' ω.2)
  obtain ⟨_, hpr, hpsea, _⟩ :=
    (A.assemble μ).surface_comparison hτ (by omega) h₁ h₂ μ (freeRate .d2 l) hfree
  have hw0 : 0 < w := zero_lt_one.trans_le C.hw
  have hk := sideWideExtra_integrable s R w ς ζ μ (freeRate .d2 l) C.u C.N C.hN F hτ hw0 C.hu
  have hk' := sideWideExtra_integrable r R w ς ζ μ (freeRate .d2 l) C.u C.N' C.hN' F' hτ hw0 C.hu
  -- Integrability of `seaCost`:
  let seaCost (ω : ReadPair I J τ P P' ι ι') : ℝ := s.mass ω.1 * r.mass ω.2 * A.price μ ω
  have hseaCost_int : Integrable seaCost (ν.prod ρ) := by
    have hc : IsCompact (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 : Set (SeaFields .d2 L)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hf := fieldPrice_continuous R w μ I J
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    have hm_fields : Measurable fun ω => (A.mask ω, A.direction ω) :=
      (measurable_pi_iff.mpr A.mask_meas).prodMk (measurable_pi_iff.mpr fun x =>
        measurable_pi_iff.mpr fun a => (continuous_blochVec_apply a).measurable.comp (C.mJoined x))
    have hmem : ∀ ω, (A.mask ω, A.direction ω) ∈
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 : Set (SeaFields .d2 L)) := fun ω => by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro x
        change ‖A.mask ω x‖ ≤ 1
        rw [C.mask_eq]
        obtain ⟨h0, h1⟩ := GluePrice.seaWeightTwo_mem_Icc R w (blochVec C.u) I (C.N ω.1)
          (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
        rwa [Real.norm_of_nonneg h0]
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro x
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        change ‖blochVec (C.joined ω x) i‖ ≤ 1
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
        exact (Finset.single_le_sum (f := fun a => (blochVec (C.joined ω x) a) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (spin_dir_unit (C.joined_unit ω x))
    have hi_sc := ((s.normal hτ).1.mul_prod (r.normal hτ).1).bdd_mul
      (hf.measurable.comp hm_fields).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => hM _ (hmem ω))
    exact hi_sc.congr (ae_of_all _ fun ω => mul_comm _ _)
  have hsea_le : (∫ ω, (A.assemble μ).seaPrice μ ω ∂ν.prod ρ) ≤ (∫ ω, seaCost ω ∂ν.prod ρ) :=
    integral_mono_ae hpsea hseaCost_int
      (Filter.Eventually.of_forall fun ω => A.sea_price hμ hRL hwR hwL ω (hv ω))
  -- Split `seaCost` + free exchange into the two one-sided `sideWideExtra` integrals + `bulkError`:
  have hspatial_pt : ∀ ω, A.price μ ω +
      (exchangeDensity 2 * (layer I J).card - freeRate .d2 l * (A.free ω).card) / R ^ 2 ≤
      spatialTerm R w μ (freeRate .d2 l) C.u I (C.N ω.1) F (sideWideDir s ς ζ R ω.1) +
      spatialTerm R w μ (freeRate .d2 l) C.u J (C.N' ω.2) F' (sideWideDir r ς ζ R ω.2) +
      bulkError R μ I J := fun ω => by
    have hmask_le : ∑ x, (A.mask ω x) ^ 2 ≤ (layer I J).card := by
      have hsub : ∑ x ∈ layer I J, (A.mask ω x) ^ 2 = ∑ x, (A.mask ω x) ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [A.mask_off ω hx]; norm_num
      rw [← hsub]
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
      rw [C.mask_eq]
      obtain ⟨h0, h1⟩ := GluePrice.seaWeightTwo_mem_Icc R w (blochVec C.u) I (C.N ω.1)
        (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
      exact pow_le_one₀ h0 h1
    have hmask_split : ((layer I J).card : ℝ) - ∑ x, (A.mask ω x) ^ 2 ≤
        missing I (GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1)) +
        missing J (GluePrice.seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2)) := by
      have hsub : ∑ x ∈ layer I J, (A.mask ω x) ^ 2 = ∑ x, (A.mask ω x) ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [A.mask_off ω hx]; norm_num
      rw [← hsub]
      have h1 : ((layer I J).card : ℝ) - ∑ x ∈ layer I J, (A.mask ω x) ^ 2 =
          ∑ x ∈ layer I J, (1 - (A.mask ω x) ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hpt : ∀ x ∈ layer I J, 1 - (A.mask ω x) ^ 2 ≤
          (1 - (GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x) ^ 2) +
          (1 - (GluePrice.seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x) ^ 2) := by
        intro x _
        rw [C.mask_eq, GluePrice.seaWeightTwo]
        obtain ⟨h0a, h1a⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x
        obtain ⟨h0b, h1b⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
        nlinarith [sq_nonneg (1 - GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x ^ 2),
          mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h0a h1a (n := 2)))
            (sub_nonneg.mpr (pow_le_one₀ h0b h1b (n := 2)))]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun x _ _ => by
          obtain ⟨h0, h1⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x
          nlinarith)
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => by
          obtain ⟨h0, h1⟩ := GluePrice.seaWeightOne_mem_Icc R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x
          nlinarith)
    have hgrad_split : (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
        jointBond R w I J (A.mask ω) (A.direction ω) x (x + Pi.single a 1)) =
        (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
          sideBond R w C.u I (C.N ω.1) (sideWideDir s ς ζ R ω.1) x (x + Pi.single a 1)) +
        (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
          sideBond R w C.u J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) x (x + Pi.single a 1)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      have heq := split_sea_bond sep C.hR hw0 C.hu (sideWideDir_unit s ς ζ R ω.1)
        (sideWideDir_unit r ς ζ R ω.2) (C.N ω.1) (C.N' ω.2)
        (GluePrice.torusMaxDist_add_single_le_one x a)
      have hm_eq : A.mask ω = GluePrice.seaWeightTwo R w (blochVec C.u) I (C.N ω.1)
          (sideWideDir s ς ζ R ω.1) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2) :=
        funext (C.mask_eq F F' ω)
      have hd_eq : A.direction ω = GluePrice.turnedDirTwo R w C.u I
          (sideWideDir s ς ζ R ω.1) J (sideWideDir r ς ζ R ω.2) :=
        funext (C.direction_eq F F' ω)
      rw [hm_eq, hd_eq]
      exact heq
    have hrcard : ((A.free ω).card : ℝ) =
        (freeBand R w I (C.N ω.1) F).card + ((freeBand R w J (C.N' ω.2) F').card : ℝ) := by
      change ((freeBand R w I (C.N ω.1) F ∪ freeBand R w J (C.N' ω.2) F').card : ℝ) = _
      rw [Finset.card_union_of_disjoint (freeBand_disjoint s.nonempty r.nonempty C.gap), Nat.cast_add]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmask_le (GluePrice.seaBulkDefect_nonneg .d2 L R μ)) (sq_nonneg R)
    have hprice_eq : A.price μ ω =
        ((-exchangeDensity 2 + GluePrice.seaBulkDefect .d2 L R μ) * ∑ x, (A.mask ω x) ^ 2) / R ^ 2 +
        seaCap .d2 μ * (∑ a : Fin Dim.d2.toNat, ∑ x : Sites .d2 L,
          jointBond R w I J (A.mask ω) (A.direction ω) x (x + Pi.single a 1)) / R ^ 2 := rfl
    rw [hprice_eq, hgrad_split, hrcard]
    unfold spatialTerm bulkError
    simp only [Dim.toNat]
    have h1 : (-exchangeDensity 2 + GluePrice.seaBulkDefect .d2 L R μ) * ∑ x, (A.mask ω x) ^ 2 =
        -exchangeDensity 2 * ∑ x, (A.mask ω x) ^ 2 +
        GluePrice.seaBulkDefect .d2 L R μ * ∑ x, (A.mask ω x) ^ 2 := add_mul _ _ _
    rw [h1, add_div]
    have h2 : (exchangeDensity 2 / R ^ 2) * (((layer I J).card : ℝ) - ∑ x, (A.mask ω x) ^ 2) ≤
        (exchangeDensity 2 / R ^ 2) *
          (missing I (GluePrice.seaWeightOne R w (blochVec C.u) I (C.N ω.1) (sideWideDir s ς ζ R ω.1)) +
           missing J (GluePrice.seaWeightOne R w (blochVec C.u) J (C.N' ω.2) (sideWideDir r ς ζ R ω.2))) :=
      mul_le_mul_of_nonneg_left hmask_split (div_nonneg (Sec1.exchangeDensity_pos .d2).le (sq_nonneg R))
    linear_combination hh + h2
  have havg_spatial :
      (∫ ω, seaCost ω ∂ν.prod ρ) +
        (exchangeDensity 2 * (layer I J).card -
          freeRate .d2 l * (∫ ω, (A.assemble μ).freeCount ω ∂ν.prod ρ)) / R ^ 2 ≤
      (∫ ω, sideWideExtra s R w ς ζ μ (freeRate .d2 l) C.u C.N F ω ∂ν) +
      (∫ ω, sideWideExtra r R w ς ζ μ (freeRate .d2 l) C.u C.N' F' ω ∂ρ) +
      bulkError R μ I J := by
    obtain ⟨hi_m, hei_m⟩ := s.normal hτ
    obtain ⟨hj_m, hej_m⟩ := r.normal hτ
    refine average_split hi_m hj_m hei_m hej_m hk hk' hseaCost_int
      ((A.assemble μ).integrable_freeCount hτ) _ _ _ _ fun ω => ?_
    have hpt := mul_le_mul_of_nonneg_left (hspatial_pt ω)
      (mul_nonneg (nsqSide_nonneg (s.f ω.1)) (nsqSide_nonneg (r.f ω.2)))
    change s.mass ω.1 * r.mass ω.2 * A.price μ ω +
      (exchangeDensity 2 * (layer I J).card * (s.mass ω.1 * r.mass ω.2) -
        freeRate .d2 l * (s.mass ω.1 * r.mass ω.2 * (A.free ω).card)) / R ^ 2 ≤
      r.mass ω.2 * (s.mass ω.1 * spatialTerm R w μ (freeRate .d2 l) C.u I (C.N ω.1) F (sideWideDir s ς ζ R ω.1)) +
      s.mass ω.1 * (r.mass ω.2 * spatialTerm R w μ (freeRate .d2 l) C.u J (C.N' ω.2) F' (sideWideDir r ς ζ R ω.2)) +
      bulkError R μ I J * (s.mass ω.1 * r.mass ω.2)
    linear_combination hpt
  refine ⟨hpr, hpsea, hk, hk', hfree, ?_⟩
  exact (add_le_add hsea_le le_rfl).trans havg_spatial

section Exchange

variable {K H : Type} [Fintype H] (G : WideGluing R w ς ζ kc s r K H) (S : Region .d2 L) (σ : Fin 2)

/- The free region follows the forced mask. The argument of JointFreeExchange
applies to the attenuated channel because its mass and its vanishing on
the free sites are both preserved. -/
lemma wave_singlets (ω : ReadPair I J τ P P' ι ι') :
    singlets .d2 (G.free ω) (trial G S σ ω) =
      s.mass ω.1 * r.mass ω.2 * freeRegionSinglets (G.free ω) (G.free ω) (G.state ω) := by
  rw [← mass_eq s R S σ ω.1]
  exact jointWaveFixed_singlets_free G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (sideWideT_contraction s (X := layer I J) Finset.inter_subset_left ς ζ R G.divides ω.1)
    (sideWideT_contraction r (X := layer I J) Finset.inter_subset_right ς ζ R G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun z hz _ => G.norm ω z hz) (Finset.Subset.refl _)

lemma wave_singlets_le (ω : ReadPair I J τ P P' ι ι') :
    singlets .d2 I (trial G S σ ω) + singlets .d2 J (trial G S σ ω) + singlets .d2 (G.free ω) (trial G S σ ω) ≤
      singlets .d2 Finset.univ (trial G S σ ω) := by
  let U : Fin 3 → Region .d2 L := ![I,J,G.free ω]
  have hdis : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) U := by
    have hI : Disjoint I (G.free ω) := (disjoint_left_layer I J).mono_right (G.subset ω)
    have hJ : Disjoint J (G.free ω) := (disjoint_right_layer I J).mono_right (G.subset ω)
    intro i _ j _ hne
    fin_cases i <;> fin_cases j
    all_goals first | exact (hne rfl).elim | exact G.hd | exact G.hd.symm | exact hI | exact hJ | exact hI.symm | exact hJ.symm
  have h := GluePrice.singlets_superadd_disjoint .d2 _ U hdis
    (fun _ _ => Finset.subset_univ _) (trial G S σ ω)
  rw [Fin.sum_univ_three] at h
  exact h

lemma singlets_resolved {κ₀ : Type} [Fintype κ₀]
    {Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ₀}
    (hΞ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ) (Y : Region .d2 L) :
    Integrable (fun ω => singlets .d2 Y (trial G S σ ω)) (Gluing.productMeasure I J τ P P' ι ι') := by
  unfold singlets
  apply Integrable.div_const
  refine integrable_finsetSum _ fun e _ => ?_
  unfold qf
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_inner_real_of_complex hΞ.2.2.2.2.1 a b).const_mul _

theorem singlet_gain {κ₀ : Type} [Fintype κ₀]
    {Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ₀}
    (hΞ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ)
    (hτ : 0 < τ) (b : ℝ)
    (hfree : ∀ ω, b * (G.free ω).card ≤ freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) :
    singlets .d2 I Ξ + singlets .d2 J Ξ + b * (∫ ω, G.freeCount ω ∂Gluing.productMeasure I J τ P P' ι ι') ≤
      singlets .d2 Finset.univ Ξ := by
  have hi := singlets_resolved G S σ hΞ I
  have hj := singlets_resolved G S σ hΞ J
  have hm := (G.integrable_freeCount hτ).const_mul b
  have hij : Integrable (fun ω => singlets .d2 I (trial G S σ ω) + singlets .d2 J (trial G S σ ω))
      (Gluing.productMeasure I J τ P P' ι ι') := hi.add hj
  simp_rw [hΞ.2.2.1]
  rw [← integral_const_mul,← integral_add hi hj,← integral_add hij hm]
  refine integral_mono (hij.add hm) (singlets_resolved G S σ hΞ _) fun ω => ?_
  apply le_trans _ (wave_singlets_le G S σ ω)
  refine add_le_add le_rfl ?_
  rw [wave_singlets G S σ]
  change b * G.freeCount ω ≤ _
  rw [WideGluing.freeCount,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hfree ω) (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))

/-- Exchange comparison for label-dependent free regions. The free volume
is weighted with the norms of the two measured input slices. -/
theorem exchange_bound {κ₀ : Type} [Fintype κ₀]
    {Ξ : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ₀}
    (hΞ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ)
    (hn : nsq Ξ = 1) (hL : 4 ≤ L) (hτ : 0 < τ) (b : ℝ)
    (hfree : ∀ ω, b * (G.free ω).card ≤ freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) :
    GluePrice.exchangeExcess .d2 R Finset.univ Ξ - GluePrice.exchangeExcess .d2 R I Ξ -
      GluePrice.exchangeExcess .d2 R J Ξ ≤
      (exchangeDensity Dim.d2.toNat * (layer I J).card -
       b * (∫ ω, G.freeCount ω ∂Gluing.productMeasure I J τ P P' ι ι') +
       exchangeDensity Dim.d2.toNat / (2 * Dim.d2.toReal) *
        ((boundary .d2 L I).card + ((boundary .d2 L J).card:ℝ))) / R ^ Dim.d2.toNat := by
  have hs := singlet_gain G S σ hΞ hτ b hfree
  have hd := Sec1.dim_toReal_pos .d2
  have hc (Y : Region .d2 L) :
      exchangeDensity Dim.d2.toNat / Dim.d2.toReal * ((bonds .d2 L Y).card / (2 : ℝ)) =
        exchangeDensity Dim.d2.toNat * (Y.card : ℝ) -
          exchangeDensity Dim.d2.toNat / (2 * Dim.d2.toReal) * (boundary .d2 L Y).card := by
    field_simp [hd.ne']
    linarith only [congrArg (exchangeDensity Dim.d2.toNat * ·) (internal_count .d2 hL Y)]
  have hu : boundary .d2 L (Finset.univ : Region .d2 L) = ∅ := by ext e; simp [boundary]
  have hn' : ((Finset.univ : Region .d2 L).card : ℝ) =
      (I.card : ℝ) + J.card + (layer I J).card := by
    have hh : (I ∪ J).card + ((I ∪ J)ᶜ).card = (Finset.univ : Region .d2 L).card :=
      Finset.card_add_card_compl _
    rw [Finset.card_union_of_disjoint G.hd,show (I ∪ J)ᶜ = layer I J from by ext x; simp [layer]] at hh
    exact_mod_cast hh.symm
  unfold GluePrice.exchangeExcess
  simp only [hn,mul_one,hc,hu,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,hn']
  rw [← sub_div,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_trans zero_le_one G.hR) _)
  linarith only [hs]

end Exchange

end SquareTJ.Wide.Hot
