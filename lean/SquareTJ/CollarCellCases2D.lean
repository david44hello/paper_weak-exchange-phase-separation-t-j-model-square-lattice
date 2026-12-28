-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarCellAllowance2D
public import SquareTJ.CollarExceptionMapRegular2D
import Mathlib

/-! # Every active cell fits its allowance -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair WeakExchange.TruncatedPair.FullKeep
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

open ExceptionMap
open HubbardTexture (sq2)
variable {L q kc : ℕ} {μ ς ζ : ℝ} [NeZero L] {R w η : ℝ} {I O H : Region .d2 L}

private lemma in_boxes (K : Cells .d2 L R w) {z : Sites .d2 L} (hz : z ∈ K.origins)
    {Y : Region .d2 L} (hy : Y ⊆ K.origins) {x : Sites .d2 L} (hx : x ∈ K.box z)
    (hx' : x ∈ Y.biUnion K.box) : K.box z ⊆ Y.biUnion K.box := by
  obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hx'
  have he : z = a := by
    by_contra h
    exact Finset.disjoint_left.mp (cells_box_pairwiseDisjoint K hz (hy ha) h) hx hxa
  subst a
  exact fun y h => Finset.mem_biUnion.mpr ⟨z,ha,h⟩

lemma inside_or_disjoint (K : Cells .d2 L R w) {z : Sites .d2 L} (hz : z ∈ activeBoxes K I)
    (η : ℝ) (q : ℕ) (H : Region .d2 L) (p : Pair .d2 L) :
    let N := collarRegion K η q I H p
    K.box z ⊆ N ∨ Disjoint (K.box z) N := by
  intro N
  by_cases h : Disjoint (K.box z) N
  · exact Or.inr h
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h
  have hz' := (Finset.mem_filter.mp hz).1
  left
  rcases Finset.mem_union.mp hx' with h₁|h₂
  · have hs : PatchSlow.fullNonfullCells K η I p ⊆ K.origins :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    exact (in_boxes K hz' hs hx h₁).trans Finset.subset_union_left
  · have hs : hotForcedCells K q I H ⊆ K.origins :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    exact (in_boxes K hz' hs hx h₂).trans Finset.subset_union_right

theorem cell_field (K : Cells .d2 L R w) (hsc : SpinScales .d2 L R w ς ζ η kc)
    (hz : ζ ≤ 1/200) (I H : Region .d2 L) (q : ℕ) (p : Pair .d2 L) (u : Spinor)
    (z : Sites .d2 L) :
    ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d2.toNat,
      FieldControl R w I (collarRegion K η q I H p) (collarTexDir I (kernel ς kc I) p u) x a := by
  have hs := PatchSlow.spinNonfullRegion_subset_fullNonfullRegion
    (zero_lt_one.trans_le hsc.hR).le K η I p
  intro x hx a
  exact PatchSlow.field_control hsc K u (hs.trans Finset.subset_union_left) hz
    (Finset.mem_inter.mp (farBox_subset K I ζ z hx)).2 a

set_option maxHeartbeats 1200000 in
theorem cell_le_allowance (K : Cells .d2 L R w)
    (hsc : SpinScales .d2 L R w ς ζ η kc) (hz : ζ ≤ 1/200) (hzw : ζ*w ≤ 1/100)
    (hrζ : 2/ζ ≤ R) (hμ : 0 ≤ μ) (hη : η ≤ (hotSimpleConst .d2 ς ζ 16)⁻¹)
    (hb : FullKeep.Bound .d2 L R w ς ζ η μ kc)
    (h2q : 2*q < L) (hq : 1000*w*R ≤ q) (hd : q ∣ L) (hk : K.k ∣ q) (ho : K.offset = 0)
    (hi : I.Nonempty) (hp : ∀ x : Sites .d2 L, ∀ j, ((planes .d2 I (cube q x) j).card:ℝ) ≤ 10)
    (H : Region .d2 L) (p : Pair .d2 L) (i : SpinGrid.Index w)
    {z : Sites .d2 L} (ha : z ∈ activeBoxes K I) :
    let N := collarRegion K η q I H p
    let S₀ := hotBoundary .d2 R q Iᶜ H
    cellPrice K μ ς ζ kc I N S₀ p (SpinGrid.spin w i) z ≤
      allowance K η q I H p (reference K η p) i commonPrice (specialPrice w ς ζ) z := by
  intro N S₀
  have hr := hsc.hR
  have hw := hsc.hw
  have hw1 : 1 ≤ w := by linarith
  have hw0 := zero_lt_one.trans_le hw1
  have hu := SpinGrid.spin_unit w i
  obtain ⟨hne,hft,hcold,hopp⟩ := allowance_bounds K p (reference K η p) i z hw1 I H η ς ζ q
  have hforce : forcedFactor ≤ commonPrice := (le_max_left _ _).trans (le_max_right _ _)
  have hex : EmptyBand.exceptionFactor ≤ commonPrice := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hhot : Whitney.cornerOf q z ∈ H
  · obtain ⟨hne' ,hsub⟩ := nearHot_and_subset_of_hot_corner K hk ho hd ha hhot
    obtain ⟨hN,hzero⟩ := SparseKeepHot.hot_cell_of_subset hi hr K ha hsub μ η ς ζ kc p
    have hsea := EmptyBand.localSea_collar_le K z hr hw h2q hq hp (kernel ς kc I) p hi hN hu
    unfold cellPrice
    rw [show farPrice R μ (retained R w ς kc I N S₀ p) (K.box z ∩ farSites R w ζ I) = 0
      from hzero,zero_add]
    have hle : EmptyBand.seaFactor ≤ commonPrice :=
      le_trans (by unfold sparseFactor; linarith : EmptyBand.seaFactor ≤ sparseFactor)
        ((le_max_right _ _).trans (le_max_left _ _))
    exact hsea.trans ((mul_le_mul_of_nonneg_right hle (pow_nonneg hw0.le 1)).trans (hne hne'))
  obtain ⟨hreg,hbad⟩ := hcold hhot
  by_cases hf : p.full R η (K.large z)
  swap
  · exact (nonfull_price K z p hsc hrζ hμ hη hi h2q hq hp
      (nonfull_inside K z p q H ha hf) S₀ hu hf).trans hbad
  have hdir := cell_field K hsc hz I H q p (SpinGrid.spin w i) z
  have hfar := FullKeep.box_le hb hi K z p hf N S₀
  have hcrude := EmptyBand.crude_price K z hw hsc.hζ hz hrζ hi S₀ p hu hdir hfar
  by_cases hanti : vecNorm (reference K η p z + SpinGrid.dir w i) ≤ 3/w
  · exact hcrude.trans (hopp hanti)
  have hna := lt_of_not_ge hanti
  by_cases hnear : z ∈ nearHotCells K q I H
  · rcases inside_or_disjoint K ha η q H p with hin | hdis
    · exact (forced_price hsc hb hi hin S₀ p hf hu h2q hq hp).trans
        ((mul_le_mul_of_nonneg_right hforce (pow_nonneg hw0.le 1)).trans (hne hnear))
    · have hg := fun x hx => gpWeight_one_of_full K hsc hi hf i hna (x := x) hx
      exact (EmptyBand.exceptional_price K z hw hsc.hζ hz hrζ h2q hq hp hi hdis H p hu
        hdir hg hfar).trans ((mul_le_mul_of_nonneg_right hex (pow_nonneg hw0.le 1)).trans (hne hnear))
  by_cases ht : Touches K N z
  · have ht' : z ∈ farTouching K η q I H p :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ha,hf,ht⟩,hnear⟩
    exact hcrude.trans ((le_max_right _ _).trans (hft ht'))
  have hfar' : z ∈ farHotCells K q I H :=
    Finset.mem_filter.mpr ⟨ha,fun h => hnear (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  exact (regular_price K z hr hw hsc.hζ hz hzw hrζ h2q hq hp S₀ p hu hdir
    (regularBond_of_not_touches K hsc hi hf i hna ht) (FullKeep.far_le hb hsc hi hfar' hf N)).trans hreg

end SquareTJ.Collar2D.TruncatedPair
