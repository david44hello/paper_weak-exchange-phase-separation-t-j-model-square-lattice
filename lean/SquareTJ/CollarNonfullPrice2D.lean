-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarCellCoverage2D
public import SquareTJ.CollarEmptyBand2D
public import SquareTJ.CollarSparseKeep2D
public import WeakExchange.PatchControl
import Mathlib

/-! # Bad and empty cells after addition of the sea price -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open scoped BigOperators Classical

open HubbardTexture (sq2)
variable {L q kc : ℕ} {μ ς ζ : ℝ} [NeZero L] {R w η : ℝ} {I O H : Region .d2 L}

def sparseFactor : ℝ := 1 + EmptyBand.seaFactor
def badFactor (w ς ζ : ℝ) := hotSimpleConst .d2 ς ζ 16 + EmptyBand.seaFactor * w^1

lemma sparseFactor_pos : 0 < sparseFactor :=
  add_pos zero_lt_one EmptyBand.seaFactor_pos

lemma badFactor_nonneg {w : ℝ} (hw : 0 ≤ w) (ς ζ : ℝ) : 0 ≤ badFactor w ς ζ :=
  add_nonneg (hotSimpleConst_nonneg ..) (mul_nonneg EmptyBand.seaFactor_pos.le (pow_nonneg hw 1))

variable (K : Cells .d2 L R w) (z : Sites .d2 L) (p : Pair .d2 L) {u : Spinor}

/-- Use the volume price on an empty cell, or the single bad-cell
coefficient for both the trace and the sea on any other non-full cell. -/
theorem nonfull_price (hsc : SpinScales .d2 L R w ς ζ η kc) (hrζ : 2/ζ ≤ R)
    (hμ : 0 ≤ μ) (hη : η ≤ (hotSimpleConst .d2 ς ζ 16)⁻¹) (hi : I.Nonempty)
    (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hp : ∀ x : Sites .d2 L, ∀ j, ((planes .d2 I (cube q x) j).card:ℝ) ≤ 10)
    {N : Region .d2 L} (hN : K.box z ⊆ N) (S₀ : Region .d2 L) (hu : sq2 u = 1)
    (hf : ¬p.full R η (K.large z)) :
    cellPrice K μ ς ζ kc I N S₀ p u z ≤
      sparseFactor*emptyCell K η p z + badFactor w ς ζ*badCell K η p z := by
  have hsea := EmptyBand.localSea_collar_le K z hsc.hR hsc.hw h2q hq hp
    (kernel ς kc I) p hi hN hu
  have h := SparseKeep.cellPrice_le_of_nonfull hi hsc hrζ hμ hη K z N S₀ p u hf
  change _ ≤ hotSimpleConst .d2 ς ζ 16 * badCell K η p z + emptyCell K η p z +
    localSea K I N u (collarTexDir I (kernel ς kc I) p u) z at h
  refine h.trans ?_
  unfold sparseFactor badFactor
  by_cases he : p.empty R η (K.large z)
  · have hb : ¬p.bad R η (K.large z) := fun hbad => hbad.2 he
    simp only [badCell,emptyCell,ite_eq_right hb,ite_eq_left he,mul_zero,add_zero,zero_add]
    linarith only [hsea]
  · have hb : p.bad R η (K.large z) := ⟨hf,he⟩
    simp only [badCell,emptyCell,ite_eq_right he,ite_eq_left hb,mul_zero,add_zero,zero_add]
    have ht := mul_nonneg (mul_nonneg EmptyBand.seaFactor_pos.le (pow_nonneg (by linarith [hsc.hw] : 0 ≤ w) 1))
      (NearSurface.localTrace_nonneg p (K.large z))
    linarith only [hsea,ht]

lemma nonfull_inside (q : ℕ) (H : Region .d2 L) (hz : z ∈ activeBoxes K I)
    (hf : ¬p.full R η (K.large z)) :
    K.box z ⊆ hotNonFullRegion K q I (PatchSlow.fullNonfullRegion K η I p) H := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hf⟩,hx⟩)

end SquareTJ.Collar2D.TruncatedPair
