-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshRow
public import SquareTJ.MeshRates
public import SquareTJ.CrudeGradLongMain
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory WeakExchange CellSurface
open SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin WeakExchange.Flex
open HubbardPlane (T2 ee)
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31
open Classical
open scoped BigOperators

set_option maxHeartbeats 800000 in
/-- The averaged row energy obeys the bound for all meshes. -/
theorem mesh_energy : MeshEnergy := by
  obtain ⟨κ₀,hκ₀,hj⟩ := jump_cost
  let κ := min κ₀ (1 / 8)
  have hk : 0 < κ := lt_min hκ₀ (by norm_num)
  have hk8 : κ ≤ 1/8 := min_le_right _ _
  have hk1 : κ ≤ 1 := by linarith
  obtain ⟨l₀,A,hA,hj⟩ := hj κ hk (min_le_left _ _)
  obtain ⟨B,hB,hb⟩ := step_cost
  obtain ⟨C,hC,hc⟩ := weak_cost
  obtain ⟨D,hD,hd⟩ := edge_cost
  obtain ⟨T,hT,ht⟩ := mark_cost
  obtain ⟨G,hG,hg⟩ := size_cost
  let E := 16 * Crude.twoHoleLocalConst .d2
  have hE : 0 < E := mul_pos (by norm_num) (Crude.twoHoleLocalConst_pos _)
  let F := T / κ^4
  have hF : 0 < F := by unfold F; positivity
  let M := 10 + A + C + D + T
  have hm : 10 ≤ M := by unfold M; linarith
  refine ⟨M,1 + 2*A + 2*B + C + 2*D + E + F + 2*G,1,κ,by linarith,by positivity,
    one_pos,le_rfl,hk,hk1,max l₀ 8,by omega,?_⟩
  intro _ l s L _ hl hls hsL χ hχ f a
  have hl8 : 8 ≤ l := (le_max_right _ _).trans hl
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hsl : (l:ℝ) ≤ s := by nlinarith
  have hML : M * l ≤ L := (mul_le_mul_of_nonneg_left hsl (by linarith : 0 ≤ M)).trans hsL
  have big (Z : ℝ) (hz : Z ≤ M) : Z * l ≤ L :=
    (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)).trans hML
  have h10 : 10 * l ≤ L := by exact_mod_cast big 10 hm
  let P : Fam L := fun Y => cutSector χ f Y
  have hp : ∀ Y, IsHoleFamily Y (P Y) := cutSector_valid χ f
  have j := hj L l P a ((le_max_left _ _).trans hl) (big A (by unfold M; linarith)) hp
  have n := hb L l P a (by omega) (by omega) hp
  have w := hc L l κ P a hl8 (big C (by unfold M; linarith)) hk hk1 hp
  have e := hd L l κ P a (by omega) (big D (by unfold M; linarith)) hk hk8 hp
  have m := ht L l κ P (by omega) (by omega) (big T (by unfold M; linarith)) hk hk1 hp
  have r := hg L l P a (by omega) (by omega) hp
  have k := freeCost_le P a (by omega : 1 ≤ l) (by omega) hp
  let H := kinetic .d2 (thicken .d2 (M * l) (Finset.univ.filter fun x => χ x ≠ 0)) f
  have hH : 0 ≤ H := Crude.kinetic_nonneg ..
  have hu : nearHole l P ≤ E * (l:ℝ)^2 * H :=
    cut_near (by omega) (by omega) (by linarith : 9 ≤ M) χ hχ f
  have m' := m.weaken (G := markCost P l κ) (fun _ _ _ => le_rfl) (add_le_add hu le_rfl)
  have all := row_cover P a s hl8 (by omega) hk hk1 k j n w e m' r
  have hpw : 1 ≤ (l:ℝ) ^ ((1:ℝ)/10) := Real.one_le_rpow hl1 (by norm_num)
  exact all.weaken (fun _ _ _ => le_rfl) (mesh_arith hl1 hsl (kinG_nonneg P) (holeG_nonneg P)
    hH hA.le hB.le hC.le hD.le hE.le hF.le hG.le hpw)

/-- Gradient control in the planar case for both boundary geometries. -/
theorem gradient : GradBound := gradBound_of_longMean (longMean_of_energy mesh_energy)

end SquareTJ.CrudeGrad
