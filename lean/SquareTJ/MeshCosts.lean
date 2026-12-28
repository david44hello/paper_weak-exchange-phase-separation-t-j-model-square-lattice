-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshCover
public import SquareTJ.CrudeGradLongCellNoise
public import SquareTJ.CrudeGradLongCellFree
public import SquareTJ.CrudeGradLongCellCut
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
variable {L : ℕ} [NeZero L]
variable [Mesh] {l : ℕ} {κ : ℝ} (F : Fam L) (a : Fin 2)

/-- Packages for the terms in the estimate of one long difference. -/
def dat (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : Ln.Dat L :=
  ⟨l,L,κ,v,Y,ω,a,amplAt l v Y (F Y) ω,nAmp l v Y (F Y) ω⟩

def freeCost (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, if freeBond l v ω a x then
    ‖amplAt l v Y (F Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (F Y) ω x‖ ^ 2 else 0

def jumpCost (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, jumpE κ l v Y (F Y) ω a x

def weakCost (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, weakE κ l v Y (F Y) ω a x

def markCost (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, if Marked L κ l v Y ω x then ‖amplAt l v Y (F Y) ω x‖ ^ 2 else 0

def wallSize (l : ℕ) (e : Bool) (x : T2 L) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  if Calm l v Y ω (wallCell l v a x e) then
    ‖nAmp l v Y (F Y) ω (wallCell l v a x e) x‖ ^ 2 else 0

def wallStep (l : ℕ) (e : Bool) (x : T2 L) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  if Calm l v Y ω (wallCell l v a x e) ∧ freeBond l v ω a x then
    ‖nAmp l v Y (F Y) ω (wallCell l v a x e) (x + ee a) -
      nAmp l v Y (F Y) ω (wallCell l v a x e) x‖ ^ 2 else 0

def edgeStep (l : ℕ) (κ : ℝ) (x : T2 L) (e : Bool) (v : T2 L) (Y : Finset (T2 L))
    (ω : Labels L) : ℝ :=
  if WeakB κ l v Y ω a x then
    ‖nAmp l v Y (F Y) ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
      bondPhase l v ω a x * nAmp l v Y (F Y) ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0

def wallSizeCost (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, ∑ e : Bool, wallSize F a l e x v Y ω

def wallStepCost (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, ∑ e : Bool, wallStep F a l e x v Y ω

def edgeCost (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : Labels L) : ℝ :=
  ∑ x, ∑ e : Bool, edgeStep F a l κ x e v Y ω

omit [Mesh] in
lemma translations (f : T2 L → ℝ) {b : ℝ} (h : ∀ v, f v ≤ b) :
    ∑ v, f v ≤ (L : ℝ)^2 * b := by
  refine (Finset.sum_le_sum fun v _ => h v).trans (le_of_eq ?_)
  simp [ZMod.card]

omit [Mesh] in
lemma kinetic_dir : (∑ Y, ∑ x, sqn (hopVec (F Y) a x)) ≤ kinG F := by
  unfold kinG
  exact Finset.sum_le_sum fun Y _ =>
    Finset.single_le_sum (f := fun j => ∑ x, sqn (hopVec (F Y) j x))
      (fun _ _ => Finset.sum_nonneg fun _ _ => sqnG_nonneg _) (Finset.mem_univ a)

lemma freeCost_le (hl : 1 ≤ l) (hL : 4 ≤ L) (hf : ∀ Y, IsHoleFamily Y (F Y)) :
    Covers (freeCost F a l) (kinG F) := by
  let Z (x : T2 L) : RowFn L := fun v Y ω => if freeBond l v ω a x then
    ‖amplAt l v Y (F Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (F Y) ω x‖ ^ 2 else 0
  have hp (x v : T2 L) (Y : Finset (T2 L)) := Flex.free_bond l hl hL v Y (F Y) (hf Y) a x
  refine Covers.sum Z (fun x v Y => (hp x v Y).1) (translations _ fun v => ?_)
  refine le_trans ?_ (kinetic_dir F a)
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => (hp x v Y).2.trans ?_
  split_ifs
  · exact le_rfl
  · exact sqnG_nonneg _

lemma mark_event (hl : 1 ≤ l) (hL : 2*l < L) (v : T2 L) (Y : Finset (T2 L)) (x : T2 L) :
    MeasurableSet {ω : Labels L | Marked L κ l v Y ω x} := by
  have hd (j : Fin 2) (z : T2 L) :
      MeasurableSet {ω : Labels L | DropB κ l v Y ω j z} :=
    (Flex.measurable_freeBond l v j z).compl.inter (measurable_weakB κ l v Y j z).compl
  have he : {ω : Labels L | Marked L κ l v Y ω x} =
      {ω : Labels L | ¬Flipped l v ω x} ∩
        ⋃ j : Fin 2, ({ω : Labels L | DropB κ l v Y ω j x} ∪
          {ω : Labels L | DropB κ l v Y ω j (x - ee j)}) := by
    ext ω
    simp [Large31.Marked, not_isolated hl hL v Y ω]
  rw [he]
  exact (Large31.measurable_flipped l v x).inter
    (MeasurableSet.iUnion fun j => (hd j x).union (hd j (x - ee j)))

end SquareTJ.CrudeGrad
