-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStrip
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v
open Mean

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "CS" => Body.cellSites (cellIdx (d := 2) l v)

variable (r : ℕ) (x : T2 L) (g : T2 L → Cfg (T2 L) → ℂ)

/-- A cell near the hole with a small enough flip count for the singlet
estimate, but too many flips near walls. -/
def excessStrip : Prop :=
  ∃ J ∈ nearCells l (cellIdx (d := 2) l v) x,
    l^2-1 ≤ (CS (insert x Y) J).card ∧
    4 * (ω J).2.card ≤ (CS (insert x Y) J).card ∧
    ¬WallQuiet r l v ω κ J

lemma spins_enough (hl : 1 ≤ l) (hL : l ≤ L) {J : T2 L} (hJ : J ∈ nearCells l (cellIdx (d := 2) l v) x)
    (hem : ∀ z ∈ Y, CI z ≠ J) : l^2-1 ≤ (CS (insert x Y) J).card := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hJ
  have hcard := (Flex.card_fullCell l hl hL v u).1
  refine (Nat.sub_le_sub_right hcard 1).trans
    ((Finset.pred_card_le_card_erase (s := fullCell l v (CI u)) (a := x)).trans ?_)
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨hx,hz⟩ := Finset.mem_erase.mp hz
  have he := (Finset.mem_filter.mp hz).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,fun hh =>
    (Finset.mem_insert.mp hh).elim hx (fun hy => hem z hy he)⟩

lemma near_weak_noFlip (hl : 3 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (hn : ¬excessStrip l v Y ω κ r x) {i j : T2 L}
    (hi : i ∈ nearCells l (cellIdx (d := 2) l v) x) (hj : j ∈ nearCells l (cellIdx (d := 2) l v) x)
    (hw : Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y ω i j) :
    WeakWall κ l v (wildWall r l v Y ω κ) (noFlip ω) i j := by
  have hf (m : T2 L) (hm : m ∈ nearCells l (cellIdx (d := 2) l v) x)
      (hem : ∀ z ∈ Y, CI z ≠ m) (hb : ((ω m).2.card:ℝ) ≤ κ^2*(l:ℝ)^2)
      (z : T2 L) (hz : z ∈ wildWall r l v Y ω κ) : CI z ≠ m := by
    intro he
    rcases (Finset.mem_filter.mp hz).2 with ht|ht|ht
    · exact hem z ht he
    · rw [he] at ht; exact (not_lt.mpr hb) ht
    · rw [he] at ht
      have hc := spins_enough l v Y x (by omega) hL hm hem
      exact hn ⟨m,hm,hc,small_count hl hk hk1 hc hb,ht⟩
  refine ⟨fun z hz => ⟨hf i hi (fun w h => (hw.1 w h).1) hw.2.1 z hz,
    hf j hj (fun w h => (hw.1 w h).2) hw.2.2.1 z hz⟩,?_,?_,hw.2.2.2⟩ <;>
    simp only [noFlip, Finset.card_empty, Nat.cast_zero] <;> positivity

lemma strip_drop (hl : 3 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    {y : T2 L} {a : Fin 2} (hd : DropB κ l v (wildWall r l v Y ω κ) (noFlip ω) a y)
    (hz : CI x = CI y ∨ CI x = CI (y+ee a)) :
    badArea l v Y ω κ x ∨ excessStrip l v Y ω κ r x := by
  by_contra! h
  have hc : CI y ≠ CI (y+ee a) := fun he => hd.1 ⟨he,Finset.notMem_empty _,Finset.notMem_empty _⟩
  refine hd.2 ⟨hc,Finset.notMem_empty _,Finset.notMem_empty _,
    near_weak_noFlip l v Y ω κ r x hl hL hk hk1 h.2 ?_ ?_ ?_⟩
  all_goals
    have ht := CrudeGrad.step_dist a y
    have ht' : torusMaxDist (d := 2) (y+ee a) y ≤ 1 :=
      (Wall.torusMaxDist_comm (d := .d2) _ _).le.trans ht
    have hh := (shape_mesh (by omega : 1 ≤ l) hL v).diam
  · refine Finset.mem_image_of_mem _ (mem_boxAt.mpr ?_)
    rcases hz with hz|hz
    · exact (hh x y hz.symm).trans (by omega)
    · exact (CellSurface.torusMaxDist_triangle' x (y+ee a) y).trans (Nat.add_le_add (hh _ _ hz.symm) ht')
  · refine Finset.mem_image_of_mem _ (mem_boxAt.mpr ?_)
    rcases hz with hz|hz
    · exact (CellSurface.torusMaxDist_triangle' x y (y+ee a)).trans (Nat.add_le_add (hh _ _ hz.symm) ht)
    · exact (hh x _ hz.symm).trans (by omega)
  · rcases hz with hz|hz
    · exact Classical.byContradiction fun hn => h.1 ⟨y,y+ee a,hh x y hz.symm,ht,hn⟩
    · apply pair_reverse l v Y ω κ (x := y+ee a) (y := y)
      exact Classical.byContradiction fun hn => h.1 ⟨y+ee a,y,hh x _ hz.symm,ht',hn⟩

theorem marked_strip (hl : 3 ≤ l) (hL : l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    {y : T2 L} (hd : Marked 1 κ l v (wildWall r l v Y ω κ) (noFlip ω) y)
    (he : CI x = CI y) : badArea l v Y ω κ x ∨ excessStrip l v Y ω κ r x := by
  obtain ⟨_,a,h|h⟩ := hd
  · exact strip_drop l v Y ω κ r x hl hL hk hk1 h.1 (.inl he)
  · exact strip_drop l v Y ω κ r x hl hL hk hk1 h.1 (.inr (by rwa [sub_add_cancel]))

end SquareTJ.Large31
