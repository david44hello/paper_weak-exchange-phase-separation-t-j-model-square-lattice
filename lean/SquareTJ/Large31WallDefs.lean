-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStrip
public import SquareTJ.Large31FlipGap
public import SquareTJ.Large31Coarse
import Mathlib

/-!
# Shared cell/line/endpoint definitions for Theorem 3.1 Steps 3, 4, and 8 (`SquareTJ.Large31WallDefs`)

Defines:
- `RegCell`: regular + wall-quiet cell (equivalent to not meeting `wildWall`).
- `badSite`: site within `2 * b` of a flipped spin in its own cell (for free fill).
- `badFlip`: site that is flipped or not `Isolated b` (for `meanM` fill in `FlipGapSum`).
- `GoodLine31` & `goodLines`: lines with transverse margin `2 * b`, wall-strip margin `6 * b + 4`
  (free of `badSite`, covered by `WallQuiet (8 * b + 4)`), and at most `ϑ₀ * l` bad sites.
- `gl31`, `gr31`, `n31`: cell endpoint averages (from filled free amplitude) and cell uncertainty average.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Flex
open HubbardDoping.Spin HubbardPlane
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open scoped BigOperators Classical

section Defs

variable [Mesh] {L : ℕ} [NeZero L]

/-- A cell `I` is regular and wall-quiet of strip width `r`: no background hole in `I`,
at most `κ² l²` flipped spins in `I`, and at most `κ l` flipped spins within `r` of any wall of `I`. -/
def RegCell (r l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (κ : ℝ) (I : T2 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧ WallQuiet r l v ω κ I

/-- Bad site for the free filled function: within `2 * b` of a flipped site in the SAME cell.
Depends only on the flip sets `fun J => (ω J).2`. -/
def badSiteB (b l : ℕ) (v : T2 L) (B : T2 L → Finset (T2 L)) (x : T2 L) : Prop :=
  ∃ y, cellIdx l v y = cellIdx l v x ∧ y ∈ B (cellIdx l v y) ∧ Near (2 * b) y x

/-- `badSite` evaluated on a label `ω`. -/
def badSite (b l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L) : Prop :=
  badSiteB b l v (fun J => (ω J).2) x

/-- Bad site for the `meanM` filled function (Step 4): either flipped or not `Isolated b`.
Depends only on `(Y, fun J => (ω J).2)`. -/
def badFlipB (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (B : T2 L → Finset (T2 L)) (x : T2 L) : Prop :=
  x ∈ B (cellIdx l v x) ∨
    ¬(∀ z : T2 L, Near (2 * b) x z →
      cellIdx l v z = cellIdx l v x ∧ z ∉ Y ∧ (z ≠ x → z ∉ B (cellIdx l v z)))

/-- `badFlip` evaluated on a label `ω`. -/
def badFlip (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (x : T2 L) : Prop :=
  badFlipB b l v Y (fun J => (ω J).2) x

omit [NeZero L] in
lemma flipped_imp_badSite (b l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L)
    (h : Flipped l v ω x) : badSite b l v ω x :=
  ⟨x, rfl, h, ⟨0, fun _ => by simp, by funext j; simp⟩⟩

omit [NeZero L] in
lemma not_badFlip_imp_isolated (b l : ℕ) (_hb : 1 ≤ b) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (x : T2 L) (h : ¬badFlip b l v Y ω x) :
    Isolated b l v Y ω x ∧ ¬Flipped l v ω x := by
  unfold badFlip badFlipB at h
  push Not at h
  exact ⟨h.2, h.1⟩

omit [NeZero L] in
lemma isolated_imp_isolated1 (b l : ℕ) (hb : 1 ≤ b) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (x : T2 L) (h : Isolated b l v Y ω x) :
    Isolated 1 l v Y ω x := by
  intro z ⟨u, hu, hzu⟩
  exact h z ⟨u, fun j => (hu j).trans (by exact_mod_cast (show 2 * 1 ≤ 2 * b by omega)), hzu⟩

/-- Transverse margin: the line `s` stays distance `> 2 * b` from the transverse walls of its cell. -/
def transGood (b l : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L) : Prop :=
  2 * b < cellPos l v (1 - a) s ∧ cellPos l v (1 - a) s + 2 * b + 1 < lenS l v (1 - a) s

/-- Wall-strip margin: no site in the `r`-strip of either `a`-wall along line `s` is `badSite b`. -/
def wallFree (r b l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (s : T2 L) : Prop :=
  ∀ p < lenS l v a s, (p < r ∨ lenS l v a s ≤ p + r) → ¬badSite b l v ω (Ln.stp a s p)

/-- A good line of cell `I` in direction `a` (for both Step 3 and Step 4). -/
def GoodLine31 (b l K : ℕ) (ϑ₀ : ℝ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (s : T2 L) : Prop :=
  transGood b l v a s ∧
  wallFree (6 * b + 4) b l v ω a s ∧
  ((lineBad l v a K (badSite b l v ω) s).card : ℝ) ≤ ϑ₀ * (l : ℝ) ∧
  4 * (lineBad l v a K (badSite b l v ω) s).card ≤ 2 ^ (K - 1)

/-- The set of good lines in cell `I` along direction `a`. -/
def goodLines (b l K : ℕ) (ϑ₀ : ℝ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (I : T2 L) :
    Finset (T2 L) :=
  (cross l v I a).filter fun s => GoodLine31 b l K ϑ₀ v ω a s

/-- Filled free amplitude along line `s` at position `p`. -/
def uFill31 (b l K : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (s : T2 L) (p : ℕ) : ℂ :=
  Fill.fill (lineBad l v a K (badSite b l v ω) s) K
    (fun q => amplAt l v Y g ω (onLine l v a s q)) p

/-- Left endpoint average `gl31` for `coarse_line_bound`. -/
def gl31 (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (I : T2 L) : ℂ :=
  if RegCell (8 * b + 4) l v Y ω κ I ∧ (goodLines b l K ϑ₀ v ω a I).Nonempty then
    (∑ s ∈ goodLines b l K ϑ₀ v ω a I, uFill31 b l K v Y g ω a s 0) /
      ((goodLines b l K ϑ₀ v ω a I).card : ℂ)
  else 0

/-- Right endpoint average `gr31` for `coarse_line_bound`. -/
def gr31 (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (I : T2 L) : ℂ :=
  if RegCell (8 * b + 4) l v Y ω κ I ∧ (goodLines b l K ϑ₀ v ω a I).Nonempty then
    (∑ s ∈ goodLines b l K ϑ₀ v ω a I, uFill31 b l K v Y g ω a s (lenS l v a s - 1)) /
      ((goodLines b l K ϑ₀ v ω a I).card : ℂ)
  else 0

/-- Cell uncertainty average `n31` for `coarse_line_bound`: mean of `nAmp I x` over unflipped sites
of cell `I` when `I` is `RegCell (8 * b + 4)`, and `0` otherwise. -/
def n31 (b l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (I : T2 L) : ℂ :=
  if RegCell (8 * b + 4) l v Y ω κ I then
    (∑ x ∈ fullCell l v I \ (ω I).2, nAmp l v Y g ω I x) /
      ((fullCell l v I \ (ω I).2).card : ℂ)
  else 0

/-- Cell mean `A_I` of `amplAt` over unflipped sites of cell `I`. -/
def cellAvg31 (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (I : T2 L) : ℂ :=
  (∑ x ∈ fullCell l v I \ (ω I).2, amplAt l v Y g ω x) /
    ((fullCell l v I \ (ω I).2).card : ℂ)

lemma regCell_of_not_mem_wildWall {r l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {κ : ℝ} {I : T2 L}
    (hW : ∀ z ∈ wildWall r l v Y ω κ, cellIdx l v z ≠ I)
    (hne : (fullCell l v I).Nonempty) :
    RegCell r l v Y ω κ I := by
  obtain ⟨x, hx⟩ := hne
  have hcx : cellIdx l v x = I := (Finset.mem_filter.mp hx).2
  have hxnot : x ∉ wildWall r l v Y ω κ := fun hm => hW x hm hcx
  have hq := quiet_of_not_mem l v Y ω κ hxnot
  rw [hcx] at hq
  refine ⟨fun z hz hcz => hW z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hz⟩) hcz,
    hq.2.1, hq.2.2⟩

lemma regCell_of_weakWall_wildWall {r l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L)
    {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {κ : ℝ} {I I' : T2 L}
    (hI : ValidCell l I) (hI' : ValidCell l I')
    (hw : WeakWall κ l v (wildWall r l v Y ω κ) (noFlip ω) I I') :
    RegCell r l v Y ω κ I ∧ RegCell r l v Y ω κ I' ∧ cellAngle ω I I' ≤ κ ^ 2 := by
  have hne : ∀ J, ValidCell l J → (fullCell l v J).Nonempty := by
    intro J hJ
    let c : T2 L := fun j => (leftEnd l L j.val (J j).val : ZMod L) + v j
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ValidCell.cellIdx_eq_iff l hl v c J hJ).mpr ?_⟩⟩
    intro j
    have hb := Mesh.bound l L j.val (J j).val hl hL
    have he := Mesh.end_le l L j.val (J j).val (hJ j)
    dsimp only [c]
    rw [add_sub_cancel_right, ZMod.val_natCast_of_lt (by omega)]
    omega
  exact ⟨regCell_of_not_mem_wildWall (fun z hz => (hw.1 z hz).1) (hne I hI),
    regCell_of_not_mem_wildWall (fun z hz => (hw.1 z hz).2) (hne I' hI'), hw.2.2.2⟩

end Defs

end SquareTJ.Large31
