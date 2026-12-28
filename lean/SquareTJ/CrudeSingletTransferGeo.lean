-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
public import SquareTJ.NoReadLaw2D
import Mathlib

/-!
# Transfer, part 2: coordinates of a cell (`SquareTJ.CrudeSinglet`)

`cemb c` embeds `[0, L₁) × [0, L₂)` into the torus with the corner `c`. The cell `partCell P J` is
its image. Bonds, steps, and isolated sites agree.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace SquareTJ.CrudeSinglet

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open SquareTJ.SingletsInside SquareTJ.SingletsMove SquareTJ.SingletsSmallSet
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L L₁ L₂ : ℕ} [NeZero L]

/-- The coordinate `i` of a point of the cell. -/
def crd (x : CellPt L₁ L₂) (i : Fin 2) : ℕ := if i = 0 then x.1.val else x.2.val

/-- The sides. -/
def sideL (L₁ L₂ : ℕ) (i : Fin 2) : ℕ := if i = 0 then L₁ else L₂

omit [NeZero L] in
lemma crd_lt (x : CellPt L₁ L₂) (i : Fin 2) : crd x i < sideL L₁ L₂ i := by
  fin_cases i
  · exact x.1.isLt
  · exact x.2.isLt

lemma crd_ext {x y : CellPt L₁ L₂} (h : ∀ i, crd x i = crd y i) : x = y :=
  Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1))

/-- The point with given coordinates. -/
def ofCrd (n : Fin 2 → ℕ) (h : ∀ i, n i < sideL L₁ L₂ i) : CellPt L₁ L₂ :=
  (⟨n 0, h 0⟩, ⟨n 1, h 1⟩)

lemma crd_ofCrd (n : Fin 2 → ℕ) (h : ∀ i, n i < sideL L₁ L₂ i) (i : Fin 2) :
    crd (ofCrd n h) i = n i := by
  fin_cases i <;> rfl

/-- The embedding, as a function. -/
def cfun (c : Site 2 L) (x : CellPt L₁ L₂) : Site 2 L := fun i => c i + ((crd x i : ℕ) : ZMod L)

lemma natCast_inj_lt {a b : ℕ} (ha : a < L) (hb : b < L) (h : (a : ZMod L) = (b : ZMod L)) :
    a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

lemma cfun_inj (c : Site 2 L) (h : ∀ i, sideL L₁ L₂ i ≤ L) :
    Function.Injective (cfun (L₁ := L₁) (L₂ := L₂) c) := by
  intro x y hxy
  refine crd_ext fun i => ?_
  have h1 := congrFun hxy i
  unfold cfun at h1
  exact natCast_inj_lt ((crd_lt x i).trans_le (h i)) ((crd_lt y i).trans_le (h i))
    (add_left_cancel h1)

/-- The embedding of a cell. -/
def cemb (c : Site 2 L) (h : ∀ i, sideL L₁ L₂ i ≤ L) : CellPt L₁ L₂ ↪ Site 2 L :=
  ⟨cfun c, cfun_inj c h⟩

lemma cellAdj_iff (x y : CellPt L₁ L₂) :
    CellAdj x y ↔ ∃ j : Fin 2, (crd x j + 1 = crd y j ∨ crd y j + 1 = crd x j) ∧
      ∀ i, i ≠ j → crd x i = crd y i := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, h1, fun i hi => by fin_cases i <;> simp_all [crd]⟩
    · exact ⟨1, h2, fun i hi => by fin_cases i <;> simp_all [crd]⟩
  · rintro ⟨j, h1, h2⟩
    fin_cases j
    · exact Or.inl ⟨h1, Fin.ext (h2 1 (by decide))⟩
    · exact Or.inr ⟨Fin.ext (h2 0 (by decide)), h1⟩

lemma cfun_add_single (c : Site 2 L) (x y : CellPt L₁ L₂) (j : Fin 2)
    (h1 : crd x j + 1 = crd y j) (h2 : ∀ i, i ≠ j → crd x i = crd y i) :
    cfun c y = cfun c x + Pi.single j 1 := by
  funext i
  unfold cfun
  by_cases hi : i = j
  · subst hi
    rw [Pi.add_apply, Pi.single_eq_same, ← h1]
    push_cast; ring
  · rw [Pi.add_apply, Pi.single_eq_of_ne hi, h2 i hi, add_zero]

lemma single_of_cfun (c : Site 2 L) (h : ∀ i, sideL L₁ L₂ i < L) (x y : CellPt L₁ L₂) (j : Fin 2)
    (he : cfun c y = cfun c x + Pi.single j 1) :
    crd x j + 1 = crd y j ∧ ∀ i, i ≠ j → crd x i = crd y i := by
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 := congrFun he j
    unfold cfun at h1
    rw [Pi.add_apply, Pi.single_eq_same, add_assoc] at h1
    have h2 : ((crd x j + 1 : ℕ) : ZMod L) = (crd y j : ℕ) := by
      push_cast; exact (add_left_cancel h1).symm
    exact natCast_inj_lt (by have := crd_lt x j; have := h j; omega)
      ((crd_lt y j).trans (h j)) h2
  · have h1 := congrFun he i
    unfold cfun at h1
    rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] at h1
    exact (natCast_inj_lt ((crd_lt y i).trans (h i)) ((crd_lt x i).trans (h i))
      (add_left_cancel h1)).symm

/-- Bonds agree. -/
lemma cfun_adj (c : Site 2 L) (h : ∀ i, sideL L₁ L₂ i < L) (x y : CellPt L₁ L₂) :
    (torusGraph 2 L).Adj (cfun c x) (cfun c y) ↔ CellAdj x y := by
  rw [cellAdj_iff]
  constructor
  · rintro ⟨-, j, hj | hj⟩
    · obtain ⟨h1, h2⟩ := single_of_cfun c h x y j hj
      exact ⟨j, Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := single_of_cfun c h y x j hj
      exact ⟨j, Or.inr h1, fun i hi => (h2 i hi).symm⟩
  · rintro ⟨j, h1, h2⟩
    refine ⟨fun he => ?_, j, ?_⟩
    · have := cfun_inj c (fun i => (h i).le) he
      subst this
      omega
    · rcases h1 with h1 | h1
      · exact Or.inl (cfun_add_single c x y j h1 h2)
      · exact Or.inr (cfun_add_single c y x j h1 fun i hi => (h2 i hi).symm)

lemma crd_up (a : Fin 2) (y : CellPt L₁ L₂) (h : crd y a + 1 < sideL L₁ L₂ a) :
    crd y a + 1 = crd (up a y) a ∧ ∀ i, i ≠ a → crd y i = crd (up a y) i := by
  fin_cases a
  · refine ⟨?_, fun i hi => ?_⟩
    · simp only [crd, sideL, up] at h ⊢
      simp at h ⊢
      omega
    · fin_cases i <;> simp_all [crd, up]
  · refine ⟨?_, fun i hi => ?_⟩
    · simp only [crd, sideL, up] at h ⊢
      simp at h ⊢
      omega
    · fin_cases i <;> simp_all [crd, up]

lemma crd_dn (a : Fin 2) (y : CellPt L₁ L₂) (h : 0 < crd y a) :
    crd (dn a y) a + 1 = crd y a ∧ ∀ i, i ≠ a → crd (dn a y) i = crd y i := by
  fin_cases a
  · refine ⟨?_, fun i hi => ?_⟩
    · simp only [crd, dn] at h ⊢
      simp at h ⊢
      omega
    · fin_cases i <;> simp_all [crd, dn]
  · refine ⟨?_, fun i hi => ?_⟩
    · simp only [crd, dn] at h ⊢
      simp at h ⊢
      omega
    · fin_cases i <;> simp_all [crd, dn]

lemma cfun_up (c : Site 2 L) (a : Fin 2) (y : CellPt L₁ L₂) (h : crd y a + 1 < sideL L₁ L₂ a) :
    cfun c (up a y) = cfun c y + Pi.single a 1 :=
  cfun_add_single c y (up a y) a (crd_up a y h).1 (crd_up a y h).2

lemma cfun_dn (c : Site 2 L) (a : Fin 2) (y : CellPt L₁ L₂) (h : 0 < crd y a) :
    cfun c (dn a y) = cfun c y - Pi.single a 1 :=
  eq_sub_of_add_eq (cfun_add_single c (dn a y) y a (crd_dn a y h).1 (crd_dn a y h).2).symm

lemma Iso_crd {b : ℕ} {B : Finset (CellPt L₁ L₂)} {y : CellPt L₁ L₂} (h : Iso b B y) (i : Fin 2) :
    2 * b ≤ crd y i ∧ crd y i + 2 * b < sideL L₁ L₂ i := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  fin_cases i
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩

/-- Sites of the torus near an isolated site lie in the cell. -/
lemma near_of_iso (c : Site 2 L) (h : ∀ i, sideL L₁ L₂ i < L) {b : ℕ}
    {B : Finset (CellPt L₁ L₂)} {y : CellPt L₁ L₂} (hy : Iso b B y) (z : Site 2 L)
    (hz : torusMaxDist (cfun c y) z ≤ 2 * b) :
    ∃ z' : CellPt L₁ L₂, cfun c z' = z ∧ cellDist y z' ≤ 2 * b := by
  have h1 : ∀ i : Fin 2, ∃ n : ℕ, n < sideL L₁ L₂ i ∧ c i + (n : ZMod L) = z i ∧
      Int.natAbs ((crd y i : ℤ) - n) ≤ 2 * b := by
    intro i
    obtain ⟨hy1, hy2⟩ := Iso_crd hy i
    have hsup : min ((cfun c y i - z i).val) (L - (cfun c y i - z i).val) ≤ 2 * b :=
      (Finset.le_sup (f := fun j : Fin 2 => min ((cfun c y j - z j).val)
        (L - (cfun c y j - z j).val)) (Finset.mem_univ i)).trans hz
    have hdL : (cfun c y i - z i).val < L := ZMod.val_lt _
    have hdz : (((cfun c y i - z i).val : ℕ) : ZMod L) = cfun c y i - z i :=
      ZMod.natCast_zmod_val _
    generalize (cfun c y i - z i).val = d at hsup hdL hdz
    have hzi : z i = cfun c y i - (d : ZMod L) := by rw [hdz]; ring
    rcases min_le_iff.1 hsup with h2 | h2
    · refine ⟨crd y i - d, by omega, ?_, by omega⟩
      rw [hzi, Nat.cast_sub (by omega)]
      unfold cfun
      ring
    · refine ⟨crd y i + (L - d), by omega, ?_, by omega⟩
      rw [hzi]
      push_cast [Nat.cast_sub hdL.le]
      unfold cfun
      rw [ZMod.natCast_self]
      ring
  choose n hn1 hn2 hn3 using h1
  refine ⟨ofCrd n hn1, ?_, ?_⟩
  · funext i
    unfold cfun
    rw [crd_ofCrd]
    exact hn2 i
  · exact max_le (hn3 0) (hn3 1)

/-! ### The cells of the partition -/

variable {p l : ℕ}

/-- The sides of the cell `J`. -/
def cL (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (i : Fin 2) : ℕ :=
  cellLen L p l (P i).1 (J i)

lemma side_cL (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) (i : Fin 2) :
    sideL (cL P J 0) (cL P J 1) i = cL P J i := by
  fin_cases i <;> rfl

lemma cL_size (hp : CellParams L p l) (h3 : 3 ≤ l) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) : CellSize l (cL P J 0) (cL P J 1) := by
  have h : ∀ i : Fin 2, l ≤ cL P J i ∧ cL P J i ≤ 2 * l := fun i => cellLen_bounds hp (P i).1 (J i)
  exact ⟨h3, (h 0).1, (h 0).2, (h 1).1, (h 1).2⟩

lemma side_lt (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) (i : Fin 2) : sideL (cL P J 0) (cL P J 1) i < L := by
  rw [side_cL]
  have h1 := (cellLen_bounds hp (P i).1 (J i)).2
  have h2 := hp.l_pos
  unfold cL
  omega

/-- The embedding of the cell `J`. -/
def pemb (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) : CellPt (cL P J 0) (cL P J 1) ↪ Sites .d2 L :=
  cemb (partCorner P J) fun i => (side_lt hp h100 P J i).le

lemma pemb_apply (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) (x : CellPt (cL P J 0) (cL P J 1)) :
    pemb hp h100 P J x = cfun (partCorner P J) x := rfl

/-- The cell is the image. -/
lemma map_pemb (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) : (Finset.univ.map (pemb hp h100 P J)) = partCell P J := by
  ext z
  rw [mem_partCell_iff]
  constructor
  · intro h
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 h
    intro i
    refine mem_torIco.2 ?_
    have h1 : pemb hp h100 P J x i - endPt L p l (P i) (J i) = ((crd x i : ℕ) : ZMod L) := by
      show endPt L p l (P i) (J i) + _ - _ = _
      rw [add_sub_cancel_left]
    rw [h1, ZMod.val_natCast_of_lt ((crd_lt x i).trans (side_lt hp h100 P J i))]
    exact (crd_lt x i).trans_eq (side_cL P J i)
  · intro h
    have h1 : ∀ i : Fin 2, (z i - endPt L p l (P i) (J i)).val < sideL (cL P J 0) (cL P J 1) i :=
      fun i => by rw [side_cL]; exact mem_torIco.1 (h i)
    refine Finset.mem_map.2 ⟨ofCrd _ h1, Finset.mem_univ _, ?_⟩
    funext i
    refine (congrArg (fun n : ℕ => endPt L p l (P i) (J i) + (n : ZMod L))
      (crd_ofCrd _ h1 i)).trans ?_
    show endPt L p l (P i) (J i) + (((z i - endPt L p l (P i) (J i)).val : ℕ) : ZMod L) = z i
    rw [ZMod.natCast_zmod_val]
    ring

lemma pemb_mem (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) (x : CellPt (cL P J 0) (cL P J 1)) :
    pemb hp h100 P J x ∈ partCell P J := by
  rw [← map_pemb hp h100 P J]
  exact Finset.mem_map_of_mem _ (Finset.mem_univ x)

lemma card_cell (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) : (partCell P J).card = cL P J 0 * cL P J 1 := by
  rw [← map_pemb hp h100 P J, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

lemma pemb_adj (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) (x y : CellPt (cL P J 0) (cL P J 1)) :
    (torusGraph Dim.d2.toNat L).Adj (pemb hp h100 P J x) (pemb hp h100 P J y) ↔ CellAdj x y :=
  cfun_adj _ (side_lt hp h100 P J) x y

/-- A sum over the bonds of a cell. -/
lemma sum_bonds_cell (hp : CellParams L p l) (h100 : 100 * l ≤ L) (P : PartDraw .d2 L p l)
    (J : CellIndex .d2 p) (F : Sites .d2 L → Sites .d2 L → ℝ) :
    ∑ e ∈ bonds .d2 L (partCell P J), F e.1 e.2 =
      ∑ x, ∑ y, if CellAdj x y then F (pemb hp h100 P J x) (pemb hp h100 P J y) else 0 := by
  unfold bonds
  rw [Finset.sum_filter, Finset.sum_product, ← map_pemb hp h100 P J, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact if_congr (pemb_adj hp h100 P J x y) rfl rfl

/-- Isolated sites agree. -/
lemma partIsolated_of_iso [NeZero p] (hp : CellParams L p l) (h100 : 100 * l ≤ L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) {b : ℕ} (Y : Finset (Sites .d2 L))
    (hY : (Y ∩ partCell P J).card = 0) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (B : Finset (CellPt (cL P J 0) (cL P J 1))) (hω : (ω J).2 = B.map (pemb hp h100 P J))
    (y : CellPt (cL P J 0) (cL P J 1)) (hy : Iso b B y) :
    partIsolated b P J Y ω (pemb hp h100 P J y) := by
  intro z hz
  obtain ⟨z', rfl, hz'⟩ := near_of_iso _ (side_lt hp h100 P J) hy z hz
  have hmem : cfun (partCorner P J) z' ∈ partCell P J := pemb_mem hp h100 P J z'
  refine ⟨hmem, fun hzY => ?_, fun hne hB => ?_⟩
  · exact Finset.notMem_empty _ (Finset.card_eq_zero.1 hY ▸ Finset.mem_inter.2 ⟨hzY, hmem⟩)
  · rw [hω] at hB
    have hB' : z' ∈ B := (Finset.mem_map' (pemb hp h100 P J)).1 hB
    have := hy.2.2.2.2 z' hB' fun h => hne (by rw [h]; rfl)
    omega

end SquareTJ.CrudeSinglet
