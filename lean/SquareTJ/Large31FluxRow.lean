-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31Flux
public import SquareTJ.Large31FluxWall
public import SquareTJ.GainRegular
import Mathlib

/-!
# Per-row application of `flux_bound` (`SquareTJ.Large31FluxRow`)

Applies `Large31Flux.flux_bound` to every row of cells in direction `a`, for a fixed
`(v, Y, ω, a)`, and bounds all five RHS terms plus the `Behind = false` correction
pointwise by integrable observables whose integrals are bounded in `Large31FluxArea`,
`Large31FluxWall`, `Large31FlipGap`, and `Large31JumpErrors`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical ComplexConjugate

section RowGeom

variable [Mesh] {L : ℕ} [NeZero L]

/-- The valid cell with coordinate `j` along `a` and `k` along `1 - a`. -/
def rowCell (l : ℕ) (a : Fin 2) (k j : Fin (num l L)) : T2 L :=
  fun c => if c = a then (j.val : ZMod L) else (k.val : ZMod L)

/-- Cyclic successor on `Fin (num l L)`. -/
def rowNext {l : ℕ} (hN : 0 < num l L) : Fin (num l L) ≃ Fin (num l L) where
  toFun j := ⟨if j.val + 1 < num l L then j.val + 1 else 0, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val = 0 then num l L - 1 else j.val - 1, by split_ifs <;> omega⟩
  left_inv j := by
    apply Fin.ext
    change (if (if j.val+1 < num l L then j.val+1 else 0) = 0 then num l L - 1
      else (if j.val+1 < num l L then j.val+1 else 0)-1) = j.val
    by_cases hj : j.val+1 < num l L
    · rw [if_pos hj,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    · rw [if_neg hj,if_pos rfl]
      have hj' : j.val + 1 = num l L := le_antisymm j.isLt (le_of_not_gt hj)
      exact (congrArg (fun n : ℕ => n-1) hj'.symm).trans (Nat.add_sub_cancel j.val 1)
  right_inv j := by ext; dsimp; split_ifs <;> omega

lemma valid_rowCell {l : ℕ} (hl : 1 ≤ l) (a : Fin 2) (k j : Fin (num l L)) :
    ValidCell l (rowCell l a k j) := by
  have hle : num l L ≤ L := num_le l L hl
  intro c
  unfold rowCell
  split_ifs
  · rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]; exact j.isLt
  · rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hle)]; exact k.isLt

lemma rowCell_nxt {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (a : Fin 2) (k j : Fin (num l L)) :
    nxtCell l (rowCell l a k j) a = rowCell l a k (rowNext (Mesh.pos l L hl hL) j) := by
  have hle : num l L ≤ L := num_le l L hl
  funext c
  by_cases hc : c = a
  · subst hc
    unfold nxtCell rowCell rowNext
    simp only [Function.update_self, ite_true, Equiv.coe_fn_mk]
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]
    split_ifs <;> simp
  · unfold nxtCell rowCell
    rw [Function.update_of_ne hc, ite_eq_right hc, ite_eq_right hc]

lemma rowCell_inj {l : ℕ} (hl : 1 ≤ l) (a : Fin 2) :
    Function.Injective (fun p : Fin (num l L) × Fin (num l L) => rowCell l a p.1 p.2) := by
  have hle : num l L ≤ L := num_le l L hl
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have ha := congrFun h a
  have hb := congrFun h (1 - a)
  unfold rowCell at ha hb
  simp only [ite_true, fin2_sub_ne a, ite_false] at ha hb
  have hj := congrArg ZMod.val ha
  have hk := congrArg ZMod.val hb
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j₁.isLt hle),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j₂.isLt hle)] at hj
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le k₁.isLt hle),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le k₂.isLt hle)] at hk
  exact Prod.ext (Fin.ext hk) (Fin.ext hj)

lemma exists_rowCell {l : ℕ} (hl : 1 ≤ l) (a : Fin 2) {I : T2 L} (hI : ValidCell l I) :
    ∃ k j : Fin (num l L), rowCell l a k j = I := by
  refine ⟨⟨(I (1 - a)).val, hI (1 - a)⟩, ⟨(I a).val, hI a⟩, ?_⟩
  funext c
  rcases fin2_eq_or_sub a c with hca | hca
  · rw [hca]; simp [rowCell]
  · rw [hca]; simp [rowCell, fin2_sub_ne a]

/-- The transverse coordinate set of row `k` along direction `a`. -/
def transSet (l : ℕ) (v : T2 L) (a : Fin 2) (k : Fin (num l L)) : Finset (ZMod L) :=
  univ.filter fun t : ZMod L =>
    leftEnd l L (1 - a).val k.val ≤ (t - v (1 - a)).val ∧
    (t - v (1 - a)).val < leftEnd l L (1 - a).val k.val + lenCell l L (1 - a).val k.val

/-- The starting site on `cross l v (rowCell l a k j) a` with transverse coordinate `t`. -/
def rowStart (l : ℕ) (v : T2 L) (a : Fin 2) (k j : Fin (num l L)) (t : ZMod L) : T2 L :=
  fun c => if c = a then v a + (leftEnd l L a.val j.val : ZMod L) else t

lemma rowStart_mem_cross {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2)
    (k j : Fin (num l L)) {t : ZMod L} (ht : t ∈ transSet l v a k) :
    rowStart l v a k j t ∈ cross l v (rowCell l a k j) a := by
  have hle : num l L ≤ L := num_le l L hl
  have hI : ValidCell l (rowCell l a k j) := valid_rowCell hl a k j
  have hja : (rowCell l a k j a).val = j.val := by
    simp [rowCell, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]
  have hkb : (rowCell l a k j (1 - a)).val = k.val := by
    simp [rowCell, fin2_sub_ne a, ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hle)]
  have hlen_a := Mesh.bound l L a.val j.val hl hL
  have hend_a := Mesh.end_le l L a.val j.val j.isLt
  have hlt_a : leftEnd l L a.val j.val < L := by omega
  have hcI : cellIdx l v (rowStart l v a k j t) = rowCell l a k j := by
    rw [ValidCell.cellIdx_eq_iff l hl v _ _ hI]
    intro c
    rcases fin2_eq_or_sub a c with hca | hca
    · rw [hca, hja]
      simp only [rowStart, ite_true, add_sub_cancel_left, ZMod.val_natCast_of_lt hlt_a]
      omega
    · rw [hca, hkb]
      simp only [rowStart, fin2_sub_ne a, ite_false]
      exact (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _, hcI, ?_⟩
  unfold cellPos
  rw [hcI, hja]
  simp only [rowStart, ite_true, add_sub_cancel_left, ZMod.val_natCast_of_lt hlt_a, Nat.sub_self]

lemma rowStart_inj (l : ℕ) (v : T2 L) (a : Fin 2) (k j : Fin (num l L)) :
    Function.Injective (rowStart l v a k j) := by
  intro t₁ t₂ h
  have := congrFun h (1 - a)
  simpa [rowStart, fin2_sub_ne a] using this

lemma image_rowStart_eq_cross {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2)
    (k j : Fin (num l L)) :
    (transSet l v a k).image (rowStart l v a k j) = cross l v (rowCell l a k j) a := by
  have hle : num l L ≤ L := num_le l L hl
  have hI : ValidCell l (rowCell l a k j) := valid_rowCell hl a k j
  have hja : (rowCell l a k j a).val = j.val := by
    simp [rowCell, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]
  have hkb : (rowCell l a k j (1 - a)).val = k.val := by
    simp [rowCell, fin2_sub_ne a, ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hle)]
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    exact rowStart_mem_cross hl hL v a k j ht
  · intro hc
    obtain ⟨hcI, hc0⟩ := (mem_filter.mp hc).2
    have hcoords := (ValidCell.cellIdx_eq_iff l hl v c _ hI).mp hcI
    refine mem_image.mpr ⟨c (1 - a), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := hcoords (1 - a); rwa [hkb] at this
    · funext d
      rcases fin2_eq_or_sub a d with hda | hda
      · rw [hda]
        simp only [rowStart, ite_true]
        unfold cellPos at hc0; rw [hcI, hja] at hc0
        have ha := hcoords a; rw [hja] at ha
        have hval : (c a - v a).val = leftEnd l L a.val j.val := by omega
        rw [← hval, ZMod.natCast_zmod_val]; abel
      · rw [hda]; simp [rowStart, fin2_sub_ne a]

lemma card_transSet {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2)
    (k j : Fin (num l L)) :
    (transSet l v a k).card = (cross l v (rowCell l a k j) a).card ∧
    l ≤ (transSet l v a k).card ∧ (transSet l v a k).card ≤ 2 * l := by
  have heq : (transSet l v a k).card = (cross l v (rowCell l a k j) a).card := by
    rw [← image_rowStart_eq_cross hl (by omega) v a k j,
      card_image_of_injective _ (rowStart_inj l v a k j)]
  have hcc := card_cross l hl hL v (rowCell l a k j) a (valid_rowCell hl a k j)
  exact ⟨heq, heq ▸ hcc.1, heq ▸ hcc.2.1⟩

lemma sh_rowStart_lenA {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2)
    (k j : Fin (num l L)) (t : ZMod L) :
    sh a (lenA l (rowCell l a k j) a) (rowStart l v a k j t) =
      rowStart l v a k (rowNext (Mesh.pos l L hl hL) j) t := by
  have hle : num l L ≤ L := num_le l L hl
  have hja : (rowCell l a k j a).val = j.val := by
    simp [rowCell, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]
  funext c
  by_cases hc : c = a
  · subst c
    simp only [sh, rowStart, Pi.add_apply, Pi.single_eq_same, ite_true, add_assoc]
    congr 1
    unfold lenA rowNext
    rw [hja]
    dsimp only [Equiv.coe_fn_mk]
    rw [← Nat.cast_add]
    split_ifs with hlt
    · rw [Mesh.step l L a.val j.val hlt]
    · rw [Mesh.last l L a.val j.val (by omega), Mesh.zero, Nat.cast_zero, ZMod.natCast_self]
  · simp [sh, rowStart, hc]

/-- Sum over all sites `x : T2 L` split by `wallL l v a x = rowCell l a k j`. -/
lemma sum_wallL_eq_rowCell {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2)
    (F : T2 L → ℝ) :
    ∑ x : T2 L, F x =
      ∑ k : Fin (num l L), ∑ j : Fin (num l L),
        ∑ x ∈ univ.filter (fun x => wallL l v a x = rowCell l a k j), F x := by
  rw [← sum_product']
  have hmap : ∀ x ∈ (univ : Finset (T2 L)),
      (⟨(wallL l v a x (1 - a)).val, valid_wallL l hl hL v x a (1 - a)⟩,
       ⟨(wallL l v a x a).val, valid_wallL l hl hL v x a a⟩) ∈
        (univ : Finset (Fin (num l L) × Fin (num l L))) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    rcases p with ⟨k, j⟩
    have h1 : (wallL l v a x (1 - a)).val = k.val := congrArg (fun q => q.1.val) h
    have h2 : (wallL l v a x a).val = j.val := congrArg (fun q => q.2.val) h
    funext c
    rcases fin2_eq_or_sub a c with hca | hca
    · rw [hca]; simp [rowCell, ← h2]
    · rw [hca]; simp [rowCell, fin2_sub_ne a, ← h1]
  · intro h
    rcases p with ⟨k, j⟩
    have hle : num l L ≤ L := num_le l L hl
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · rw [h]; simp [rowCell, fin2_sub_ne a, ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hle)]
    · rw [h]; simp [rowCell, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]

/-- Sum over all sites `x : T2 L` split by `cellIdx l v x = rowCell l a k j`. -/
lemma sum_cellIdx_eq_rowCell {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2)
    (F : T2 L → ℝ) :
    ∑ x : T2 L, F x =
      ∑ k : Fin (num l L), ∑ j : Fin (num l L),
        ∑ x ∈ fullCell l v (rowCell l a k j), F x := by
  rw [← sum_product']
  have hmap : ∀ x ∈ (univ : Finset (T2 L)),
      (⟨(cellIdx l v x (1 - a)).val, valid_cellIdx l hl hL v x (1 - a)⟩,
       ⟨(cellIdx l v x a).val, valid_cellIdx l hl hL v x a⟩) ∈
        (univ : Finset (Fin (num l L) × Fin (num l L))) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun p _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [fullCell, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    rcases p with ⟨k, j⟩
    have h1 : (cellIdx l v x (1 - a)).val = k.val := congrArg (fun q => q.1.val) h
    have h2 : (cellIdx l v x a).val = j.val := congrArg (fun q => q.2.val) h
    funext c
    rcases fin2_eq_or_sub a c with hca | hca
    · rw [hca]; simp [rowCell, ← h2]
    · rw [hca]; simp [rowCell, fin2_sub_ne a, ← h1]
  · intro h
    rcases p with ⟨k, j⟩
    have hle : num l L ≤ L := num_le l L hl
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · rw [h]; simp [rowCell, fin2_sub_ne a, ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hle)]
    · rw [h]; simp [rowCell, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)]

end RowGeom

/-! ### Constant wall jump `endJL` and splitting `endJ` -/

section EndJL

variable [Mesh] {L : ℕ} [NeZero L]

/-- The wall jump evaluated on the left cell `I` (`Behind = true`). -/
def endJL (b l K : ℕ) (ϑ₀ κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2) (I : T2 L) : ℂ :=
  let I' := nxtCell l I a
  let p := wallPhase (dirVec (ω I).1) (dirVec (ω I').1)
  det2 (dirVec (ω I).1) (dirVec (ω I').1) * gr31 b l K ϑ₀ κ v Y g ω a I +
  det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * n31 b l κ v Y g ω I +
  det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * conj p * n31 b l κ v Y g ω I'

/-- Pointwise bound on `‖endJ x‖²` in terms of `‖endJL I‖²` and `κ² * ‖gl31 I' - p * gr31 I‖²`. -/
lemma endJ_sq_le_endJL {b l K : ℕ} {ϑ₀ κ δ : ℝ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (h3 : 3 ≤ num l L)
    (hδ : 0 < δ) {v : T2 L} {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ}
    {ω : T2 L → Label (T2 L)} {a : Fin 2} {x : T2 L}
    (hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
      (wallCell l v a x false) (wallCell l v a x true)) :
    ‖endJ l v ω a (gl31 b l K ϑ₀ κ v Y g ω a) (gr31 b l K ϑ₀ κ v Y g ω a)
      (n31 b l κ v Y g ω) x‖ ^ 2 ≤
    (1 + δ) * ‖endJL b l K ϑ₀ κ v Y g ω a (wallL l v a x)‖ ^ 2 +
    (1 + δ⁻¹) * κ ^ 2 *
      ‖gl31 b l K ϑ₀ κ v Y g ω a (nxtCell l (wallL l v a x) a) -
        wallPhase (dirVec (ω (wallL l v a x)).1) (dirVec (ω (nxtCell l (wallL l v a x) a)).1) *
          gr31 b l K ϑ₀ κ v Y g ω a (wallL l v a x)‖ ^ 2 := by
  set I := wallL l v a x with hI
  set I' := nxtCell l I a with hI'
  set p := wallPhase (dirVec (ω I).1) (dirVec (ω I').1) with hp
  set gl := gl31 b l K ϑ₀ κ v Y g ω a
  set gr := gr31 b l K ϑ₀ κ v Y g ω a
  set n := n31 b l κ v Y g ω
  have hIv : ValidCell l I := valid_wallL l (by omega) (by omega) v x a
  have hne : I' ≠ I := nxt_ne l (by omega) hL I a hIv
  have hnxt2 : nxtCell l I' a ≠ I := nxt_nxt_ne (by omega) (by omega) h3 I (hIv a)
  have hprv : prvCell l I' a = I := prv_nxt l (by omega) (by omega) I a hIv
  have hp_unit : ‖p‖ = 1 := Ln.wallPhase_unit _ _
  have hpp : p * conj p = 1 := by rw [Complex.mul_conj', hp_unit]; norm_num
  by_cases hb : Behind l v a x
  · have hcx : cellIdx l v x = I := (Ln.wallL_behind hb).symm
    have heq : endJ l v ω a gl gr n x = endJL b l K ϑ₀ κ v Y g ω a I := by
      unfold endJ jumpOf endG ncell endJL
      simp only [Ln.wallCell_false, Ln.wallCell_true, ← hI, ← hI', hb, ite_true, hcx,
        ite_eq_right hne.symm, ite_eq_right hnxt2.symm, ite_eq_left hprv.symm, ← hp]
      ring
    rw [heq]
    have h1 : 0 ≤ δ * ‖endJL b l K ϑ₀ κ v Y g ω a I‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 + δ⁻¹) * κ ^ 2 * ‖gl I' - p * gr I‖ ^ 2 := by positivity
    linarith
  · have hcx : cellIdx l v x = I' := by
      have := Ln.wallL_front hb
      rw [hI', hI, this, nxt_prv l (by omega) hL]
    have heq : endJ l v ω a gl gr n x =
        p * endJL b l K ϑ₀ κ v Y g ω a I +
        det2 (dirVec (ω I).1) (dirVec (ω I').1) * (gl I' - p * gr I) := by
      unfold endJ jumpOf endG ncell endJL
      simp only [Ln.wallCell_false, Ln.wallCell_true, ← hI, ← hI', hb, ite_false, hcx,
        ite_eq_right hne, ite_eq_left rfl, ite_true, ← hp]
      linear_combination -(det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * n I') * hpp
    rw [heq]
    have hdet2 : ‖det2 (dirVec (ω I).1) (dirVec (ω I').1)‖ ^ 2 ≤ κ ^ 2 := by
      have h1 := (HubbardPlane.det2_norm (ω I).1 (ω I').1).1
      have h2 : cellAngle ω I I' ≤ κ ^ 2 := hw.2.2.2
      exact h1.trans_le h2
    have hnorm : ‖p * endJL b l K ϑ₀ κ v Y g ω a I +
        det2 (dirVec (ω I).1) (dirVec (ω I').1) * (gl I' - p * gr I)‖ ≤
        ‖endJL b l K ϑ₀ κ v Y g ω a I‖ +
        ‖det2 (dirVec (ω I).1) (dirVec (ω I').1)‖ * ‖gl I' - p * gr I‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hp_unit, one_mul]
    have hyoung : ∀ u w : ℝ, (u + w) ^ 2 ≤ (1 + δ) * u ^ 2 + (1 + δ⁻¹) * w ^ 2 := fun u w => by
      have : (1 + δ) * u ^ 2 + (1 + δ⁻¹) * w ^ 2 - (u + w) ^ 2 = δ⁻¹ * (δ * u - w) ^ 2 := by
        field_simp; ring
      have : 0 ≤ δ⁻¹ * (δ * u - w) ^ 2 := by positivity
      linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ((hyoung _ _).trans ?_)
    refine add_le_add le_rfl ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdet2 (sq_nonneg _)) (by positivity)

end EndJL

/-! ### Pointwise helper bounds for `gr31`, `gl31`, `n31` -/

section PointwiseErrors

variable [Mesh] {L : ℕ} [NeZero L]

private lemma norm_sq_add2 (u w : ℂ) : ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
  nlinarith [sq_nonneg (‖u‖ - ‖w‖)]

private lemma norm_sq_add3 (u v w : ℂ) : ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

private lemma norm_sq_add4 (x1 x2 x3 x4 : ℂ) :
    ‖x1 + x2 + x3 + x4‖ ^ 2 ≤ 4 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 + ‖x4‖ ^ 2) := by
  have h1 : ‖x1 + x2 + x3 + x4‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ := by
    calc _ ≤ ‖x1 + x2 + x3‖ + ‖x4‖ := norm_add_le _ _
      _ ≤ ‖x1 + x2‖ + ‖x3‖ + ‖x4‖ := by linarith [norm_add_le (x1 + x2) x3]
      _ ≤ _ := by linarith [norm_add_le x1 x2]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (‖x3‖ - ‖x4‖),
    sq_nonneg ((‖x1‖ + ‖x2‖) - (‖x3‖ + ‖x4‖))]

private lemma avg_diff_sq {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℂ) (c : ℂ) :
    ‖(∑ i ∈ S, f i) / (S.card : ℂ) - c‖ ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖f i - c‖ ^ 2 := by
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hne : (S.card : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have heq : (∑ i ∈ S, f i) / (S.card : ℂ) - c = (∑ i ∈ S, (f i - c)) / (S.card : ℂ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp
  rw [heq, norm_div, Complex.norm_natCast, div_pow]
  have hcs : ‖∑ i ∈ S, (f i - c)‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i - c‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  exact (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq (by field_simp)

/-- In a `QuietArea` cell `I` (`κ ≤ 1/8`), the number of unflipped sites is at least `l² / 2`. -/
lemma card_unflipped_ge {l : ℕ} {κ : ℝ} (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8)
    {v I : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    (hI : ValidCell l I) (hQ : QuietArea κ l v Y ω I) :
    (l : ℝ) ^ 2 / 2 ≤ ((fullCell l v I \ (ω I).2).card : ℝ) := by
  obtain ⟨z, hz⟩ := exists_site l (by omega) v I hI
  have hfc : l ^ 2 ≤ (fullCell l v I).card := by rw [← hz]; exact (card_fullCell l (by omega) hL v z).1
  have hsub : (fullCell l v I).card ≤ (fullCell l v I \ (ω I).2).card + (ω I).2.card := by
    have := card_le_card (show fullCell l v I ⊆ (fullCell l v I \ (ω I).2) ∪ (ω I).2 from fun x hx => by
      by_cases hm : x ∈ (ω I).2
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hm⟩))
    exact this.trans (card_union_le _ _)
  have hfc_r : (l : ℝ) ^ 2 ≤ (fullCell l v I).card := by exact_mod_cast hfc
  have hsub_r : ((fullCell l v I).card : ℝ) ≤ ((fullCell l v I \ (ω I).2).card : ℝ) + ((ω I).2.card : ℝ) := by
    exact_mod_cast hsub
  have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
  have hB : ((ω I).2.card : ℝ) ≤ (l : ℝ) ^ 2 / 64 := by
    refine hQ.2.trans ?_; nlinarith [sq_nonneg (l : ℝ)]
  linarith

/-- For any unflipped site `x` in a `QuietArea` cell `I`,
`‖cellAvg31 I - amplAt x‖² ≤ 2 / l² * pairAt x`. -/
lemma cellAvg31_sub_amplAt_sq {l : ℕ} {κ : ℝ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8)
    {v I x : T2 L} {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)}
    (hI : ValidCell l I) (hQ : QuietArea κ l v Y ω I) (hxI : cellIdx l v x = I) (hxf : ¬Flipped l v ω x) :
    ‖cellAvg31 l v Y g ω I - amplAt l v Y g ω x‖ ^ 2 ≤ 2 / (l : ℝ) ^ 2 * pairAt l v Y g ω x := by
  set U := fullCell l v I \ (ω I).2 with hU
  have hUge : (l : ℝ) ^ 2 / 2 ≤ U.card := card_unflipped_ge hl (by omega) hκ hκ8 hI hQ
  have hlpos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hUne : U.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < U.card := by linarith
    exact_mod_cast this)
  have h1 := avg_diff_sq U hUne (fun y => amplAt l v Y g ω y) (amplAt l v Y g ω x)
  have hinv : (U.card : ℝ)⁻¹ ≤ 2 / (l : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have : (U.card : ℝ) * (2 / (l : ℝ) ^ 2) ≥ ((l : ℝ) ^ 2 / 2) * (2 / (l : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hUge (by positivity)
    have e : ((l : ℝ) ^ 2 / 2) * (2 / (l : ℝ) ^ 2) = 1 := by field_simp
    linarith
  have hsum : ∑ y ∈ U, ‖amplAt l v Y g ω y - amplAt l v Y g ω x‖ ^ 2 ≤ pairAt l v Y g ω x := by
    unfold pairAt
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨hyD, hyB⟩ := mem_sdiff.mp hy
    have hyI : cellIdx l v y = I := (mem_filter.mp hyD).2
    have hc : cellIdx l v x = cellIdx l v y := hxI.trans hyI.symm
    refine mem_filter.mpr ⟨mem_univ _, hc, near_of_same_cell l (by omega) (by omega) v x y hc, hxf, ?_⟩
    unfold Flipped; rwa [hyI]
  exact h1.trans (mul_le_mul hinv hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- For any unflipped site `x` in cell `J`, and `I ∈ {J, nxtCell J a, prvCell J a}` with `RegCell I`:
`‖n31 I - nAmp I x‖² ≤ 2 / l² * noiseAt x` when `J = I` (same-cell noise average). -/
lemma n31_sub_nAmp_sq {b l : ℕ} {κ : ℝ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8)
    {v I x : T2 L} {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ} {ω : T2 L → Label (T2 L)} {a : Fin 2}
    (hI : ValidCell l I) (hReg : RegCell (8 * b + 4) l v Y ω κ I)
    (hxI : cellIdx l v x = I) (hxf : ¬Flipped l v ω x) :
    ‖n31 b l κ v Y g ω I - nAmp l v Y g ω I x‖ ^ 2 ≤ 2 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω x := by
  set U := fullCell l v I \ (ω I).2 with hU
  have hUge : (l : ℝ) ^ 2 / 2 ≤ U.card := card_unflipped_ge hl (by omega) hκ hκ8 hI (regCell_imp_quietArea hReg)
  have hlpos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hUne : U.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < U.card := by linarith
    exact_mod_cast this)
  have hn31 : n31 b l κ v Y g ω I = (∑ y ∈ U, nAmp l v Y g ω I y) / (U.card : ℂ) := by
    unfold n31; exact ite_eq_left hReg
  rw [hn31]
  have h1 := avg_diff_sq U hUne (fun y => nAmp l v Y g ω I y) (nAmp l v Y g ω I x)
  have hinv : (U.card : ℝ)⁻¹ ≤ 2 / (l : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have : (U.card : ℝ) * (2 / (l : ℝ) ^ 2) ≥ ((l : ℝ) ^ 2 / 2) * (2 / (l : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hUge (by positivity)
    have e : ((l : ℝ) ^ 2 / 2) * (2 / (l : ℝ) ^ 2) = 1 := by field_simp
    linarith
  have hcalm : Calm l v Y ω I := by
    refine ⟨hReg.1, ?_⟩
    have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
    have h8 : (8 * (ω I).2.card : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith [hReg.2.1, sq_nonneg (l : ℝ)]
    exact_mod_cast h8
  have hsum : ∑ y ∈ U, ‖nAmp l v Y g ω I y - nAmp l v Y g ω I x‖ ^ 2 ≤ noiseAt l v Y g a ω x := by
    unfold noiseAt
    have hsub : U ⊆ univ := subset_univ _
    refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      split_ifs
      · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
      · exact le_rfl)
    obtain ⟨hyD, hyB⟩ := mem_sdiff.mp hy
    have hyI : cellIdx l v y = I := (mem_filter.mp hyD).2
    have hc : cellIdx l v x = cellIdx l v y := hxI.trans hyI.symm
    have hyf : ¬Flipped l v ω y := by unfold Flipped; rwa [hyI]
    rw [ite_eq_left ⟨hc, near_of_same_cell l (by omega) (by omega) v x y hc, hxf, hyf⟩]
    have hmem : I ∈ ({cellIdx l v x, nxtCell l (cellIdx l v x) a, prvCell l (cellIdx l v x) a} : Finset (T2 L)) := by
      rw [hxI]; simp
    classical
    have huu := single_le_sum (f := fun J => if Calm l v Y ω J then ‖nAmp l v Y g ω J y - nAmp l v Y g ω J x‖ ^ 2 else 0)
      (fun _ _ => by split_ifs <;> positivity) hmem
    rw [ite_eq_left hcalm] at huu
    exact huu
  exact h1.trans (mul_le_mul hinv hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end PointwiseErrors

end SquareTJ.Large31
