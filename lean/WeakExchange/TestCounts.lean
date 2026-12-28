-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.InsideCount
import Mathlib

/-! # Separate lower bounds from each end of the intermediate interval -/

@[expose] public section
noncomputable section
namespace WeakExchange.Grid
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q k j M : ℕ} [NeZero L] {J b : ℝ} (D : Grid d L q)

/-- A low top block is read and non-full. -/
lemma low_nonfull (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    {c : Sites d L} (hc : c ∈ corners d L (blockSide q k))
    (hlo : D.blockOcc J k c X ≤ 1-3*b) :
    levelGap b k * ((4 ^ k) ^ d.toNat : ℝ) ≤ st.nonfullIn q k c := by
  have hlt : D.blockOcc J k c X < 1-outerMargin b k := by
    linarith [outerMargin_lt_two_mul hb k]
  have hr := hcl.1 c hc
  have hn : st.isNonfullBlock k c := by
    cases k with
    | zero =>
      have hc' : c ∈ corners d L q := by simpa using hc
      rw [D.blockOcc_zero J hc' X, outerMargin_zero] at hlt
      have hf := hfit.1 c hc'
      rintro (he|he)
      · rw [he] at hf
        linarith [hf.1]
      · exact hr he
    | succ m =>
      simp only [PlanState.isNonfullBlock]
      have hf := (hfit.2 (m+1) (by omega) le_rfl c hc).1
      cases he : st.bState (m+1) c
      · exact (hr he).elim
      · linarith [(hf he).1]
      · rfl
  exact D.lemma_3_3_a_vol hJ hb (by linarith) hcl hfit le_rfl hk hc hn
    (by linarith [innerMargin_lt_outerMargin hb k])

/-- The smoothed counts of the interior read blocks force non-full
volume in the triple of the test block containing the origin. -/
theorem test_nonfull (hk : blockSide q k ∣ L) (hj : blockSide q j ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hm : (1-4*b) * (blockSide q j:ℝ)^d.toNat ≤
      ((blockSide q j - 4*blockSide q k : ℕ):ℝ)^d.toNat)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    {z p : Sites d L} (hp : p ∈ corners d L (blockSide q j)) (hz : z ∈ cube (blockSide q j) p)
    (hcount : ((X ∩ cube (blockSide q j) z).card:ℝ) ≤
      (1-8*b) * (rhoStarConst d * width d J (blockSide q j) ^ d.toNat)) :
    levelGap b k * ((4 ^ k) ^ d.toNat : ℝ) ≤
      (((cubes3 d L q j p).filter fun a => ¬ (st.u a).rich).card : ℝ) := by
  have hN := Nat.le_of_dvd (NeZero.pos L) hj
  obtain ⟨c,hc,hlo⟩ := D.low_inside hk hN (pos_of_dvd_L hj) hJ hb hb' hm hcount
  refine (D.low_nonfull hk hJ hb hb' hcl hfit (Finset.mem_filter.mp hc).1 hlo).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha',hna⟩ := Finset.mem_filter.mp ha
  obtain ⟨haq,hac⟩ := Finset.mem_filter.mp ha'
  have hmem := insideBlocks_cube hk hN hc hac
  have hall := corner_in_triple hj hp hz hmem
  rw [cornerOf_self D.divides haq] at hall
  exact Finset.mem_filter.mpr ⟨hall,hna⟩

/-- All non-void cubes on a set are rich or paid for. The constant
multiplying the payment may depend on the fixed base scale. -/
lemma nonvoid_le (hJ : 0 < J) (u : Sites d L → Kind)
    (X A : Finset (Sites d L)) :
    ((A.filter fun a => u a ≠ .void).card : ℝ) ≤
      ((A.filter fun a => (u a).rich).card : ℝ) +
        (1 + width d J q ^ d.toNat) * D.payOn J u X A := by
  let P := D.payOn J u X A
  let F := A.filter fun a => (u a).rich
  let B := A.filter fun a => (u a).mixed
  let O := A.filter fun a => u a = .occupied
  let v := width d J q ^ d.toNat
  have hv : 0 < v := by
    have := polaronR_pos d (show 0 < 4/J by positivity)
    have hq := D.positive
    unfold v width; positivity
  have hsub : (A.filter fun a => u a ≠ .void) ⊆ F ∪ B ∪ O := by
    intro a ha
    obtain ⟨ha',he⟩ := Finset.mem_filter.mp ha
    simp only [F,B,O,Finset.mem_union,Finset.mem_filter,ha',true_and]
    cases h : u a <;> simp [h,Kind.rich,Kind.mixed] at he ⊢
  have hm : (B.card : ℝ) ≤ ∑ a ∈ A, if (u a).mixed then 1 + D.occ J a X else 0 := by
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _a ∈ B, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (D.occ_nonneg hJ a X)
  have hsplit : (B.card:ℝ) + (O.card:ℝ)/v ≤ P :=
    add_le_add_left (hm.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split <;> norm_num))) _
  have hb : (B.card:ℝ) ≤ P :=
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg O.card) hv.le)).trans hsplit
  have ho : (O.card:ℝ) ≤ P * v := (div_le_iff₀ hv).mp
    ((le_add_of_nonneg_left (Nat.cast_nonneg B.card)).trans hsplit)
  have hsum := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hsum).trans ?_
  push_cast
  change _ ≤ (F.card:ℝ) + (1 + v) * P
  linarith only [hb,ho]

/-- At fixed J it suffices to bound the number of holes in any base
cube by its number of lattice sites. This avoids a boundary correction
to the lower endpoint of the density interval. -/
lemma test_nonvoid (hj : blockSide q j ∣ L) (hJ : 0 < J)
    {u : Sites d L → Kind} {X : Finset (Sites d L)}
    (hfit : ∀ a ∈ corners d L q, D.fits J b (u a) a X)
    {z p : Sites d L} (hp : p ∈ corners d L (blockSide q j)) (hz : z ∈ cube (blockSide q j) p) :
    let A := cubes3 d L q j p
    ((X ∩ cube (blockSide q j) z).card : ℝ) ≤
      (((A.filter fun a => (u a).rich).card : ℝ) +
        (1 + width d J q ^ d.toNat) * D.payOn J u X A) * (q:ℝ)^d.toNat := by
  intro A
  let T := A.filter fun a => u a ≠ .void
  have hsub : X ∩ cube (blockSide q j) z ⊆ T.biUnion (cube q) := by
    intro x hx
    obtain ⟨hX,hz'⟩ := Finset.mem_inter.mp hx
    have ha := cornerOf_mem_corners q x
    have hmem := mem_cube_cornerOf D.divides x
    have hv : u (cornerOf d L q x) ≠ .void := by
      intro he
      have h := hfit _ ha
      rw [he] at h
      exact Finset.disjoint_left.mp (D.void_empty ha h) hmem hX
    exact Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_filter.mpr ⟨corner_in_triple hj hp hz hz', hv⟩,hmem⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Whitney.cube_card (Nat.le_of_dvd (NeZero.pos L) D.divides), Finset.sum_const,
    smul_eq_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (D.nonvoid_le hJ u X A) (by positivity))
  exact_mod_cast h

end WeakExchange.Grid
