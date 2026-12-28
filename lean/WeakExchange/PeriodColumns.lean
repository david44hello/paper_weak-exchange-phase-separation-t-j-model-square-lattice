-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodBudget
import Mathlib

/-! # Lifted spin columns and the bond sum over a period -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {p : Pair d L} {t : Sites d L} {r : ℝ}

def spinColumn (p : Pair d L) (t : Sites d L) (j : Orb d L) (z : Lattice d) : Spinor :=
  if z ∈ liftSet t p.Ω then rowSpinor p (foldSite t z) j else 0

lemma spinColumn_off (p : Pair d L) (t : Sites d L) (j : Orb d L) (z : Lattice d)
    (hz : z ∉ liftSet t p.Ω) : spinColumn p t j z = 0 := ite_eq_right hz

lemma spinColumn_on (p : Pair d L) (t : Sites d L) (j : Orb d L) (x : Sites d L) :
    spinColumn p t j (liftSite t x) = rowSpinor p x j := by
  simp only [spinColumn,mem_lift,fold_lift]
  by_cases hx : x ∈ p.Ω
  · exact ite_eq_left hx
  · rw [ite_eq_right hx,rowSpinor_eq_zero_of_notMem p hx]

lemma spinColumn_carry (p : Pair d L) (t : Sites d L) (j : Orb d L) (z : Lattice d) :
    rankOneProj (liftSpin p t z) *ᵥ spinColumn p t j z = spinColumn p t j z := by
  unfold spinColumn liftSpin
  split
  · exact rankOneProj_mulVec_rowSpinor p _ j
  · simp

def spinEquiv (d : Dim) (L : ℕ) [NeZero L] : Fin (Fintype.card (Orb d L)) ≃ Orb d L :=
  (Fintype.equivFin _).symm

lemma spinColumn_gram (p : Pair d L) (t : Sites d L) :
    gramDensity (liftSet t p.Ω) (fun i => spinColumn p t (spinEquiv d L i)) =
      liftGamma p t := by
  ext i j
  simp only [gramDensity, Matrix.of_apply,spinColumn,i.1.property,j.1.property,↓reduceIte,
    liftGamma,Matrix.submatrix_apply,Pair.Γ,Matrix.mul_apply,Matrix.conjTranspose_apply,
    foldOrb,rowSpinor]
  exact Equiv.sum_comp (spinEquiv d L) (fun k => p.F (foldSite t i.1.val,i.2) k *
    star (p.F (foldSite t j.1.val,j.2) k))

lemma inside_before_step (h : buffered p t r) (a : Fin d.toNat) {s : ℕ}
    (hs : (s:ℝ) ≤ r) (z : Lattice d)
    (hz : z + Pi.single a (s:ℤ) ∈ liftSet t p.Ω) :
    z ∈ liftSet t Finset.univ := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
  let y := x - Pi.single a (s:ZMod L)
  have hy : y + Pi.single a (s:ZMod L) = x := sub_add_cancel _ _
  have hb := along_step h y a hs (Or.inr (by rwa [hy]))
  rw [hy,he] at hb
  exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,add_right_cancel hb⟩

/-- A lattice summand vanishing on bonds with two unoccupied ends has no
contribution from outside this period, even at the lower face. -/
lemma bond_sum (h : buffered p t r) (a : Fin d.toNat) {s : ℕ}
    (hs : (s:ℝ) ≤ r) (f : Lattice d → ℝ)
    (hf : ∀ z ∉ liftSet t p.Ω, z + Pi.single a (s:ℤ) ∉ liftSet t p.Ω → f z = 0) :
    ∑' z, f z = ∑ x, f (liftSite t x) := by
  rw [← lift_sum t Finset.univ f]
  refine tsum_eq_sum fun z hz => hf z ?_ (fun h' => hz (inside_before_step h a hs z h'))
  intro he
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp he
  exact hz (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩)

lemma spinColumn_shift (h : buffered p t r) (x : Sites d L) (a : Fin d.toNat)
    {s : ℕ} (hs : (s:ℝ) ≤ r) (j : Orb d L) :
    spinColumn p t j (liftSite t x + Pi.single a (s:ℤ)) =
      rowSpinor p (x + Pi.single a (s:ZMod L)) j := by
  unfold spinColumn
  rw [fold_step]
  by_cases hy : x + Pi.single a (s:ZMod L) ∈ p.Ω
  · apply ite_eq_left
    rw [along_step h x a hs (Or.inr hy),mem_lift]
    exact hy
  · rw [rowSpinor_eq_zero_of_notMem p hy]
    simp

lemma proj_shift (h : buffered p t r) (x : Sites d L) (a : Fin d.toNat)
    {s : ℕ} (hs : (s:ℝ) ≤ r) :
    let z := liftSite t x + Pi.single a (s:ℤ)
    (if z ∈ liftSet t p.Ω then rankOneProj (liftSpin p t z) else 0) =
      p.siteP (x + Pi.single a (s:ZMod L)) := by
  intro z
  have he : z ∈ liftSet t p.Ω ↔ x + Pi.single a (s:ZMod L) ∈ p.Ω := by
    constructor
    · intro hz
      exact (fold_step t x a s) ▸ folded_mem hz
    · intro hy
      unfold z
      rw [along_step h x a hs (Or.inr hy),mem_lift]
      exact hy
  simp only [he,liftSpin,z,fold_step,Pair.siteP]

end WeakExchange.Period
