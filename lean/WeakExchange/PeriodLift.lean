-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.BadCellGap
public import WeakExchange.ShiftBounds
public import WeakExchange.Torus
import Mathlib

/-! # Lifting a periodic pair to a translated period of the lattice -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Tails ShiftBounds
open scoped Matrix ComplexOrder

variable {d : Dim} {L : ℕ} [NeZero L]

/-- A period starting at t, with local coordinates from 0 to L−1. -/
def liftSite (t x : Sites d L) : Lattice d := fun j => ((x j - t j).val:ℤ)

def foldSite (t : Sites d L) (z : Lattice d) : Sites d L := fun j => (z j : ZMod L) + t j

@[simp] lemma fold_lift (t x : Sites d L) : foldSite t (liftSite t x) = x := by
  ext j
  simp [foldSite,liftSite]

lemma lift_inj (t : Sites d L) : Function.Injective (liftSite t) :=
  Function.LeftInverse.injective (fold_lift t)

def liftSet (t : Sites d L) (A : Finset (Sites d L)) := A.image (liftSite t)

@[simp] lemma card_lift (t : Sites d L) (A : Finset (Sites d L)) :
    (liftSet t A).card = A.card := Finset.card_image_of_injective A (lift_inj t)

@[simp] lemma mem_lift {t x : Sites d L} {A : Finset (Sites d L)} :
    liftSite t x ∈ liftSet t A ↔ x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    rwa [← lift_inj t he]
  · exact Finset.mem_image_of_mem _

lemma lift_fold {t : Sites d L} {A : Finset (Sites d L)} {z : Lattice d} (hz : z ∈ liftSet t A) :
    liftSite t (foldSite t z) = z := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  rw [fold_lift]

lemma folded_mem {t : Sites d L} {A : Finset (Sites d L)} {z : Lattice d}
    (hz : z ∈ liftSet t A) : foldSite t z ∈ A := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  rwa [fold_lift]

lemma lift_sum {E : Type*} [AddCommMonoid E] (t : Sites d L) (A : Finset (Sites d L))
    (f : Lattice d → E) :
    ∑ z ∈ liftSet t A, f z = ∑ x ∈ A, f (liftSite t x) :=
  Finset.sum_image (lift_inj t).injOn

def liftSpin (p : Pair d L) (t : Sites d L) (z : Lattice d) := p.χ (foldSite t z)

def foldOrb (t : Sites d L) (A : Finset (Sites d L)) (i : ↥(liftSet t A) × Fin 2) :
    Orb d L := (foldSite t i.1.val,i.2)

lemma foldOrb_inj (t : Sites d L) (A : Finset (Sites d L)) :
    Function.Injective (foldOrb t A) := by
  intro i j h
  have he : foldSite t i.1.val = foldSite t j.1.val := congrArg Prod.fst h
  have he' := congrArg Prod.snd h
  change i.2 = j.2 at he'
  refine Prod.ext ?_ he'
  exact Subtype.ext (by rw [← lift_fold i.1.property,he,lift_fold j.1.property])

variable (p : Pair d L) (t : Sites d L)

def liftGamma : Matrix (↥(liftSet t p.Ω) × Fin 2) (↥(liftSet t p.Ω) × Fin 2) ℂ :=
  p.Γ.submatrix (foldOrb t p.Ω) (foldOrb t p.Ω)

lemma liftSpin_unit (z : Lattice d) : ∑ i, ‖liftSpin p t z i‖^2 = 1 := p.unit _

theorem lift_admissible :
    IsAdmissibleGamma (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) := by
  refine ⟨p.positive.submatrix _,?_⟩
  have he : projMat (liftSet t p.Ω) (liftSpin p t) =
      (spinProjection (d := d) p.Ω p.χ).submatrix (foldOrb t p.Ω) (foldOrb t p.Ω) := by
    ext i j
    have hi : foldSite t i.1.val = foldSite t j.1.val ↔ i.1 = j.1 := by
      constructor
      · intro h
        exact Subtype.ext (by rw [← lift_fold i.1.property,h,lift_fold j.1.property])
      · intro h
        rw [h]
    simp only [projMat,Matrix.of_apply,Matrix.submatrix_apply,spinProjection,foldOrb,
      liftSpin,folded_mem i.1.property,hi,and_true]
  rw [he]
  exact p.cap.submatrix (foldOrb t p.Ω)

theorem lift_trace (A : Finset (Sites d L)) :
    latTrace (liftSet t A) (liftGamma p t) = p.localTrace A := by
  let f := fun x : Sites d L => ∑ a, (p.Γ (x,a) (x,a)).re
  let F := fun z : Lattice d => if z ∈ liftSet t A then f (foldSite t z) else 0
  change ∑ z : ↥(liftSet t p.Ω), F z.val = ∑ x ∈ A, f x
  rw [Finset.sum_coe_sort _ F,lift_sum]
  simp only [F,mem_lift,fold_lift,← Finset.sum_filter]
  have he : p.Ω.filter (fun x => x ∈ A) = A ∩ p.Ω := by ext; simp [and_comm]
  rw [he]
  apply Finset.sum_subset Finset.inter_subset_left
  intro x hx hx'
  have h : x ∉ p.Ω := fun h => hx' (Finset.mem_inter.mpr ⟨hx,h⟩)
  simp [f,gamma_eq_zero_of_notMem_left p h]

theorem lift_total_trace : (liftGamma p t).trace.re = p.localTrace Finset.univ := by
  rw [← lift_trace p t, Matrix.trace,Complex.re_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : y.val ∈ liftSet t Finset.univ := by
    rw [← lift_fold y.property,mem_lift]
    exact Finset.mem_univ _
  simp [hy]

def liftFactor : Matrix (↥(liftSet t p.Ω) × Fin 2) (Orb d L) ℂ :=
  p.F.submatrix (foldOrb t p.Ω) id

lemma liftFactor_gram : liftFactor p t * (liftFactor p t)ᴴ = liftGamma p t := by
  ext i j
  simp only [liftFactor,liftGamma,Pair.Γ,Matrix.submatrix_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,id_eq]

lemma lift_column (a : Fin 2) (j : Orb d L) (x : Sites d L) :
    column (liftFactor p t) (a,j) (liftSite t x) = p.F (x,a) j := by
  rw [column,lp_finset_sum_apply]
  simp only [liftFactor,Matrix.submatrix_apply,foldOrb,id_eq,lp.coeFn_smul,
    Pi.smul_apply,lp.coeFn_single,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases hx : x ∈ p.Ω
  · let z : ↥(liftSet t p.Ω) := ⟨liftSite t x,mem_lift.mpr hx⟩
    have he (y : ↥(liftSet t p.Ω)) : liftSite t x = y.val ↔ y = z :=
      by simp [z,Subtype.ext_iff,eq_comm]
    simp [he,z]
  · have he (y : ↥(liftSet t p.Ω)) : liftSite t x ≠ y.val :=
      fun h => hx (mem_lift.mp (h.symm ▸ y.property))
    simp [he,F_eq_zero_of_notMem p hx]

lemma localFactor_lift (A : Finset (Sites d L)) :
    localFactor (liftSet t A) (ContinuousLinearMap.id ℂ _) (liftFactor p t) =
      p.F.submatrix (foldOrb t A) id := by
  ext i j
  simp only [localFactor,Matrix.of_apply,ContinuousLinearMap.id_apply,Matrix.submatrix_apply,
    foldOrb,id_eq]
  exact (congrArg (fun z => column (liftFactor p t) (i.2,j) z)
    (lift_fold i.1.property).symm).trans (lift_column p t i.2 j _)

theorem compress_lift (A : Finset (Sites d L)) :
    compress (liftSet t A) (ContinuousLinearMap.id ℂ _) (liftGamma p t) =
      p.Γ.submatrix (foldOrb t A) (foldOrb t A) := by
  rw [← liftFactor_gram,compress_gram,localFactor_lift]
  ext i j
  simp only [Pair.Γ,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,id_eq]

end WeakExchange.Period
