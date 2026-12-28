-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PeriodLift
public import WeakExchange.TraceEmbedding
import Mathlib

/-! # Transporting the empty, full and bad tests through a period -/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardFerro.Holes HubbardSurface Tails
open scoped Matrix

variable {d : Dim} {L : ℕ} [NeZero L] {R η : ℝ} {t : Sites d L}
  {A : Finset (Sites d L)} {p : Pair d L}

/-- Signed differences in the chosen period represent the local coordinates. -/
def unwrapped (t : Sites d L) (A : Finset (Sites d L)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a, windowCoord (x a - y a) = liftSite t x a - liftSite t y a

lemma mem_range_foldOrb (i : Orb d L) :
    i ∈ Set.range (foldOrb t A) ↔ i.1 ∈ A := by
  constructor
  · rintro ⟨j,rfl⟩
    exact folded_mem j.1.property
  · intro h
    refine ⟨(⟨liftSite t i.1,mem_lift.mpr h⟩,i.2),?_⟩
    simp [foldOrb]

lemma block_compression (t : Sites d L) (A : Finset (Sites d L)) (H : Kernel d L) :
    matTraceNorm (Pair.block (d := d) A H) ≤
      matTraceNorm (H.submatrix (foldOrb t A) (foldOrb t A)) := by
  let f := foldOrb t A
  let X := injectMatrix f
  have he : Pair.block (d := d) A H = X * (H.submatrix f f) * Xᴴ := by
    ext i j
    by_cases hi : i.1 ∈ A
    · by_cases hj : j.1 ∈ A
      · obtain ⟨u,hu⟩ := (mem_range_foldOrb (t := t) i).mpr hi
        obtain ⟨v,hv⟩ := (mem_range_foldOrb (t := t) j).mpr hj
        rw [Pair.block, Matrix.of_apply, ite_eq_left ⟨hi,hj⟩, ← hu, ← hv]
        exact (injectMatrix_entry (foldOrb_inj t A) (H.submatrix f f) u v).symm
      · rw [injectMatrix_zero _ _ _ (Or.inr (mt (mem_range_foldOrb (t := t) j).mp hj))]
        simp [Pair.block,hj]
    · rw [injectMatrix_zero _ _ _ (Or.inl (mt (mem_range_foldOrb (t := t) i).mp hi))]
      simp [Pair.block,hi]
  rw [he]
  exact traceNorm_embed X (injectMatrix_isometry (foldOrb_inj t A)) _

lemma ball_lift (hA : unwrapped t A) (R : ℝ) (ξ : Spinor) :
    Tails.latticeBall (liftSet t A) R (kappaConst d) ξ =
      (Pair.ballKernel d L R ξ).submatrix (foldOrb t A) (foldOrb t A) := by
  ext i j
  have h (a : Fin d.toNat) := hA _ (folded_mem i.1.property) _ (folded_mem j.1.property) a
  simp only [Tails.latticeBall,Pair.ballKernel,Matrix.submatrix_apply,Matrix.of_apply,foldOrb,
    h,lift_fold i.1.property,lift_fold j.1.property]

theorem empty_of_lift (h : latticeEmpty R η (liftSet t A) (liftGamma p t)) :
    p.empty R η A := by
  have he : liftSet t A ∩ liftSet t p.Ω = liftSet t (A ∩ p.Ω) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hy
      rw [← lift_fold ha,mem_lift]
      exact Finset.mem_inter.mpr ⟨folded_mem ha,folded_mem hb⟩
    · intro hy
      rw [← lift_fold hy,Finset.mem_inter,mem_lift,mem_lift]
      exact Finset.mem_inter.mp (folded_mem hy)
  rw [latticeEmpty,he,card_lift,lift_trace] at h
  exact h

theorem full_of_lift (hA : unwrapped t A)
    (h : latticeFull R η (liftSet t A) (liftSpin p t) (liftGamma p t)) :
    p.full R η A := by
  have he : liftSet t A \ liftSet t p.Ω = liftSet t (A \ p.Ω) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hy
      rw [← lift_fold ha,mem_lift]
      exact Finset.mem_sdiff.mpr ⟨folded_mem ha,fun h => hb (lift_fold ha ▸ mem_lift.mpr h)⟩
    · intro hy
      rw [← lift_fold hy,Finset.mem_sdiff,mem_lift,mem_lift]
      exact Finset.mem_sdiff.mp (folded_mem hy)
  obtain ⟨hv,ξ,hξ,hspin,htr⟩ := h
  rw [he,card_lift] at hv
  rw [lift_sum] at hspin
  simp only [liftSpin,fold_lift] at hspin
  refine ⟨hv,ξ,hξ,hspin,?_⟩
  rw [compress_lift,ball_lift hA] at htr
  exact (block_compression t A (p.Γ - Pair.ballKernel d L R ξ)).trans htr

theorem bad_lift (hA : unwrapped t A) (h : p.bad R η A) :
    latticeBad R η (liftSet t A) (liftSpin p t) (liftGamma p t) :=
  ⟨fun hf => h.1 (full_of_lift hA hf),fun he => h.2 (empty_of_lift he)⟩

end WeakExchange.Period
