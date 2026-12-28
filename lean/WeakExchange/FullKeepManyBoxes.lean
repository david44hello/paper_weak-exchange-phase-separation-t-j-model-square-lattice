-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManySea
public import WeakExchange.JointSnapped
import Mathlib

/-! # Geometry of the actual exterior reading partition -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

lemma boxes_diameter (hb : Boxes l P) :
    ∀ D ∈ P, ∀ a ∈ D, ∀ b ∈ D, torusMaxDist a b ≤ 2*l+2 := by
  intro D hD a ha b hb'
  obtain ⟨B,rfl,hs⟩ := hb D hD
  have hsub : B.sites ⊆ cube (2*l) B.corner := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j => lt_of_lt_of_le ((Finset.mem_filter.mp hx).2 j) (hs j).2⟩
  exact (GluePrice.torusMaxDist_le_of_mem_cube (hsub ha) (hsub hb')).trans
    (Nat.le_add_right _ _)

lemma exchange_scale (d : Dim) (hw : 4 ≤ w) (hl : w^2 ≤ (l:ℝ)) :
    4*d.toReal/(l:ℝ) * (w/4)^d.toNat ≤ w^(d.toNat-2) := by
  have hw0 : 0 < w := by linarith
  have hl0 := lt_of_lt_of_le (show 0 < w^2 by positivity) hl
  rw [div_mul_eq_mul_div,div_le_iff₀ hl0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (pow_nonneg hw0.le _))
  cases d <;> norm_num [Dim.toReal,Dim.toNat] <;>
    linarith only [sq_nonneg w,pow_pos hw0 3]

/-- The ordinary and snapped `ExteriorBoxes` families cover only Iᶜ.
This suffices for all the cell bounds. -/
theorem geometry_of_exteriorBoxes (K : Cells d L R w) (B : ExteriorBoxes l I)
    (hR : 2 ≤ R) (hw : 4 ≤ w) (h2q : 2*q < L) (h6 : 6*w*R ≤ q)
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (hplanes : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A) :
    Geometry K I B.family q l A := by
  have hr : 0 < R := by linarith only [hR]
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hl1 : 1 ≤ l := Nat.one_le_cast.mp ((one_le_pow₀ hw1).trans hl)
  refine ⟨hR,hw,hl1,h2q,?_,?_,exchange_scale d hw hl,hplanes,?_,boxes_diameter B.boxes⟩
  · linarith only [h6,mul_le_mul_of_nonneg_right hw hr.le,hr]
  · rw [div_le_one hr]
    linarith only [hsmall,le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2*(l:ℝ)+6) hw1]
  · intro x hx
    rw [← B.cover] at hx
    exact Finset.mem_biUnion.mp hx

end WeakExchange.FullKeepMany
