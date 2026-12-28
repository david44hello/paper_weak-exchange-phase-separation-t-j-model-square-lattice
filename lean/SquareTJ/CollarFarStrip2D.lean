-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawCells
public import WeakExchange.PatchSlowBridge
import Mathlib

/-! # The thin layer not cancelled by the full-cell kinetic estimate -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N : Region .d2 L}

def farBox (K : Cells .d2 L R w) (I : Region .d2 L) (ζ : ℝ) (z : Sites .d2 L) :=
  K.box z ∩ farSites R w ζ I

lemma farBox_subset (K : Cells .d2 L R w) (I : Region .d2 L) (ζ : ℝ) (z : Sites .d2 L) :
    farBox K I ζ z ⊆ slice I K z :=
  Finset.inter_subset_inter (Finset.Subset.refl _) Finset.inter_subset_right

lemma farBox_away (K : Cells .d2 L R w) (I : Region .d2 L) (ζ : ℝ) (z : Sites .d2 L) :
    farBox K I ζ z ⊆ K.box z ∩ away .d2 ((7/2)*ζ*R) I := by
  intro x hx
  obtain ⟨hxk,hx'⟩ := Finset.mem_inter.mp hx
  have ho := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').1).2
  refine Finset.mem_inter.mpr ⟨hxk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro y hy
  exact le_of_not_ge fun h => ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,h⟩)

private lemma strip_scalar {t : ℝ} (hr : 0 < R) (hz : 0 < ζ)
    (ht : 0 ≤ t) (htw : t ≤ w) (hζw : ζ*w ≤ 1/100) (hrζ : 2/ζ ≤ R) :
    2*(2:ℝ)*3^2*10*((7/2)*ζ-0+2/R)*t^1 ≤ 20 := by
  have hd : 2/R ≤ ζ := (div_le_iff₀ hr).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hz).mp hrζ)
  have h₁ := mul_le_mul_of_nonneg_left htw hz.le
  rw [pow_one]
  linarith only [mul_le_mul_of_nonneg_right hd ht, h₁, hζw]

/-- The lost band has bounded volume per cell at ζ w ≤ 1/100. -/
theorem strip_volume (K : Cells .d2 L R w) (hr : 0 < R) (hw : 1 ≤ w)
    (hz : 0 < ζ) (hζw : ζ*w ≤ 1/100) (hrζ : 2/ζ ≤ R)
    (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hplanes : ∀ z : Sites .d2 L, ∀ j, ((planes .d2 I (cube q z) j).card:ℝ) ≤ 10)
    (z : Sites .d2 L) :
    vol .d2 R (slice I K z \ farBox K I ζ z) ≤ 20 := by
  let U := (cube K.k z).filter fun x =>
    x ∉ I ∧ 0 ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ (7/2)*ζ
  have hsub : slice I K z \ farBox K I ζ z ⊆ U := by
    intro x hx
    obtain ⟨hsl,hf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hK,hxo⟩ := Finset.mem_inter.mp hsl
    have hxi := (Finset.mem_filter.mp hxo).1
    have hth : x ∈ thicken .d2 ((7/2)*ζ*R) I :=
      Classical.byContradiction fun hn => hf (Finset.mem_inter.mpr
        ⟨hK,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxi,hn⟩,hxo⟩⟩)
    obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hth).2
    exact Finset.mem_filter.mpr ⟨hK,Finset.mem_compl.mp hxi,rescaledDist_nonneg hr I x,
      (div_le_iff₀ hr).mpr ((Nat.cast_le.mpr (distSet_le_of_mem x hy)).trans hxy)⟩
  have hkr : (K.k:ℝ) ≤ w*R := K.size.2.trans (by nlinarith)
  have hkq : K.k ≤ q := by exact_mod_cast (show (K.k:ℝ) ≤ q by nlinarith)
  have hb : 7/2*ζ*R ≤ (q:ℝ) := by
    have hle : ζ ≤ w := by nlinarith
    nlinarith
  have hvol := vol_rescaledShell_cube_le (by omega) h2q K.pos hkq hr
    (le_refl (0:ℝ)) (by positivity) hb hplanes z
  have h₁ : vol .d2 R (slice I K z \ farBox K I ζ z) ≤ vol .d2 R U :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  refine h₁.trans (hvol.trans ?_)
  exact strip_scalar hr hz (by positivity) ((div_le_iff₀ hr).mpr hkr) hζw hrζ

end SquareTJ.Collar2D.TruncatedPair
