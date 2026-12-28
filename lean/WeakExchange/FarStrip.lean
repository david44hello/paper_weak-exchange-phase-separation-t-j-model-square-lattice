-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawCells
public import WeakExchange.PatchSlowBridge
import Mathlib

/-! # The thin layer not cancelled by the full-cell kinetic estimate -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w ζ : ℝ} {I N : Region .d3 L}

def farBox (K : Cells .d3 L R w) (I : Region .d3 L) (ζ : ℝ) (z : Sites .d3 L) :=
  K.box z ∩ farSites R w ζ I

lemma farBox_subset (K : Cells .d3 L R w) (I : Region .d3 L) (ζ : ℝ) (z : Sites .d3 L) :
    farBox K I ζ z ⊆ slice I K z :=
  Finset.inter_subset_inter (Finset.Subset.refl _) Finset.inter_subset_right

lemma farBox_away (K : Cells .d3 L R w) (I : Region .d3 L) (ζ : ℝ) (z : Sites .d3 L) :
    farBox K I ζ z ⊆ K.box z ∩ away .d3 ((7/2)*ζ*R) I := by
  intro x hx
  obtain ⟨hxk,hx'⟩ := Finset.mem_inter.mp hx
  have ho := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').1).2
  refine Finset.mem_inter.mpr ⟨hxk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro y hy
  exact le_of_not_ge fun h => ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,h⟩)

private lemma strip_scalar {t : ℝ} (hr : 0 < R) (hw : 1 ≤ w) (hz : 0 < ζ)
    (ht : 0 ≤ t) (htw : t ≤ w) (hζw : ζ*w ≤ 1/100) (hrζ : 2/ζ ≤ R) :
    2*(3:ℝ)*3^3*10*((7/2)*ζ-0+2/R)*t^2 ≤ 8100*w := by
  have hd : 2/R ≤ ζ := (div_le_iff₀ hr).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hz).mp hrζ)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htw 2) hz.le
  have h₂ := mul_le_mul_of_nonneg_right hζw (show 0 ≤ w by linarith)
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg t), h₁,h₂,
    show 0 ≤ w by linarith]

/-- The lost band has volume O(w) per cell at ζ w ≤ 1/100. -/
theorem strip_volume (K : Cells .d3 L R w) (hr : 0 < R) (hw : 1 ≤ w)
    (hz : 0 < ζ) (hζw : ζ*w ≤ 1/100) (hrζ : 2/ζ ≤ R)
    (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
    (hplanes : ∀ z : Sites .d3 L, ∀ j, ((planes .d3 I (cube q z) j).card:ℝ) ≤ 10)
    (z : Sites .d3 L) :
    vol .d3 R (slice I K z \ farBox K I ζ z) ≤ 8100*w := by
  let U := (cube K.k z).filter fun x =>
    x ∉ I ∧ 0 ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ (7/2)*ζ
  have hsub : slice I K z \ farBox K I ζ z ⊆ U := by
    intro x hx
    obtain ⟨hsl,hf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hK,hxo⟩ := Finset.mem_inter.mp hsl
    have hxi := (Finset.mem_filter.mp hxo).1
    have hth : x ∈ thicken .d3 ((7/2)*ζ*R) I :=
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
  have h₁ : vol .d3 R (slice I K z \ farBox K I ζ z) ≤ vol .d3 R U :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  refine h₁.trans (hvol.trans ?_)
  exact strip_scalar hr hw hz (by positivity) ((div_le_iff₀ hr).mpr hkr) hζw hrζ

end WeakExchange.TruncatedPair
