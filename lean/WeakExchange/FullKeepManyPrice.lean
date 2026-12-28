-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyHole
import Mathlib

/-! # Bad and empty cell prices for both collar constructions -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {φ : Sites d L → ℝ}

/-- The smallness requirement on η is uniform in the lattice and the box. -/
def tolerance (d : Dim) (ς ζ : ℝ) :=
  min (rhoStarConst d / 4) (1 / (hotSimpleConst d ς ζ 16 + 1))

lemma tolerance_pos (d : Dim) (ς ζ : ℝ) : 0 < tolerance d ς ζ := by
  have := Sec1.rhoStarConst_pos d
  have hc := hotSimpleConst_nonneg d ς ζ 16
  unfold tolerance
  positivity

lemma tolerance_spec (h : η ≤ tolerance d ς ζ) :
    2*η < rhoStarConst d ∧ hotSimpleConst d ς ζ 16 * η ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have hc := hotSimpleConst_nonneg d ς ζ 16
  refine ⟨by linarith only [h₁,Sec1.rhoStarConst_pos d],?_⟩
  refine (mul_le_mul_of_nonneg_left h₂ hc).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  linarith only

def shellFactor (d : Dim) (A : ℝ) := 1 + 3 * nonFullSeaExConst d * (1+A)

def badFactor (d : Dim) (w ς ζ A : ℝ) :=
  hotSimpleConst d ς ζ 16 + 3 * nonFullSeaExConst d * (1+A) * w^(d.toNat-1)

def emptyPrice (K : Cells d L R w) (I : Region d L) (A : ℝ) (l : ℕ) (z : Sites d L) :=
  (if MeetsShell K I z then shellFactor d A * w^(d.toNat-1) else 0) + remainder d R w l

lemma shellFactor_pos (hA : 0 ≤ A) (d : Dim) : 0 < shellFactor d A := by
  have := nonFullSeaExConst_pos d
  unfold shellFactor
  positivity

lemma badFactor_pos (hA : 0 ≤ A) (hw : 0 < w) (d : Dim) (ς ζ : ℝ) :
    0 < badFactor d w ς ζ A := by
  have := nonFullSeaExConst_pos d
  have hc := hotSimpleConst_nonneg d ς ζ 16
  unfold badFactor
  positivity

lemma box_subset (hz : z ∈ activeCells K I) (hf : ¬ p.eFull R η Iᶜ (K.large z))
    (hN : origNonFullRegion K η I p ⊆ N) : K.box z ⊆ N := by
  intro x hx
  exact hN (Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hz,hf⟩, hx⟩)

lemma vol_of_active (hR : 1 ≤ R) (hw : 1 ≤ w) (hq : 40*w*R ≤ q)
    (hE : ThickBoxes d q Iᶜ) (hz : z ∈ activeCells K I) :
    1 ≤ vol d R (K.large z ∩ Iᶜ) := by
  obtain ⟨_,x,hx,hI,_⟩ := Finset.mem_filter.mp hz
  exact K.one_le_vol_large_inter_of_thickBoxes hw hR hq hE
    ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_compl.mpr hI⟩⟩

/-- Shared non-full estimate for the original and enlarged non-full regions. -/
theorem nonfull_collar_le (g : Geometry K I P q l A) (s : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (c : Cutoff R w I N φ) (hsub : K.box z ⊆ N) (p : Pair d L) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤
    hotSimpleConst d ς ζ 16 * p.localTrace (K.large z ∩ Iᶜ) +
      3 * nonFullSeaExConst d * (1+A) * w^(d.toNat-1) := by
  rw [cellCollarExcess,add_assoc]
  exact add_le_add (hole_le s (by linarith only [g.hw]) c K z p)
    (spatial_le g hu hn hρ h64 hsub)

/-- The E-bad price uses the exterior trace on the enlarged box. -/
theorem bad_collar_le (g : Geometry K I P q l A) (s : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (c : Cutoff R w I N φ) (hN : origNonFullRegion K η I p ⊆ N)
    (hz : z ∈ activeCells K I) (hb : p.eBad R η Iᶜ (K.large z)) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤
    badFactor d w ς ζ A * (1 + p.localTrace (K.large z ∩ Iᶜ)) := by
  refine (nonfull_collar_le g s hu hn hρ h64 c (box_subset hz hb.1 hN) p).trans ?_
  have hA := g.A_nonneg
  have hw : 0 < w := by linarith only [g.hw]
  have := nonFullSeaExConst_pos d
  have ht : 0 ≤ 3 * nonFullSeaExConst d * (1+A) * w^(d.toNat-1) := by positivity
  unfold badFactor
  linarith only [hotSimpleConst_nonneg d ς ζ 16,
    mul_nonneg ht (p.localTrace_nonneg (K.large z ∩ Iᶜ))]

/-- No charge for holes off the shell. In particular the order w^(d-1)
term is paid only on boxes counted by the empty-shell statistic. -/
theorem empty_collar_le (g : Geometry K I P q l A) (s : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (c : Cutoff R w I N φ) (hN : origNonFullRegion K η I p ⊆ N)
    (hz : z ∈ activeCells K I) (he : p.eEmpty η Iᶜ (K.large z))
    (hvol : 1 ≤ vol d R (K.large z ∩ Iᶜ)) (hη : η ≤ tolerance d ς ζ) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤ emptyPrice K I A l z := by
  obtain ⟨hsep,hsmall⟩ := tolerance_spec hη
  have hsub := box_subset hz (fun hf => p.not_eFull_and_eEmpty hvol hsep ⟨hf,he⟩) hN
  have hw : 1 ≤ w := by linarith only [g.hw]
  have hr : 1 ≤ R := by linarith only [g.hR]
  unfold emptyPrice
  split
  · refine (nonfull_collar_le g s hu hn hρ h64 c hsub p).trans ?_
    have hh := (mul_le_mul_of_nonneg_left he (hotSimpleConst_nonneg d ς ζ 16)).trans hsmall
    unfold shellFactor
    linarith only [hh,one_le_pow₀ hw (n := d.toNat-1),
      remainder_nonneg d (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hw) l]
  · next hs =>
    rw [cellCollarExcess,add_assoc,hole_off_shell hr s.hζ hsub hs c,zero_add,zero_add]
    exact spatial_off_shell g hu hn hρ h64 hsub hs

end WeakExchange.FullKeepMany
