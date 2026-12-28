-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.PadTrial
import Mathlib

/-! # The seam and the extra volume disappear at fixed test side -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

def nextSide (N L : ℕ) := 2*N * (L/(2*N)+1)

lemma side_lt {N : ℕ} (hn : 0 < N) (L : ℕ) : L < nextSide N L :=
  Nat.lt_mul_div_succ L (by positivity : 0 < 2*N)

lemma side_dvd (N L : ℕ) : N ∣ nextSide N L := dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma even_next {N L : ℕ} (hn : 0 < N) (hL : IsEvenTorusSize L) :
    IsEvenTorusSize (nextSide N L) := by
  refine ⟨hL.1.trans (side_lt hn L).le, ?_⟩
  exact (even_two.mul_right _).mul_right _

lemma next_top {N : ℕ} (hn : 0 < N) : Tendsto (nextSide N) atTop atTop :=
  tendsto_atTop_mono (fun L => (side_lt hn L).le) tendsto_id

lemma volume_ratio (d : Dim) {N : ℕ} (hn : 0 < N) :
    Tendsto (fun L : ℕ => (torusSites d (nextSide N L):ℝ) / torusSites d L)
      atTop (𝓝 1) := by
  have h2 : 0 < 2*N := by positivity
  have hv : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((ratio_length h2).add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hv)).const_mul
    ((2*N:ℕ):ℝ)
  rw [add_zero, mul_one_div, div_self (by positivity)] at h
  have hu : Tendsto (fun L : ℕ => (nextSide N L:ℝ)/(L:ℝ)) atTop (𝓝 1) := by
    refine h.congr fun L => ?_
    unfold nextSide
    push_cast
    ring
  simpa only [torusSites, Nat.cast_pow, div_pow, one_pow] using hu.pow d.toNat

lemma loss_ratio (d : Dim) (N : ℕ) :
    Tendsto (fun L : ℕ => loss d L N / torusSites d L) atTop (𝓝 0) := by
  have hv : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := ((N+2:ℕ):ℝ)) |>.div_atTop hv).const_sub 1
  have ht := (h.pow d.toNat).const_sub 1
  rw [sub_zero,one_pow,sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (N+2)] with L hL
  have hl : 0 < L := by omega
  simp only [loss,torusSites,Nat.cast_pow,Nat.cast_sub hL]
  rw [sub_div,div_self (by positivity : (L:ℝ)^d.toNat ≠ 0), ← div_pow, sub_div,
    div_self (by positivity : (L:ℝ) ≠ 0)]

lemma background_ratio (d : Dim) {J : ℝ} (hj : 0 < J) {L : ℕ → ℕ}
    (he : ∀ i, IsEvenTorusSize (L i)) (ht : Tendsto L atTop atTop) :
    Tendsto (fun i => rawF d J (L i) 0 / (L i:ℝ)^d.toNat) atTop
      (𝓝 (-(J * exchangeDensity d.toNat))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hv : Tendsto (fun i => (L i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    ((tendsto_const_nhds (x := backgroundCost d J)).div_atTop hv)
  rw [Real.dist_eq,sub_neg_eq_add]
  exact raw_zero_bound d hj (he i)

/-- Exact regrouping puts both background energies in per-site units. -/
lemma transfer_eq (d : Dim) (J m A a : ℝ) (N L M h : ℕ) [NeZero L] [NeZero M] :
    transfer d J m A a N L M h =
      A * ((finiteEnergy d J L h - m * holeDensity d L h) +
        rawF d J L 0 / (L:ℝ)^d.toNat +
        surfaceCost d J * (loss d L N / torusSites d L) +
        (a - rawF d J M 0 / (M:ℝ)^d.toNat) *
          ((torusSites d M:ℝ) / torusSites d L)) + loss d L N / torusSites d L := by
  rw [normalized_energy]
  have hl := NeZero.pos L
  have hm := NeZero.pos M
  simp only [transfer,torusSites,holeDensity,Nat.cast_pow]
  field_simp
  ring

theorem transfer_limit {d : Dim} {J m A a x : ℝ} {N : ℕ} (hn : 0 < N)
    (hj : 0 < J) (hx : x ∈ Set.Icc (0:ℝ) 1) (he : energy d J x = m*x)
    {L h : ℕ → ℕ} (hL : ∀ i, IsEvenTorusSize (L i)) (hh : ∀ i, h i ≤ torusSites d (L i))
    (ht : Tendsto L atTop atTop) (hd : Tendsto (fun i => holeDensity d (L i) (h i)) atTop (𝓝 x)) :
    Tendsto (fun i => transfer d J m A a N (L i) (nextSide N (L i)) (h i)) atTop (𝓝 (A*a)) := by
  have hem := fun i => even_next hn (hL i)
  have htm := (next_top hn).comp ht
  have hraw := background_ratio d hj hL ht
  have hraw' := background_ratio d hj hem htm
  have hfin := (thermodynamic d hj).1 x hx L h (fun i => ⟨hL i,hh i⟩) ht hd
  have hvol := (volume_ratio d hn).comp ht
  have hloss := (loss_ratio d N).comp ht
  have hsum := (((((hfin.sub (hd.const_mul m)).add hraw).add
    (hloss.const_mul (surfaceCost d J))).add
      ((hraw'.const_sub a).mul hvol)).const_mul A).add hloss
  rw [he,sub_self,zero_add,mul_zero,add_zero,mul_one,add_zero] at hsum
  have hz : -(J * exchangeDensity d.toNat) + (a - -(J * exchangeDensity d.toNat)) = a := by ring
  rw [hz] at hsum
  exact hsum.congr fun i => by
    let _ : NeZero (L i) := ⟨even_size_ne_zero (hL i)⟩
    let _ : NeZero (nextSide N (L i)) := ⟨even_size_ne_zero (hem i)⟩
    exact (transfer_eq d J m A a N (L i) (nextSide N (L i)) (h i)).symm

end WeakExchange.Pad
