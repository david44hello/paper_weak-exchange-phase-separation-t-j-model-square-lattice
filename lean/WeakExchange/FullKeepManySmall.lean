-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyPrice
import Mathlib

/-! # E-empty boxes with arbitrarily small exterior intersection -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

/-- A deep exterior site forces at least a unit of rescaled exterior
volume in the large box. No assumption on the thickness of Iᶜ is needed. -/
lemma vol_of_deep (g : Geometry K I P q l A) (hx : x ∈ K.box z)
    (hdeep : 3 < rescaledDist R I x) : 1 ≤ vol d R (K.large z ∩ Iᶜ) := by
  have hr : 0 < R := by linarith only [g.hR]
  have hwR := mul_le_mul_of_nonneg_right g.hw hr.le
  have hceil := Nat.ceil_lt_add_one hr.le
  have hqL : (q:ℝ) ≤ L := Nat.cast_le.mpr (by have := g.h2q; omega)
  have hL : ⌈R⌉₊ ≤ L := Nat.cast_le.mp
    (show (⌈R⌉₊:ℝ) ≤ L by linarith only [hceil,hqL,g.hwq,hwR,g.hR])
  have hpos : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr hr
  have hxx : x ∈ cube ⌈R⌉₊ x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => by simpa using hpos⟩
  have hsub : cube ⌈R⌉₊ x ⊆ K.large z ∩ Iᶜ := by
    intro y hy
    have hxy : (torusMaxDist x y:ℝ) ≤ ⌈R⌉₊ :=
      Nat.cast_le.mpr (GluePrice.torusMaxDist_le_of_mem_cube hxx hy)
    refine Finset.mem_inter.mpr ⟨mem_of_away_compl_of_dist_lt
      (K.box_subset_away_large_compl z hx) (by linarith only [hxy,hceil,hwR,g.hR]),?_⟩
    refine Finset.mem_compl.mpr fun hi => ?_
    have hd : 3*R < (distSet x I:ℝ) := (lt_div_iff₀ hr).mp hdeep
    have hle : (distSet x I:ℝ) ≤ (torusMaxDist x y:ℝ) := Nat.cast_le.mpr (distSet_le_of_mem x hi)
    linarith only [hd,hle,hxy,hceil,g.hR]
  rw [vol,le_div_iff₀ (pow_pos hr _),one_mul]
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
  rw [Whitney.cube_card hL,Nat.cast_pow]
  exact pow_le_pow_left₀ hr.le (Nat.le_ceil R) _

lemma small_spatial (g : Geometry K I P q l A) (hv : vol d R (K.large z ∩ Iᶜ) < 1)
    (ρ : ℝ) (u : Spinor) (N : Region d L) (n : Sites d L → Fin 3 → ℝ) :
    spatial K l ρ u I N n P z ≤ 4 * d.toReal := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hd := Sec1.dim_toReal_pos d
  have hsub : K.box z ∩ Iᶜ ⊆ K.large z ∩ Iᶜ := by
    refine Finset.inter_subset_inter ?_ (Finset.Subset.refl _)
    exact fun _ hx => mem_of_away_compl (by positivity) (K.box_subset_away_large_compl z hx)
  have hv' : vol d R (K.box z ∩ Iᶜ) ≤ 1 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (pow_nonneg hr.le _)).trans hv.le
  have hpt (x : Sites d L) (hx : x ∈ K.box z ∩ Iᶜ) : point R w l ρ u I N n P x ≤ 4*d.toReal := by
    have hx3 := le_of_not_gt fun h => hv.not_ge (vol_of_deep g (Finset.mem_inter.mp hx).1 h)
    have hψ := seaWeightOne_of_le_w hw (blochVec u) N n
      (show rescaledDist R I x ≤ w by linarith only [hx3,g.hw])
    have hzero (a : Fin d.toNat) : sideBond R w u I N n x (x + Pi.single a 1) = 0 := by
      have hxy := (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans
        (show 1 ≤ R by linarith only [g.hR])
      have hy := seaWeightOne_of_le_w hw (blochVec u) N n
        (show rescaledDist R I (x + Pi.single a 1) ≤ w by
          linarith only [g.hw,hx3,(abs_le.mp (depth_step hr I hxy)).1])
      simp [sideBond,seaBondTerm,hψ,hy]
    simp only [point,hψ,hzero,Finset.sum_const_zero,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0)]
    split
    · exact div_le_self (by positivity) (Nat.one_le_cast.mpr g.hl)
    · linarith only [Sec1.exchangeDensity_le_two_dim d,hd]
  rw [spatial_eq]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (pow_nonneg hr.le _)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity) hv'

private lemma small_le_shell (g : Geometry K I P q l A) :
    1 + 4 * d.toReal ≤ shellFactor d A * w^(d.toNat-1) := by
  have hn := nonFullSeaExConst_pos d
  have hl := mul_le_mul_of_nonneg_left (show 1 ≤ 1+A by linarith only [g.A_nonneg]) hn.le
  have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  have hd' : 16 * (d.toNat:ℝ) ≤ nonFullSeaExConst d := by
    have := seaThetaGradConst_pos d
    unfold nonFullSeaExConst
    exact le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4))
      (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_right (shellFactor_pos g.A_nonneg d).le
    (one_le_pow₀ (by linarith only [g.hw] : 1 ≤ w)))
  unfold shellFactor
  linarith only [hd,hd',hl,hn]

/-- Active empty boxes of either construction, including boxes with a
small exterior sliver for which E-full and E-empty need not be disjoint. -/
theorem empty_collar_le_active {φ : Sites d L → ℝ} (g : Geometry K I P q l A)
    (sc : Scales d L R ς ζ μ kc) (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1)
    (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (c : Cutoff R w I N φ)
    (hN : origNonFullRegion K η I p ⊆ N) (hz : z ∈ activeCells K I)
    (he : p.eEmpty η Iᶜ (K.large z)) (hη : η ≤ tolerance d ς ζ) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤ emptyPrice K I A l z := by
  rcases le_or_gt 1 (vol d R (K.large z ∩ Iᶜ)) with hv|hv
  · exact empty_collar_le g sc hu hn hρ h64 c hN hz he hv hη
  obtain ⟨_,x,hx,hi,_⟩ := Finset.mem_filter.mp hz
  have hs : MeetsShell K I z :=
    ⟨x,hx,hi,Or.inl (le_of_not_gt fun h => hv.not_ge (vol_of_deep g hx h))⟩
  have hh := (hole_le sc (by linarith only [g.hw]) c K z p).trans
    ((mul_le_mul_of_nonneg_left he (hotSimpleConst_nonneg d ς ζ 16)).trans (tolerance_spec hη).2)
  rw [cellCollarExcess,add_assoc,emptyPrice,ite_eq_left hs]
  refine (add_le_add hh (small_spatial g hv ρ u N n)).trans ?_
  exact (small_le_shell g).trans (le_add_of_nonneg_right
    (remainder_nonneg d (by linarith only [g.hR]) (by linarith only [g.hw]) l))

end WeakExchange.FullKeepMany
