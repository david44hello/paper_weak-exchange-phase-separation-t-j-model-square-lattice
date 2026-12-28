-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManySea
import Mathlib

/-! # Empty cells away from the two exterior shells -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

/-- Exactly the exterior shells counted in the empty-cell sample. -/
def MeetsShell (K : Cells d L R w) (I : Region d L) (z : Sites d L) : Prop :=
  ∃ t ∈ K.box z, t ∉ I ∧ (rescaledDist R I t ≤ 3 ∨
    (4*w-1 ≤ rescaledDist R I t ∧ rescaledDist R I t ≤ 4*w+1))

lemma split_depth (hs : ¬ MeetsShell K I z) (hx : x ∈ K.box z) (he : x ∉ I) :
    3 < rescaledDist R I x ∧ (rescaledDist R I x < 4*w-1 ∨ 4*w+1 < rescaledDist R I x) := by
  have h := fun h => hs ⟨x,hx,he,h⟩
  exact ⟨lt_of_not_ge (fun h' => h (Or.inl h')), by
    by_cases ht : rescaledDist R I x < 4*w-1
    · exact Or.inl ht
    · exact Or.inr (lt_of_not_ge fun h' => h (Or.inr ⟨le_of_not_gt ht,h'⟩))⟩

def faceWidth (R : ℝ) (l : ℕ) := (2*(l:ℝ)+5)/R

lemma inside_of_not_face (hr : 0 < R) (hx : x ∈ K.box z)
    (hf : x ∉ cellFaceShell K (faceWidth R l) z)
    (hy : (torusMaxDist x y : ℝ) ≤ 2*(l:ℝ)+4) : y ∈ K.box z := by
  have ha : x ∈ away d (faceWidth R l * R) (K.box z)ᶜ := by
    by_contra h
    exact hf (Finset.mem_filter.mpr ⟨hx,h⟩)
  refine mem_of_away_compl_of_dist_lt ha ?_
  rw [faceWidth,div_mul_cancel₀ _ hr.ne']
  linarith only [hy]

lemma depth_step (hr : 0 < R) (I : Region d L) (h : (torusMaxDist x y : ℝ) ≤ R) :
    |rescaledDist R I x - rescaledDist R I y| ≤ 1 :=
  (abs_rescaledDist_sub_le hr I x y).trans ((div_le_one hr).mpr h)

/-- A partition element through a low site can fail to be selected only
within a partition diameter plus two lattice steps of a box face. -/
lemma mem_antiferro (g : Geometry K I P q l A) (hsub : K.box z ⊆ N)
    (hs : ¬ MeetsShell K I z) (hx : x ∈ K.box z) (he : x ∉ I)
    (hlo : rescaledDist R I x < 4*w-1) (hf : x ∉ cellFaceShell K (faceWidth R l) z) :
    x ∈ (antiferroCells R w I N P).biUnion id := by
  have hr : 0 < R := by linarith only [g.hR]
  have hx3 := (split_depth hs hx he).1
  obtain ⟨D,hD,hxD⟩ := g.cover x (Finset.mem_compl.mpr he)
  have ha (y : Sites d L) (hy : y ∈ thicken d 2 D) :
      y ∈ N ∩ (Iᶜ.filter fun t => 3 ≤ rescaledDist R I t ∧ rescaledDist R I t ≤ 4*w-1) := by
    obtain ⟨v,hv,hyv⟩ := (Finset.mem_filter.mp hy).2
    have hxy : (torusMaxDist x y : ℝ) ≤ 2*(l:ℝ)+4 := by
      have hxv : (torusMaxDist x v : ℝ) ≤ 2*(l:ℝ)+2 := by
        exact_mod_cast g.diam D hD x hxD v hv
      have ht : (torusMaxDist x y : ℝ) ≤ (torusMaxDist x v : ℝ) + (torusMaxDist v y : ℝ) := by
        exact_mod_cast GluePrice.torusMaxDist_triangle x v y
      rw [torusMaxDist_comm' y v] at hyv
      linarith only [hxv,ht,hyv]
    have hyK := inside_of_not_face hr hx hf hxy
    obtain ⟨hl,hu⟩ := abs_le.mp (depth_step hr I (hxy.trans ((div_le_one hr).mp g.hlR)))
    have hyI : y ∉ I := fun h => by
      rw [rescaledDist_eq_zero_of_mem R h] at hu
      linarith only [hu,hx3]
    obtain ⟨hy3,hy4⟩ := split_depth hs hyK hyI
    exact Finset.mem_inter.mpr ⟨hsub hyK, Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr hyI,hy3.le,(hy4.resolve_right (by linarith only [hl,hlo])).le⟩⟩
  refine Finset.mem_biUnion.mpr ⟨D,Finset.mem_filter.mpr ⟨hD,?_,fun y => ha y⟩,hxD⟩
  intro y hy
  have ht : y ∈ thicken d 2 D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,y,hy,by simp [torusMaxDist_self']⟩
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp (ha y ht)).2).1

lemma low_bond (hR : 1 ≤ R) (hxN : x ∈ N) (hlo : rescaledDist R I x < 4*w-1)
    (u : Spinor) (n : Sites d L → Fin 3 → ℝ) (a : Fin d.toNat) :
    sideBond R w u I N n x (x + Pi.single a 1) = 0 := by
  let y := x + Pi.single a 1
  have hr := zero_lt_one.trans_le hR
  have hxy : (torusMaxDist x y : ℝ) ≤ R :=
    (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans hR
  have hy : rescaledDist R I y ≤ 4*w := by
    linarith only [hlo,(abs_le.mp (depth_step hr I hxy)).1]
  have hgy : gWeight R N y = 0 :=
    gWeight_eq_zero_of_near hr hxN (by rwa [torusMaxDist_comm'])
  change sideBond R w u I N n x y = 0
  simp [sideBond,seaBondTerm,seaWeightOne,hy,show rescaledDist R I x ≤ 4*w by linarith,
    gWeight_eq_zero_of_mem hr hxN,hgy]

lemma high_bond (g : Geometry K I P q l A) (hu : sq2 u = 1)
    (hn : ∀ t, vecNormSq (n t) = 1) (hsub : K.box z ⊆ N)
    (hs : ¬ MeetsShell K I z) (hx : x ∈ K.box z) (hhi : 4*w+1 < rescaledDist R I x)
    (a : Fin d.toNat) :
    sideBond R w u I N n x (x + Pi.single a 1) ≤
      if x ∈ cellFaceShell K (faceWidth R l) z then 1 else 0 := by
  let y := x + Pi.single a 1
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hxy : (torusMaxDist x y : ℝ) ≤ 1 := Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)
  have hxyR := hxy.trans (show 1 ≤ R by linarith only [g.hR])
  have hy4 : 4*w < rescaledDist R I y := by
    linarith only [hhi,(abs_le.mp (depth_step hr I hxyR)).2]
  have htx : turnedDirOne R w u I n x = blochVec u :=
    turnedDirOne_of_three_w_le hw hu hn (by linarith only [hhi,hw])
  have hty : turnedDirOne R w u I n y = blochVec u :=
    turnedDirOne_of_three_w_le hw hu hn (by linarith only [hy4,hw])
  have hψx := seaWeightOne_of_four_w_add_one_le (blochVec u) N n hhi.le
  have hdeep : 4*w ≤ rescaledDist R I x ∧ 4*w ≤ rescaledDist R I y :=
    ⟨by linarith only [hhi],hy4.le⟩
  change sideBond R w u I N n x y ≤ _
  simp only [sideBond,seaBondTerm,htx,hty,hψx,ite_eq_left hdeep,sub_self,vecNormSq,
    Pi.zero_apply,zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,mul_zero,add_zero]
  split
  · have hgy : gWeight R N y = 0 :=
      gWeight_eq_zero_of_near hr (hsub hx) (by rwa [torusMaxDist_comm'])
    have hle : |seaWeightOne R w (blochVec u) I N n y - 1| ≤ 1/R := by
      rw [seaWeightOne_eq_max hw,hgy,mul_zero,zero_mul,max_eq_right (ramp01_mem_Icc _).1]
      conv_lhs =>
        rw [← ramp01_of_one_le (show 1 ≤ rescaledDist R I x - 4*w by linarith only [hhi])]
      refine (abs_ramp01_sub_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right,abs_sub_comm]
      exact (abs_rescaledDist_sub_le hr I x y).trans (div_le_div_of_nonneg_right hxy hr.le)
    rw [← mul_pow, ← sq_abs,abs_mul,abs_of_pos hr]
    refine pow_le_one₀ (by positivity) ?_
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp hle
  · next hf =>
    have hyK := inside_of_not_face hr hx hf (hxy.trans (by linarith [Nat.cast_nonneg (α := ℝ) l]))
    have hyI : y ∉ I := fun h => by
      rw [rescaledDist_eq_zero_of_mem R h] at hy4
      linarith only [hw,hy4]
    have hy := (split_depth hs hyK hyI).2.resolve_left (by linarith only [hy4])
    rw [seaWeightOne_of_four_w_add_one_le _ _ _ hy.le,sub_self]
    simp

def faceCost (d : Dim) := exchangeDensity d.toNat + 64 * d.toNat

lemma faceCost_nonneg (d : Dim) : 0 ≤ faceCost d :=
  add_nonneg (Sec1.exchangeDensity_pos d).le (by positivity)

lemma point_off_shell (g : Geometry K I P q l A) (hu : sq2 u = 1)
    (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hsub : K.box z ⊆ N) (hs : ¬ MeetsShell K I z) (hx : x ∈ K.box z ∩ Iᶜ) :
    point R w l ρ u I N n P x ≤ 4*d.toReal/(l:ℝ) +
      (if x ∈ cellFaceShell K (faceWidth R l) z then faceCost d else 0) := by
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hx
  have hI := Finset.mem_compl.mp he
  have ha := Sec1.exchangeDensity_pos d
  have hd := Sec1.dim_toReal_pos d
  have hrate : 0 ≤ 4*d.toReal/(l:ℝ) := by positivity
  rcases (split_depth hs hk hI).2 with hlo|hhi
  · have hzero := low_bond (by linarith only [g.hR] : 1 ≤ R) (hsub hk) hlo u n
    have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (sq_nonneg (seaWeightOne R w (blochVec u) I N n x))
    simp only [point,hzero,Finset.sum_const_zero,mul_zero,add_zero]
    by_cases hf : x ∈ cellFaceShell K (faceWidth R l) z
    · rw [ite_eq_left hf,faceCost]
      split <;> linarith only [hneg,hrate,ha,Nat.cast_nonneg (α := ℝ) d.toNat]
    · rw [ite_eq_right hf,ite_eq_left (mem_antiferro g hsub hs hk hI hlo hf)]
      linarith only [hneg]
  · have hb := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      high_bond g hu hn hsub hs hk hhi a
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    have hm := mul_le_mul_of_nonneg_left hb hρ
    rw [point,seaWeightOne_of_four_w_add_one_le _ _ _ hhi.le,one_pow,mul_one]
    by_cases hf : x ∈ cellFaceShell K (faceWidth R l) z
    · rw [ite_eq_left hf,mul_one] at hm
      rw [ite_eq_left hf,faceCost]
      have hcap := hm.trans (mul_le_mul_of_nonneg_right h64 (Nat.cast_nonneg _))
      split <;> linarith only [ha,hrate,hcap]
    · rw [ite_eq_right hf,mul_zero,mul_zero] at hm
      rw [ite_eq_right hf]
      split <;> linarith only [ha,hrate,hm]

/-- Exchange rate plus the cost of the partition-width face strip.
For fixed w these vanish as l tends to infinity and l/R tends to zero. -/
def remainder (d : Dim) (R w : ℝ) (l : ℕ) :=
  4*d.toReal/(l:ℝ) * (w/4)^d.toNat +
    faceCost d * (2 * (d.toNat:ℝ) * (faceWidth R l + 1/R) * (w/4)^(d.toNat-1))

lemma remainder_nonneg (d : Dim) (hr : 0 < R) (hw : 0 < w) (l : ℕ) :
    0 ≤ remainder d R w l := by
  have := Sec1.dim_toReal_pos d
  have hf := faceCost_nonneg d
  unfold remainder faceWidth
  positivity

theorem spatial_off_shell (g : Geometry K I P q l A) (hu : sq2 u = 1)
    (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hsub : K.box z ⊆ N) (hs : ¬ MeetsShell K I z) :
    spatial K l ρ u I N n P z ≤ remainder d R w l := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have hd := Sec1.dim_toReal_pos d
  let E := K.box z ∩ Iᶜ
  let B := cellFaceShell K (faceWidth R l) z
  have hv : vol d R E ≤ (w/4)^d.toNat :=
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (show E ⊆ K.box z from Finset.inter_subset_left)))
      (pow_nonneg hr.le _)).trans (K.vol_box_le hr z)
  have hB := vol_cell_faceShell_le hr hw.le (r₀ := faceWidth R l) (by unfold faceWidth; positivity)
    K g.h2k z
  have hcard : ((E.filter fun x => x ∈ B).card:ℝ) ≤ B.card :=
    Nat.cast_le.mpr (Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2)
  rw [spatial_eq]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := E) fun _ hx =>
    point_off_shell g hu hn hρ h64 hsub hs hx) (pow_nonneg hr.le _)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,add_div]
  unfold remainder
  refine add_le_add ?_ ?_
  · rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  · rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hcard (pow_nonneg hr.le _)).trans hB) (faceCost_nonneg d)

end WeakExchange.FullKeepMany
