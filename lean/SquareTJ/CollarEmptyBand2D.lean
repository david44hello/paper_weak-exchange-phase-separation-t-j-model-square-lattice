-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SeaLocal
public import WeakExchange.GluePriceExchange
import Mathlib

/-! # The one-body sea price on a cell contained in the non-full region

On a bond starting in the cell, both endpoints have zero non-full cutoff.
The sea amplitude is the unit ramp there. Its varying part lies beyond the
end of the turn, so controlling the direction field along the cell is unnecessary.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.EmptyBand
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState TruncatedPair
open HubbardTexture (sq2)
open scoped BigOperators

variable {L q : ℕ} [NeZero L] {R w : ℝ} {I N Y : Region .d2 L}
  {u : Spinor} {n : Sites .d2 L → Fin 3 → ℝ}

def shell (K : Cells .d2 L R w) (I : Region .d2 L) (z : Sites .d2 L) (a b : ℝ) :=
  (K.box z).filter fun x =>
    x ∉ I ∧ a ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ b

variable (K : Cells .d2 L R w) (z : Sites .d2 L)
  (hR : 1 ≤ R) (hw : 24 ≤ w) (h2q : 2*q < L) (hq : 1000*w*R ≤ q)
  (hplanes : ∀ c : Sites .d2 L, ∀ j, ((planes .d2 I (cube q c) j).card : ℝ) ≤ 10)

include hR hw h2q hq hplanes in
lemma shell_vol {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 5*w) :
    vol .d2 R (shell K I z a b) ≤ 360*(b-a+2)*(w/4)^1 := by
  have hr := zero_lt_one.trans_le hR
  have hp : 0 < w := by linarith
  have hk : K.k ≤ q := by
    exact_mod_cast (show (K.k : ℝ) ≤ q by nlinarith [K.size.2])
  have hbq : b*R ≤ (q : ℝ) := by nlinarith
  refine (vol_rescaledShell_cube_le (by omega) h2q K.pos hk hr ha hab hbq hplanes z).trans ?_
  have hd : 2/R ≤ 2 := (div_le_self (by norm_num) hR)
  have ht : (K.k : ℝ)/R ≤ w/4 := (div_le_iff₀ hr).mpr (by linarith [K.size.2])
  norm_num [Dim.toNat]
  have : 0 ≤ b-a+2 := by linarith
  gcongr

private lemma w1_eq (w : ℝ) : (w/4)^1 = w^1/4 := by rw [pow_one, pow_one]

omit [NeZero L] in
private lemma sum_supported {A B : Region .d2 L} {f : Sites .d2 L → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ x ∈ A, x ∈ B → f x ≤ C) (hz : ∀ x ∈ A, x ∉ B → f x = 0) :
    ∑ x ∈ A, f x ≤ (B.card : ℝ)*C := by
  have he : ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x :=
    Finset.sum_subset Finset.inter_subset_left fun x hx hx' =>
      hz x hx (fun hb => hx' (Finset.mem_inter.mpr ⟨hx,hb⟩))
  rw [← he]
  calc
    _ ≤ ∑ _x ∈ A ∩ B, C :=
      Finset.sum_le_sum fun x hx => h x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hc

lemma volume_support (hi : I.Nonempty) (hN : K.box z ⊆ N)
    (p : Fin 3 → ℝ) (n : Sites .d2 L → Fin 3 → ℝ)
    {x : Sites .d2 L} (hx : x ∈ K.box z) (ho : x ∈ collarOmegaE R w I N)
    (hr : 0 < R) (he : x ∉ shell K I z 0 3 ∪ shell K I z (4*w) (4*w+1)) :
    1 - (seaWeightOne R w p I N n x)^2 = 0 := by
  obtain ⟨hext,hout⟩ := Finset.mem_filter.mp ho
  rw [intDist_eq hi] at hout
  have hg : 3 < rescaledDist R I x := lt_of_not_ge fun hl =>
    he (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hx,Finset.mem_compl.mp hext,rescaledDist_nonneg hr I x,hl⟩))
  have hh : 4*w < rescaledDist R I x :=
    lt_of_not_ge fun hl => hout ⟨hN hx,hg.le,hl⟩
  have hd : 4*w+1 < rescaledDist R I x := lt_of_not_ge fun hl =>
    he (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hx,Finset.mem_compl.mp hext,hh.le,hl⟩))
  rw [seaWeightOne_of_four_w_add_one_le p N n hd.le,one_pow,sub_self]

include hR hw h2q hq hplanes in
/-- Only the shells of widths three and one contribute to the volume price. -/
theorem volume_le (hi : I.Nonempty) (hN : K.box z ⊆ N) (hY : Y ⊆ K.box z)
    (p : Fin 3 → ℝ) (n : Sites .d2 L → Fin 3 → ℝ) :
    (∑ x ∈ Y ∩ collarOmegaE R w I N, (1 - (seaWeightOne R w p I N n x)^2)) / R^2 ≤
      720*w^1 := by
  have hr := zero_lt_one.trans_le hR
  let A := shell K I z 0 3
  let B := shell K I z (4*w) (4*w+1)
  have hs := sum_supported (A := Y ∩ collarOmegaE R w I N) (B := A ∪ B)
    (f := fun x => 1 - (seaWeightOne R w p I N n x)^2) zero_le_one
    (fun _ _ _ => sub_le_self _ (sq_nonneg _))
    (fun _ hx => volume_support K z hi hN p n (hY (Finset.mem_inter.mp hx).1)
      (Finset.mem_inter.mp hx).2 hr)
  rw [mul_one] at hs
  have hu : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast Finset.card_union_le A B
  refine (div_le_div_of_nonneg_right (hs.trans hu) (by positivity : 0 ≤ R^2)).trans ?_
  rw [add_div]
  have ha := shell_vol K z hR hw h2q hq hplanes (a := 0) (b := 3)
    le_rfl (by norm_num) (by linarith)
  have hb := shell_vol K z hR hw h2q hq hplanes (a := 4*w) (b := 4*w+1)
    (by linarith) (by linarith) (by linarith)
  exact (add_le_add ha hb).trans_eq (by ring)

section Bond
variable {x y : Sites .d2 L}

omit [NeZero L] in
lemma weight_eq_ramp (hg : gWeight R N x = 0) (w : ℝ) (I : Region .d2 L)
    (p : Fin 3 → ℝ) (n : Sites .d2 L → Fin 3 → ℝ) :
    seaWeightOne R w p I N n x = ramp01 (rescaledDist R I x - 4*w) := by
  unfold seaWeightOne
  split
  · next h => rw [hg,mul_zero,zero_mul,ramp01_of_nonpos (sub_nonpos.mpr h)]
  · rw [hg,zero_mul,max_eq_right (ramp01_mem_Icc _).1]

include hR in
private lemma near_step (hx : x ∈ N) (he : torusMaxDist x y ≤ 1) :
    gWeight R N x = 0 ∧ gWeight R N y = 0 := by
  have hr := zero_lt_one.trans_le hR
  refine ⟨gWeight_eq_zero_of_mem hr hx,gWeight_eq_zero_of_near hr hx ?_⟩
  rw [torusMaxDist_comm']
  exact (Nat.cast_le_one.mpr he).trans hR

include hR in
lemma ramp_step (hx : x ∈ N) (he : torusMaxDist x y ≤ 1)
    (w : ℝ) (I : Region .d2 L) (p : Fin 3 → ℝ) (n : Sites .d2 L → Fin 3 → ℝ) :
    let ψ := seaWeightOne R w p I N n
    |R*(ψ y - ψ x)| ≤ 1 := by
  have hr := zero_lt_one.trans_le hR
  obtain ⟨hg,hg'⟩ := near_step hR hx he
  dsimp only
  rw [weight_eq_ramp hg,weight_eq_ramp hg',abs_mul,abs_of_pos hr,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_ramp01_sub_le _ _) hr.le).trans ?_
  rw [sub_sub_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left (abs_rescaledDist_sub_le hr I x y) hr.le).trans ?_
  rw [mul_div_cancel₀ _ hr.ne']
  exact Nat.cast_le_one.mpr he

include hR in
private lemma depth_step (he : torusMaxDist x y ≤ 1) (I : Region .d2 L) :
    |rescaledDist R I x - rescaledDist R I y| ≤ 1 := by
  have hr := zero_lt_one.trans_le hR
  exact (abs_rescaledDist_sub_le hr I x y).trans
    ((div_le_one hr).mpr ((Nat.cast_le_one.mpr he).trans hR))

include hR hw in
/-- Away from the enlarged ramp shell both endpoints have amplitude zero,
or both are in the constant far sea. This also covers starts inside I. -/
lemma outside_ramp (hx : x ∈ K.box z) (hxN : x ∈ N) (he : torusMaxDist x y ≤ 1)
    (hout : x ∉ shell K I z (4*w-1) (4*w+2))
    (p : Fin 3 → ℝ) (n : Sites .d2 L → Fin 3 → ℝ) :
    let ψ := seaWeightOne R w p I N n
    (ψ x = 0 ∧ ψ y = 0) ∨ (Far R w I x ∧ Far R w I y) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (depth_step hR he I)
  by_cases hl : 4*w-1 ≤ rescaledDist R I x
  · have hi : x ∉ I := fun h => by linarith [rescaledDist_eq_zero_of_mem R h]
    have hh : 4*w+2 < rescaledDist R I x := lt_of_not_ge fun h =>
      hout (Finset.mem_filter.mpr ⟨hx,hi,hl,h⟩)
    right
    unfold Far
    constructor <;> linarith
  · obtain ⟨hg,hg'⟩ := near_step hR hxN he
    left
    rw [weight_eq_ramp hg,weight_eq_ramp hg']
    constructor <;> apply ramp01_of_nonpos <;> linarith

include hR hw in
/-- On the enlarged ramp shell both directions have finished turning.
Only the scalar difference and the partition term can contribute. -/
lemma bond_cap (hx : x ∈ N) (he : torusMaxDist x y ≤ 1)
    (hl : 4*w-1 ≤ rescaledDist R I x) (hu : sq2 u = 1)
    (hn : ∀ v, vecNormSq (n v) = 1) :
    sideBond R w u I N n x y ≤ 1 + seaPartGradConst .d2 := by
  have hp : 0 < w := by linarith
  have hd := (abs_le.mp (depth_step hR he I)).2
  have ht (v : Sites .d2 L) (hv : 3*w ≤ rescaledDist R I v) :=
    turnedDirOne_of_three_w_le hp hu hn hv
  have hx' := ht x (by linarith)
  have hy' := ht y (by linarith)
  let ψ := seaWeightOne R w (blochVec u) I N n
  have hs : R^2 * (ψ y - ψ x)^2 ≤ 1 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (ramp_step hR hx he w I (blochVec u) n)
  have hψ (v) : (ψ v)^2 ≤ 1 := by
    have hm : ψ v ∈ Set.Icc (0:ℝ) 1 := seaWeightOne_mem_Icc ..
    exact pow_le_one₀ hm.1 hm.2
  have hc := seaPartGradConst_pos .d2
  have hc' : seaPartGradConst .d2 / w^2 ≤ seaPartGradConst .d2 :=
    div_le_self hc.le (one_le_pow₀ (by linarith))
  have hz : vecNormSq 0 = 0 := by simp [vecNormSq]
  simp only [sideBond,seaBondTerm,hx',hy',sub_self,hz,mul_zero,add_zero]
  refine add_le_add hs ?_
  have hm : (1/2:ℝ) * ((ψ x)^2 + (ψ y)^2) ≤ 1 := by linarith only [hψ x,hψ y]
  refine (mul_le_of_le_one_left (by split <;> positivity) hm).trans ?_
  split
  · exact hc.le
  · exact hc'

end Bond

include hR hw h2q hq hplanes in
private lemma sum_ramp_shell (f : Sites .d2 L → Sites .d2 L → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x ∈ Y, ∀ y, torusMaxDist x y ≤ 1 →
      4*w-1 ≤ rescaledDist R I x → f x y ≤ C)
    (hz : ∀ x ∈ Y, ∀ y, torusMaxDist x y ≤ 1 →
      x ∉ shell K I z (4*w-1) (4*w+2) → f x y = 0) :
    (∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, f x (x + Pi.single a 1)) / R^2 ≤
      900*C*w^1 := by
  have hr := zero_lt_one.trans_le hR
  let T := shell K I z (4*w-1) (4*w+2)
  have hsum (a : Fin Dim.d2.toNat) :
      ∑ x ∈ Y, f x (x + Pi.single a 1) ≤ (T.card : ℝ)*C :=
    sum_supported hc
      (fun x hx ht => h x hx _ (torusMaxDist_add_single_le_one x a)
        (Finset.mem_filter.mp ht).2.2.1)
      (fun x hx => hz x hx _ (torusMaxDist_add_single_le_one x a))
  have hall := Finset.sum_le_sum (s := Finset.univ) fun a _ => hsum a
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    show (Dim.d2.toNat : ℝ) = 2 by norm_num [Dim.toNat]] at hall
  have hv : 2 * vol .d2 R T ≤ 900*w^1 := by
    have ht := shell_vol K z hR hw h2q hq hplanes (a := 4*w-1) (b := 4*w+2)
      (by linarith) (by linarith) (by linarith)
    unfold T
    linarith only [ht, w1_eq w]
  refine (div_le_div_of_nonneg_right hall (by positivity : 0 ≤ R^2)).trans ?_
  change 2 * ((T.card : ℝ)*C) / R^2 ≤ _
  change 2 * ((T.card : ℝ) / R^2) ≤ _ at hv
  calc
    _ = 2 * ((T.card : ℝ) / R^2) * C := by ring
    _ ≤ 900*w^1*C := mul_le_mul_of_nonneg_right hv hc
    _ = _ := by ring

include hR hw h2q hq hplanes in
/-- Squared, scaled nearest-neighbor differences on any subset of the cell. -/
theorem ramp_energy_le (hN : K.box z ⊆ N) (hY : Y ⊆ K.box z)
    (p : Fin 3 → ℝ) (n : Sites .d2 L → Fin 3 → ℝ) :
    let ψ := seaWeightOne R w p I N n
    (∑ a : Fin Dim.d2.toNat, ∑ x ∈ Y, (R * (ψ (x + Pi.single a 1) - ψ x))^2) / R^2 ≤
      900*w^1 := by
  intro ψ
  have h := sum_ramp_shell K z hR hw h2q hq hplanes (Y := Y)
    (fun x y => (R * (ψ y - ψ x))^2) zero_le_one
  rw [mul_one] at h
  refine h ?_ ?_
  · intro x hx y he _
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (ramp_step hR (hN (hY hx)) he w I p n)
  · intro x hx y he hout
    unfold ψ
    rcases outside_ramp K z hR hw (hY hx) (hN (hY hx)) he hout p n with ⟨hx0,hy0⟩|⟨hx1,hy1⟩
    · simp [hx0,hy0]
    · simp [seaWeightOne_of_four_w_add_one_le p N n hx1,
        seaWeightOne_of_four_w_add_one_le p N n hy1]

include hR hw h2q hq hplanes in
/-- The entire side-bond sum, including the partition term, is of surface order. -/
theorem edgeSum_le (hN : K.box z ⊆ N) (hY : Y ⊆ K.box z)
    (hu : sq2 u = 1) (hn : ∀ v, vecNormSq (n v) = 1) :
    edgeSum R w I N u n Y / R^2 ≤ 900*(1 + seaPartGradConst .d2)*w^1 := by
  have hc := seaPartGradConst_pos .d2
  refine sum_ramp_shell K z hR hw h2q hq hplanes (sideBond R w u I N n)
    (by positivity) ?_ ?_
  · exact fun x hx _ he hl => bond_cap hR hw (hN (hY hx)) he hl hu hn
  · intro x hx y he hout
    rcases outside_ramp K z hR hw (hY hx) (hN (hY hx)) he hout (blochVec u) n with
      ⟨hx0,hy0⟩|⟨hx1,hy1⟩
    · simp [sideBond,seaBondTerm,hx0,hy0]
    · exact Far.side_zero hx1 hy1 (by linarith) hu hn N

def seaFactor : ℝ :=
  720 * exchangeDensity 2 + 9 * densityCap .d2 * (900 * (1 + seaPartGradConst .d2))

lemma seaFactor_pos : 0 < seaFactor := by
  have ha : 0 < exchangeDensity 2 := Sec1.exchangeDensity_pos .d2
  have hd := densityCap_pos .d2
  have hc := seaPartGradConst_pos .d2
  unfold seaFactor
  positivity

include hR hw h2q hq hplanes in
/-- A non-full or forced-hot cell pays a uniform multiple of w for its
whole local sea price. No slow variation of the unit field is needed. -/
theorem localSea_le (hi : I.Nonempty) (hN : K.box z ⊆ N)
    (hu : sq2 u = 1) (hn : ∀ v, vecNormSq (n v) = 1) :
    localSea K I N u n z ≤ seaFactor*w^1 := by
  have hY : slice I K z ⊆ K.box z := Finset.inter_subset_left
  have hv := volume_le K z hR hw h2q hq hplanes hi hN hY (blochVec u) n
  have he := edgeSum_le K z hR hw h2q hq hplanes hN hY hu hn
  have ha : 0 ≤ exchangeDensity 2 := (Sec1.exchangeDensity_pos .d2).le
  have hd := mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (densityCap_pos .d2).le
  simp only [localSea,Dim.toNat,seaFactor]
  have hs := add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left he hd)
  exact le_trans (le_of_eq (by ring)) (hs.trans_eq (by ring))

section Collar
variable (S : Sites .d2 L → Sites .d2 L → ℝ) (p : Pair .d2 L)

include hR hw h2q hq hplanes in
/-- Volume estimate on the whole cell in the original collar notation. -/
theorem collar_volume_le (hi : I.Nonempty) (hN : K.box z ⊆ N) (u : Spinor) :
    (∑ x ∈ K.box z ∩ collarOmegaE R w I N, (1 - (collarPsi R w I N S p u x)^2)) / R^2 ≤
      720*w^1 := by
  simp only [psi_eq hi (show 0 < w by linarith)]
  exact volume_le K z hR hw h2q hq hplanes hi hN (Finset.Subset.refl _) _ _

include hR hw h2q hq hplanes in
/-- Scalar energy on all positive coordinate edges starting in the cell. -/
theorem collar_ramp_energy_le (hi : I.Nonempty) (hN : K.box z ⊆ N) (u : Spinor) :
    let ψ := collarPsi R w I N S p u
    (∑ a : Fin Dim.d2.toNat, ∑ x ∈ K.box z, (R * (ψ (x + Pi.single a 1) - ψ x))^2) / R^2 ≤
      900*w^1 := by
  simp only [psi_eq hi (show 0 < w by linarith)]
  exact ramp_energy_le K z hR hw h2q hq hplanes hN (Finset.Subset.refl _) _ _

include hR hw h2q hq hplanes in
/-- The sea term of the one-body cell price for any smoothing kernel. -/
theorem localSea_collar_le (hi : I.Nonempty) (hN : K.box z ⊆ N) (hu : sq2 u = 1) :
    localSea K I N u (collarTexDir I S p u) z ≤ seaFactor*w^1 :=
  localSea_le K z hR hw h2q hq hplanes hi hN hu (collarTexDir_norm_sq I S p hu)

end Collar

end SquareTJ.Collar2D.EmptyBand
