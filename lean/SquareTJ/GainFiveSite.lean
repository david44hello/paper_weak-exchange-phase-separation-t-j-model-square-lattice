-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxRow
public import SquareTJ.GainRowData
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open Finset
open scoped BigOperators Classical ComplexConjugate


variable [Mesh] {L : ℕ} [NeZero L]

set_option maxHeartbeats 750000

/-- Pointwise bound on `‖ρRow ... k j t‖²` for a single good line `t ∈ SRow k j ∩ SRow k (s j)`
across a weak wall `(I, I')`. -/
lemma flux_T5_per_t {b l K : ℕ} {κ ϑ₀ : ℝ} (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (hb : 2 ≤ b) (hl : 576 ≤ l) (hbl : 64 * (4 * b + 290) ≤ l) (hL : 17 * l ≤ L)
    (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hN : 0 < num l L)
    (k j : Fin (num l L))
    (hw : WeakWall κ l v (wildWall (8 * b + 4) l v Y ω κ) (noFlip ω)
      (rowCell (L := L) l a k j) (rowCell (L := L) l a k (rowNext hN j)))
    {t : ZMod L}
    (ht : t ∈ SRow b l K ϑ₀ κ v Y ω a k j ∩ SRow b l K ϑ₀ κ v Y ω a k (rowNext hN j)) :
    let s := rowNext (L := L) (l := l) hN
    let I := rowCell (L := L) l a k j
    let I' := rowCell (L := L) l a k (s j)
    let c := rowStart l v a k j t
    let c' := rowStart l v a k (s j) t
    let s_pt := sh a (lenA l I a - 2 * b - 2) c
    let s'_pt := sh a (2 * b + 1) c'
    let z := sh a (lenA l I a - 2 * b - 3) c
    let x_w := sh a (lenA l I a - 1) c
    ‖ρRow b l K ϑ₀ κ v Y g ω a hN k j t‖ ^ 2 ≤
    4 * (‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
          (fun q => meanM l v Y g ω a (onLine l v a c q)) (posInR (L := L) b l a (I a).val) - meanM l v Y g ω a s_pt‖ ^ 2 +
        ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c') K
          (fun q => meanM l v Y g ω a (onLine l v a c' q)) (posInL b (I' a).val) - meanM l v Y g ω a s'_pt‖ ^ 2) +
    20 * (singWallAt b κ l v Y g a s_pt ω + dipAt l v Y g a ω s_pt + dipAt l v Y g a ω s'_pt +
      2 * (if ¬Flipped l v ω (sh a (2 * b + 2) x_w) then
        broadE κ l v Y g (addFlip l v ω (sh a (2 * b + 2) x_w)) a x_w else 0) +
      2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
        if i = 2 * b + 2 then 0 else
          if cellPos l v a (sh a i z) = crossFreePos (L := L) b l a i (cellIdx l v (sh a i z) a).val ∧
              ¬Flipped l v ω (sh a (4 * b + 4 - i) (sh a i z)) ∧
              freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) a (sh a i z) then
            ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) (sh a i z + ee a) -
              amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) (sh a i z)‖ ^ 2 else 0) +
    24 * κ ^ 2 * (‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2 +
      2 / (l : ℝ) ^ 2 * pairAt l v Y g ω z) +
    24 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω z +
    36 * (2 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω c' +
      (if CalmBond l v Y ω a x_w then
        ‖nAmp l v Y g ω (cellIdx l v (x_w + ee a)) (x_w + ee a) -
          bondPhase l v ω a x_w * nAmp l v Y g ω (cellIdx l v (x_w + ee a)) x_w‖ ^ 2 else 0) +
      noiseStepAt b l v Y g a ω z) := by
  dsimp only
  set s := rowNext (L := L) (l := l) hN
  set I := rowCell (L := L) l a k j
  set I' := rowCell (L := L) l a k (s j)
  set c := rowStart l v a k j t
  set c' := rowStart l v a k (s j) t
  set s_pt := sh a (lenA l I a - 2 * b - 2) c
  set s'_pt := sh a (2 * b + 1) c'
  set z := sh a (lenA l I a - 2 * b - 3) c
  set x_w := sh a (lenA l I a - 1) c
  have hlr : (576 : ℝ) ≤ l := by exact_mod_cast hl
  have hnxt : nxtCell l I a = I' := rowCell_nxt (by omega) (by omega) a k j
  have hIv : ValidCell l I := valid_rowCell (by omega) a k j
  have hI'v : ValidCell l I' := valid_rowCell (by omega) a k (s j)
  obtain ⟨hReg1, hReg2, hang⟩ := regCell_of_weakWall_wildWall (by omega) (by omega) hIv hI'v hw
  have hlen := len_bounds l (by omega) (by omega) I a hIv
  have hlen' := len_bounds l (by omega) (by omega) I' a hI'v
  have hne_II : I ≠ I' := by rw [← hnxt]; exact (nxt_ne l (by omega) (by omega) I a hIv).symm
  set p := wallPhase (dirVec (ω I).1) (dirVec (ω I').1) with hp_def
  have hp_u : ‖p‖ = 1 := Ln.wallPhase_unit _ _
  have hpp : p * conj p = 1 := by rw [Complex.mul_conj', hp_u]; norm_num
  obtain ⟨hdet, hd1, hd2⟩ := HubbardPlane.det2_norm (ω I).1 (ω I').1
  have hdet2_le : ‖det2 (dirVec (ω I).1) (dirVec (ω I').1)‖ ^ 2 ≤ κ ^ 2 := hdet.trans_le hang
  have ha1_n : ‖a₁Row l ω a hN k j‖ ≤ 1 := hd1
  have ha2_n : ‖a₂Row l ω a hN k j‖ ≤ 1 := by
    unfold a₂Row; rw [norm_mul, norm_star, hp_u, mul_one]; exact hd2
  obtain ⟨ht1, ht2⟩ := mem_inter.mp ht
  have hS1sub : SRow b l K ϑ₀ κ v Y ω a k j ⊆ transSet l v a k := by
    unfold SRow; rw [ite_eq_left hReg1]; exact filter_subset _ _
  have htT : t ∈ transSet l v a k := hS1sub ht1
  have hcC : c ∈ cross l v I a := rowStart_mem_cross (by omega) (by omega) v a k j htT
  have hc'C : c' ∈ cross l v I' a := rowStart_mem_cross (by omega) (by omega) v a k (s j) htT
  have hfg1 : FluxGoodLine b l K ϑ₀ v ω a c := by
    unfold SRow at ht1; rw [ite_eq_left hReg1] at ht1; exact (mem_filter.mp ht1).2
  have hfg2 : FluxGoodLine b l K ϑ₀ v ω a c' := by
    unfold SRow at ht2; rw [ite_eq_left hReg2] at ht2; exact (mem_filter.mp ht2).2
  have hlenS1 : lenS l v a c = lenA l I a := by unfold lenS lenA; rw [(mem_filter.mp hcC).2.1]
  have hlenS2 : lenS l v a c' = lenA l I' a := by unfold lenS lenA; rw [(mem_filter.mp hc'C).2.1]
  -- Geometric shift identities
  have hc'_eq : sh a (lenA l I a) c = c' := sh_rowStart_lenA (by omega) (by omega) v a k j t
  have hz_eq : s_pt - ee a = z := by
    have e : lenA l I a - 2 * b - 2 = (lenA l I a - 2 * b - 3) + 1 := by omega
    dsimp [s_pt, z]; rw [e, sh_sub_ee]
  have hs'_eq : sh a (4 * b + 3) s_pt = s'_pt := by
    dsimp [s_pt, s'_pt]; rw [sh_sh, ← hc'_eq, sh_sh]; congr 1; omega
  have hxw_eq : sh a (2 * b + 2) z = x_w := by
    dsimp [z, x_w]; rw [sh_sh]; congr 1; omega
  have hxw_e : x_w + ee a = c' := by
    dsimp [x_w]; rw [sh_add_ee, Nat.sub_add_cancel (by omega)]; exact hc'_eq
  have hs'_xw : sh a (2 * b + 2) x_w = s'_pt := by
    dsimp [x_w, s'_pt]; rw [sh_sh, ← hc'_eq, sh_sh]; congr 1; omega
  have hs'_m_eq : s'_pt - ee a = sh a (4 * b + 3) z := by
    dsimp [s'_pt, z]; rw [← hc'_eq, sh_sh, sh_sh]
    have e : lenA l I a + (2 * b + 1) = (lenA l I a - 2 * b - 3 + (4 * b + 3)) + 1 := by omega
    rw [e, sh_sub_ee]
  have hs'_z : sh a (4 * b + 4) z = s'_pt := by
    dsimp [z, s'_pt]; rw [sh_sh, ← hc'_eq, sh_sh]; congr 1; omega
  -- Positions & unflipped properties on the wall strip
  have hp_c := fun q (hq : q < lenA l I a) => pos_first l (by omega) (by omega) v I a hIv c hcC q hq
  have hp_c' := fun q (hq : q < lenA l I' a) => pos_first l (by omega) (by omega) v I' a hI'v c' hc'C q hq
  have hnf_c : ∀ q, q < lenA l I a → lenA l I a ≤ q + (6 * b + 4) → ¬Flipped l v ω (sh a q c) :=
    fun q hq1 hq2 hf => hfg1.1.2.1 q (by omega) (Or.inr (by omega))
      (by simpa only [Ln.stp, sh] using flipped_imp_badSite b l v ω _ hf)
  have hnf_c' : ∀ q, q < lenA l I' a → q < 6 * b + 4 → ¬Flipped l v ω (sh a q c') :=
    fun q hq1 hq2 hf => hfg2.1.2.1 q (by omega) (Or.inl (by omega))
      (by simpa only [Ln.stp, sh] using flipped_imp_badSite b l v ω _ hf)
  have hnf_z : ¬Flipped l v ω z := hnf_c _ (by omega) (by omega)
  have hnf_s : ¬Flipped l v ω s_pt := hnf_c _ (by omega) (by omega)
  have hnf_sp : ¬Flipped l v ω (s_pt + ee a) := by
    dsimp [s_pt]; rw [sh_add_ee]; exact hnf_c _ (by omega) (by omega)
  have hnf_xw : ¬Flipped l v ω x_w := hnf_c _ (by omega) (by omega)
  have hnf_c'0 : ¬Flipped l v ω c' := by
    have := hnf_c' 0 (by omega) (by omega); simpa [sh_zero] using this
  have hnf_s' : ¬Flipped l v ω s'_pt := hnf_c' _ (by omega) (by omega)
  have hnf_s'p : ¬Flipped l v ω (s'_pt + ee a) := by
    dsimp [s'_pt]; rw [sh_add_ee]; exact hnf_c' _ (by omega) (by omega)
  have hnf_s'm : ¬Flipped l v ω (s'_pt - ee a) := by
    have : s'_pt - ee a = sh a (2 * b) c' := by dsimp [s'_pt]; rw [sh_sub_ee]
    rw [this]; exact hnf_c' _ (by omega) (by omega)
  -- Split `ρRow k j t = X1 + X2 + X3 + X4`
  have heR : 2 * b + 1 + (nRow b l a k j - 1) = posInR (L := L) b l a (I a).val := by
    change 2*b+1+(lenA l I a - 4*b-2-1) = lenA l I a - 2*b-2
    omega
  have heL : 2 * b + 1 + 0 = posInL b (I' a).val := rfl
  have hρ_eq : ρRow b l K ϑ₀ κ v Y g ω a hN k j t =
      (endJL b l K ϑ₀ κ v Y g ω a I - jumpAmp l v Y g ω I I' z) +
      (jumpAmp l v Y g ω I I' z + a₁Row l ω a hN k j * meanM l v Y g ω a s_pt +
        a₂Row l ω a hN k j * meanM l v Y g ω a s'_pt) +
      a₁Row l ω a hN k j * (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
        (fun q => meanM l v Y g ω a (onLine l v a c q)) (posInR (L := L) b l a (I a).val) - meanM l v Y g ω a s_pt) +
      a₂Row l ω a hN k j * (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c') K
        (fun q => meanM l v Y g ω a (onLine l v a c' q)) (posInL b (I' a).val) - meanM l v Y g ω a s'_pt) := by
    unfold ρRow hRow
    dsimp only
    rw [ite_eq_left hw, ite_eq_left hReg1, ite_eq_left hReg2, heR, heL]
    ring
  rw [hρ_eq]
  have h4sq := norm_sq_add4'
    (endJL b l K ϑ₀ κ v Y g ω a I - jumpAmp l v Y g ω I I' z)
    (jumpAmp l v Y g ω I I' z + a₁Row l ω a hN k j * meanM l v Y g ω a s_pt +
      a₂Row l ω a hN k j * meanM l v Y g ω a s'_pt)
    (a₁Row l ω a hN k j * (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
      (fun q => meanM l v Y g ω a (onLine l v a c q)) (posInR (L := L) b l a (I a).val) - meanM l v Y g ω a s_pt))
    (a₂Row l ω a hN k j * (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c') K
      (fun q => meanM l v Y g ω a (onLine l v a c' q)) (posInL b (I' a).val) - meanM l v Y g ω a s'_pt))
  have hX3 : ‖a₁Row l ω a hN k j * (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
        (fun q => meanM l v Y g ω a (onLine l v a c q)) (posInR (L := L) b l a (I a).val) - meanM l v Y g ω a s_pt)‖ ^ 2 ≤
      ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c) K
        (fun q => meanM l v Y g ω a (onLine l v a c q)) (posInR (L := L) b l a (I a).val) - meanM l v Y g ω a s_pt‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (a₁Row l ω a hN k j)])
  have hX4 : ‖a₂Row l ω a hN k j * (Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c') K
        (fun q => meanM l v Y g ω a (onLine l v a c' q)) (posInL b (I' a).val) - meanM l v Y g ω a s'_pt)‖ ^ 2 ≤
      ‖Fill.fill (lineBad l v a K (badFlip1 b l v Y a ω) c') K
        (fun q => meanM l v Y g ω a (onLine l v a c' q)) (posInL b (I' a).val) - meanM l v Y g ω a s'_pt‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (a₂Row l ω a hN k j)])
  -- Bound `‖X2‖²` via `site_first` and `cross_path`
  have hX2 : ‖jumpAmp l v Y g ω I I' z + a₁Row l ω a hN k j * meanM l v Y g ω a s_pt +
      a₂Row l ω a hN k j * meanM l v Y g ω a s'_pt‖ ^ 2 ≤
      5 * (singWallAt b κ l v Y g a s_pt ω + dipAt l v Y g a ω s_pt + dipAt l v Y g a ω s'_pt +
        2 * (if ¬Flipped l v ω (sh a (2 * b + 2) x_w) then
          broadE κ l v Y g (addFlip l v ω (sh a (2 * b + 2) x_w)) a x_w else 0) +
        2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
          if i = 2 * b + 2 then 0 else
            if cellPos l v a (sh a i z) = crossFreePos (L := L) b l a i (cellIdx l v (sh a i z) a).val ∧
                ¬Flipped l v ω (sh a (4 * b + 4 - i) (sh a i z)) ∧
                freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) a (sh a i z) then
              ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) (sh a i z + ee a) -
                amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) (sh a i z)‖ ^ 2 else 0) := by
    have hs_I : cellIdx l v s_pt = I := (hp_c _ (by omega)).1
    have hs'_I' : cellIdx l v (sh a (4 * b + 3) s_pt) = I' := by rw [hs'_eq]; exact (hp_c' _ (by omega)).1
    have hsf := site_first l (4 * b + 3) v Y g a ω z s_pt I I' hs_I hs'_I'
    rw [hz_eq, hs'_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsf
    refine hsf.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hsing_eq : ‖singR l v Y g ω s_pt s'_pt z‖ ^ 2 = singWallAt b κ l v Y g a s_pt ω := by
      unfold singWallAt
      rw [hz_eq, hs'_eq, hs_I, (hp_c' _ (by omega)).1, ← hnxt]
      have hp_s : cellPos l v a s_pt = lenS l v a s_pt - 2 * b - 2 := by
        unfold lenS; rw [hs_I]; exact (hp_c _ (by omega)).2
      have hz_I : cellIdx l v z = I := (hp_c _ (by omega)).1
      have hwwa : WeakWallArea κ l v Y ω I (nxtCell l I a) := by
        rw [hnxt]; exact weakWallArea_of_regCell hReg1 hReg2 hang
      rw [ite_eq_left ⟨hp_s, hz_I, rfl, hwwa, hnf_s, hnf_s'⟩]
    have hdip1 : ‖dipM l v Y g ω a s_pt‖ ^ 2 = dipAt l v Y g a ω s_pt := by
      unfold dipAt
      have hcp : cellIdx l v (s_pt + ee a) = I := by dsimp [s_pt]; rw [sh_add_ee]; exact (hp_c _ (by omega)).1
      have hcm : cellIdx l v (s_pt - ee a) = I := by rw [hz_eq]; exact (hp_c _ (by omega)).1
      rw [ite_eq_left ⟨hnf_s, hcp.trans hs_I.symm, hcm.trans hs_I.symm, hnf_sp, by rw [hz_eq]; exact hnf_z⟩]
    have hdip2 : ‖dipM l v Y g ω a s'_pt‖ ^ 2 = dipAt l v Y g a ω s'_pt := by
      unfold dipAt
      have hs'I : cellIdx l v s'_pt = I' := (hp_c' _ (by omega)).1
      have hcp : cellIdx l v (s'_pt + ee a) = I' := by dsimp [s'_pt]; rw [sh_add_ee]; exact (hp_c' _ (by omega)).1
      have hcm : cellIdx l v (s'_pt - ee a) = I' := by
        have : s'_pt - ee a = sh a (2 * b) c' := by dsimp [s'_pt]; rw [sh_sub_ee]
        rw [this]; exact (hp_c' _ (by omega)).1
      rw [ite_eq_left ⟨hnf_s', hcp.trans hs'I.symm, hcm.trans hs'I.symm, hnf_s'p, hnf_s'm⟩]
    have hcross : ‖amplAt l v Y g (addFlip l v ω s'_pt) (s'_pt - ee a) -
        p * amplAt l v Y g (addFlip l v ω s'_pt) z‖ ^ 2 ≤
        2 * (if ¬Flipped l v ω (sh a (2 * b + 2) x_w) then
          broadE κ l v Y g (addFlip l v ω (sh a (2 * b + 2) x_w)) a x_w else 0) +
        2 * (4 * (b : ℝ) + 3) * ∑ i ∈ range (4 * b + 3),
          if i = 2 * b + 2 then 0 else
            if cellPos l v a (sh a i z) = crossFreePos (L := L) b l a i (cellIdx l v (sh a i z) a).val ∧
                ¬Flipped l v ω (sh a (4 * b + 4 - i) (sh a i z)) ∧
                freeBond l v (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) a (sh a i z) then
              ‖amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) (sh a i z + ee a) -
                amplAt l v Y g (addFlip l v ω (sh a (4 * b + 4 - i) (sh a i z))) (sh a i z)‖ ^ 2 else 0 := by
      have hdir : ∀ J, (addFlip l v ω s'_pt J).1 = (ω J).1 := fun J => by
        unfold addFlip; by_cases hJ : J = cellIdx l v s'_pt
        · subst hJ; rw [Function.update_self]
        · rw [Function.update_of_ne hJ]
      have hc1 : ∀ i ≤ 2 * b + 2, cellIdx l v (sh a i z) = I := fun i hi => by
        dsimp [z]; rw [sh_sh]; exact (hp_c _ (by omega)).1
      have hc2 : ∀ i, 2 * b + 2 < i → i ≤ 4 * b + 3 → cellIdx l v (sh a i z) = I' := fun i hi1 hi2 => by
        have e : sh a i z = sh a (i - (2 * b + 3)) c' := by
          dsimp [z]; rw [sh_sh, ← hc'_eq, sh_sh]; congr 1; omega
        rw [e]; exact (hp_c' _ (by omega)).1
      have hnf_path : ∀ i ≤ 4 * b + 3, ¬Flipped l v (addFlip l v ω s'_pt) (sh a i z) := fun i hi => by
        have hne_i : sh a i z ≠ s'_pt := by
          rw [← hs'_z]
          intro heq
          have h1 := congrFun heq a
          simp only [sh, Pi.add_apply, Pi.single_eq_same, add_right_inj] at h1
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
          omega
        rw [flipped_addFlip_of_ne l v ω hne_i]
        by_cases hle : i ≤ 2 * b + 2
        · dsimp [z]; rw [sh_sh]; exact hnf_c _ (by omega) (by omega)
        · have e : sh a i z = sh a (i - (2 * b + 3)) c' := by
            dsimp [z]; rw [sh_sh, ← hc'_eq, sh_sh]; congr 1; omega
          rw [e]; exact hnf_c' _ (by omega) (by omega)
      have hcp := cross_path l v Y g (addFlip l v ω s'_pt) a z (2 * b + 2) (4 * b + 3) (by omega)
        I I' hne_II hc1 hc2 hnf_path
      rw [← hs'_m_eq, hdir I, hdir I', hxw_eq] at hcp
      refine hcp.trans (add_le_add ?_ ?_)
      · rw [hs'_xw, ite_eq_left hnf_s']
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hwb' : weakBond l v κ (addFlip l v ω s'_pt) Y a x_w := by
          have hxw_I : cellIdx l v x_w = I := (hp_c _ (by omega)).1
          have hc'_I' : cellIdx l v c' = I' := (hp_c' 0 (by omega)).1 |> fun h => by simpa [sh_zero] using h
          have h8_1 : 8 * (addFlip l v ω s'_pt I).2.card ≤ (fullCell l v I).card := by
            have hne_s' : I ≠ cellIdx l v s'_pt := by rw [(hp_c' _ (by omega)).1]; exact hne_II
            have he : addFlip l v ω s'_pt I = ω I := Function.update_of_ne hne_s' _ _
            rw [he]
            obtain ⟨w, hw'⟩ := exists_site l (by omega) v I hIv
            have hfc : l ^ 2 ≤ (fullCell l v I).card := by rw [← hw']; exact (card_fullCell l (by omega) (by omega) v w).1
            have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
            have h1 : (8 * (ω I).2.card : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith [hReg1.2.1, sq_nonneg (l : ℝ)]
            have h2 : 8 * (ω I).2.card ≤ l ^ 2 := by exact_mod_cast h1
            omega
          have h8_2 : 8 * (addFlip l v ω s'_pt I').2.card ≤ (fullCell l v I').card := by
            have he : (addFlip l v ω s'_pt I').2 = insert s'_pt (ω I').2 := by
              unfold addFlip; rw [(hp_c' _ (by omega)).1, Function.update_self]
            rw [he]
            obtain ⟨w, hw'⟩ := exists_site l (by omega) v I' hI'v
            have hfc : l ^ 2 ≤ (fullCell l v I').card := by rw [← hw']; exact (card_fullCell l (by omega) (by omega) v w).1
            have hcard_ins : (insert s'_pt (ω I').2).card ≤ (ω I').2.card + 1 := card_insert_le _ _
            have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
            have hl2 : (25 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
            have h1 : (8 * ((ω I').2.card + 1 : ℕ) : ℝ) ≤ (l : ℝ) ^ 2 := by
              push_cast; nlinarith [hReg2.2.1]
            have h2 : 8 * ((ω I').2.card + 1) ≤ l ^ 2 := by exact_mod_cast h1
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, hxw_e, hxw_I, hc'_I']; exact hne_II
          · have := hnf_path (2 * b + 2) (by omega); rwa [hxw_eq] at this
          · have := hnf_path (2 * b + 3) (by omega)
            have e : sh a (2 * b + 3) z = x_w + Pi.single a 1 := by
              rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, ← hxw_eq, sh_add_ee]
            rwa [e] at this
          · intro q hq
            rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, hxw_e, hxw_I, hc'_I']
            exact ⟨hReg1.1 q hq, hReg2.1 q hq⟩
          · rw [hxw_I]; exact h8_1
          · rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, hxw_e, hc'_I']; exact h8_2
          · rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, hxw_e, hxw_I, hc'_I', hdir I, hdir I']
            exact hang
        have hbp' : bondPhase l v (addFlip l v ω s'_pt) a x_w = p := by
          have hxw_I : cellIdx l v x_w = I := (hp_c _ (by omega)).1
          have hc'_I' : cellIdx l v c' = I' := (hp_c' 0 (by omega)).1 |> fun h => by simpa [sh_zero] using h
          unfold bondPhase
          rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, hxw_e, hxw_I, hc'_I',
            ite_eq_right hne_II, hdir I, hdir I']
        unfold broadE; rw [ite_eq_left hwb', hbp']
      · have hcast : ((4 * b + 3 : ℕ) : ℝ) = 4 * (b : ℝ) + 3 := by push_cast; ring
        rw [hcast]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
        have hi_lt : i < 4 * b + 3 := mem_range.mp hi
        by_cases hik : i = 2 * b + 2
        · subst hik
          rw [ite_eq_left rfl, ite_eq_right]
          intro hfb
          have hxw_I : cellIdx l v (sh a (2 * b + 2) z) = I := hc1 (2 * b + 2) le_rfl
          have hxw1_I' : cellIdx l v (sh a (2 * b + 2) z + Pi.single a 1) = I' := by
            rw [show sh a (2 * b + 2) z + Pi.single a 1 = sh a (2 * b + 3) z from sh_add_ee a _ _]
            exact hc2 (2 * b + 3) (by omega) (by omega)
          exact hne_II (hxw_I.symm.trans (hfb.1.trans hxw1_I'))
        · rw [ite_eq_right hik]
          have hsh_s' : sh a (4 * b + 4 - i) (sh a i z) = s'_pt := by
            rw [sh_sh, show i + (4 * b + 4 - i) = 4 * b + 4 by omega, hs'_z]
          have hpos_i : cellPos l v a (sh a i z) = crossFreePos (L := L) b l a i (cellIdx l v (sh a i z) a).val := by
            unfold crossFreePos
            by_cases hilt : i < 2 * b + 2
            · rw [ite_eq_left hilt]
              have e : sh a i z = sh a (lenA l I a - (2 * b + 3 - i)) c := by
                dsimp [z]; rw [sh_sh]; congr 1; omega
              rw [e, (hp_c _ (by omega)).1, (hp_c _ (by omega)).2]; rfl
            · rw [ite_eq_right hilt]
              have e : sh a i z = sh a (i - (2 * b + 3)) c' := by
                dsimp [z]; rw [sh_sh, ← hc'_eq, sh_sh]; congr 1; omega
              rw [e, (hp_c' _ (by omega)).2]
          rw [hsh_s']
          by_cases hfb : freeBond l v (addFlip l v ω s'_pt) a (sh a i z)
          · rw [ite_eq_left hfb, ite_eq_left ⟨hpos_i, hnf_s', hfb⟩]
          · rw [ite_eq_right hfb, ite_eq_right fun h => hfb h.2.2]
    rw [hsing_eq, hdip1, hdip2]; linarith only [hcross]
  -- Bound `‖X1‖²`
  have hX1 : ‖endJL b l K ϑ₀ κ v Y g ω a I - jumpAmp l v Y g ω I I' z‖ ^ 2 ≤
      6 * κ ^ 2 * (‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2 +
        2 / (l : ℝ) ^ 2 * pairAt l v Y g ω z) +
      6 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω z +
      9 * (2 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω c' +
        (if CalmBond l v Y ω a x_w then
          ‖nAmp l v Y g ω (cellIdx l v (x_w + ee a)) (x_w + ee a) -
            bondPhase l v ω a x_w * nAmp l v Y g ω (cellIdx l v (x_w + ee a)) x_w‖ ^ 2 else 0) +
        noiseStepAt b l v Y g a ω z) := by
    have hsub : endJL b l K ϑ₀ κ v Y g ω a I - jumpAmp l v Y g ω I I' z =
        det2 (dirVec (ω I).1) (dirVec (ω I').1) * (gr31 b l K ϑ₀ κ v Y g ω a I - amplAt l v Y g ω z) +
        det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * (n31 b l κ v Y g ω I - nAmp l v Y g ω I z) +
        det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * (conj p * n31 b l κ v Y g ω I' - nAmp l v Y g ω I' z) := by
      unfold endJL jumpAmp; rw [hnxt]; ring
    rw [hsub]
    refine (norm_sq_add3' _ _ _).trans ?_
    have hp1 : ‖det2 (dirVec (ω I).1) (dirVec (ω I').1) * (gr31 b l K ϑ₀ κ v Y g ω a I - amplAt l v Y g ω z)‖ ^ 2 ≤
        2 * κ ^ 2 * (‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2 +
          2 / (l : ℝ) ^ 2 * pairAt l v Y g ω z) := by
      rw [norm_mul, mul_pow]
      have h1 := norm_sq_add2' (gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I)
        (cellAvg31 l v Y g ω I - amplAt l v Y g ω z)
      rw [sub_add_sub_cancel] at h1
      have h2 := cellAvg31_sub_amplAt_sq (g := g) (by omega) (by omega) hκ hκ8 hIv (regCell_imp_quietArea hReg1)
        (hp_c _ (by omega)).1 hnf_z
      have h3 : ‖gr31 b l K ϑ₀ κ v Y g ω a I - amplAt l v Y g ω z‖ ^ 2 ≤
          2 * (‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2 + 2 / (l : ℝ) ^ 2 * pairAt l v Y g ω z) := by
        linarith
      calc _ ≤ κ ^ 2 * ‖gr31 b l K ϑ₀ κ v Y g ω a I - amplAt l v Y g ω z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hdet2_le (sq_nonneg _)
        _ ≤ κ ^ 2 * (2 * (‖gr31 b l K ϑ₀ κ v Y g ω a I - cellAvg31 l v Y g ω I‖ ^ 2 + 2 / (l : ℝ) ^ 2 * pairAt l v Y g ω z)) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = _ := by ring
    have hp2 : ‖det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * (n31 b l κ v Y g ω I - nAmp l v Y g ω I z)‖ ^ 2 ≤
        2 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω z := by
      rw [norm_mul, mul_pow]
      have h1 : ‖det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1))]
      exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans
        (n31_sub_nAmp_sq (by omega) (by omega) hκ hκ8 hIv hReg1 (hp_c _ (by omega)).1 hnf_z)
    have hp3 : ‖det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * (conj p * n31 b l κ v Y g ω I' - nAmp l v Y g ω I' z)‖ ^ 2 ≤
        3 * (2 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω c' +
          (if CalmBond l v Y ω a x_w then
            ‖nAmp l v Y g ω (cellIdx l v (x_w + ee a)) (x_w + ee a) -
              bondPhase l v ω a x_w * nAmp l v Y g ω (cellIdx l v (x_w + ee a)) x_w‖ ^ 2 else 0) +
          noiseStepAt b l v Y g a ω z) := by
      rw [norm_mul, mul_pow]
      have h1 : ‖det2 (dirVec (ω I).1) (perp (dirVec (ω I').1))‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)))]
      refine (mul_le_of_le_one_left (sq_nonneg _) h1).trans ?_
      have hmul_p : ‖conj p * n31 b l κ v Y g ω I' - nAmp l v Y g ω I' z‖ =
          ‖n31 b l κ v Y g ω I' - p * nAmp l v Y g ω I' z‖ := by
        have e : n31 b l κ v Y g ω I' - p * nAmp l v Y g ω I' z =
            p * (conj p * n31 b l κ v Y g ω I' - nAmp l v Y g ω I' z) := by
          rw [mul_sub, ← mul_assoc, hpp, one_mul]
        rw [e, norm_mul, hp_u, one_mul]
      rw [hmul_p]
      have hsplit3 : n31 b l κ v Y g ω I' - p * nAmp l v Y g ω I' z =
          (n31 b l κ v Y g ω I' - nAmp l v Y g ω I' c') +
          (nAmp l v Y g ω I' c' - p * nAmp l v Y g ω I' x_w) +
          p * (nAmp l v Y g ω I' x_w - nAmp l v Y g ω I' z) := by ring
      rw [hsplit3]
      refine (norm_sq_add3' _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hc'I : cellIdx l v c' = I' := by have := (hp_c' 0 (by omega)).1; simpa [sh_zero] using this
      have hleg1 : ‖n31 b l κ v Y g ω I' - nAmp l v Y g ω I' c'‖ ^ 2 ≤
          2 / (l : ℝ) ^ 2 * noiseAt l v Y g a ω c' :=
        n31_sub_nAmp_sq (by omega) (by omega) hκ hκ8 hI'v hReg2 hc'I hnf_c'0
      have hleg2 : ‖nAmp l v Y g ω I' c' - p * nAmp l v Y g ω I' x_w‖ ^ 2 =
          if CalmBond l v Y ω a x_w then
            ‖nAmp l v Y g ω (cellIdx l v (x_w + ee a)) (x_w + ee a) -
              bondPhase l v ω a x_w * nAmp l v Y g ω (cellIdx l v (x_w + ee a)) x_w‖ ^ 2 else 0 := by
        have hxw_I : cellIdx l v x_w = I := (hp_c _ (by omega)).1
        have hcb : CalmBond l v Y ω a x_w := calmBond_of_quietArea (by omega) hκ hκ8
          (by rw [hxw_e, hxw_I, hc'I]; exact hne_II) hnf_xw (by rw [hxw_e]; exact hnf_c'0)
          (by rw [hxw_I]; exact regCell_imp_quietArea hReg1)
          (by rw [hxw_e, hc'I]; exact regCell_imp_quietArea hReg2)
        have hbp : bondPhase l v ω a x_w = p := by
          unfold bondPhase
          rw [show x_w + Pi.single a 1 = x_w + ee a from rfl, hxw_e, hxw_I, hc'I, ite_eq_right hne_II]
        rw [ite_eq_left hcb, hxw_e, hc'I, hbp]
      have hleg3 : ‖p * (nAmp l v Y g ω I' x_w - nAmp l v Y g ω I' z)‖ ^ 2 =
          noiseStepAt b l v Y g a ω z := by
        rw [norm_mul, hp_u, one_mul]
        unfold noiseStepAt
        have hz_I : cellIdx l v z = I := (hp_c _ (by omega)).1
        have hxw_I : cellIdx l v x_w = I := (hp_c _ (by omega)).1
        have hp_z : cellPos l v a z = lenS l v a z - 2 * b - 3 := by
          unfold lenS; rw [hz_I]; exact (hp_c _ (by omega)).2
        have hcalm' : Calm l v Y ω I' := by
          refine ⟨hReg2.1, ?_⟩
          have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
          have h8 : (8 * (ω I').2.card : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith [hReg2.2.1, sq_nonneg (l : ℝ)]
          exact_mod_cast h8
        rw [hxw_eq, hz_I, hnxt, ite_eq_left ⟨hp_z, hxw_I.symm, hcalm', hnf_z, hnf_xw⟩]
      exact add_le_add (add_le_add hleg1 hleg2.le) hleg3.le
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp1 hp2) hp3)
      (by norm_num : (0:ℝ) ≤ 3)).trans (le_of_eq ?_)
    ring
  refine h4sq.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hX1 hX2) hX3) hX4)
    (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq ?_))
  ring


end SquareTJ.Large31
