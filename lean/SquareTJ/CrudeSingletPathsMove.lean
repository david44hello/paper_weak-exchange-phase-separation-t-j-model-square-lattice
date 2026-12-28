-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletDefs
import all SquareTJ.SingletsMove
import Mathlib

/-!
# Lemma 4.3 with a length bounded by the distances (`CrudeSinglet.MovePaths`)

The walk of `SingletsMove.lemma_4_3_move` visits every site a bounded number of times and stays near
the two segments. So its length is at most a constant times the number of sites near them.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open SquareTJ.SingletsInside SquareTJ.SingletsMove
open scoped BigOperators Classical

private lemma length_le_sum_visits {α : Type*} [DecidableEq α] (S : Finset α) (W : List α)
    (hS : ∀ z ∈ W, z ∈ S) : W.length ≤ ∑ z ∈ S, visitCount z W := by
  induction W with
  | nil => simp
  | cons a l ih =>
    simp only [visitCount, List.length_cons, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq S a, ite_eq_left (hS a List.mem_cons_self)]
    have := ih fun z hz => hS z (List.mem_cons_of_mem _ hz)
    omega

private lemma card_nearSeg_le {L₁ L₂ : ℕ} (a b : CellPt L₁ L₂) :
    (Finset.univ.filter fun z => NearSeg (8 : ℝ) a b z).card ≤ 1225 * (cellDist a b + 1) := by
  let T : CellPt L₁ L₂ → ℝ := fun z => if h : NearSeg (8 : ℝ) a b z then h.choose else 0
  have hT : ∀ z, NearSeg (8 : ℝ) a b z → 0 ≤ T z ∧ T z ≤ 1 ∧
      |(z.1.val : ℝ) - ((1 - T z) * (a.1.val : ℝ) + T z * (b.1.val : ℝ))| ≤ 8 ∧
      |(z.2.val : ℝ) - ((1 - T z) * (a.2.val : ℝ) + T z * (b.2.val : ℝ))| ≤ 8 := by
    intro z hz
    simp only [T, dite_eq_left hz]
    exact hz.choose_spec
  let S := Finset.univ.filter fun z => NearSeg (8 : ℝ) a b z
  let φ : CellPt L₁ L₂ → ℕ := fun z => ⌊T z * (cellDist a b : ℝ)⌋₊
  have hfib : ∀ k ∈ S.image φ, (S.filter fun z => φ z = k).card ≤ 1225 := by
    intro k hk
    obtain ⟨z₀, hz₀, hk₀⟩ := Finset.mem_image.1 hk
    refine le_trans (Finset.card_le_card ?_) (card_cellBall_le z₀ 17)
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hz hz₀ ⊢
    obtain ⟨h0, h1, h2, h3⟩ := hT z hz.1
    obtain ⟨g0, g1, g2, g3⟩ := hT z₀ hz₀
    have hm : (0 : ℝ) ≤ (cellDist a b : ℝ) := Nat.cast_nonneg _
    have hfl : φ z = φ z₀ := hz.2.trans hk₀.symm
    have e1 := Nat.floor_le (mul_nonneg h0 hm)
    have e2 := Nat.lt_floor_add_one (T z * (cellDist a b : ℝ))
    have e3 := Nat.floor_le (mul_nonneg g0 hm)
    have e4 := Nat.lt_floor_add_one (T z₀ * (cellDist a b : ℝ))
    have hflR : ((⌊T z * (cellDist a b : ℝ)⌋₊ : ℕ) : ℝ) = (⌊T z₀ * (cellDist a b : ℝ)⌋₊ : ℕ) := by
      exact_mod_cast hfl
    have hd : |T z - T z₀| * (cellDist a b : ℝ) ≤ 1 := by
      have habs : |T z - T z₀| * (cellDist a b : ℝ) = |(T z - T z₀) * (cellDist a b : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hm]
      rw [habs, abs_le]
      constructor <;> nlinarith
    have hcoord : ∀ p q u v : ℝ, |p - q| ≤ (cellDist a b : ℝ) →
        |u - ((1 - T z) * p + T z * q)| ≤ 8 → |v - ((1 - T z₀) * p + T z₀ * q)| ≤ 8 →
        |v - u| ≤ 17 := by
      intro p q u v hpq hu hv
      have hprod : |(T z - T z₀) * (p - q)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hpq (abs_nonneg _)).trans hd
      rw [abs_le] at hu hv hprod ⊢
      constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2, hprod.1, hprod.2]
    have c1 := hcoord _ _ _ _ (abs_fst_sub_le_cellDist a b) h2 g2
    have c2 := hcoord _ _ _ _ (abs_snd_sub_le_cellDist a b) h3 g3
    have hnat : ∀ u v : ℕ, |(v : ℝ) - (u : ℝ)| ≤ 17 → Int.natAbs ((v : ℤ) - (u : ℤ)) ≤ 17 := by
      intro u v h
      rw [abs_le] at h
      have h1 : -(17 : ℤ) ≤ (v : ℤ) - (u : ℤ) := by exact_mod_cast h.1
      have h2 : (v : ℤ) - (u : ℤ) ≤ 17 := by exact_mod_cast h.2
      omega
    exact max_le (hnat _ _ c1) (hnat _ _ c2)
  refine (Finset.card_le_mul_card_image S 1225 hfib).trans (Nat.mul_le_mul_left _ ?_)
  refine (Finset.card_le_card (t := Finset.range (cellDist a b + 1)) ?_).trans_eq
    (Finset.card_range _)
  intro k hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hz
  obtain ⟨h0, h1, -, -⟩ := hT z hz
  rw [Finset.mem_range, Nat.lt_succ_iff]
  refine Nat.floor_le_of_le ?_
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) h1

private lemma length_le_of_visits {L₁ L₂ : ℕ} (x s s' : CellPt L₁ L₂) (W : List (CellPt L₁ L₂))
    (hseg : ∀ z ∈ x :: W, NearSeg 8 x s' z ∨ NearSeg 8 s' s z)
    (hvis : ∀ z, visitCount z (x :: W) ≤ 113482) :
    W.length ≤ 300000000 * (1 + cellDist x s' + cellDist s' s) := by
  let S := (Finset.univ.filter fun z => NearSeg (8 : ℝ) x s' z) ∪
    (Finset.univ.filter fun z => NearSeg (8 : ℝ) s' s z)
  have h1 : W.length ≤ ∑ z ∈ S, visitCount z W := by
    refine length_le_sum_visits S W fun z hz => ?_
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hseg z (List.mem_cons_of_mem _ hz)
  have h2 : ∑ z ∈ S, visitCount z W ≤ S.card * 113482 := by
    refine Finset.sum_le_card_nsmul S _ 113482 fun z _ => ?_
    have := hvis z
    simp only [visitCount] at this
    omega
  have h3 : S.card ≤ 1225 * (cellDist x s' + 1) + 1225 * (cellDist s' s + 1) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_nearSeg_le _ _) (card_nearSeg_le _ _))
  nlinarith

/-- **Lemma 4.3** with the length bounded by the distances. -/
theorem movePaths : MovePaths := by
  refine ⟨300000000, by omega, ?_⟩
  intro l L₁ L₂ hsz x s s' hxs hxs' hss'
  obtain ⟨hl, hL₁l, hL₁u, hL₂l, hL₂u⟩ := hsz
  obtain ⟨u, Wp, hux, hus, hus', dus', hWpw, hWpend, hWpperm, hWplen, hWpseg, hWpvis, hWpdisp⟩ :=
    exists_master_walk hl hL₁l hL₁u hL₂l hL₂u x s s' hxs hxs' hss'
  let Wm := revWalk x Wp
  have hWmw : IsCellWalk x Wm := by
    have := isCellWalk_revWalk hWpw; rwa [hWpend] at this
  have hWmend : endOfWalk x Wm = x := by
    have := endOfWalk_revWalk x Wp; rwa [hWpend] at this
  have hWmperm : permOfWalk x Wm = (cycle3 s s' u)⁻¹ := by
    have := permOfWalk_revWalk x Wp; rwa [hWpend, hWpperm] at this
  have hWplen' : Wp.length ≤ 300000000 * (1 + cellDist x s' + cellDist s' s) :=
    length_le_of_visits x s s' Wp hWpseg hWpvis
  have hWmlen : Wm.length ≤ 300000000 * (1 + cellDist x s' + cellDist s' s) := by
    dsimp only [Wm]; rw [length_revWalk]; exact hWplen'
  have hWmvis : ∀ z, visitCount z (x :: Wm) ≤ 113482 := by
    intro z
    have hrev : x :: Wm = (x :: Wp).reverse := by
      have := cons_revWalk_eq_reverse x Wp; rwa [hWpend] at this
    rw [hrev, visitCount_reverse]
    exact hWpvis z
  refine ⟨fun B' => traceWalk x (insert s B') (if u ∈ B' then Wm else Wp), ?_, ?_⟩
  · intro B' hxB hsB hs'B
    by_cases huB : u ∈ B'
    · simp only [ite_eq_left huB]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hp := isLabelPath_traceWalk (B := insert s B') hWmw
        rw [hWmend, hWmperm,
          finset_map_cycle3_inv_insert_mem hss' hus.symm hus'.symm hsB hs'B huB] at hp
        exact hp
      · rwa [length_pathEdges_traceWalk]
      · intro v hv
        obtain ⟨k, _, h1, _⟩ := mem_traceWalk_iff hv
        have hmem : v.1 ∈ x :: Wm := by
          rw [h1]
          have hm := endOfWalk_mem x (Wm.take k)
          rcases List.mem_cons.1 hm with hm_eq | hm'
          · rw [hm_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hm')
        have hmemp : v.1 ∈ x :: Wp := by
          rcases List.mem_cons.1 hmem with hm_eq | hm'
          · rw [hm_eq]; exact List.mem_cons_self
          · exact mem_of_mem_revWalk hm'
        rcases hWpseg v.1 hmemp with hseg1 | hseg2
        · exact Or.inl (nearSeg_mono (by norm_num) hseg1)
        · exact Or.inr (nearSeg_mono (by norm_num) hseg2)
      · intro v hv b hb
        obtain ⟨k, hk, _, h2⟩ := mem_traceWalk_iff hv
        have hk' : k ≤ Wp.length := by dsimp only [Wm] at hk; rwa [length_revWalk] at hk
        refine ⟨permOfWalk x (Wm.take k) b, ?_, ?_⟩
        · apply Finset.mem_insert_of_mem
          rw [h2, Finset.mem_map]
          exact ⟨b, Finset.mem_insert_of_mem hb, rfl⟩
        · have hpt := permOfWalk_take_revWalk x Wp hk'
          rw [hWpend, hWpperm] at hpt
          change cellDist b (permOfWalk x ((revWalk x Wp).take k) b) ≤ 300000000
          rw [hpt, Equiv.Perm.mul_apply, cycle3_inv]
          have hbx : b ≠ x := fun h => hxB (h ▸ hb)
          have hbs : b ≠ s := fun h => hsB (h ▸ hb)
          have hbs' : b ≠ s' := fun h => hs'B (h ▸ hb)
          by_cases hbu : b = u
          · rw [hbu, cycle3_apply_snd]
            have hd := hWpdisp (Wp.length - k) (Nat.sub_le _ _) s' hxs'.symm hss'.symm hus'.symm
            have htri := cellDist_triangle u s' (permOfWalk x (Wp.take (Wp.length - k)) s')
            omega
          · rw [cycle3_apply_other hbs hbu hbs']
            have hd := hWpdisp (Wp.length - k) (Nat.sub_le _ _) b hbx hbs hbu
            omega
    · simp only [ite_eq_right huB]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hp := isLabelPath_traceWalk (B := insert s B') hWpw
        rw [hWpend, hWpperm,
          finset_map_cycle3_insert_notMem hss' hus.symm hus'.symm hsB hs'B huB] at hp
        exact hp
      · rwa [length_pathEdges_traceWalk]
      · intro v hv
        obtain ⟨k, _, h1, _⟩ := mem_traceWalk_iff hv
        have hmemp : v.1 ∈ x :: Wp := by
          rw [h1]
          have hm := endOfWalk_mem x (Wp.take k)
          rcases List.mem_cons.1 hm with hm_eq | hm'
          · rw [hm_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hm')
        rcases hWpseg v.1 hmemp with hseg1 | hseg2
        · exact Or.inl (nearSeg_mono (by norm_num) hseg1)
        · exact Or.inr (nearSeg_mono (by norm_num) hseg2)
      · intro v hv b hb
        obtain ⟨k, hk, _, h2⟩ := mem_traceWalk_iff hv
        refine ⟨permOfWalk x (Wp.take k) b, ?_, ?_⟩
        · apply Finset.mem_insert_of_mem
          rw [h2, Finset.mem_map]
          exact ⟨b, Finset.mem_insert_of_mem hb, rfl⟩
        · have hbx : b ≠ x := fun h => hxB (h ▸ hb)
          have hbs : b ≠ s := fun h => hsB (h ▸ hb)
          have hbu : b ≠ u := fun h => huB (h ▸ hb)
          have hd := hWpdisp k hk b hbx hbs hbu
          omega
  · intro e
    let Fp := (Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B' =>
      s ∉ B' ∧ e ∈ pathEdges (traceWalk x (insert s B') Wp)
    let Fm := (Finset.univ : Finset (Finset (CellPt L₁ L₂))).filter fun B' =>
      s ∉ B' ∧ e ∈ pathEdges (traceWalk x (insert s B') Wm)
    refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le Fp Fm) ?_)
    · intro B' hB'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB'
      rw [Finset.mem_union]
      by_cases huB : u ∈ B'
      · right
        simp only [ite_eq_left huB] at hB'
        simp only [Fm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hB'.2.1, hB'.2.2.2⟩
      · left
        simp only [ite_eq_right huB] at hB'
        simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hB'.2.1, hB'.2.2.2⟩
    · have hc1 : Fp.card ≤ visitCount e.1.1 (x :: Wp) := card_filter_pathEdges_traceWalk_le x s Wp e
      have hc2 : Fm.card ≤ visitCount e.1.1 (x :: Wm) := card_filter_pathEdges_traceWalk_le x s Wm e
      have hv1 := hWpvis e.1.1
      have hv2 := hWmvis e.1.1
      omega

end SquareTJ.CrudeSinglet
