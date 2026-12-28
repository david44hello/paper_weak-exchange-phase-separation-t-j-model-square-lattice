-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotRegular
public import WeakExchange.Types
public import WeakExchange.ExceptionMapGeometry
public import WeakExchange.SpinGrid
import Mathlib

/-! # Neighbors and exceptional directions of full exterior cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

/-- Exactly the full part of the active sum in the measured comparison. -/
def fullBoxes (K : Cells d L R w) (η : ℝ) (I : Region d L) (p : Pair d L) :=
  (activeBoxes K I).filter fun z => p.eFull R η Iᶜ (K.large z)

def badBoxes (K : Cells d L R w) (η : ℝ) (I : Region d L) (p : Pair d L) :=
  (activeBoxes K I).filter fun z => p.eBad R η Iᶜ (K.large z)

def adjacentFull (K : Cells d L R w) (η : ℝ) (I : Region d L) (p : Pair d L) :=
  (fullBoxes K η I p).filter fun z =>
    ¬ K.box z ⊆ away d (2*R) (origNonFullRegion K η I p)

/-- A neighbor in the original nonfull region is bad, by separation on the
thick exterior. Its own origin is excluded from the possible charges. -/
theorem adjacentFull_subset (K : Cells d L R w) (hr : 1 ≤ R) (hw : 24 ≤ w)
    (hq : 40*w*R ≤ (q:ℝ)) (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (p : Pair d L) :
    adjacentFull K η I p ⊆
      (badBoxes K η I p).biUnion fun b => (neighborhood d K.k 1 b).erase b := by
  intro a ha
  obtain ⟨ha',hne⟩ := Finset.mem_filter.mp ha
  obtain ⟨hact,hf⟩ := Finset.mem_filter.mp ha'
  obtain ⟨hao,t,hta,hti,_⟩ := Finset.mem_filter.mp hact
  obtain ⟨x,hx,hxn⟩ := Finset.not_subset.mp hne
  have hn : ¬ ∀ y ∈ origNonFullRegion K η I p, 2*R ≤ (torusMaxDist x y : ℝ) :=
    fun h => hxn (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩)
  push Not at hn
  obtain ⟨y,hy,hxy⟩ := hn
  obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hb',hnf⟩ := Finset.mem_filter.mp hb
  have hab : ExceptionMap.Adjacent K a b := ⟨x,hx,y,hyb,by linarith only [hxy]⟩
  have hd : (torusMaxDist x y : ℝ) ≤ 5*w*R := by
    nlinarith only [hxy,mul_le_mul_of_nonneg_right hw (zero_le_one.trans hr),hr]
  have hsep := K.not_eFull_and_eEmpty_of_near p (by linarith only [hw]) hr hq ht
    (show (K.box a ∩ Iᶜ).Nonempty from
      ⟨t,Finset.mem_inter.mpr ⟨hta,Finset.mem_compl.mpr hti⟩⟩)
    (z₂ := b) ⟨x,hx,y,hyb,hd⟩ he
  have hbad : p.eBad R η Iᶜ (K.large b) := ⟨hnf,fun h => hsep ⟨hf,h⟩⟩
  refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr ⟨hb',hbad⟩,
    Finset.mem_erase.mpr ⟨?_,ExceptionMap.mem_neighborhood_of_adjacent K hr hw hao
      (Finset.mem_filter.mp hb').1 hab⟩⟩
  rintro rfl
  exact hnf hf

theorem card_adjacentFull_le (K : Cells d L R w) (hr : 1 ≤ R) (hw : 24 ≤ w)
    (hq : 40*w*R ≤ (q:ℝ)) (ht : ThickBoxes d q Iᶜ) (he : 2*η < rhoStarConst d)
    (p : Pair d L) :
    (adjacentFull K η I p).card ≤ (3^d.toNat - 1) * (badBoxes K η I p).card := by
  refine (Finset.card_le_card (adjacentFull_subset K hr hw hq ht he p)).trans
    (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ badBoxes K η I p, (3^d.toNat - 1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.card_erase_of_mem (Absorb.mem_neighborhood_self K.k 1 b)]
      exact Nat.sub_le_sub_right (neighborhood_card (d := d) (q := K.k) (r := 1) b) 1
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm]

/-- A single physical reference spin controls the whole box. It comes
from the conjugated measured pair and is independent of the sea grid. -/
theorem regular_off_cap (s : Side I τ P ι κ) (H : SpinScales d L R w ς ζ η kc)
    (K : Cells d L R w) (ω : ReadSpace I τ P ι)
    (hf : (s.pair ω).eFull R η Iᶜ (K.large z))
    (hfar : K.box z ⊆ away d (2*R) (s.nonfull K η ω)) :
    ∃ v : Fin 3 → ℝ, ∀ i : SpinGrid.Index w, 3/w < vecNorm (v + SpinGrid.dir w i) →
      HotRegular.IsRegularCell K ζ (blochVec (SpinGrid.spin w i)) I
        (s.nonfull K η ω) (s.dir ς kc ω) z := by
  obtain ⟨v,hv,hspin⟩ := s.full_spin hf
  have hw := H.hw
  have hw0 : 0 < w := by linarith
  have hr := zero_lt_one.trans_le H.hR
  refine ⟨v,fun i hi => ⟨hfar,?_⟩⟩
  intro x hx _ hd
  have hxx : (torusMaxDist x x : ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    positivity
  have hn : vecNorm (s.dir ς kc ω x - v) ≤ 3/w^3 :=
    s.near_direction H hv hspin (near_box hr (by linarith) hx hxx) hd
  have hs : 3/w^3 ≤ 1/w := by
    field_simp
    nlinarith
  have hh := (abs_le.mp (abs_vecNorm_sub_le (s.dir ς kc ω x + SpinGrid.dir w i)
    (v + SpinGrid.dir w i))).1
  rw [add_sub_add_right_eq_sub] at hh
  rw [SpinGrid.spin_dir hw0 i,mul_comm,← div_le_iff₀ hw0]
  linarith only [hh,hi,hn,hs,show 3/w = 1/w + 2/w by ring]

end WeakExchange.FullCharge
