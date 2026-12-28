-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31NoiseDefs
public import HubbardPlane.Jump.Transport
public import HubbardDoping.Main.Loops
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Body.Reduce
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# The loops for one hole, with the other holes fixed (`SquareTJ.Large31OneHole`)

The estimates for closed walks of a hole are proved in `HubbardDoping` for states with many holes. A function
`g (x)` of the position of one hole is the state `oneF g` with exactly one hole. So the estimates hold for every such function,
in particular for `χ(x) f(Y ∪ x)` with a cut-off `χ` and with the other holes `Y` fixed. A family `f Y x` of such functions, one for
every `Y`, takes the place of the amplitudes `amp sg f Y x` in all estimates of `HubbardPlane.Jump`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane
open HubbardDoping.Body
open Finset
open scoped BigOperators

/-- One function of the position of a hole for every set `Y` of the other holes. -/
abbrev Fam (L : ℕ) : Type := Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ

section Defs
variable {L : ℕ} [NeZero L]

/-- The kinetic energy of one function. -/
def kin1 (g : T2 L → Cfg (T2 L) → ℂ) : ℝ := ∑ a, ∑ x, sqn (hopVec g a x)

/-- The kinetic energy of a family. -/
def kinG (f : Fam L) : ℝ := ∑ Y : Finset (T2 L), ∑ a, ∑ x, sqn (hopVec (f Y) a x)

/-- The weight of a family. -/
def holeG (f : Fam L) : ℝ := ∑ Y : Finset (T2 L), ∑ x, sqn (f Y x)

lemma sqnG_nonneg (Ψ : Cfg (T2 L) → ℂ) : 0 ≤ sqn Ψ := by
  unfold sqn
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma kinG_nonneg (f : Fam L) : 0 ≤ kinG f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sqnG_nonneg _

lemma holeG_nonneg (f : Fam L) : 0 ≤ holeG f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sqnG_nonneg _

lemma kinG_eq (f : Fam L) : kinG f = ∑ Y, kin1 (f Y) := rfl

/-- The state with one hole. -/
def oneF (g : T2 L → Cfg (T2 L) → ℂ) (X : Finset (T2 L)) : Cfg (T2 L) → ℂ := by
  classical
  exact if h : ∃ x, X = {x} then g h.choose else 0

lemma oneF_single (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L) : oneF g {x} = g x := by
  classical
  have h : ∃ z, ({x} : Finset (T2 L)) = {z} := ⟨x, rfl⟩
  have h1 : h.choose = x := (Finset.singleton_inj.1 h.choose_spec).symm
  unfold oneF
  rw [dite_eq_left h, h1]

lemma dummy_oneF (g : T2 L → Cfg (T2 L) → ℂ) (hg : ∀ x, Dummy {x} (g x)) (X : Finset (T2 L)) : Dummy X (oneF g X) := by
  classical
  by_cases h : ∃ x, X = {x}
  · obtain ⟨x, rfl⟩ := h
    rw [oneF_single]
    exact hg x
  · intro σ _
    unfold oneF
    rw [dite_eq_right h]
    rfl

lemma amp_oneF_empty (sg : T2 L → T2 L → ℝ) (g : T2 L → Cfg (T2 L) → ℂ) : amp sg (oneF g) ∅ = g := by
  funext x
  have h : insert x (∅ : Finset (T2 L)) = {x} := rfl
  unfold amp
  rw [ite_eq_right (Finset.notMem_empty x), Finset.prod_empty, h, oneF_single]
  simp

lemma amp_oneF_ne (sg : T2 L → T2 L → ℝ) (g : T2 L → Cfg (T2 L) → ℂ) {Y : Finset (T2 L)} (hY : Y ≠ ∅) :
    amp sg (oneF g) Y = 0 := by
  classical
  funext x
  unfold amp
  by_cases hx : x ∈ Y
  · rw [ite_eq_left hx]; rfl
  · have h : ¬∃ z, insert x Y = {z} := by
      rintro ⟨z, hz⟩
      have hxz : x = z := Finset.mem_singleton.1 (hz ▸ Finset.mem_insert_self x Y)
      refine hY (Finset.eq_empty_of_forall_notMem fun w hw => hx ?_)
      have hw' : w = z := Finset.mem_singleton.1 (hz ▸ Finset.mem_insert_of_mem hw)
      rw [hxz, ← hw']; exact hw
    rw [ite_eq_right hx]
    unfold oneF
    rw [dite_eq_right h, smul_zero]; rfl

lemma kinSum_oneF (sg : T2 L → T2 L → ℝ) (g : T2 L → Cfg (T2 L) → ℂ) : kinSum sg (oneF g) = kin1 g := by
  classical
  unfold kinSum
  rw [Finset.sum_eq_single ∅]
  · rw [amp_oneF_empty]; rfl
  · intro Y _ hY
    rw [amp_oneF_ne sg g hY]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
    simp [sqn, hopVec]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dummy_mono {X X' : Finset (T2 L)} (h : X ⊆ X') {Ψ : Cfg (T2 L) → ℂ} (hΨ : Dummy X' Ψ) : Dummy X Ψ := by
  rintro σ ⟨x, hx, hσ⟩
  exact hΨ σ ⟨x, h hx, hσ⟩

lemma dummy_family {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ} (hg : IsHoleFamily Y g) (x : T2 L) : Dummy {x} (g x) :=
  dummy_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x Y)) (hg.2 x)

/-- The standard signs. -/
def sg0 (L : ℕ) [NeZero L] : T2 L → T2 L → ℝ := (HubbardCoexistence.Phys.stdSign (T2 L)).sgn

lemma sg0_rule : IsSignRule (sg0 L) :=
  ⟨(HubbardCoexistence.Phys.stdSign (T2 L)).sq_one, (HubbardCoexistence.Phys.stdSign (T2 L)).anti⟩

/-- A bound for all states with holes gives the same bound for one function of the position of a hole. -/
lemma one_of_all (Φ : Finset (T2 L) → (T2 L → Cfg (T2 L) → ℂ) → ℝ) (h0 : ∀ Y g, 0 ≤ Φ Y g) (B : ℝ)
    (g : T2 L → Cfg (T2 L) → ℂ)
    (h : ∑ Y : Finset (T2 L), Φ Y (amp (sg0 L) (oneF g) Y) ≤ B * kinSum (sg0 L) (oneF g)) : Φ ∅ g ≤ B * kin1 g := by
  classical
  have h1 := Finset.single_le_sum (f := fun Y => Φ Y (amp (sg0 L) (oneF g) Y)) (fun Y _ => h0 Y _) (Finset.mem_univ ∅)
  simp only [amp_oneF_empty] at h1
  rw [kinSum_oneF] at h
  exact h1.trans h

end Defs

/-- The bound for closed walks, for families. -/
def LoopG : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ) (_ : T2 L → T2 L → ℝ)
    (f : Fam L) (u u' : Fin 2 → ℤ), 1 ≤ b → C * b ≤ L →
    (∀ Y, IsHoleFamily Y (f Y)) → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) → u ≠ 0 → u' ≠ 0 → u ≠ u' →
    ∑ Y : Finset (T2 L), ∑ x : T2 L, (if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
        x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
      pairE (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (f Y x) else 0) ≤
      C * (b : ℝ) ^ 2 * kinG f

theorem loopG : LoopG := by
  classical
  obtain ⟨C, hC, H⟩ := HubbardDoping.loopBound 2 le_rfl
  refine ⟨C, hC, ?_⟩
  intro L _ b _ f u u' hb hL hf hu hu' h0 h0' hne
  rw [kinG_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  have h1 := one_of_all (fun Y g => ∑ x : T2 L, (if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
        x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
      pairE (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (g x) else 0))
    (fun Y g => Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact HubbardPlane.walk_pairE_nonneg _ _ _
      · exact le_rfl) (C * (b : ℝ) ^ 2) (f Y)
    (H L b (sg0 L) (oneF (f Y)) u u' hb hL sg0_rule (dummy_oneF _ (dummy_family (hf Y))) hu hu' h0 h0' hne)
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) h1
  by_cases h : x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧ x + (fun j => (u' j : ZMod L)) ∉ insert x Y
  · have h' : x + (fun j => (u j : ZMod L)) ∉ insert x (∅ : Finset (T2 L)) ∧
        x + (fun j => (u' j : ZMod L)) ∉ insert x (∅ : Finset (T2 L)) :=
      ⟨fun hm => h.1 (Finset.insert_subset_insert x (Finset.empty_subset Y) hm),
        fun hm => h.2 (Finset.insert_subset_insert x (Finset.empty_subset Y) hm)⟩
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]
    split_ifs
    · exact HubbardPlane.walk_pairE_nonneg _ _ _
    · exact le_rfl

/-- **Corollary E.3 (a)** for families: the hop over a long distance. -/
theorem long_hopG (_ : LoopG) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (_ : T2 L → T2 L → ℝ) (f : Fam L) (u : Fin 2 → ℤ), 1 ≤ b → C * b ≤ L →
    (∀ Y, IsHoleFamily Y (f Y)) → (∀ j, |u j| ≤ b) →
    ∑ Y : Finset (T2 L), ∑ x, sqn (HubbardPlane.longHop (f Y) x (x + fun j => (u j : ZMod L))) ≤ C * (b : ℝ) ^ 2 * kinG f := by
  obtain ⟨C, hC, H⟩ := HubbardPlane.long_hop (HubbardDoping.loopBound 2 le_rfl) (HubbardDoping.twoHoleBound 2 le_rfl)
  refine ⟨C, hC, ?_⟩
  intro L _ b _ f u hb hL hf hu
  rw [kinG_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  exact one_of_all (fun _ g => ∑ x, sqn (HubbardPlane.longHop g x (x + fun j => (u j : ZMod L))))
    (fun _ g => Finset.sum_nonneg fun x _ => sqnG_nonneg _) (C * (b : ℝ) ^ 2) (f Y)
    (H L b (sg0 L) (oneF (f Y)) u hb hL sg0_rule (dummy_oneF _ (dummy_family (hf Y))) hu)

section Pairs
variable {L : ℕ} [NeZero L]

lemma sitePairs_empty_le (l : ℕ) (Y : Finset (T2 L)) (x y : T2 L) (Ψ : Cfg (T2 L) → ℂ) :
    sitePairs l Y x y Ψ ≤ sitePairs l ∅ x y Ψ := by
  classical
  unfold sitePairs
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases h : y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q
  · have h' : y ≠ q ∧ y ∉ insert x (∅ : Finset (T2 L)) ∧ q ∉ insert x (∅ : Finset (T2 L)) ∧ Near (4 * l) x q :=
      ⟨h.1, fun hm => h.2.1 (Finset.insert_subset_insert x (Finset.empty_subset Y) hm),
        fun hm => h.2.2.1 (Finset.insert_subset_insert x (Finset.empty_subset Y) hm), h.2.2.2⟩
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]
    split_ifs
    · exact HubbardPlane.walk_pairE_nonneg _ _ _
    · exact le_rfl

lemma nearPairs_empty_le (l : ℕ) (Y : Finset (T2 L)) (x : T2 L) (Ψ : Cfg (T2 L) → ℂ) :
    nearPairs l Y x Ψ ≤ nearPairs l ∅ x Ψ := by
  classical
  unfold nearPairs
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact sitePairs_empty_le l Y x p Ψ
  · exact le_rfl

lemma sitePairsG_nonneg (l : ℕ) (Y : Finset (T2 L)) (x y : T2 L) (Ψ : Cfg (T2 L) → ℂ) : 0 ≤ sitePairs l Y x y Ψ := by
  classical
  unfold sitePairs
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact HubbardPlane.walk_pairE_nonneg _ _ _
  · exact le_rfl

lemma nearPairsG_nonneg (l : ℕ) (Y : Finset (T2 L)) (x : T2 L) (Ψ : Cfg (T2 L) → ℂ) : 0 ≤ nearPairs l Y x Ψ := by
  classical
  unfold nearPairs
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact sitePairsG_nonneg _ _ _ _ _
  · exact le_rfl

/-- The three sums over pairs, for one function. -/
def pairP (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : ℝ := ∑ a, ∑ x, sitePairs l Y x (x + Pi.single a 1) (g x)
def pairM (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : ℝ := ∑ a, ∑ x, sitePairs l Y x (x - Pi.single a 1) (g x)
def pairN (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : ℝ := ∑ x, nearPairs l Y x (g x)

lemma pairP_nonneg (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : 0 ≤ pairP l Y g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sitePairsG_nonneg _ _ _ _ _
lemma pairM_nonneg (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : 0 ≤ pairM l Y g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sitePairsG_nonneg _ _ _ _ _
lemma pairN_nonneg (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : 0 ≤ pairN l Y g :=
  Finset.sum_nonneg fun _ _ => nearPairsG_nonneg _ _ _ _
lemma pairP_le (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : pairP l Y g ≤ pairP l ∅ g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => sitePairs_empty_le _ _ _ _ _
lemma pairM_le (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : pairM l Y g ≤ pairM l ∅ g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => sitePairs_empty_le _ _ _ _ _
lemma pairN_le (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) : pairN l Y g ≤ pairN l ∅ g :=
  Finset.sum_le_sum fun _ _ => nearPairs_empty_le _ _ _ _

end Pairs

/-- A bound for all states with holes gives the same bound for families. -/
lemma fam_of_all {L : ℕ} [NeZero L] (f : Fam L) (Φ : Finset (T2 L) → (T2 L → Cfg (T2 L) → ℂ) → ℝ)
    (h0 : ∀ Y g, 0 ≤ Φ Y g) (hm : ∀ Y g, Φ Y g ≤ Φ ∅ g) (B B' : ℝ)
    (h : ∀ Y, ∑ Y' : Finset (T2 L), Φ Y' (amp (sg0 L) (oneF (f Y)) Y') ≤ B * (B' * kinSum (sg0 L) (oneF (f Y)))) :
    ∑ Y, Φ Y (f Y) ≤ B * (B' * kinG f) := by
  have e : B * (B' * kinG f) = ∑ Y, B * B' * kin1 (f Y) := by
    rw [kinG_eq, ← mul_assoc, Finset.mul_sum]
  rw [e]
  refine Finset.sum_le_sum fun Y _ => (hm Y (f Y)).trans ?_
  refine one_of_all Φ h0 _ (f Y) ?_
  have h1 := h Y
  rwa [← mul_assoc] at h1

/-- The sums over the pairs of spins near the hole, for families. -/
theorem loop_pair_sumsG (_ : LoopG) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (_ : T2 L → T2 L → ℝ) (f : Fam L),
        5 ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
        (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x + Pi.single a 1) (f Y x)) ≤
          C * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) ∧
        (∑ Y : Finset (T2 L), ∑ a, ∑ x, sitePairs l Y x (x - Pi.single a 1) (f Y x)) ≤
          C * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) ∧
        (∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (f Y x)) ≤
          C * (l : ℝ) ^ (2 * 2) * ((l : ℝ) ^ 2 * kinG f) := by
  classical
  obtain ⟨C, hC, H⟩ := reduction_loop_pair_sums 2 (by norm_num) (HubbardDoping.loopBound 2 le_rfl)
  refine ⟨C, hC, ?_⟩
  intro L _ l _ f hl hL hf
  have hY := fun Y : Finset (T2 L) => H L l (sg0 L) (oneF (f Y)) hl hL sg0_rule (dummy_oneF _ (dummy_family (hf Y)))
  have h1 : ∑ Y, pairP l Y (f Y) ≤ C * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) :=
    fam_of_all f (pairP l) (pairP_nonneg l) (pairP_le l) _ _ fun Y => (hY Y).1
  have h2 : ∑ Y, pairM l Y (f Y) ≤ C * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) :=
    fam_of_all f (pairM l) (pairM_nonneg l) (pairM_le l) _ _ fun Y => (hY Y).2.1
  have h3 : ∑ Y, pairN l Y (f Y) ≤ C * (l : ℝ) ^ (2 * 2) * ((l : ℝ) ^ 2 * kinG f) :=
    fam_of_all f (pairN l) (pairN_nonneg l) (pairN_le l) _ _ fun Y => (hY Y).2.2
  exact ⟨h1, h2, h3⟩

end SquareTJ.Large31
