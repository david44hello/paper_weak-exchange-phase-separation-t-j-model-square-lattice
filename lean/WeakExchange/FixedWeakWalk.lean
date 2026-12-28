-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedTests
import Mathlib

@[expose] public section
noncomputable section

namespace WeakExchange.FixedWeak

open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardDoping.Loops
open HubbardTexture
open scoped BigOperators

section SpinWalk

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Squared spin-configuration difference of a one-hole family along a directed step `z → y`. -/
def bondSq (h : V → Cfg V → ℂ) (z y : V) : ℝ :=
  ∑ σ : Cfg V, ‖h y (swapCfg z y σ) - h z σ‖ ^ 2

/-- Configurationwise walk cost on `Cfg V` following spin swaps along a walk. -/
def hWalkCost (h : V → Cfg V → ℂ) : V → List V → Cfg V → ℝ
  | _, [], _ => 0
  | z, y :: l, σ => ‖h y (swapCfg z y σ) - h z σ‖ ^ 2 + hWalkCost h y l (swapCfg z y σ)

/-- Total bond cost of a one-hole family along a walk. -/
def hPathCost (h : V → Cfg V → ℂ) : V → List V → ℝ
  | _, [] => 0
  | z, y :: l => bondSq h z y + hPathCost h y l

lemma bondSq_nonneg (h : V → Cfg V → ℂ) (z y : V) : 0 ≤ bondSq h z y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
lemma hWalkCost_nonneg (h : V → Cfg V → ℂ) (z : V) (l : List V) (σ : Cfg V) :
    0 ≤ hWalkCost h z l σ := by
  induction l generalizing z σ with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (sq_nonneg _) (ih y (swapCfg z y σ))

lemma hPathCost_nonneg (h : V → Cfg V → ℂ) (z : V) (l : List V) :
    0 ≤ hPathCost h z l := by
  induction l generalizing z with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (bondSq_nonneg h z y) (ih y)

lemma sum_hWalkCost (h : V → Cfg V → ℂ) (z : V) (l : List V) :
    ∑ σ : Cfg V, hWalkCost h z l σ = hPathCost h z l := by
  induction l generalizing z with
  | nil => simp [hWalkCost, hPathCost]
  | cons y l ih =>
    simp only [hWalkCost, hPathCost, Finset.sum_add_distrib]
    rw [sum_swapCfg z y (hWalkCost h y l), ih]
    rfl

private lemma norm_add_sq_step {a c : ℂ} {m : ℕ} {T S : ℝ} (hS : 0 ≤ S)
    (ha : ‖a‖ ^ 2 ≤ T) (hc : ‖c‖ ^ 2 ≤ (m : ℝ) * S) :
    ‖a + c‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (T + S) := by
  have h0 : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := by
    have := norm_add_le a c
    gcongr
  refine h0.trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc0 : ‖c‖ = 0 := by
      have h2 : ‖c‖ ^ 2 ≤ 0 := by simpa using hc
      nlinarith [norm_nonneg c]
    rw [hc0]
    push_cast
    linarith
  · have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    push_cast
    refine le_of_mul_le_mul_left ?_ hmp
    have e1 : (m : ℝ) * ((m : ℝ) + 1) * ‖a‖ ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) * T := by gcongr
    have e2 : ((m : ℝ) + 1) * ‖c‖ ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) * S) := by gcongr
    nlinarith [sq_nonneg ((m : ℝ) * ‖a‖ - ‖c‖)]

omit [Fintype V] in
/-- Telescoping estimate along any walk on `Cfg V`, without dummy-spin or hole-avoidance hypotheses. -/
lemma walk_telescope (h : V → Cfg V → ℂ) (z : V) (l : List V) (σ : Cfg V) :
    ‖h (walkLast z l) (σ ∘ walkPerm z l) - h z σ‖ ^ 2 ≤
      (l.length : ℝ) * hWalkCost h z l σ := by
  induction l generalizing z σ with
  | nil => simp [walkLast, walkPerm, hWalkCost]
  | cons y l ih =>
    have hcomp : swapCfg z y σ ∘ walkPerm y l = σ ∘ walkPerm z (y :: l) := rfl
    have h2 := ih y (swapCfg z y σ)
    rw [hcomp] at h2
    have hsplit :
        h (walkLast z (y :: l)) (σ ∘ walkPerm z (y :: l)) - h z σ =
          (h y (swapCfg z y σ) - h z σ) +
            (h (walkLast y l) (σ ∘ walkPerm z (y :: l)) - h y (swapCfg z y σ)) := by
      simp only [walkLast]
      ring
    rw [hsplit, List.length_cons]
    exact norm_add_sq_step (hWalkCost_nonneg h y l (swapCfg z y σ)) le_rfl h2

private lemma fin2_two_of_three (a b c : Fin 2) : a = b ∨ c = a ∨ c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Two closed walks inducing opposite 3-cycles `(i, j, k)` and `(k, j, i)` bound `pairE i j (h x)`. -/
theorem pairE_le_of_cycles (h : V → Cfg V → ℂ) {x i j k : V} {l₁ l₂ : List V} {n : ℕ}
    (hn1 : l₁.length ≤ n) (hn2 : l₂.length ≤ n)
    (he1 : walkLast x l₁ = x) (he2 : walkLast x l₂ = x)
    (hP1 : walkPerm x l₁ i = j ∧ walkPerm x l₁ j = k ∧ walkPerm x l₁ k = i ∧
      ∀ z, z ≠ i → z ≠ j → z ≠ k → walkPerm x l₁ z = z)
    (hP2 : walkPerm x l₂ k = j ∧ walkPerm x l₂ j = i ∧ walkPerm x l₂ i = k ∧
      ∀ z, z ≠ k → z ≠ j → z ≠ i → walkPerm x l₂ z = z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    pairE i j (h x) ≤ ((n : ℝ) / 4) * (hPathCost h x l₁ + hPathCost h x l₂) := by
  have hpt : ∀ σ : Cfg V,
      ‖h x σ - h x (swapCfg i j σ)‖ ^ 2 / 4 ≤
        ((n : ℝ) / 4) * (hWalkCost h x l₁ σ + hWalkCost h x l₂ σ) := by
    intro σ
    have hw1 := hWalkCost_nonneg h x l₁ σ
    have hw2 := hWalkCost_nonneg h x l₂ σ
    have hn1' : (l₁.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn2' : (l₂.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases fin2_two_of_three (σ i) (σ j) (σ k) with hij_eq | hki_eq | hkj_eq
    · have hsw : swapCfg i j σ = σ := by
        funext z
        unfold swapCfg
        simp only [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · subst h1; exact hij_eq.symm
        · subst h2; exact hij_eq
        · rfl
      rw [hsw, sub_self, norm_zero]
      nlinarith
    · have hsw : σ ∘ walkPerm x l₁ = swapCfg i j σ := by
        funext z
        unfold swapCfg
        simp only [Function.comp_apply]
        by_cases hzi : z = i
        · subst hzi; rw [hP1.1, Equiv.swap_apply_left]
        by_cases hzj : z = j
        · subst hzj; rw [hP1.2.1, hki_eq, Equiv.swap_apply_right]
        by_cases hzk : z = k
        · subst hzk
          rw [hP1.2.2.1, hki_eq.symm, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
        · rw [hP1.2.2.2 z hzi hzj hzk, Equiv.swap_apply_of_ne_of_ne hzi hzj]
      have ht := (walk_telescope h x l₁ σ).trans (mul_le_mul_of_nonneg_right hn1' hw1)
      rw [he1, hsw, norm_sub_rev] at ht
      nlinarith
    · have hsw : σ ∘ walkPerm x l₂ = swapCfg i j σ := by
        funext z
        unfold swapCfg
        simp only [Function.comp_apply]
        by_cases hzk : z = k
        · subst hzk
          rw [hP2.1, hkj_eq.symm, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
        by_cases hzj : z = j
        · subst hzj; rw [hP2.2.1, Equiv.swap_apply_right]
        by_cases hzi : z = i
        · subst hzi; rw [hP2.2.2.1, hkj_eq, Equiv.swap_apply_left]
        · rw [hP2.2.2.2 z hzk hzj hzi, Equiv.swap_apply_of_ne_of_ne hzi hzj]
      have ht := (walk_telescope h x l₂ σ).trans (mul_le_mul_of_nonneg_right hn2' hw2)
      rw [he2, hsw, norm_sub_rev] at ht
      nlinarith
  calc
    pairE i j (h x) = ∑ σ : Cfg V, ‖h x σ - h x (swapCfg i j σ)‖ ^ 2 / 4 := rfl
    _ ≤ ∑ σ : Cfg V, ((n : ℝ) / 4) * (hWalkCost h x l₁ σ + hWalkCost h x l₂ σ) :=
        Finset.sum_le_sum fun σ _ => hpt σ
    _ = ((n : ℝ) / 4) * (hPathCost h x l₁ + hPathCost h x l₂) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hWalkCost, sum_hWalkCost]

end SpinWalk

/-! ### Projection of integer corner routes to `T3 L` -/

section TorusRoute

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private lemma toTorus_ne_of_coord {B_box : ℕ} (h2BL : 2 * B_box < L)
    {q1 q2 : Fin 3 → ℤ} (h1 : ∀ i, |q1 i| ≤ (B_box : ℤ)) (h2 : ∀ i, |q2 i| ≤ (B_box : ℤ))
    {j : Fin 3} (hne : q1 j ≠ q2 j) :
    (toTorus q1 : T3 L) ≠ toTorus q2 := by
  intro heq
  refine hne (coord_eq_of_toTorus_eq heq ?_)
  have e1 := abs_le.mp (h1 j)
  have e2 := abs_le.mp (h2 j)
  have hBL : 2 * (B_box : ℤ) < (L : ℤ) := by exact_mod_cast h2BL
  rw [abs_lt]
  constructor <;> linarith

/-- Given an integer route in `[-B_box, B_box]³` from `0` to a unit square corner cycling
`u` and `u'`, the two closed integer loops `loop 0 l_int p q r` and `loop 0 l_int r q p` bound
`pairE (x + toTorus u) (x + toTorus u') (h x)` at every `x : T3 L`. -/
theorem pairE_le_of_intCorner {B_box n : ℕ} (h2BL : 2 * B_box < L)
    {u u' s' : Fin 3 → ℤ} {j k : Fin 3} {α γ : ℤ} {l_int : List (Fin 3 → ℤ)}
    (hjk : j ≠ k) (hα : α = 1 ∨ α = -1) (hγ : γ = 1 ∨ γ = -1)
    (_hw : IsWalk IntStep 0 l_int)
    (hn : 2 * l_int.length + 4 ≤ n)
    (hlast : walkLast 0 l_int = s' + Pi.single k γ)
    (hpu : (walkPerm 0 l_int)⁻¹ u = s')
    (hqu' : (walkPerm 0 l_int)⁻¹ u' = s' + Pi.single j α)
    (huB : ∀ i, |u i| ≤ (B_box : ℤ))
    (hu'B : ∀ i, |u' i| ≤ (B_box : ℤ))
    (hwB : ∀ q ∈ (0 : Fin 3 → ℤ) :: l_int, ∀ i, |q i| ≤ (B_box : ℤ))
    (hsB : ∀ i, |s' i| ≤ (B_box : ℤ))
    (hqB : ∀ i, |(s' + Pi.single j α : Fin 3 → ℤ) i| ≤ (B_box : ℤ))
    (hrB : ∀ i, |(s' + Pi.single j α + Pi.single k γ : Fin 3 → ℤ) i| ≤ (B_box : ℤ))
    (h : T3 L → Cfg (T3 L) → ℂ) (x : T3 L) :
    let p := s'
    let q := s' + Pi.single j α
    let r := s' + Pi.single j α + Pi.single k γ
    pairE (x + toTorus u) (x + toTorus u') (h x) ≤
      ((n : ℝ) / 4) *
        (hPathCost h (x + toTorus (0 : Fin 3 → ℤ))
            ((loop 0 l_int p q r).map (fun w => x + toTorus w)) +
          hPathCost h (x + toTorus (0 : Fin 3 → ℤ))
            ((loop 0 l_int r q p).map (fun w => x + toTorus w))) := by
  intro p q r
  let F : (Fin 3 → ℤ) → T3 L := fun w => x + toTorus w
  let S : Set (Fin 3 → ℤ) := {w | ∀ i, |w i| ≤ (B_box : ℤ)}
  have hinjT : Set.InjOn (toTorus : (Fin 3 → ℤ) → T3 L) S :=
    fun q1 h1 q2 h2 heq => funext fun i =>
      by_contra fun hne => toTorus_ne_of_coord h2BL h1 h2 hne heq
  have hinjF : Set.InjOn F S :=
    fun q1 h1 q2 h2 heq => hinjT h1 h2 (add_left_cancel heq)
  have hzB : ∀ i, |(s' + Pi.single k γ : Fin 3 → ℤ) i| ≤ (B_box : ℤ) :=
    hlast ▸ hwB _ (walkLast_mem 0 l_int)
  have hpermF : ∀ {v v' : Fin 3 → ℤ}, v ∈ S → (walkPerm 0 l_int)⁻¹ v = v' →
      walkPerm (F 0) (l_int.map F) (F v') = F v := by
    intro v v' hv hperm
    have hm := walkPerm_inv_map_injOn hinjF hwB hv
    rw [hperm] at hm
    exact (Equiv.Perm.inv_eq_iff_eq.mp hm).symm
  have hv1 : walkPerm (F 0) (l_int.map F) (F p) = F u := hpermF huB hpu
  have hv2 : walkPerm (F 0) (l_int.map F) (F q) = F u' := hpermF hu'B hqu'
  have hlastF : walkLast (F 0) (l_int.map F) = F (s' + Pi.single k γ) := by
    rw [walkLast_map, hlast]
  have hne_zp : walkLast (F 0) (l_int.map F) ≠ F p := by
    rw [hlastF]
    intro he
    refine toTorus_ne_of_coord h2BL hzB hsB (j := k) ?_ (add_left_cancel he)
    simp only [Pi.add_apply, Pi.single_eq_same]
    rcases hγ with rfl | rfl <;> omega
  have hne_zq : walkLast (F 0) (l_int.map F) ≠ F q := by
    rw [hlastF]
    intro he
    refine toTorus_ne_of_coord h2BL hzB hqB (j := j) ?_ (add_left_cancel he)
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    rcases hα with rfl | rfl <;> omega
  have hne_zr : walkLast (F 0) (l_int.map F) ≠ F r := by
    rw [hlastF]
    intro he
    refine toTorus_ne_of_coord h2BL hzB hrB (j := j) ?_ (add_left_cancel he)
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    rcases hα with rfl | rfl <;> omega
  have hne_pq : F p ≠ F q := by
    intro he
    refine toTorus_ne_of_coord h2BL hsB hqB (j := j) ?_ (add_left_cancel he)
    change p j ≠ q j
    simp only [p, q, Pi.add_apply, Pi.single_eq_same]
    rcases hα with rfl | rfl <;> omega
  have hne_pr : F p ≠ F r := by
    intro he
    refine toTorus_ne_of_coord h2BL hsB hrB (j := j) ?_ (add_left_cancel he)
    change p j ≠ r j
    simp only [p, r, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    rcases hα with rfl | rfl <;> omega
  have hne_qr : F q ≠ F r := by
    intro he
    refine toTorus_ne_of_coord h2BL hqB hrB (j := k) ?_ (add_left_cancel he)
    change q k ≠ r k
    simp only [q, r, Pi.add_apply, Pi.single_eq_same]
    rcases hγ with rfl | rfl <;> omega
  have c1 := walkPerm_loop_conj hne_zp hne_zq hne_zr hne_pq hne_pr hne_qr
  have c2 := walkPerm_loop_conj hne_zr hne_zq hne_zp hne_qr.symm hne_pr.symm hne_pq.symm
  have ginj := (walkPerm (F 0) (l_int.map F)).injective
  have e1 := loop_map F 0 l_int p q r
  have e2 := loop_map F 0 l_int r q p
  have hlen1 : (loop (F 0) (l_int.map F) (F p) (F q) (F r)).length ≤ n := by
    rw [e1, List.length_map, length_loop]; omega
  have hlen2 : (loop (F 0) (l_int.map F) (F r) (F q) (F p)).length ≤ n := by
    rw [e2, List.length_map, length_loop]; omega
  have main := pairE_le_of_cycles h
    (x := F 0)
    (i := walkPerm (F 0) (l_int.map F) (F p))
    (j := walkPerm (F 0) (l_int.map F) (F q))
    (k := walkPerm (F 0) (l_int.map F) (F r))
    (l₁ := loop (F 0) (l_int.map F) (F p) (F q) (F r))
    (l₂ := loop (F 0) (l_int.map F) (F r) (F q) (F p))
    hlen1 hlen2 (walkLast_loop ..) (walkLast_loop ..) c1 c2
    (ginj.ne hne_pq) (ginj.ne hne_pr) (ginj.ne hne_qr)
  have hF0 : (toTorus (0 : Fin 3 → ℤ) : T3 L) = 0 := by
    funext i; simp [toTorus]
  rw [e1, e2, hv1, hv2] at main
  simpa only [F, hF0, add_zero] using main

end TorusRoute

/-! ### Wall-coordinate separation and wall-restricted path summation -/

section WallSum

variable {L : ℕ} [NeZero L]

/-- Coordinate predicate characterizing `cellIdx l v x ≠ cellIdx l v (x + ee a)` via `x a`. -/
def isWallCoord (l : ℕ) (v : T3 L) (a : Fin 3) (ξ : ZMod L) : Prop :=
  Body.cellIdx l v (Function.update (0 : T3 L) a ξ) ≠
    Body.cellIdx l v (Function.update (0 : T3 L) a ξ + ee a)

omit [NeZero L] in
lemma cellIdx_ne_iff_isWallCoord (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) :
    Body.cellIdx l v x ≠ Body.cellIdx l v (x + ee a) ↔ isWallCoord l v a (x a) := by
  unfold isWallCoord
  have hsame : ∀ y : T3 L, ∀ j : Fin 3, j ≠ a →
      Body.cellIdx l v y j = Body.cellIdx l v (y + ee a) j := by
    intro y j hja
    simp [Body.cellIdx, ee, hja]
  have hcoord1 : Body.cellIdx l v (Function.update (0 : T3 L) a (x a)) a = Body.cellIdx l v x a := by
    simp [Body.cellIdx]
  have hcoord2 :
      Body.cellIdx l v (Function.update (0 : T3 L) a (x a) + ee a) a =
        Body.cellIdx l v (x + ee a) a := by
    simp [Body.cellIdx]
  constructor
  · intro hne heq
    apply hne
    funext j
    by_cases hja : j = a
    · subst hja
      have ha := congrFun heq j
      simpa only [hcoord1, hcoord2] using ha
    · exact hsame x j hja
  · intro hne heq
    apply hne
    funext j
    by_cases hja : j = a
    · subst hja
      have ha := congrFun heq j
      simpa only [hcoord1, hcoord2] using ha
    · exact hsame (Function.update (0 : T3 L) a (x a)) j hja

lemma isWallCoord_separated {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v : T3 L) (a : Fin 3) (ξ : ZMod L) {k : ℕ} (hk : k < l)
    (h1 : isWallCoord l v a ξ) (h2 : isWallCoord l v a (ξ + (k : ZMod L))) :
    k = 0 := by
  let x : T3 L := Function.update (0 : T3 L) a ξ
  have hx1 : Body.cellIdx l v x ≠ Body.cellIdx l v (x + Pi.single a 1) := h1
  have hshift :
      x + (k : ZMod L) • (Pi.single a 1 : T3 L) = Function.update (0 : T3 L) a (ξ + (k : ZMod L)) := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [x]
    · simp [x, hja]
  have hx2 : Body.cellIdx l v (x + (k : ZMod L) • Pi.single a 1) ≠
      Body.cellIdx l v (x + (k : ZMod L) • Pi.single a 1 + Pi.single a 1) := by
    rw [hshift]
    exact h2
  have hzero := wall_separated l hl hL v x a k hk hx1 hx2
  have ha := congrFun hzero a
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at ha
  have hlt : k < L := by omega
  have hval := congrArg ZMod.val ha
  rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval

private lemma bondSq_add_ee (h : T3 L → Cfg (T3 L) → ℂ) (c : Fin 3) (z : T3 L) :
    bondSq h z (z + ee c) = sqn (hopVec h c z) := by
  unfold bondSq sqn hopVec
  rw [← sum_swapCfg z (z + ee c) (fun σ =>
    ‖h (z + ee c) σ - h z (swapCfg z (z + ee c) σ)‖ ^ 2)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [swapCfg_swapCfg]

private lemma bondSq_sub_ee (h : T3 L → Cfg (T3 L) → ℂ) (c : Fin 3) (z : T3 L) :
    bondSq h (z + ee c) z = sqn (hopVec h c z) := by
  unfold bondSq sqn hopVec
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [norm_sub_rev, swapCfg_comm]

private lemma sqn_nonneg_local {V : Type} [Fintype V] [DecidableEq V] (Ψ : Cfg V → ℂ) :
    0 ≤ sqn Ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

open Classical in
lemma bondSq_intStep_wall_sum (l : ℕ) (v : T3 L) (a : Fin 3)
    (h : T3 L → Cfg (T3 L) → ℂ) {p q : Fin 3 → ℤ} (hst : IntStep p q) :
    (∑ x : T3 L,
      if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else bondSq h (x + toTorus p) (x + toTorus q)) ≤
    ∑ z : T3 L,
      ((if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) +
        (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0)) *
        (∑ c : Fin 3, sqn (hopVec h c z)) := by
  obtain ⟨c, hq | hp⟩ := hst
  · subst hq
    have hstep : ∀ x : T3 L,
        x + toTorus (p + Pi.single c 1) = (x + toTorus p) + ee c := by
      intro x
      rw [toTorus_add_single, add_assoc]
    have hsum :
        (∑ x : T3 L,
          if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
          else bondSq h (x + toTorus p) (x + toTorus (p + Pi.single c 1))) =
        ∑ z : T3 L,
          (if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) *
            sqn (hopVec h c z) := by
      rw [← Equiv.sum_comp (Equiv.subRight (toTorus p : T3 L))]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if Body.cellIdx l v (z - toTorus p) = Body.cellIdx l v (z - toTorus p + ee a) then 0
        else bondSq h (z - toTorus p + toTorus p) (z - toTorus p + toTorus (p + Pi.single c 1))) = _
      rw [sub_add_cancel]
      have hiff :
          Body.cellIdx l v (z - toTorus p) ≠
            Body.cellIdx l v (z - toTorus p + ee a) ↔
          isWallCoord l v a (z a - (p a : ZMod L)) := by
        exact cellIdx_ne_iff_isWallCoord l v a (z - toTorus p)
      have heq :
          bondSq h z (z - toTorus p + toTorus (p + Pi.single c 1)) =
            sqn (hopVec h c z) := by
        rw [hstep (z - toTorus p), sub_add_cancel, bondSq_add_ee]
      by_cases hw : isWallCoord l v a (z a - (p a : ZMod L))
      · have hne :
            Body.cellIdx l v (z - toTorus p) ≠
              Body.cellIdx l v (z - toTorus p + ee a) := hiff.mpr hw
        rw [ite_eq_right hne, ite_eq_left hw, one_mul, heq]
      · have hne :
            Body.cellIdx l v (z - toTorus p) =
              Body.cellIdx l v (z - toTorus p + ee a) :=
          by_contra fun h' => hw (hiff.mp h')
        rw [ite_eq_left hne, ite_eq_right hw, zero_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hle1 : sqn (hopVec h c z) ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.single_le_sum (f := fun c' => sqn (hopVec h c' z))
        (fun c' _ => sqn_nonneg_local (hopVec h c' z)) (Finset.mem_univ c)
    have hnn1 : (0 : ℝ) ≤ if isWallCoord l v a (z a - (p a : ZMod L)) then 1 else 0 := by
      split_ifs <;> positivity
    have hnn2 : (0 : ℝ) ≤ if isWallCoord l v a (z a - ((p + Pi.single c 1 : Fin 3 → ℤ) a : ZMod L))
        then 1 else 0 := by
      split_ifs <;> positivity
    have hnnS : 0 ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.sum_nonneg fun c' _ => sqn_nonneg_local (hopVec h c' z)
    calc
      (if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) * sqn (hopVec h c z)
        ≤ (if isWallCoord l v a (z a - (p a : ZMod L)) then (1 : ℝ) else 0) *
            (∑ c' : Fin 3, sqn (hopVec h c' z)) :=
          mul_le_mul_of_nonneg_left hle1 hnn1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn2) hnnS
  · subst hp
    have hstep : ∀ x : T3 L,
        x + toTorus (q + Pi.single c 1) = (x + toTorus q) + ee c := by
      intro x
      rw [toTorus_add_single, add_assoc]
    have hsum :
        (∑ x : T3 L,
          if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
          else bondSq h (x + toTorus (q + Pi.single c 1)) (x + toTorus q)) =
        ∑ z : T3 L,
          (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0) *
            sqn (hopVec h c z) := by
      rw [← Equiv.sum_comp (Equiv.subRight (toTorus q : T3 L))]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if Body.cellIdx l v (z - toTorus q) = Body.cellIdx l v (z - toTorus q + ee a) then 0
        else bondSq h (z - toTorus q + toTorus (q + Pi.single c 1)) (z - toTorus q + toTorus q)) = _
      rw [sub_add_cancel]
      have hiff :
          Body.cellIdx l v (z - toTorus q) ≠
            Body.cellIdx l v (z - toTorus q + ee a) ↔
          isWallCoord l v a (z a - (q a : ZMod L)) := by
        exact cellIdx_ne_iff_isWallCoord l v a (z - toTorus q)
      have heq :
          bondSq h (z - toTorus q + toTorus (q + Pi.single c 1)) z =
            sqn (hopVec h c z) := by
        rw [hstep (z - toTorus q), sub_add_cancel, bondSq_sub_ee]
      by_cases hw : isWallCoord l v a (z a - (q a : ZMod L))
      · have hne :
            Body.cellIdx l v (z - toTorus q) ≠
              Body.cellIdx l v (z - toTorus q + ee a) := hiff.mpr hw
        rw [ite_eq_right hne, ite_eq_left hw, one_mul, heq]
      · have hne :
            Body.cellIdx l v (z - toTorus q) =
              Body.cellIdx l v (z - toTorus q + ee a) :=
          by_contra fun h' => hw (hiff.mp h')
        rw [ite_eq_left hne, ite_eq_right hw, zero_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hle1 : sqn (hopVec h c z) ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.single_le_sum (f := fun c' => sqn (hopVec h c' z))
        (fun c' _ => sqn_nonneg_local (hopVec h c' z)) (Finset.mem_univ c)
    have hnn1 : (0 : ℝ) ≤ if isWallCoord l v a (z a - ((q + Pi.single c 1 : Fin 3 → ℤ) a : ZMod L))
        then 1 else 0 := by
      split_ifs <;> positivity
    have hnn2 : (0 : ℝ) ≤ if isWallCoord l v a (z a - (q a : ZMod L)) then 1 else 0 := by
      split_ifs <;> positivity
    have hnnS : 0 ≤ ∑ c' : Fin 3, sqn (hopVec h c' z) :=
      Finset.sum_nonneg fun c' _ => sqn_nonneg_local (hopVec h c' z)
    calc
      (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0) * sqn (hopVec h c z)
        ≤ (if isWallCoord l v a (z a - (q a : ZMod L)) then (1 : ℝ) else 0) *
            (∑ c' : Fin 3, sqn (hopVec h c' z)) :=
          mul_le_mul_of_nonneg_left hle1 hnn2
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnn1) hnnS

open Classical in
private lemma hPathCost_intWalk_wall_sum_aux (l : ℕ) (v : T3 L) (a : Fin 3)
    (h : T3 L → Cfg (T3 L) → ℂ) :
    ∀ {p₀ : Fin 3 → ℤ} {Γ : List (Fin 3 → ℤ)},
      IsWalk IntStep p₀ Γ →
      (∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else hPathCost h (x + toTorus p₀) (Γ.map (fun w => x + toTorus w))) ≤
      ∑ z : T3 L,
        ((if isWallCoord l v a (z a - (p₀ a : ZMod L)) then (1 : ℝ) else 0) +
          2 * ((Γ.countP (fun w => decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ)) *
          (∑ c : Fin 3, sqn (hopVec h c z))
  | p₀, [], _ => by
      simp only [List.map_nil, hPathCost, ite_self, Finset.sum_const_zero]
      refine Finset.sum_nonneg fun z _ => mul_nonneg ?_
        (Finset.sum_nonneg fun c _ => sqn_nonneg_local (hopVec h c z))
      split_ifs <;> positivity
  | p₀, q :: Γ, hw => by
      have hsplit : ∀ x : T3 L,
          (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then (0 : ℝ)
           else hPathCost h (x + toTorus p₀)
             ((q :: Γ).map (fun w => x + toTorus w))) =
          (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
           else bondSq h (x + toTorus p₀) (x + toTorus q)) +
          (if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
           else hPathCost h (x + toTorus q) (Γ.map (fun w => x + toTorus w))) := by
        intro x
        simp only [List.map_cons, hPathCost]
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have h1 := bondSq_intStep_wall_sum l v a h hw.1
      have h2 := hPathCost_intWalk_wall_sum_aux l v a h hw.2
      refine (add_le_add h1 h2).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hnnS : 0 ≤ ∑ c : Fin 3, sqn (hopVec h c z) :=
        Finset.sum_nonneg fun c _ => sqn_nonneg_local (hopVec h c z)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hnnS
      simp only [List.countP_cons]
      by_cases hq : isWallCoord l v a (z a - (q a : ZMod L))
      · simp only [hq, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero]
        linarith

open Classical in
/-- Wall-restricted sum of `hPathCost` along an integer walk, bounded in terms of `countP` of wall
hits among the walk vertices. -/
theorem hPathCost_intWalk_wall_sum (l : ℕ) (v : T3 L) (a : Fin 3)
    (h : T3 L → Cfg (T3 L) → ℂ) {p₀ : Fin 3 → ℤ} {Γ : List (Fin 3 → ℤ)}
    (hw : IsWalk IntStep p₀ Γ) :
    (∑ x : T3 L,
      if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else hPathCost h (x + toTorus p₀) (Γ.map (fun w => x + toTorus w))) ≤
    2 * ∑ z : T3 L,
      (((p₀ :: Γ).countP (fun w => decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
        (∑ c : Fin 3, sqn (hopVec h c z)) := by
  refine (hPathCost_intWalk_wall_sum_aux l v a h hw).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hnnS : 0 ≤ ∑ c : Fin 3, sqn (hopVec h c z) :=
    Finset.sum_nonneg fun c _ => sqn_nonneg_local (hopVec h c z)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hnnS
  simp only [List.countP_cons]
  by_cases hp : isWallCoord l v a (z a - (p₀ a : ZMod L))
  · simp only [hp, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    linarith
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero]
    linarith

omit [NeZero L] in
private lemma countP_cover_ten {l : ℕ} (hl : 1 ≤ l) (P : ℤ → Bool) (ws : List (Fin 3 → ℤ))
    (a : Fin 3)
    (hdom : ∀ w ∈ ws, -((4 * l : ℕ) : ℤ) ≤ w a ∧ w a < ((6 * l : ℕ) : ℤ)) :
    ws.countP (fun w => P (w a)) ≤
      ∑ m : Fin 10, ws.countP (fun w =>
        decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
          w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P (w a)) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := hdom w List.mem_cons_self
    have ih' := ih (fun w' hw' => hdom w' (List.mem_cons_of_mem w hw'))
    simp only [List.countP_cons]
    by_cases hP : P (w a) = true
    · have hl0 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast (show 0 < l by omega)
      let idx : ℕ := ((w a + 4 * (l : ℤ)) / (l : ℤ)).toNat
      have hnonneg : 0 ≤ w a + 4 * (l : ℤ) := by push_cast at hw; linarith
      have hupper : w a + 4 * (l : ℤ) < 10 * (l : ℤ) := by push_cast at hw; linarith
      have hdiv0 : 0 ≤ (w a + 4 * (l : ℤ)) / (l : ℤ) := Int.ediv_nonneg hnonneg hl0.le
      have hdiv10 : (w a + 4 * (l : ℤ)) / (l : ℤ) < 10 := by
        rw [Int.ediv_lt_iff_lt_mul hl0]
        exact hupper
      have hidx_lt : idx < 10 := by
        dsimp [idx]
        omega
      let m₀ : Fin 10 := ⟨idx, hidx_lt⟩
      have hm₀_eq : (m₀.1 : ℤ) = (w a + 4 * (l : ℤ)) / (l : ℤ) := by
        dsimp [m₀, idx]
        omega
      have hmod := Int.emod_add_mul_ediv (w a + 4 * (l : ℤ)) (l : ℤ)
      have hmod0 := Int.emod_nonneg (w a + 4 * (l : ℤ)) (ne_of_gt hl0)
      have hmodlt := Int.emod_lt_of_pos (w a + 4 * (l : ℤ)) hl0
      have hbox : ((m₀.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
          w a < ((m₀.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ) := by
        rw [hm₀_eq]
        constructor <;> linarith
      let term (m : Fin 10) : ℕ :=
        if (decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
          w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P (w a)) = true then 1 else 0
      have hhit : term m₀ = 1 := by simp [term, hbox, hP]
      have h1 : 1 ≤ ∑ m : Fin 10, term m := by
        have hle : term m₀ ≤ ∑ m : Fin 10, term m :=
          Finset.single_le_sum (f := term) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m₀)
        rwa [hhit] at hle
      rw [ite_eq_left hP, Finset.sum_add_distrib]
      exact Nat.add_le_add ih' h1
    · rw [ite_eq_right hP, Nat.add_zero]
      refine ih'.trans (Finset.sum_le_sum fun m _ => ?_)
      simp [hP]

open Classical in
/-- Averaging `countP` of wall-coordinate hits over `l` height-shifted walks bounds the total hit
count by `10 * (2 * M_len + K_off * l)` uniformly in the shift `v` and base coordinate `ξ`. -/
theorem wall_countP_sum_le {l M_len K_off : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v : T3 L) (a : Fin 3) (ξ : ZMod L) (F : Fin l → List (Fin 3 → ℤ))
    (hlen : ∀ i : Fin l, (F i).length ≤ M_len)
    (hdom : ∀ i : Fin l, ∀ w ∈ F i, -((4 * l : ℕ) : ℤ) ≤ w a ∧ w a < ((6 * l : ℕ) : ℤ))
    (hoff : ∀ (i : Fin l) (η : ℤ),
      η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) → η ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) →
      (F i).countP (fun w => decide (w a = η)) ≤ K_off) :
    (∑ i : Fin l, (F i).countP (fun w => decide (isWallCoord l v a (ξ - (w a : ZMod L))))) ≤
      10 * (2 * M_len + K_off * l) := by
  let P_wall : ℤ → Bool := fun η => decide (isWallCoord l v a (ξ - (η : ZMod L)))
  let Q (m : Fin 10) (η : ℤ) : Prop :=
    ((m.1 : ℤ) - 4) * (l : ℤ) ≤ η ∧ η < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ) ∧
      isWallCoord l v a (ξ - (η : ZMod L))
  have hQ_uniq : ∀ (m : Fin 10) {η₁ η₂ : ℤ}, Q m η₁ → Q m η₂ → η₁ = η₂ := by
    intro m η₁ η₂ h1 h2
    have haux : ∀ {a₁ a₂ : ℤ}, a₁ ≤ a₂ → Q m a₁ → Q m a₂ → a₁ = a₂ := by
      intro a₁ a₂ hle q1 q2
      let k : ℕ := (a₂ - a₁).toNat
      have hk_lt : k < l := by
        dsimp [k]
        have := q1.1
        have := q2.2.1
        omega
      have hk_eq : a₂ = a₁ + (k : ℤ) := by
        dsimp [k]
        omega
      have hcast : (ξ - (a₂ : ZMod L)) + (k : ZMod L) = ξ - (a₁ : ZMod L) := by
        rw [hk_eq]
        push_cast
        ring
      have hk0 := isWallCoord_separated hl hL v a (ξ - (a₂ : ZMod L)) hk_lt q2.2.2
        (by rw [hcast]; exact q1.2.2)
      omega
    rcases le_total η₁ η₂ with hle | hle
    · exact haux hle h1 h2
    · exact (haux hle h2 h1).symm
  have hblock : ∀ m : Fin 10,
      (∑ i : Fin l, (F i).countP (fun w =>
        decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
          w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a))) ≤
      2 * M_len + K_off * l := by
    intro m
    by_cases hex : ∃ η₀ : ℤ, Q m η₀
    · obtain ⟨η₀, hη₀⟩ := hex
      have hpt : ∀ i : Fin l,
          (F i).countP (fun w =>
            decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
              w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) ≤
          (F i).countP (fun w => decide (w a = η₀)) := by
        intro i
        refine List.countP_mono_left ?_
        intro w _ htrue
        dsimp only [P_wall] at htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue ⊢
        exact hQ_uniq m ⟨htrue.1.1, htrue.1.2, htrue.2⟩ hη₀
      refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
      let S₁ : Finset (Fin l) := Finset.univ.filter fun i : Fin l =>
        η₀ = ((4 * l + 2 + i.1 : ℕ) : ℤ)
      let S₂ : Finset (Fin l) := Finset.univ.filter fun i : Fin l =>
        η₀ = ((4 * l + 3 + i.1 : ℕ) : ℤ)
      let S : Finset (Fin l) := S₁ ∪ S₂
      have hS₁ : S₁.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro i₁ hi₁ i₂ hi₂
        have e1 := (Finset.mem_filter.mp hi₁).2
        have e2 := (Finset.mem_filter.mp hi₂).2
        ext
        omega
      have hS₂ : S₂.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro i₁ hi₁ i₂ hi₂
        have e1 := (Finset.mem_filter.mp hi₁).2
        have e2 := (Finset.mem_filter.mp hi₂).2
        ext
        omega
      have hScard : S.card ≤ 2 := (Finset.card_union_le S₁ S₂).trans (by omega)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l)) (· ∈ S)]
      have hfilt_eq : Finset.univ.filter (· ∈ S) = S := by ext i; simp
      rw [hfilt_eq]
      have hpart1 : (∑ i ∈ S, (F i).countP (fun w => decide (w a = η₀))) ≤ 2 * M_len := by
        calc
          (∑ i ∈ S, (F i).countP (fun w => decide (w a = η₀)))
            ≤ ∑ _i ∈ S, M_len :=
              Finset.sum_le_sum fun i _ => (List.countP_le_length).trans (hlen i)
          _ = S.card * M_len := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * M_len := Nat.mul_le_mul_right M_len hScard
      have hpart2 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin l => i ∉ S),
            (F i).countP (fun w => decide (w a = η₀))) ≤ K_off * l := by
        calc
          _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin l => i ∉ S), K_off := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnotS : i ∉ S := (Finset.mem_filter.mp hi).2
              have hne1 : η₀ ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) := fun h =>
                hnotS (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              have hne2 : η₀ ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) := fun h =>
                hnotS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              exact hoff i η₀ hne1 hne2
          _ = (Finset.univ.filter (fun i : Fin l => i ∉ S)).card * K_off := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ l * K_off := by
              have hc : (Finset.univ.filter (fun i : Fin l => i ∉ S)).card ≤ l :=
                (Finset.card_filter_le _ _).trans (by simp)
              exact Nat.mul_le_mul_right K_off hc
          _ = K_off * l := Nat.mul_comm l K_off
      exact Nat.add_le_add hpart1 hpart2
    · push Not at hex
      have hzero : ∀ i : Fin l,
          (F i).countP (fun w =>
            decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
              w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) = 0 := by
        intro i
        rw [List.countP_eq_zero]
        intro w _ htrue
        dsimp only [P_wall] at htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
        exact hex (w a) ⟨htrue.1.1, htrue.1.2, htrue.2⟩
      simp only [hzero, Finset.sum_const_zero]
      exact Nat.zero_le _
  calc
    (∑ i : Fin l, (F i).countP (fun w => P_wall (w a)))
      ≤ ∑ i : Fin l, ∑ m : Fin 10, (F i).countP (fun w =>
          decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
            w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) :=
        Finset.sum_le_sum fun i _ => countP_cover_ten hl P_wall (F i) a (hdom i)
    _ = ∑ m : Fin 10, ∑ i : Fin l, (F i).countP (fun w =>
          decide (((m.1 : ℤ) - 4) * (l : ℤ) ≤ w a ∧
            w a < ((m.1 : ℤ) - 4) * (l : ℤ) + (l : ℤ)) && P_wall (w a)) :=
        Finset.sum_comm
    _ ≤ ∑ _m : Fin 10, (2 * M_len + K_off * l) :=
        Finset.sum_le_sum fun m _ => hblock m
    _ = 10 * (2 * M_len + K_off * l) := by simp

end WallSum

end WeakExchange.FixedWeak
