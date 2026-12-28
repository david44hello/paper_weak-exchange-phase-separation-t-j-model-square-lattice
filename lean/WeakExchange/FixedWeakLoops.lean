-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FixedWeakWalk
import Mathlib

@[expose] public section
noncomputable section

namespace WeakExchange.FixedWeak

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardDoping.Loops
open HubbardTexture (T3 ee)
open scoped BigOperators

/-! ### Coordinate frame relative to wall normal `a : Fin 3` -/

def axisB (a : Fin 3) : Fin 3 := a + 1
def axisC (a : Fin 3) : Fin 3 := a + 2

lemma axis_ne (a : Fin 3) : a ≠ axisB a ∧ a ≠ axisC a ∧ axisB a ≠ axisC a := by
  fin_cases a <;> decide

lemma axis_cases (a j : Fin 3) : j = a ∨ j = axisB a ∨ j = axisC a := by
  fin_cases a <;> fin_cases j <;> decide

/-- Point in `ℤ³` given by its coordinates along `(a, axisB a, axisC a)`. -/
def mkPt (a : Fin 3) (xa xb xc : ℤ) : Fin 3 → ℤ :=
  fun j => if j = a then xa else if j = axisB a then xb else xc

@[simp] lemma mkPt_a (a : Fin 3) (xa xb xc : ℤ) : mkPt a xa xb xc a = xa := by
  simp [mkPt]

@[simp] lemma mkPt_b (a : Fin 3) (xa xb xc : ℤ) : mkPt a xa xb xc (axisB a) = xb := by
  have h := (axis_ne a).1.symm
  simp [mkPt, h]

@[simp] lemma mkPt_c (a : Fin 3) (xa xb xc : ℤ) : mkPt a xa xb xc (axisC a) = xc := by
  obtain ⟨_, h2, h3⟩ := axis_ne a
  simp [mkPt, h2.symm, h3.symm]

lemma mkPt_self (a : Fin 3) (w : Fin 3 → ℤ) :
    mkPt a (w a) (w (axisB a)) (w (axisC a)) = w := by
  funext j
  rcases axis_cases a j with rfl | rfl | rfl <;> simp

lemma mkPt_zero (a : Fin 3) : mkPt a 0 0 0 = (0 : Fin 3 → ℤ) := by
  funext j
  simp [mkPt]

lemma mkPt_inj (a : Fin 3) {xa₁ xb₁ xc₁ xa₂ xb₂ xc₂ : ℤ} :
    mkPt a xa₁ xb₁ xc₁ = mkPt a xa₂ xb₂ xc₂ ↔ xa₁ = xa₂ ∧ xb₁ = xb₂ ∧ xc₁ = xc₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h a,
      by simpa using congrFun h (axisB a),
      by simpa using congrFun h (axisC a)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

lemma mkPt_congr (a : Fin 3) {xa₁ xb₁ xc₁ xa₂ xb₂ xc₂ : ℤ}
    (ha : xa₁ = xa₂) (hb : xb₁ = xb₂) (hc : xc₁ = xc₂) :
    mkPt a xa₁ xb₁ xc₁ = mkPt a xa₂ xb₂ xc₂ := by
  subst ha; subst hb; subst hc; rfl

lemma mkPt_add_a (a : Fin 3) (xa xb xc e : ℤ) :
    mkPt a (xa + e) xb xc = mkPt a xa xb xc + Pi.single a e := by
  have hne := axis_ne a
  funext j
  rcases axis_cases a j with h | h | h
  · rw [h]; simp
  · rw [h]; simp [Pi.single_eq_of_ne hne.1.symm]
  · rw [h]; simp [Pi.single_eq_of_ne hne.2.1.symm]

lemma mkPt_add_b (a : Fin 3) (xa xb xc e : ℤ) :
    mkPt a xa (xb + e) xc = mkPt a xa xb xc + Pi.single (axisB a) e := by
  have hne := axis_ne a
  funext j
  rcases axis_cases a j with h | h | h
  · rw [h]; simp [Pi.single_eq_of_ne hne.1]
  · rw [h]; simp
  · rw [h]; simp [Pi.single_eq_of_ne hne.2.2.symm]

lemma mkPt_add_c (a : Fin 3) (xa xb xc e : ℤ) :
    mkPt a xa xb (xc + e) = mkPt a xa xb xc + Pi.single (axisC a) e := by
  have hne := axis_ne a
  funext j
  rcases axis_cases a j with h | h | h
  · rw [h]; simp [Pi.single_eq_of_ne hne.2.1]
  · rw [h]; simp [Pi.single_eq_of_ne hne.2.2]
  · rw [h]; simp

lemma intStep_mkPt_a (a : Fin 3) (xa xb xc e : ℤ) (he : e = 1 ∨ e = -1) :
    IntStep (mkPt a xa xb xc) (mkPt a (xa + e) xb xc) := by
  rw [mkPt_add_a]
  exact intStep_add _ a he

lemma intStep_mkPt_b (a : Fin 3) (xa xb xc e : ℤ) (he : e = 1 ∨ e = -1) :
    IntStep (mkPt a xa xb xc) (mkPt a xa (xb + e) xc) := by
  rw [mkPt_add_b]
  exact intStep_add _ (axisB a) he

lemma intStep_mkPt_c (a : Fin 3) (xa xb xc e : ℤ) (he : e = 1 ∨ e = -1) :
    IntStep (mkPt a xa xb xc) (mkPt a xa xb (xc + e)) := by
  rw [mkPt_add_c]
  exact intStep_add _ (axisC a) he

/-! ### Explicit tracked routes in `ℤ³` -/

/-- An explicit integer walk from `z` to `z'` transporting spins `(s, r)` to `(s', r')`, bounded in
length by `n`, staying inside `[-4 B_max, t + 1] × [-4 B_max - 1, 4 B_max + 1]²`, and visiting any
off-shelf height `η ∉ {t, t + 1}` at most `K` times. -/
structure TrackedRoute (a : Fin 3) (t B_max : ℤ) (n K : ℕ)
    (z s r z' s' r' : Fin 3 → ℤ) where
  l : List (Fin 3 → ℤ)
  walk : IsWalk IntStep z l
  len_le : l.length ≤ n
  last_eq : walkLast z l = z'
  perm_s : (walkPerm z l)⁻¹ s = s'
  perm_r : (walkPerm z l)⁻¹ r = r'
  box_a : ∀ w ∈ l, -(4 * B_max) ≤ w a ∧ w a ≤ t + 1
  box_bc : ∀ w ∈ l, |w (axisB a)| ≤ 4 * B_max + 1 ∧ |w (axisC a)| ≤ 4 * B_max + 1
  off_count : ∀ η : ℤ, η ≠ t → η ≠ t + 1 →
    l.countP (fun w => decide (w a = η)) ≤ K

namespace TrackedRoute

def refl (a : Fin 3) (t B_max : ℤ) (z s r : Fin 3 → ℤ) :
    TrackedRoute a t B_max 0 0 z s r z s r where
  l := []
  walk := trivial
  len_le := le_rfl
  last_eq := rfl
  perm_s := by simp [walkPerm]
  perm_r := by simp [walkPerm]
  box_a := by simp
  box_bc := by simp
  off_count := by simp

def weaken {a : Fin 3} {t B_max : ℤ} {n K n' K' : ℕ} {z s r z' s' r' : Fin 3 → ℤ}
    (R : TrackedRoute a t B_max n K z s r z' s' r') (hn : n ≤ n') (hK : K ≤ K') :
    TrackedRoute a t B_max n' K' z s r z' s' r' where
  l := R.l
  walk := R.walk
  len_le := R.len_le.trans hn
  last_eq := R.last_eq
  perm_s := R.perm_s
  perm_r := R.perm_r
  box_a := R.box_a
  box_bc := R.box_bc
  off_count η h1 h2 := (R.off_count η h1 h2).trans hK

def withCount {a : Fin 3} {t B_max : ℤ} {n K K' : ℕ} {z s r z' s' r' : Fin 3 → ℤ}
    (R : TrackedRoute a t B_max n K z s r z' s' r')
    (hc : ∀ η : ℤ, η ≠ t → η ≠ t + 1 → R.l.countP (fun w => decide (w a = η)) ≤ K') :
    TrackedRoute a t B_max n K' z s r z' s' r' where
  l := R.l
  walk := R.walk
  len_le := R.len_le
  last_eq := R.last_eq
  perm_s := R.perm_s
  perm_r := R.perm_r
  box_a := R.box_a
  box_bc := R.box_bc
  off_count := hc

def castEnd {a : Fin 3} {t B_max : ℤ} {n K : ℕ} {z s r z' s' r' z'' s'' r'' : Fin 3 → ℤ}
    (R : TrackedRoute a t B_max n K z s r z' s' r')
    (hz : z' = z'') (hs : s' = s'') (hr : r' = r'') :
    TrackedRoute a t B_max n K z s r z'' s'' r'' where
  l := R.l
  walk := R.walk
  len_le := R.len_le
  last_eq := R.last_eq.trans hz
  perm_s := R.perm_s.trans hs
  perm_r := R.perm_r.trans hr
  box_a := R.box_a
  box_bc := R.box_bc
  off_count := R.off_count

def castStart {a : Fin 3} {t B_max : ℤ} {n K : ℕ} {z s r z₀ s₀ r₀ z' s' r' : Fin 3 → ℤ}
    (R : TrackedRoute a t B_max n K z s r z' s' r')
    (hz : z₀ = z) (hs : s₀ = s) (hr : r₀ = r) :
    TrackedRoute a t B_max n K z₀ s₀ r₀ z' s' r' where
  l := R.l
  walk := hz.symm ▸ R.walk
  len_le := R.len_le
  last_eq := hz.symm ▸ R.last_eq
  perm_s := hz.symm ▸ hs.symm ▸ R.perm_s
  perm_r := hz.symm ▸ hr.symm ▸ R.perm_r
  box_a := R.box_a
  box_bc := R.box_bc
  off_count := R.off_count

def trans {a : Fin 3} {t B_max : ℤ} {n₁ K₁ n₂ K₂ : ℕ}
    {z₀ s₀ r₀ z₁ s₁ r₁ z₂ s₂ r₂ : Fin 3 → ℤ}
    (R₁ : TrackedRoute a t B_max n₁ K₁ z₀ s₀ r₀ z₁ s₁ r₁)
    (R₂ : TrackedRoute a t B_max n₂ K₂ z₁ s₁ r₁ z₂ s₂ r₂) :
    TrackedRoute a t B_max (n₁ + n₂) (K₁ + K₂) z₀ s₀ r₀ z₂ s₂ r₂ where
  l := R₁.l ++ R₂.l
  walk := isWalk_append.mpr ⟨R₁.walk, R₁.last_eq.symm ▸ R₂.walk⟩
  len_le := by rw [List.length_append]; exact Nat.add_le_add R₁.len_le R₂.len_le
  last_eq := by rw [walkLast_append, R₁.last_eq, R₂.last_eq]
  perm_s := by rw [walkPerm_append, R₁.last_eq, mul_inv_rev, Equiv.Perm.mul_apply, R₁.perm_s, R₂.perm_s]
  perm_r := by rw [walkPerm_append, R₁.last_eq, mul_inv_rev, Equiv.Perm.mul_apply, R₁.perm_r, R₂.perm_r]
  box_a w hw := by
    rcases List.mem_append.mp hw with hw | hw
    · exact R₁.box_a w hw
    · exact R₂.box_a w hw
  box_bc w hw := by
    rcases List.mem_append.mp hw with hw | hw
    · exact R₁.box_bc w hw
    · exact R₂.box_bc w hw
  off_count η h1 h2 := by
    rw [List.countP_append]
    exact Nat.add_le_add (R₁.off_count η h1 h2) (R₂.off_count η h1 h2)

def freeStep {a : Fin 3} {t B_max : ℤ} {z y s r : Fin 3 → ℤ}
    (hst : IntStep z y) (hsz : s ≠ z) (hsy : s ≠ y) (hrz : r ≠ z) (hry : r ≠ y)
    (ha : -(4 * B_max) ≤ y a ∧ y a ≤ t + 1)
    (hbc : |y (axisB a)| ≤ 4 * B_max + 1 ∧ |y (axisC a)| ≤ 4 * B_max + 1) :
    TrackedRoute a t B_max 1 1 z s r y s r where
  l := [y]
  walk := ⟨hst, trivial⟩
  len_le := le_rfl
  last_eq := rfl
  perm_s := by simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hsz hsy]
  perm_r := by simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hrz hry]
  box_a w hw := by rcases List.mem_singleton.mp hw with rfl; exact ha
  box_bc w hw := by rcases List.mem_singleton.mp hw with rfl; exact hbc
  off_count _ _ _ := List.countP_le_length

def freeStepHigh {a : Fin 3} {t B_max : ℤ} {z y s r : Fin 3 → ℤ}
    (hst : IntStep z y) (hsz : s ≠ z) (hsy : s ≠ y) (hrz : r ≠ z) (hry : r ≠ y)
    (hhigh : y a = t ∨ y a = t + 1)
    (ha : -(4 * B_max) ≤ y a ∧ y a ≤ t + 1)
    (hbc : |y (axisB a)| ≤ 4 * B_max + 1 ∧ |y (axisC a)| ≤ 4 * B_max + 1) :
    TrackedRoute a t B_max 1 0 z s r y s r where
  l := [y]
  walk := ⟨hst, trivial⟩
  len_le := le_rfl
  last_eq := rfl
  perm_s := by simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hsz hsy]
  perm_r := by simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hrz hry]
  box_a w hw := by rcases List.mem_singleton.mp hw with rfl; exact ha
  box_bc w hw := by rcases List.mem_singleton.mp hw with rfl; exact hbc
  off_count η h1 h2 := by
    rcases hhigh with heq | heq <;> simp [heq, Ne.symm h1, Ne.symm h2]

def pushFstStep {a : Fin 3} {t B_max : ℤ} {z s r : Fin 3 → ℤ}
    (hst : IntStep z s) (hrz : r ≠ z) (hrs : r ≠ s)
    (ha : -(4 * B_max) ≤ s a ∧ s a ≤ t + 1)
    (hbc : |s (axisB a)| ≤ 4 * B_max + 1 ∧ |s (axisC a)| ≤ 4 * B_max + 1) :
    TrackedRoute a t B_max 1 1 z s r s z r where
  l := [s]
  walk := ⟨hst, trivial⟩
  len_le := le_rfl
  last_eq := rfl
  perm_s := by simp [walkPerm]
  perm_r := by simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hrz hrs]
  box_a w hw := by rcases List.mem_singleton.mp hw with rfl; exact ha
  box_bc w hw := by rcases List.mem_singleton.mp hw with rfl; exact hbc
  off_count _ _ _ := List.countP_le_length

def pushFstStepHigh {a : Fin 3} {t B_max : ℤ} {z s r : Fin 3 → ℤ}
    (hst : IntStep z s) (hrz : r ≠ z) (hrs : r ≠ s)
    (hhigh : s a = t ∨ s a = t + 1)
    (ha : -(4 * B_max) ≤ s a ∧ s a ≤ t + 1)
    (hbc : |s (axisB a)| ≤ 4 * B_max + 1 ∧ |s (axisC a)| ≤ 4 * B_max + 1) :
    TrackedRoute a t B_max 1 0 z s r s z r where
  l := [s]
  walk := ⟨hst, trivial⟩
  len_le := le_rfl
  last_eq := rfl
  perm_s := by simp [walkPerm]
  perm_r := by simp [walkPerm, Equiv.swap_apply_of_ne_of_ne hrz hrs]
  box_a w hw := by rcases List.mem_singleton.mp hw with rfl; exact ha
  box_bc w hw := by rcases List.mem_singleton.mp hw with rfl; exact hbc
  off_count η h1 h2 := by
    rcases hhigh with heq | heq <;> simp [heq, Ne.symm h1, Ne.symm h2]

end TrackedRoute

/-! ### Elementary route gadgets for Phases 1--5 -/

section Gadgets

private lemma climbFree_aux (a : Fin 3) (t B_max xb xc : ℤ) (s r : Fin 3 → ℤ)
    (hbc : |xb| ≤ 4 * B_max + 1 ∧ |xc| ≤ 4 * B_max + 1) :
    ∀ (m : ℕ) (k : ℤ),
      -(4 * B_max) ≤ k → k + (m : ℤ) ≤ t + 1 →
      (∀ h : ℤ, k ≤ h → h ≤ k + (m : ℤ) → mkPt a h xb xc ≠ s ∧ mkPt a h xb xc ≠ r) →
      ∃ R : TrackedRoute a t B_max m 1 (mkPt a k xb xc) s r (mkPt a (k + (m : ℤ)) xb xc) s r,
        (∀ w ∈ R.l, k + 1 ≤ w a) ∧ ∀ η : ℤ, R.l.countP (fun w => decide (w a = η)) ≤ 1
  | 0, k, _, _, _ =>
      ⟨(TrackedRoute.refl a t B_max _ s r).weaken (Nat.zero_le 0) (by decide)
        |>.castEnd (by simp) rfl rfl,
        by simp [TrackedRoute.castEnd, TrackedRoute.weaken, TrackedRoute.refl],
        by simp [TrackedRoute.castEnd, TrackedRoute.weaken, TrackedRoute.refl]⟩
  | m + 1, k, hk_lo, hk_hi, havoid => by
      have h0 := havoid k le_rfl (by push_cast; omega)
      have h1 := havoid (k + 1) (by omega) (by push_cast; omega)
      let st := TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max) (s := s) (r := r)
        (intStep_mkPt_a a k xb xc 1 (Or.inl rfl))
        h0.1.symm h1.1.symm h0.2.symm h1.2.symm
        (by simp; push_cast at hk_hi; omega)
        (by simpa using hbc)
      obtain ⟨R_tail, htail_lo, htail_cnt⟩ := climbFree_aux a t B_max xb xc s r hbc m (k + 1)
        (by omega) (by push_cast at hk_hi ⊢; omega)
        (fun h hh1 hh2 => havoid h (by omega) (by push_cast at hh2 ⊢; omega))
      let R_raw := ((st.trans R_tail).weaken (show 1 + m ≤ m + 1 by omega) le_rfl).castEnd
        (mkPt_congr a (show k + 1 + (m : ℤ) = k + ((m + 1 : ℕ) : ℤ) by push_cast; ring) rfl rfl)
        rfl rfl
      have hcnt : ∀ η : ℤ, R_raw.l.countP (fun w => decide (w a = η)) ≤ 1 := by
        intro η
        change ([mkPt a (k + 1) xb xc] ++ R_tail.l).countP (fun w => decide (w a = η)) ≤ 1
        simp only [List.singleton_append, List.countP_cons, mkPt_a]
        by_cases hη : k + 1 = η
        · subst hη
          have hz : R_tail.l.countP (fun w => decide (w a = k + 1)) = 0 := by
            rw [List.countP_eq_zero]
            intro w hw
            have := htail_lo w hw
            simp only [decide_eq_true_eq]
            omega
          simp [hz]
        · simp only [hη, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact htail_cnt η
      refine ⟨R_raw.withCount (fun η _ _ => hcnt η), ?_, hcnt⟩
      intro w hw
      change w ∈ [mkPt a (k + 1) xb xc] ++ R_tail.l at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_singleton.mp hw with rfl; simp
      · have := htail_lo w hw; omega

private lemma descendFree_aux (a : Fin 3) (t B_max xb xc : ℤ) (s r : Fin 3 → ℤ)
    (hbc : |xb| ≤ 4 * B_max + 1 ∧ |xc| ≤ 4 * B_max + 1) :
    ∀ (m : ℕ) (top : ℤ),
      -(4 * B_max) ≤ top - (m : ℤ) → top ≤ t + 1 →
      (∀ h : ℤ, top - (m : ℤ) ≤ h → h ≤ top → mkPt a h xb xc ≠ s ∧ mkPt a h xb xc ≠ r) →
      ∃ R : TrackedRoute a t B_max m 1 (mkPt a top xb xc) s r (mkPt a (top - (m : ℤ)) xb xc) s r,
        (∀ w ∈ R.l, w a ≤ top - 1) ∧ ∀ η : ℤ, R.l.countP (fun w => decide (w a = η)) ≤ 1
  | 0, top, _, _, _ =>
      ⟨(TrackedRoute.refl a t B_max _ s r).weaken (Nat.zero_le 0) (by decide)
        |>.castEnd (by simp) rfl rfl,
        by simp [TrackedRoute.castEnd, TrackedRoute.weaken, TrackedRoute.refl],
        by simp [TrackedRoute.castEnd, TrackedRoute.weaken, TrackedRoute.refl]⟩
  | m + 1, top, hlo, hhi, havoid => by
      have h0 := havoid top (by push_cast; omega) le_rfl
      have h1 := havoid (top - 1) (by push_cast; omega) (by omega)
      have heq_step : mkPt a (top + (-1)) xb xc = mkPt a (top - 1) xb xc :=
        mkPt_congr a (show top + (-1) = top - 1 by omega) rfl rfl
      let st := (TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max) (s := s) (r := r)
        (intStep_mkPt_a a top xb xc (-1) (Or.inr rfl))
        h0.1.symm (by rw [heq_step]; exact h1.1.symm)
        h0.2.symm (by rw [heq_step]; exact h1.2.symm)
        (by simp; push_cast at hlo; omega)
        (by simpa using hbc)).castEnd heq_step rfl rfl
      obtain ⟨R_tail, htail_hi, htail_cnt⟩ := descendFree_aux a t B_max xb xc s r hbc m (top - 1)
        (by push_cast at hlo ⊢; omega) (by omega)
        (fun h hh1 hh2 => havoid h (by push_cast at hh1 ⊢; omega) (by omega))
      let R_raw := ((st.trans R_tail).weaken (show 1 + m ≤ m + 1 by omega) le_rfl).castEnd
        (mkPt_congr a (show top - 1 - (m : ℤ) = top - ((m + 1 : ℕ) : ℤ) by push_cast; ring) rfl rfl)
        rfl rfl
      have hcnt : ∀ η : ℤ, R_raw.l.countP (fun w => decide (w a = η)) ≤ 1 := by
        intro η
        change ([mkPt a (top + -1) xb xc] ++ R_tail.l).countP (fun w => decide (w a = η)) ≤ 1
        simp only [List.singleton_append, List.countP_cons, mkPt_a]
        by_cases hη : top + -1 = η
        · subst hη
          have hz : R_tail.l.countP (fun w => decide (w a = top + -1)) = 0 := by
            rw [List.countP_eq_zero]
            intro w hw
            have := htail_hi w hw
            simp only [decide_eq_true_eq]
            omega
          simp [hz]
        · simp only [hη, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact htail_cnt η
      refine ⟨R_raw.withCount (fun η _ _ => hcnt η), ?_, hcnt⟩
      intro w hw
      change w ∈ [mkPt a (top + -1) xb xc] ++ R_tail.l at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_singleton.mp hw with rfl; simp
      · have := htail_hi w hw; omega

private lemma walkBHigh_aux (a : Fin 3) (t B_max : ℤ) (s r : Fin 3 → ℤ)
    (ht_lo : -(4 * B_max) ≤ t + 1) (hs_hi : s a < t + 1) (hr_hi : r a < t + 1) :
    ∀ (m : ℕ) (xb xb_end xc : ℤ),
      (xb_end - xb).natAbs = m →
      |xb| ≤ 4 * B_max + 1 → |xb_end| ≤ 4 * B_max + 1 → |xc| ≤ 4 * B_max + 1 →
      Nonempty (TrackedRoute a t B_max m 0
        (mkPt a (t + 1) xb xc) s r (mkPt a (t + 1) xb_end xc) s r)
  | 0, xb, xb_end, xc, hm, _, _, _ => by
      have heq : xb = xb_end := by omega
      subst heq
      exact ⟨TrackedRoute.refl a t B_max _ s r⟩
  | m + 1, xb, xb_end, xc, hm, hxb, hxb_end, hxc => by
      let δ : ℤ := if xb < xb_end then 1 else -1
      have hδ : δ = 1 ∨ δ = -1 := by dsimp [δ]; split_ifs <;> simp
      have hm' : (xb_end - (xb + δ)).natAbs = m := by dsimp [δ]; split_ifs <;> omega
      have hxb' : |xb + δ| ≤ 4 * B_max + 1 := by
        have h1 := abs_le.mp hxb
        have h2 := abs_le.mp hxb_end
        dsimp [δ]; split_ifs <;> (rw [abs_le]; constructor <;> omega)
      have hne_s : ∀ b' : ℤ, s ≠ mkPt a (t + 1) b' xc := by
        intro b' he; have := congrFun he a; simp at this; omega
      have hne_r : ∀ b' : ℤ, r ≠ mkPt a (t + 1) b' xc := by
        intro b' he; have := congrFun he a; simp at this; omega
      let st := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max) (s := s) (r := r)
        (intStep_mkPt_b a (t + 1) xb xc δ hδ)
        (hne_s xb) (hne_s (xb + δ)) (hne_r xb) (hne_r (xb + δ))
        (Or.inr (by simp))
        (by simp [ht_lo])
        (by simp [hxb', hxc])
      obtain ⟨R_tail⟩ := walkBHigh_aux a t B_max s r ht_lo hs_hi hr_hi m (xb + δ) xb_end xc
        hm' hxb' hxb_end hxc
      exact ⟨(st.trans R_tail).weaken (by omega) le_rfl⟩

private lemma walkCHigh_aux (a : Fin 3) (t B_max : ℤ) (s r : Fin 3 → ℤ)
    (ht_lo : -(4 * B_max) ≤ t + 1) (hs_hi : s a < t + 1) (hr_hi : r a < t + 1) :
    ∀ (m : ℕ) (xb xc xc_end : ℤ),
      (xc_end - xc).natAbs = m →
      |xb| ≤ 4 * B_max + 1 → |xc| ≤ 4 * B_max + 1 → |xc_end| ≤ 4 * B_max + 1 →
      Nonempty (TrackedRoute a t B_max m 0
        (mkPt a (t + 1) xb xc) s r (mkPt a (t + 1) xb xc_end) s r)
  | 0, xb, xc, xc_end, hm, _, _, _ => by
      have heq : xc = xc_end := by omega
      subst heq
      exact ⟨TrackedRoute.refl a t B_max _ s r⟩
  | m + 1, xb, xc, xc_end, hm, hxb, hxc, hxc_end => by
      let δ : ℤ := if xc < xc_end then 1 else -1
      have hδ : δ = 1 ∨ δ = -1 := by dsimp [δ]; split_ifs <;> simp
      have hm' : (xc_end - (xc + δ)).natAbs = m := by dsimp [δ]; split_ifs <;> omega
      have hxc' : |xc + δ| ≤ 4 * B_max + 1 := by
        have h1 := abs_le.mp hxc
        have h2 := abs_le.mp hxc_end
        dsimp [δ]; split_ifs <;> (rw [abs_le]; constructor <;> omega)
      have hne_s : ∀ c' : ℤ, s ≠ mkPt a (t + 1) xb c' := by
        intro c' he; have := congrFun he a; simp at this; omega
      have hne_r : ∀ c' : ℤ, r ≠ mkPt a (t + 1) xb c' := by
        intro c' he; have := congrFun he a; simp at this; omega
      let st := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max) (s := s) (r := r)
        (intStep_mkPt_c a (t + 1) xb xc δ hδ)
        (hne_s xc) (hne_s (xc + δ)) (hne_r xc) (hne_r (xc + δ))
        (Or.inr (by simp))
        (by simp [ht_lo])
        (by simp [hxb, hxc'])
      obtain ⟨R_tail⟩ := walkCHigh_aux a t B_max s r ht_lo hs_hi hr_hi m xb (xc + δ) xc_end
        hm' hxb hxc' hxc_end
      exact ⟨(st.trans R_tail).weaken (by omega) le_rfl⟩

private lemma ite_eq_comm (x y : ℤ) :
    (if x = y then (1 : ℕ) else 0) = if y = x then 1 else 0 := by
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · have h' : y ≠ x := fun hyx => h hyx.symm
    rw [ite_eq_right h, ite_eq_right h']

private lemma pullUp_aux (a : Fin 3) (t B_max xb xc σ₁ : ℤ) (r : Fin 3 → ℤ)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (hbc : |xb| ≤ 4 * B_max + 1 ∧ |xc| ≤ 4 * B_max + 1)
    (hsp_b : |xb + σ₁| ≤ 4 * B_max + 1)
    (hr_sp : xb + σ₁ ≠ r (axisB a)) :
    ∀ (m : ℕ) (k : ℤ),
      -(4 * B_max) ≤ k → k + (m : ℤ) ≤ t →
      (∀ h : ℤ, k ≤ h → r ≠ mkPt a h xb xc) →
      ∃ R : TrackedRoute a t B_max (5 * m) 5
        (mkPt a (k + 1) xb xc) (mkPt a k xb xc) r
        (mkPt a (k + (m : ℤ) + 1) xb xc) (mkPt a (k + (m : ℤ)) xb xc) r,
        ∀ η : ℤ, R.l.countP (fun w => decide (w a = η)) ≤
          if η < k then 0 else if η = k then 2 else if η = k + 1 then 3 else 5
  | 0, k, _, _, _ =>
      ⟨(TrackedRoute.refl a t B_max _ _ r).weaken (Nat.zero_le 0) (by decide)
        |>.castEnd (by simp) (by simp) rfl,
        fun η => by simp [TrackedRoute.castEnd, TrackedRoute.weaken, TrackedRoute.refl]⟩
  | m + 1, k, hk_lo, hk_hi, hr_col => by
      have hr_sp_ne : ∀ h : ℤ, r ≠ mkPt a h (xb + σ₁) xc := by
        intro h he; have := congrFun he (axisB a); simp at this; exact hr_sp this.symm
      let s1 := (TrackedRoute.pushFstStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (k + 1) xb xc) (s := mkPt a k xb xc) (r := r)
        (by
          have heq : mkPt a k xb xc = mkPt a ((k + 1) + (-1)) xb xc :=
            mkPt_congr a (show k = (k + 1) + (-1) by omega) rfl rfl
          rw [heq]; exact intStep_mkPt_a a (k + 1) xb xc (-1) (Or.inr rfl))
        (hr_col (k + 1) (by omega)) (hr_col k le_rfl)
        (by simp; push_cast at hk_hi; omega)
        (by simpa using hbc))
      let s2 := TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a k xb xc) (y := mkPt a k (xb + σ₁) xc)
        (s := mkPt a (k + 1) xb xc) (r := r)
        (intStep_mkPt_b a k xb xc σ₁ hσ₁)
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_col k le_rfl) (hr_sp_ne k)
        (by simp; push_cast at hk_hi; omega)
        (by simp [hsp_b, hbc.2])
      let s3 := TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a k (xb + σ₁) xc) (y := mkPt a (k + 1) (xb + σ₁) xc)
        (s := mkPt a (k + 1) xb xc) (r := r)
        (intStep_mkPt_a a k (xb + σ₁) xc 1 (Or.inl rfl))
        (by intro he; rw [mkPt_inj] at he; rcases hσ₁ with rfl | rfl <;> omega)
        (by intro he; rw [mkPt_inj] at he; rcases hσ₁ with rfl | rfl <;> omega)
        (hr_sp_ne k) (hr_sp_ne (k + 1))
        (by simp; push_cast at hk_hi; omega)
        (by simp [hsp_b, hbc.2])
      let s4 := (TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (k + 1) (xb + σ₁) xc) (y := mkPt a ((k + 1) + 1) (xb + σ₁) xc)
        (s := mkPt a (k + 1) xb xc) (r := r)
        (intStep_mkPt_a a (k + 1) (xb + σ₁) xc 1 (Or.inl rfl))
        (by intro he; rw [mkPt_inj] at he; rcases hσ₁ with rfl | rfl <;> omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_sp_ne (k + 1)) (hr_sp_ne ((k + 1) + 1))
        (by simp; push_cast at hk_hi; omega)
        (by simp [hsp_b, hbc.2])).castEnd
        (mkPt_congr a (show (k + 1) + 1 = k + 2 by omega) rfl rfl) rfl rfl
      have hσ_neg : -σ₁ = 1 ∨ -σ₁ = -1 := by rcases hσ₁ with rfl | rfl <;> simp
      let s5 := (TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (k + 2) (xb + σ₁) xc) (y := mkPt a (k + 2) ((xb + σ₁) + (-σ₁)) xc)
        (s := mkPt a (k + 1) xb xc) (r := r)
        (intStep_mkPt_b a (k + 2) (xb + σ₁) xc (-σ₁) hσ_neg)
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_sp_ne (k + 2))
        (by
          have heq : mkPt a (k + 2) ((xb + σ₁) + (-σ₁)) xc = mkPt a (k + 2) xb xc :=
            mkPt_congr a rfl (show (xb + σ₁) + (-σ₁) = xb by omega) rfl
          rw [heq]; exact hr_col (k + 2) (by omega))
        (by simp; push_cast at hk_hi; omega)
        (by
          have heq : (xb + σ₁) + (-σ₁) = xb := by ring
          simp [heq, hbc])).castEnd
        (mkPt_congr a rfl (show (xb + σ₁) + (-σ₁) = xb by omega) rfl) rfl rfl
      let R_unit := (((s1.trans s2).trans s3).trans s4).trans s5
      obtain ⟨R_tail, htail_cnt⟩ := pullUp_aux a t B_max xb xc σ₁ r hσ₁ hbc hsp_b hr_sp m (k + 1)
        (by omega) (by push_cast at hk_hi ⊢; omega)
        (fun h hh => hr_col h (by omega))
      have hstart_eq : mkPt a ((k + 1) + 1) xb xc = mkPt a (k + 2) xb xc :=
        mkPt_congr a (show (k + 1) + 1 = k + 2 by omega) rfl rfl
      let R_tail' := R_tail.castStart hstart_eq.symm rfl rfl
      let R_raw := ((R_unit.trans R_tail').weaken
        (show 1 + 1 + 1 + 1 + 1 + 5 * m ≤ 5 * (m + 1) by omega) le_rfl).castEnd
        (mkPt_congr a (show k + 1 + (m : ℤ) + 1 = k + ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring) rfl rfl)
        (mkPt_congr a (show k + 1 + (m : ℤ) = k + ((m + 1 : ℕ) : ℤ) by push_cast; ring) rfl rfl)
        rfl
      have hcnt : ∀ η : ℤ, R_raw.l.countP (fun w => decide (w a = η)) ≤
          if η < k then 0 else if η = k then 2 else if η = k + 1 then 3 else 5 := by
        intro η
        have ht_le := htail_cnt η
        change ([mkPt a k xb xc, mkPt a k (xb + σ₁) xc,
          mkPt a (k + 1) (xb + σ₁) xc, mkPt a ((k + 1) + 1) (xb + σ₁) xc,
          mkPt a (k + 2) ((xb + σ₁) + -σ₁) xc] ++ R_tail.l).countP
          (fun w => decide (w a = η)) ≤ _
        rw [List.countP_append]
        simp only [List.countP_cons, List.countP_nil, mkPt_a, decide_eq_true_eq]
        generalize R_tail.l.countP (fun w => decide (w a = η)) = N at ht_le ⊢
        have r1 : k + 1 + 1 = k + 2 := by omega
        rw [r1] at ht_le ⊢
        rw [ite_eq_comm k η, ite_eq_comm (k + 1) η, ite_eq_comm (k + 2) η]
        split_ifs at ht_le ⊢ <;> omega
      refine ⟨R_raw.withCount (fun η _ _ => (hcnt η).trans (by split_ifs <;> omega)), hcnt⟩

private lemma dragBHigh_aux (a : Fin 3) (t B_max : ℤ) (r : Fin 3 → ℤ)
    (ht_lo : -(4 * B_max) ≤ t) (hr_hi : r a < t) :
    ∀ (m : ℕ) (xb xb_end xc : ℤ),
      (xb_end - xb).natAbs = m →
      |xb| ≤ 4 * B_max → |xb_end| ≤ 4 * B_max → |xc| ≤ 4 * B_max →
      Nonempty (TrackedRoute a t B_max (5 * m) 0
        (mkPt a (t + 1) xb xc) (mkPt a t xb xc) r
        (mkPt a (t + 1) xb_end xc) (mkPt a t xb_end xc) r)
  | 0, xb, xb_end, xc, hm, _, _, _ => by
      have heq : xb = xb_end := by omega
      subst heq
      exact ⟨TrackedRoute.refl a t B_max _ _ r⟩
  | m + 1, xb, xb_end, xc, hm, hxb, hxb_end, hxc => by
      let δ : ℤ := if xb < xb_end then 1 else -1
      have hδ : δ = 1 ∨ δ = -1 := by dsimp [δ]; split_ifs <;> simp
      have hm' : (xb_end - (xb + δ)).natAbs = m := by dsimp [δ]; split_ifs <;> omega
      have hxb' : |xb + δ| ≤ 4 * B_max := by
        have h1 := abs_le.mp hxb
        have h2 := abs_le.mp hxb_end
        dsimp [δ]; split_ifs <;> (rw [abs_le]; constructor <;> omega)
      have hxb1 : |xb| ≤ 4 * B_max + 1 := by linarith
      have hxb'1 : |xb + δ| ≤ 4 * B_max + 1 := by linarith
      have hxc1 : |xc| ≤ 4 * B_max + 1 := by linarith
      have hr_ne : ∀ (ha' : ℤ) (hb' : ℤ), t ≤ ha' → r ≠ mkPt a ha' hb' xc := by
        intro ha' hb' hge he; have := congrFun he a; simp at this; omega
      let s1 := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (t + 1) xb xc) (y := mkPt a (t + 1) (xb + δ) xc)
        (s := mkPt a t xb xc) (r := r)
        (intStep_mkPt_b a (t + 1) xb xc δ hδ)
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_ne (t + 1) xb (by omega)) (hr_ne (t + 1) (xb + δ) (by omega))
        (Or.inr (by simp)) (by simp; omega) (by simp [hxb'1, hxc1])
      let s2 := (TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (t + 1) (xb + δ) xc) (y := mkPt a ((t + 1) + (-1)) (xb + δ) xc)
        (s := mkPt a t xb xc) (r := r)
        (intStep_mkPt_a a (t + 1) (xb + δ) xc (-1) (Or.inr rfl))
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; rcases hδ with h | h <;> omega)
        (hr_ne (t + 1) (xb + δ) (by omega)) (hr_ne ((t + 1) + (-1)) (xb + δ) (by omega))
        (Or.inl (by simp)) (by simp; omega) (by simp [hxb'1, hxc1])).castEnd
        (mkPt_congr a (show (t + 1) + (-1) = t by omega) rfl rfl) rfl rfl
      have hδ_neg : -δ = 1 ∨ -δ = -1 := by rcases hδ with h | h <;> simp [h]
      let s3 := TrackedRoute.pushFstStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a t (xb + δ) xc) (s := mkPt a t xb xc) (r := r)
        (by
          have heq : mkPt a t xb xc = mkPt a t ((xb + δ) + (-δ)) xc :=
            mkPt_congr a rfl (show xb = (xb + δ) + (-δ) by omega) rfl
          rw [heq]; exact intStep_mkPt_b a t (xb + δ) xc (-δ) hδ_neg)
        (hr_ne t (xb + δ) le_rfl) (hr_ne t xb le_rfl)
        (Or.inl (by simp)) (by simp; omega) (by simp [hxb1, hxc1])
      let s4 := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a t xb xc) (y := mkPt a (t + 1) xb xc)
        (s := mkPt a t (xb + δ) xc) (r := r)
        (intStep_mkPt_a a t xb xc 1 (Or.inl rfl))
        (by intro he; rw [mkPt_inj] at he; rcases hδ with h | h <;> omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_ne t xb le_rfl) (hr_ne (t + 1) xb (by omega))
        (Or.inr (by simp)) (by simp; omega) (by simp [hxb1, hxc1])
      let s5 := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (t + 1) xb xc) (y := mkPt a (t + 1) (xb + δ) xc)
        (s := mkPt a t (xb + δ) xc) (r := r)
        (intStep_mkPt_b a (t + 1) xb xc δ hδ)
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_ne (t + 1) xb (by omega)) (hr_ne (t + 1) (xb + δ) (by omega))
        (Or.inr (by simp)) (by simp; omega) (by simp [hxb'1, hxc1])
      let R_unit := (((s1.trans s2).trans s3).trans s4).trans s5
      obtain ⟨R_tail⟩ := dragBHigh_aux a t B_max r ht_lo hr_hi m (xb + δ) xb_end xc
        hm' hxb' hxb_end hxc
      exact ⟨(R_unit.trans R_tail).weaken (by omega) le_rfl⟩

private lemma dragCHigh_aux (a : Fin 3) (t B_max : ℤ) (r : Fin 3 → ℤ)
    (ht_lo : -(4 * B_max) ≤ t) (hr_hi : r a < t) :
    ∀ (m : ℕ) (xb xc xc_end : ℤ),
      (xc_end - xc).natAbs = m →
      |xb| ≤ 4 * B_max → |xc| ≤ 4 * B_max → |xc_end| ≤ 4 * B_max →
      Nonempty (TrackedRoute a t B_max (5 * m) 0
        (mkPt a (t + 1) xb xc) (mkPt a t xb xc) r
        (mkPt a (t + 1) xb xc_end) (mkPt a t xb xc_end) r)
  | 0, xb, xc, xc_end, hm, _, _, _ => by
      have heq : xc = xc_end := by omega
      subst heq
      exact ⟨TrackedRoute.refl a t B_max _ _ r⟩
  | m + 1, xb, xc, xc_end, hm, hxb, hxc, hxc_end => by
      let δ : ℤ := if xc < xc_end then 1 else -1
      have hδ : δ = 1 ∨ δ = -1 := by dsimp [δ]; split_ifs <;> simp
      have hm' : (xc_end - (xc + δ)).natAbs = m := by dsimp [δ]; split_ifs <;> omega
      have hxc' : |xc + δ| ≤ 4 * B_max := by
        have h1 := abs_le.mp hxc
        have h2 := abs_le.mp hxc_end
        dsimp [δ]; split_ifs <;> (rw [abs_le]; constructor <;> omega)
      have hxb1 : |xb| ≤ 4 * B_max + 1 := by linarith
      have hxc1 : |xc| ≤ 4 * B_max + 1 := by linarith
      have hxc'1 : |xc + δ| ≤ 4 * B_max + 1 := by linarith
      have hr_ne : ∀ (ha' : ℤ) (hc' : ℤ), t ≤ ha' → r ≠ mkPt a ha' xb hc' := by
        intro ha' hc' hge he; have := congrFun he a; simp at this; omega
      let s1 := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (t + 1) xb xc) (y := mkPt a (t + 1) xb (xc + δ))
        (s := mkPt a t xb xc) (r := r)
        (intStep_mkPt_c a (t + 1) xb xc δ hδ)
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_ne (t + 1) xc (by omega)) (hr_ne (t + 1) (xc + δ) (by omega))
        (Or.inr (by simp)) (by simp; omega) (by simp [hxb1, hxc'1])
      let s2 := (TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (t + 1) xb (xc + δ)) (y := mkPt a ((t + 1) + (-1)) xb (xc + δ))
        (s := mkPt a t xb xc) (r := r)
        (intStep_mkPt_a a (t + 1) xb (xc + δ) (-1) (Or.inr rfl))
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; rcases hδ with h | h <;> omega)
        (hr_ne (t + 1) (xc + δ) (by omega)) (hr_ne ((t + 1) + (-1)) (xc + δ) (by omega))
        (Or.inl (by simp)) (by simp; omega) (by simp [hxb1, hxc'1])).castEnd
        (mkPt_congr a (show (t + 1) + (-1) = t by omega) rfl rfl) rfl rfl
      have hδ_neg : -δ = 1 ∨ -δ = -1 := by rcases hδ with h | h <;> simp [h]
      let s3 := TrackedRoute.pushFstStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a t xb (xc + δ)) (s := mkPt a t xb xc) (r := r)
        (by
          have heq : mkPt a t xb xc = mkPt a t xb ((xc + δ) + (-δ)) :=
            mkPt_congr a rfl rfl (show xc = (xc + δ) + (-δ) by omega)
          rw [heq]; exact intStep_mkPt_c a t xb (xc + δ) (-δ) hδ_neg)
        (hr_ne t (xc + δ) le_rfl) (hr_ne t xc le_rfl)
        (Or.inl (by simp)) (by simp; omega) (by simp [hxb1, hxc1])
      let s4 := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a t xb xc) (y := mkPt a (t + 1) xb xc)
        (s := mkPt a t xb (xc + δ)) (r := r)
        (intStep_mkPt_a a t xb xc 1 (Or.inl rfl))
        (by intro he; rw [mkPt_inj] at he; rcases hδ with h | h <;> omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_ne t xc le_rfl) (hr_ne (t + 1) xc (by omega))
        (Or.inr (by simp)) (by simp; omega) (by simp [hxb1, hxc1])
      let s5 := TrackedRoute.freeStepHigh (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (t + 1) xb xc) (y := mkPt a (t + 1) xb (xc + δ))
        (s := mkPt a t xb (xc + δ)) (r := r)
        (intStep_mkPt_c a (t + 1) xb xc δ hδ)
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_ne (t + 1) xc (by omega)) (hr_ne (t + 1) (xc + δ) (by omega))
        (Or.inr (by simp)) (by simp; omega) (by simp [hxb1, hxc'1])
      let R_unit := (((s1.trans s2).trans s3).trans s4).trans s5
      obtain ⟨R_tail⟩ := dragCHigh_aux a t B_max r ht_lo hr_hi m xb (xc + δ) xc_end
        hm' hxb hxc' hxc_end
      exact ⟨(R_unit.trans R_tail).weaken (by omega) le_rfl⟩

private lemma pushDown_aux (a : Fin 3) (t B_max : ℤ) (r : Fin 3 → ℤ)
    (hr_a : -(4 * B_max) ≤ r a)
    (hr_b : |r (axisB a)| ≤ 4 * B_max)
    (hr_c : |r (axisC a)| ≤ 4 * B_max) :
    ∀ (m : ℕ) (top : ℤ),
      r a + 1 ≤ top - (m : ℤ) → top ≤ t →
      ∃ R : TrackedRoute a t B_max (5 * m) 5
        (mkPt a (top + 1) (r (axisB a)) (r (axisC a)))
        (mkPt a top (r (axisB a)) (r (axisC a))) r
        (mkPt a (top - (m : ℤ) + 1) (r (axisB a)) (r (axisC a)))
        (mkPt a (top - (m : ℤ)) (r (axisB a)) (r (axisC a))) r,
        ∀ η : ℤ, R.l.countP (fun w => decide (w a = η)) ≤
          if top + 1 < η then 0 else if η = top + 1 then 1 else if η = top then 3 else 5
  | 0, top, _, _ =>
      ⟨(TrackedRoute.refl a t B_max _ _ r).weaken (Nat.zero_le 0) (by decide)
        |>.castEnd (by simp) (by simp) rfl,
        fun η => by simp [TrackedRoute.castEnd, TrackedRoute.weaken, TrackedRoute.refl]⟩
  | m + 1, top, hlo, hhi => by
      let xb := r (axisB a)
      let xc := r (axisC a)
      have hxb1 : |xb| ≤ 4 * B_max + 1 := by dsimp [xb]; linarith
      have hxbp : |xb + 1| ≤ 4 * B_max + 1 := by
        dsimp [xb]
        have := abs_le.mp hr_b
        rw [abs_le]; constructor <;> omega
      have hxc1 : |xc| ≤ 4 * B_max + 1 := by dsimp [xc]; linarith
      have hr_sp : ∀ h : ℤ, r ≠ mkPt a h (xb + 1) xc := by
        intro h he; have := congrFun he (axisB a); simp [xb] at this
      have hr_col : ∀ h : ℤ, r a < h → r ≠ mkPt a h xb xc := by
        intro h hgt he; have := congrFun he a; simp at this; omega
      let s1 := TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (top + 1) xb xc) (y := mkPt a (top + 1) (xb + 1) xc)
        (s := mkPt a top xb xc) (r := r)
        (intStep_mkPt_b a (top + 1) xb xc 1 (Or.inl rfl))
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_col (top + 1) (by push_cast at hlo; omega)) (hr_sp (top + 1))
        (by simp; push_cast at hlo; omega) (by simp [hxbp, hxc1])
      let s2 := (TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (top + 1) (xb + 1) xc) (y := mkPt a ((top + 1) + (-1)) (xb + 1) xc)
        (s := mkPt a top xb xc) (r := r)
        (intStep_mkPt_a a (top + 1) (xb + 1) xc (-1) (Or.inr rfl))
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_sp (top + 1)) (hr_sp ((top + 1) + (-1)))
        (by simp; push_cast at hlo; omega) (by simp [hxbp, hxc1])).castEnd
        (mkPt_congr a (show (top + 1) + (-1) = top by omega) rfl rfl) rfl rfl
      let s3 := (TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a top (xb + 1) xc) (y := mkPt a (top + (-1)) (xb + 1) xc)
        (s := mkPt a top xb xc) (r := r)
        (intStep_mkPt_a a top (xb + 1) xc (-1) (Or.inr rfl))
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_sp top) (hr_sp (top + (-1)))
        (by simp; push_cast at hlo; omega) (by simp [hxbp, hxc1])).castEnd
        (mkPt_congr a (show top + (-1) = top - 1 by omega) rfl rfl) rfl rfl
      let s4 := (TrackedRoute.freeStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (top - 1) (xb + 1) xc) (y := mkPt a (top - 1) ((xb + 1) + (-1)) xc)
        (s := mkPt a top xb xc) (r := r)
        (intStep_mkPt_b a (top - 1) (xb + 1) xc (-1) (Or.inr rfl))
        (by intro he; rw [mkPt_inj] at he; omega)
        (by intro he; rw [mkPt_inj] at he; omega)
        (hr_sp (top - 1))
        (by
          have heq : mkPt a (top - 1) ((xb + 1) + (-1)) xc = mkPt a (top - 1) xb xc :=
            mkPt_congr a rfl (show (xb + 1) + (-1) = xb by omega) rfl
          rw [heq]; exact hr_col (top - 1) (by push_cast at hlo; omega))
        (by simp; push_cast at hlo; omega)
        (by
          have heq : (xb + 1) + (-1) = xb := by ring
          simp [heq, hxb1, hxc1])).castEnd
        (mkPt_congr a rfl (show (xb + 1) + (-1) = xb by omega) rfl) rfl rfl
      let s5 := TrackedRoute.pushFstStep (a := a) (t := t) (B_max := B_max)
        (z := mkPt a (top - 1) xb xc) (s := mkPt a top xb xc) (r := r)
        (by
          have heq : mkPt a top xb xc = mkPt a ((top - 1) + 1) xb xc :=
            mkPt_congr a (show top = (top - 1) + 1 by omega) rfl rfl
          rw [heq]; exact intStep_mkPt_a a (top - 1) xb xc 1 (Or.inl rfl))
        (hr_col (top - 1) (by push_cast at hlo; omega))
        (hr_col top (by push_cast at hlo; omega))
        (by simp; push_cast at hlo; omega) (by simp [hxb1, hxc1])
      let R_unit := (((s1.trans s2).trans s3).trans s4).trans s5
      obtain ⟨R_tail, htail_cnt⟩ := pushDown_aux a t B_max r hr_a hr_b hr_c m (top - 1)
        (by push_cast at hlo ⊢; omega) (by omega)
      have hstart_eq : mkPt a ((top - 1) + 1) xb xc = mkPt a top xb xc :=
        mkPt_congr a (show (top - 1) + 1 = top by omega) rfl rfl
      let R_tail' := R_tail.castStart hstart_eq.symm rfl rfl
      let R_raw := ((R_unit.trans R_tail').weaken
        (show 1 + 1 + 1 + 1 + 1 + 5 * m ≤ 5 * (m + 1) by omega) le_rfl).castEnd
        (mkPt_congr a
          (show top - 1 - (m : ℤ) + 1 = top - ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring) rfl rfl)
        (mkPt_congr a
          (show top - 1 - (m : ℤ) = top - ((m + 1 : ℕ) : ℤ) by push_cast; ring) rfl rfl)
        rfl
      have hcnt : ∀ η : ℤ, R_raw.l.countP (fun w => decide (w a = η)) ≤
          if top + 1 < η then 0 else if η = top + 1 then 1 else if η = top then 3 else 5 := by
        intro η
        have ht_le := htail_cnt η
        change ([mkPt a (top + 1) (xb + 1) xc, mkPt a ((top + 1) + -1) (xb + 1) xc,
          mkPt a (top + -1) (xb + 1) xc, mkPt a (top - 1) ((xb + 1) + -1) xc,
          mkPt a top xb xc] ++ R_tail.l).countP
          (fun w => decide (w a = η)) ≤ _
        rw [List.countP_append]
        simp only [List.countP_cons, List.countP_nil, mkPt_a, decide_eq_true_eq]
        generalize R_tail.l.countP (fun w => decide (w a = η)) = N at ht_le ⊢
        have r1 : (top + 1) + -1 = top := by omega
        have r2 : top + -1 = top - 1 := by omega
        have r3 : top - 1 + 1 = top := by omega
        rw [r1, r2]
        rw [r3] at ht_le
        rw [ite_eq_comm (top + 1) η, ite_eq_comm top η, ite_eq_comm (top - 1) η]
        split_ifs at ht_le ⊢ <;> omega
      refine ⟨R_raw.withCount (fun η _ _ => (hcnt η).trans (by split_ifs <;> omega)), hcnt⟩

/-- Assembles Phases 1--5 at shelf height `t = 4 l + 2 + i` (`i < l`), routing the hole from `0`
and spins `(u, u')` into unit-square corner position around `s' = u' + Pi.single a 1`. -/
theorem exists_shelf_route {l : ℕ} (hl : 1 ≤ l) (a : Fin 3) (i : Fin l)
    {u u' : Fin 3 → ℤ}
    (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
    (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0)
    (hord : (u (axisB a) ≠ u' (axisB a) ∨ u (axisC a) ≠ u' (axisC a)) ∨ u' a < u a) :
    Nonempty (TrackedRoute a ((4 * l + 2 + i.1 : ℕ) : ℤ) (l : ℤ) (192 * l + 13) 15
      (0 : Fin 3 → ℤ) u u'
      ((u' + Pi.single a 1) + Pi.single (axisB a) 1)
      (u' + Pi.single a 1)
      ((u' + Pi.single a 1) + Pi.single a (-1))) := by
  let t : ℤ := ((4 * l + 2 + i.1 : ℕ) : ℤ)
  let s' : Fin 3 → ℤ := u' + Pi.single a 1
  have hi_lt : i.1 < l := i.2
  have ht_lo : 4 * (l : ℤ) + 2 ≤ t := by dsimp [t]; omega
  have ht_hi : t ≤ 5 * (l : ℤ) + 1 := by dsimp [t]; omega
  have hua := abs_le.mp (hu a)
  have hub := abs_le.mp (hu (axisB a))
  have huc := abs_le.mp (hu (axisC a))
  have hu'a := abs_le.mp (hu' a)
  have hu'b := abs_le.mp (hu' (axisB a))
  have hu'c := abs_le.mp (hu' (axisC a))
  have hub_abs : |u (axisB a)| ≤ 4 * (l : ℤ) := by simpa using hu (axisB a)
  have huc_abs : |u (axisC a)| ≤ 4 * (l : ℤ) := by simpa using hu (axisC a)
  have hu'b_abs : |u' (axisB a)| ≤ 4 * (l : ℤ) := by simpa using hu' (axisB a)
  have hu'c_abs : |u' (axisC a)| ≤ 4 * (l : ℤ) := by simpa using hu' (axisC a)
  -- Phase 1: free step to a clear column `(pb, 0)` and monotone climb to `t + 1`
  let bad (x : ℤ) : Prop :=
    (x = u (axisB a) ∧ u (axisC a) = 0) ∨ (x = u' (axisB a) ∧ u' (axisC a) = 0)
  have hpb_choice : ¬ bad 0 ∨ ¬ bad 1 ∨ ¬ bad (-1) := by dsimp [bad]; omega
  obtain ⟨pb, hpb_val, hpb_ok⟩ :
      ∃ pb : ℤ, (pb = 0 ∨ pb = 1 ∨ pb = -1) ∧ ¬ bad pb := by
    rcases hpb_choice with h0 | h1 | hm1
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
    · exact ⟨-1, Or.inr (Or.inr rfl), hm1⟩
  have hpb_bc : |pb| ≤ 4 * (l : ℤ) + 1 ∧ |(0 : ℤ)| ≤ 4 * (l : ℤ) + 1 := by
    rcases hpb_val with rfl | rfl | rfl <;>
      exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  have hpb_col : ∀ h : ℤ, mkPt a h pb 0 ≠ u ∧ mkPt a h pb 0 ≠ u' := by
    intro h
    constructor
    · intro he
      apply hpb_ok
      left
      exact ⟨by simpa using congrFun he (axisB a), by simpa using congrFun he.symm (axisC a)⟩
    · intro he
      apply hpb_ok
      right
      exact ⟨by simpa using congrFun he (axisB a), by simpa using congrFun he.symm (axisC a)⟩
  have hp1a : Nonempty (TrackedRoute a t (l : ℤ) 1 1 (0 : Fin 3 → ℤ) u u' (mkPt a 0 pb 0) u u') := by
    rcases hpb_val with rfl | hstep
    · exact ⟨(TrackedRoute.refl a t (l : ℤ) (0 : Fin 3 → ℤ) u u').weaken (by decide) (by decide)
        |>.castEnd (mkPt_zero a).symm rfl rfl⟩
    · have hst : IntStep (0 : Fin 3 → ℤ) (mkPt a 0 pb 0) := by
        rw [← mkPt_zero a]
        simpa using intStep_mkPt_b a 0 0 0 pb hstep
      exact ⟨TrackedRoute.freeStep hst hu0 (hpb_col 0).1.symm hu'0 (hpb_col 0).2.symm
        (by simp; omega) (by simpa using hpb_bc)⟩
  obtain ⟨R1a⟩ := hp1a
  let m1 : ℕ := (t + 1).toNat
  have hm1_eq : (0 : ℤ) + (m1 : ℤ) = t + 1 := by dsimp [m1]; omega
  have hm1_le : m1 ≤ 5 * l + 2 := by dsimp [m1]; omega
  obtain ⟨R1b, _, _⟩ := climbFree_aux a t (l : ℤ) pb 0 u u' hpb_bc m1 0
    (by omega) (by rw [hm1_eq]) (fun h _ _ => hpb_col h)
  let R1 := (R1a.trans ((R1b.weaken hm1_le le_rfl).castEnd
    (mkPt_congr a hm1_eq rfl rfl) rfl rfl)).weaken
    (show 1 + (5 * l + 2) ≤ 5 * l + 3 by omega) le_rfl
  -- Phase 2a: horizontal free walk at height `t + 1` to `(t + 1, u_b, u_c)`
  let m2b : ℕ := (u (axisB a) - pb).natAbs
  have hm2b_le : m2b ≤ 4 * l + 2 := by
    dsimp [m2b]; push_cast at hub; rcases hpb_val with rfl | rfl | rfl <;> omega
  obtain ⟨R2a_b⟩ := walkBHigh_aux a t (l : ℤ) u u' (by omega)
    (by push_cast at hua; omega) (by push_cast at hu'a; omega)
    m2b pb (u (axisB a)) 0 rfl hpb_bc.1 (by linarith) hpb_bc.2
  let m2c : ℕ := (u (axisC a) - 0).natAbs
  have hm2c_le : m2c ≤ 4 * l := by dsimp [m2c]; push_cast at huc; omega
  obtain ⟨R2a_c⟩ := walkCHigh_aux a t (l : ℤ) u u' (by omega)
    (by push_cast at hua; omega) (by push_cast at hu'a; omega)
    m2c (u (axisB a)) 0 (u (axisC a)) rfl (by linarith) hpb_bc.2 (by linarith)
  let R2a := (R2a_b.weaken hm2b_le le_rfl).trans (R2a_c.weaken hm2c_le le_rfl)
  -- Phase 2b: vertical descent to `(u_a + 1, u_b, u_c)`
  let m2d : ℕ := (t - u a).toNat
  have hm2d_eq : (t + 1) - (m2d : ℤ) = u a + 1 := by
    dsimp [m2d]; push_cast at hua; omega
  have hm2d_le : m2d ≤ 9 * l + 1 := by
    dsimp [m2d]; push_cast at hua; omega
  have hu_col_u' : ∀ h : ℤ, u a ≤ h → u' ≠ mkPt a h (u (axisB a)) (u (axisC a)) := by
    intro h hge he
    have ha_eq : u' a = h := by simpa using congrFun he a
    have hb_eq : u' (axisB a) = u (axisB a) := by simpa using congrFun he (axisB a)
    have hc_eq : u' (axisC a) = u (axisC a) := by simpa using congrFun he (axisC a)
    rcases hord with (hneb | hnec) | hlt
    · exact hneb hb_eq.symm
    · exact hnec hc_eq.symm
    · omega
  obtain ⟨R2b_raw, _, _⟩ := descendFree_aux a t (l : ℤ) (u (axisB a)) (u (axisC a)) u u'
    ⟨by linarith, by linarith⟩ m2d (t + 1)
    (by rw [hm2d_eq]; push_cast at hua; omega) le_rfl
    (fun h hh1 _ => by
      rw [hm2d_eq] at hh1
      refine ⟨?_, fun he => hu_col_u' h (by omega) he.symm⟩
      intro he
      have ha_eq : h = u a := by simpa using congrFun he a
      omega)
  let R2b := (R2b_raw.weaken hm2d_le le_rfl).castEnd (mkPt_congr a hm2d_eq rfl rfl) rfl rfl
  -- Phase 3: pull Spin 1 vertically up from `u` to `(t, u_b, u_c)`
  let σ₁ : ℤ := if u (axisB a) + 1 = u' (axisB a) then -1 else 1
  have hσ₁ : σ₁ = 1 ∨ σ₁ = -1 := by dsimp [σ₁]; split_ifs <;> simp
  have hσ₁_ne : u (axisB a) + σ₁ ≠ u' (axisB a) := by dsimp [σ₁]; split_ifs <;> omega
  have hσ₁_box : |u (axisB a) + σ₁| ≤ 4 * (l : ℤ) + 1 := by
    push_cast at hub
    rcases hσ₁ with h | h <;> (rw [h, abs_le]; constructor <;> omega)
  have hm3_eq : u a + (m2d : ℤ) = t := by dsimp [m2d]; push_cast at hua; omega
  obtain ⟨R3_raw, _⟩ := pullUp_aux a t (l : ℤ) (u (axisB a)) (u (axisC a)) σ₁ u' hσ₁
    ⟨by linarith, by linarith⟩ hσ₁_box hσ₁_ne m2d (u a)
    (by push_cast at hua; omega) (le_of_eq hm3_eq) hu_col_u'
  let R3 := ((R3_raw.castStart rfl (mkPt_self a u).symm rfl).weaken
    (Nat.mul_le_mul_left 5 hm2d_le) le_rfl).castEnd
    (mkPt_congr a (show u a + (m2d : ℤ) + 1 = t + 1 by omega) rfl rfl)
    (mkPt_congr a hm3_eq rfl rfl) rfl
  -- Phase 4: drag Spin 1 horizontally at shelf `t` to `(t, u'_b, u'_c)`
  let m4b : ℕ := (u' (axisB a) - u (axisB a)).natAbs
  have hm4b_le : m4b ≤ 8 * l := by dsimp [m4b]; push_cast at hub hu'b; omega
  obtain ⟨R4b_raw⟩ := dragBHigh_aux a t (l : ℤ) u' (by omega)
    (by push_cast at hu'a; omega) m4b (u (axisB a)) (u' (axisB a)) (u (axisC a))
    rfl hub_abs hu'b_abs huc_abs
  let m4c : ℕ := (u' (axisC a) - u (axisC a)).natAbs
  have hm4c_le : m4c ≤ 8 * l := by dsimp [m4c]; push_cast at huc hu'c; omega
  obtain ⟨R4c_raw⟩ := dragCHigh_aux a t (l : ℤ) u' (by omega)
    (by push_cast at hu'a; omega) m4c (u' (axisB a)) (u (axisC a)) (u' (axisC a))
    rfl hu'b_abs huc_abs hu'c_abs
  let R4 := (R4b_raw.weaken (Nat.mul_le_mul_left 5 hm4b_le) le_rfl).trans
    (R4c_raw.weaken (Nat.mul_le_mul_left 5 hm4c_le) le_rfl)
  -- Phase 5: push Spin 1 vertically down to `u' + e_a` and step Hole to `u' + e_a + e_b`
  let m5 : ℕ := (t - (u' a + 1)).toNat
  have hm5_eq : t - (m5 : ℤ) = u' a + 1 := by dsimp [m5]; push_cast at hu'a; omega
  have hm5_le : m5 ≤ 9 * l := by dsimp [m5]; push_cast at hu'a; omega
  obtain ⟨R5a_raw, _⟩ := pushDown_aux a t (l : ℤ) u'
    (by push_cast at hu'a; omega) hu'b_abs hu'c_abs m5 t
    (le_of_eq hm5_eq.symm) le_rfl
  let R5a := (R5a_raw.weaken (Nat.mul_le_mul_left 5 hm5_le) le_rfl).castEnd
    (mkPt_congr a (show t - (m5 : ℤ) + 1 = u' a + 2 by omega) rfl rfl)
    (mkPt_congr a hm5_eq rfl rfl) rfl
  have hu'bp_box : |u' (axisB a) + 1| ≤ 4 * (l : ℤ) + 1 := by
    push_cast at hu'b; rw [abs_le]; constructor <;> omega
  let R5b_1 := TrackedRoute.freeStep (a := a) (t := t) (B_max := (l : ℤ))
    (z := mkPt a (u' a + 2) (u' (axisB a)) (u' (axisC a)))
    (y := mkPt a (u' a + 2) (u' (axisB a) + 1) (u' (axisC a)))
    (s := mkPt a (u' a + 1) (u' (axisB a)) (u' (axisC a))) (r := u')
    (intStep_mkPt_b a (u' a + 2) (u' (axisB a)) (u' (axisC a)) 1 (Or.inl rfl))
    (by intro he; rw [mkPt_inj] at he; omega)
    (by intro he; rw [mkPt_inj] at he; omega)
    (by intro he; have := congrFun he a; simp at this)
    (by intro he; have := congrFun he (axisB a); simp at this)
    (by simp; push_cast at hu'a; omega)
    (by simp [hu'bp_box]; linarith)
  let R5b_2 := (TrackedRoute.freeStep (a := a) (t := t) (B_max := (l : ℤ))
    (z := mkPt a (u' a + 2) (u' (axisB a) + 1) (u' (axisC a)))
    (y := mkPt a ((u' a + 2) + (-1)) (u' (axisB a) + 1) (u' (axisC a)))
    (s := mkPt a (u' a + 1) (u' (axisB a)) (u' (axisC a))) (r := u')
    (intStep_mkPt_a a (u' a + 2) (u' (axisB a) + 1) (u' (axisC a)) (-1) (Or.inr rfl))
    (by intro he; rw [mkPt_inj] at he; omega)
    (by intro he; rw [mkPt_inj] at he; omega)
    (by intro he; have := congrFun he (axisB a); simp at this)
    (by intro he; have := congrFun he (axisB a); simp at this)
    (by simp; push_cast at hu'a; omega)
    (by simp [hu'bp_box]; linarith)).castEnd
    (mkPt_congr a (show (u' a + 2) + (-1) = u' a + 1 by omega) rfl rfl) rfl rfl
  let R_all := (((((R1.trans R2a).trans R2b).trans R3).trans R4).trans R5a).trans
    (R5b_1.trans R5b_2)
  have hs'_eq : mkPt a (u' a + 1) (u' (axisB a)) (u' (axisC a)) = s' := by
    dsimp [s']
    rw [mkPt_add_a, mkPt_self]
  have hz'_eq : mkPt a (u' a + 1) (u' (axisB a) + 1) (u' (axisC a)) =
      s' + Pi.single (axisB a) 1 := by
    rw [mkPt_add_b, hs'_eq]
  have hr'_eq : u' = s' + Pi.single a (-1) := by
    dsimp [s']
    rw [add_assoc, ← Pi.single_add]
    simp
  exact ⟨(R_all.castEnd hz'_eq hs'_eq hr'_eq).weaken (by omega) (by omega)⟩

end Gadgets

/-! ### Wall-restricted pair and cluster estimates for arbitrary hole families -/

section WallPairs

private lemma countP_walkBack_le {V : Type*} (P : V → Bool) :
    ∀ (x : V) (l : List V), (walkBack x l).countP P ≤ (x :: l).countP P
  | _, [] => by simp [walkBack]
  | x, y :: l => by
      simp only [walkBack, List.countP_append, List.countP_cons, List.countP_nil]
      have ih := countP_walkBack_le P y l
      simp only [List.countP_cons] at ih
      omega

/-- Explicit numerical constant in the fixed-shift wall pair inequality. -/
def wallPairConst : ℝ := 3190200

lemma wallPairConst_pos : 0 < wallPairConst := by
  unfold wallPairConst; norm_num

private lemma pairE_symm {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V) (Ψ : Cfg V → ℂ) :
    pairE p q Ψ = pairE q p Ψ := by
  unfold pairE
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [swapCfg, Equiv.swap_comm p q]

open Classical in
private lemma wall_pairE_ordered {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ)
    {u u' : Fin 3 → ℤ}
    (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
    (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0)
    (hord : (u (axisB a) ≠ u' (axisB a) ∨ u (axisC a) ≠ u' (axisC a)) ∨ u' a < u a) :
    (∑ x : T3 L,
      if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)) ≤
    wallPairConst * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  have hl1 : 1 ≤ l := by omega
  let s' : Fin 3 → ℤ := u' + Pi.single a 1
  let p : Fin 3 → ℤ := s'
  let q : Fin 3 → ℤ := s' + Pi.single a (-1)
  let r' : Fin 3 → ℤ := s' + Pi.single a (-1) + Pi.single (axisB a) 1
  let R_of (i : Fin l) := Classical.choice (exists_shelf_route hl1 a i hu hu' hu0 hu'0 hord)
  let Γ₁ (i : Fin l) : List (Fin 3 → ℤ) := loop 0 (R_of i).l p q r'
  let Γ₂ (i : Fin l) : List (Fin 3 → ℤ) := loop 0 (R_of i).l r' q p
  have hu'a := abs_le.mp (hu' a)
  have hu'b := abs_le.mp (hu' (axisB a))
  have hu'c := abs_le.mp (hu' (axisC a))
  have hjk : a ≠ axisB a := (axis_ne a).1
  have h2BL : 2 * (6 * l) < L := by omega
  have huB : ∀ j, |u j| ≤ ((6 * l : ℕ) : ℤ) := fun j =>
    (hu j).trans (by push_cast; omega)
  have hu'B : ∀ j, |u' j| ≤ ((6 * l : ℕ) : ℤ) := fun j =>
    (hu' j).trans (by push_cast; omega)
  have hsB : ∀ j, |s' j| ≤ ((6 * l : ℕ) : ℤ) := by
    have hne := axis_ne a
    intro j
    rcases axis_cases a j with hj | hj | hj
    · rw [hj]; dsimp [s']; rw [Pi.single_eq_same]
      push_cast at hu'a ⊢; rw [abs_le]; constructor <;> omega
    · rw [hj]; dsimp [s']; rw [Pi.single_eq_of_ne hne.1.symm, add_zero]
      exact hu'B _
    · rw [hj]; dsimp [s']; rw [Pi.single_eq_of_ne hne.2.1.symm, add_zero]
      exact hu'B _
  have hq_eq : q = u' := by
    dsimp [q, s']
    rw [add_assoc, ← Pi.single_add]
    simp
  have hqB : ∀ j, |q j| ≤ ((6 * l : ℕ) : ℤ) := by rw [hq_eq]; exact hu'B
  have hr_eq : r' = u' + Pi.single (axisB a) 1 := by
    dsimp [r']
    change q + Pi.single (axisB a) 1 = _
    rw [hq_eq]
  have hrB : ∀ j, |r' j| ≤ ((6 * l : ℕ) : ℤ) := by
    have hne := axis_ne a
    rw [hr_eq]
    intro j
    rcases axis_cases a j with hj | hj | hj
    · rw [hj, Pi.add_apply, Pi.single_eq_of_ne hne.1, add_zero]
      exact hu'B _
    · rw [hj, Pi.add_apply, Pi.single_eq_same]
      push_cast at hu'b ⊢; rw [abs_le]; constructor <;> omega
    · rw [hj, Pi.add_apply, Pi.single_eq_of_ne hne.2.2.symm, add_zero]
      exact hu'B _
  have hwB_of : ∀ (i : Fin l), ∀ w ∈ (0 : Fin 3 → ℤ) :: (R_of i).l,
      ∀ j, |w j| ≤ ((6 * l : ℕ) : ℤ) := by
    intro i w hw j
    have hi_lt := i.2
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    · have ha_bd := (R_of i).box_a w hw
      have hbc_bd := (R_of i).box_bc w hw
      rcases axis_cases a j with hj | hj | hj
      · rw [hj, abs_le]; push_cast at ha_bd ⊢; constructor <;> omega
      · rw [hj]; exact hbc_bd.1.trans (by push_cast; omega)
      · rw [hj]; exact hbc_bd.2.trans (by push_cast; omega)
  let n_loop : ℕ := 390 * l
  have hn_loop : ∀ i : Fin l, 2 * (R_of i).l.length + 4 ≤ n_loop := by
    intro i
    have hle := (R_of i).len_le
    dsimp [n_loop]; omega
  -- Each height `i : Fin l` gives an integer loop walk and pointwise `pairE` bound
  have hpt : ∀ (i : Fin l) (x : T3 L),
      pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x) ≤
        ((n_loop : ℝ) / 4) *
          (hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
              ((Γ₁ i).map (fun w => x + Plaquette.toTorus w)) +
            hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
              ((Γ₂ i).map (fun w => x + Plaquette.toTorus w))) := by
    intro i x
    exact pairE_le_of_intCorner (B_box := 6 * l) (n := n_loop) h2BL
      hjk (Or.inr rfl) (Or.inl rfl)
      (R_of i).walk (hn_loop i) (R_of i).last_eq (R_of i).perm_s (R_of i).perm_r
      huB hu'B (hwB_of i) hsB hqB hrB h x
  have hwalk₁ : ∀ i : Fin l, IsWalk IntStep 0 (Γ₁ i) := by
    intro i
    have hlast := (R_of i).last_eq
    have a1 : IntStep (walkLast 0 (R_of i).l) p := by
      rw [hlast]; exact intStep_symm (intStep_add s' (axisB a) (Or.inl rfl))
    have a2 : IntStep p q := intStep_add s' a (Or.inr rfl)
    have a3 : IntStep q r' := intStep_add q (axisB a) (Or.inl rfl)
    have a4 : IntStep r' (walkLast 0 (R_of i).l) := by
      rw [hlast, hr_eq]
      have heq : u' + Pi.single a 1 + Pi.single (axisB a) 1 =
          (u' + Pi.single (axisB a) 1) + Pi.single a 1 := by abel
      rw [heq]
      exact intStep_add _ a (Or.inl rfl)
    exact isWalk_loop (fun _ _ hs => intStep_symm hs) (R_of i).walk a1 a2 a3 a4
  have hwalk₂ : ∀ i : Fin l, IsWalk IntStep 0 (Γ₂ i) := by
    intro i
    have hlast := (R_of i).last_eq
    have a1 : IntStep (walkLast 0 (R_of i).l) p := by
      rw [hlast]; exact intStep_symm (intStep_add s' (axisB a) (Or.inl rfl))
    have a2 : IntStep p q := intStep_add s' a (Or.inr rfl)
    have a3 : IntStep q r' := intStep_add q (axisB a) (Or.inl rfl)
    have a4 : IntStep r' (walkLast 0 (R_of i).l) := by
      rw [hlast, hr_eq]
      have heq : u' + Pi.single a 1 + Pi.single (axisB a) 1 =
          (u' + Pi.single (axisB a) 1) + Pi.single a 1 := by abel
      rw [heq]
      exact intStep_add _ a (Or.inl rfl)
    exact isWalk_loop (fun _ _ hs => intStep_symm hs) (R_of i).walk
      (intStep_symm a4) (intStep_symm a3) (intStep_symm a2) (intStep_symm a1)
  -- Properties of the vertex lists `0 :: Γ₁ i` and `0 :: Γ₂ i`
  let F₁ (i : Fin l) : List (Fin 3 → ℤ) := (0 : Fin 3 → ℤ) :: Γ₁ i
  let F₂ (i : Fin l) : List (Fin 3 → ℤ) := (0 : Fin 3 → ℤ) :: Γ₂ i
  have hF₁_len : ∀ i : Fin l, (F₁ i).length ≤ 391 * l := by
    intro i
    dsimp [F₁, Γ₁]
    rw [length_loop]
    have := (R_of i).len_le
    omega
  have hF₂_len : ∀ i : Fin l, (F₂ i).length ≤ 391 * l := by
    intro i
    dsimp [F₂, Γ₂]
    rw [length_loop]
    have := (R_of i).len_le
    omega
  have hdom_mem : ∀ (i : Fin l) (w : Fin 3 → ℤ),
      (w ∈ F₁ i ∨ w ∈ F₂ i) →
      -((4 * l : ℕ) : ℤ) ≤ w a ∧ w a < ((6 * l : ℕ) : ℤ) := by
    intro i w hmem
    have hmem₁ : w ∈ F₁ i := by
      rcases hmem with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_loop_symm h2')
    have hi_lt := i.2
    rcases List.mem_cons.mp hmem₁ with rfl | hloop
    · simp; omega
    · dsimp [Γ₁, loop] at hloop
      rcases List.mem_append.mp hloop with hRl | hrest
      · have hba := (R_of i).box_a w hRl
        push_cast at hba ⊢; omega
      · simp only [List.mem_cons] at hrest
        rcases hrest with rfl | rfl | rfl | hlast_w | hback
        · dsimp [p, s']
          rw [Pi.single_eq_same]
          push_cast at hu'a ⊢; omega
        · rw [hq_eq]; push_cast at hu'a ⊢; omega
        · rw [hr_eq, Pi.add_apply, Pi.single_eq_of_ne (axis_ne a).1, add_zero]
          push_cast at hu'a ⊢; omega
        · subst hlast_w
          rcases List.mem_cons.mp (walkLast_mem 0 (R_of i).l) with heq0 | hRl
          · rw [heq0]; simp; omega
          · have hba := (R_of i).box_a _ hRl
            push_cast at hba ⊢; omega
        · rcases List.mem_cons.mp (mem_of_mem_walkBack hback) with rfl | hRl
          · simp; omega
          · have hba := (R_of i).box_a w hRl
            push_cast at hba ⊢; omega
  have hite1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have hoff₁ : ∀ (i : Fin l) (η : ℤ),
      η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) → η ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) →
      (F₁ i).countP (fun w => decide (w a = η)) ≤ 36 := by
    intro i η h1 h2
    have h1' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) := h1
    have h2' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) + 1 := by
      intro he; apply h2; push_cast at he ⊢; omega
    have hR := (R_of i).off_count η h1' h2'
    have hwb := countP_walkBack_le (fun w : Fin 3 → ℤ => decide (w a = η)) 0 (R_of i).l
    dsimp [F₁, Γ₁, loop]
    simp only [List.countP_cons, List.countP_append]
    simp only [List.countP_cons] at hwb
    have b0 := hite1 (decide ((0 : Fin 3 → ℤ) a = η))
    have b1 := hite1 (decide (p a = η))
    have b2 := hite1 (decide (q a = η))
    have b3 := hite1 (decide (r' a = η))
    have b4 := hite1 (decide (walkLast 0 (R_of i).l a = η))
    omega
  have hoff₂ : ∀ (i : Fin l) (η : ℤ),
      η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) → η ≠ ((4 * l + 3 + i.1 : ℕ) : ℤ) →
      (F₂ i).countP (fun w => decide (w a = η)) ≤ 36 := by
    intro i η h1 h2
    have h1' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) := h1
    have h2' : η ≠ ((4 * l + 2 + i.1 : ℕ) : ℤ) + 1 := by
      intro he; apply h2; push_cast at he ⊢; omega
    have hR := (R_of i).off_count η h1' h2'
    have hwb := countP_walkBack_le (fun w : Fin 3 → ℤ => decide (w a = η)) 0 (R_of i).l
    dsimp [F₂, Γ₂, loop]
    simp only [List.countP_cons, List.countP_append]
    simp only [List.countP_cons] at hwb
    have b0 := hite1 (decide ((0 : Fin 3 → ℤ) a = η))
    have b1 := hite1 (decide (r' a = η))
    have b2 := hite1 (decide (q a = η))
    have b3 := hite1 (decide (p a = η))
    have b4 := hite1 (decide (walkLast 0 (R_of i).l a = η))
    omega
  -- Average the wall-restricted `pairE` sum over the `l` shelf heights `i : Fin l`
  let S_wall : ℝ := ∑ x : T3 L,
    if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
    else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)
  let K_tot : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hsum_F₁ :
      (∑ i : Fin l, ∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
          ((Γ₁ i).map (fun w => x + Plaquette.toTorus w))) ≤
      (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
    calc
      _ ≤ ∑ i : Fin l, 2 * ∑ z : T3 L,
            (((F₁ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) :=
          Finset.sum_le_sum fun i _ => hPathCost_intWalk_wall_sum l v a h (hwalk₁ i)
      _ = 2 * ∑ z : T3 L,
            ((∑ i : Fin l, (F₁ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ 2 * ∑ z : T3 L,
            ((10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) zero_le_two
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact_mod_cast wall_countP_sum_le hl1 (by omega) v a (z a) F₁ hF₁_len
            (fun i w hw => hdom_mem i w (Or.inl hw)) hoff₁
      _ = (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
          dsimp [K_tot]
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
  have hsum_F₂ :
      (∑ i : Fin l, ∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
          ((Γ₂ i).map (fun w => x + Plaquette.toTorus w))) ≤
      (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
    calc
      _ ≤ ∑ i : Fin l, 2 * ∑ z : T3 L,
            (((F₂ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) :=
          Finset.sum_le_sum fun i _ => hPathCost_intWalk_wall_sum l v a h (hwalk₂ i)
      _ = 2 * ∑ z : T3 L,
            ((∑ i : Fin l, (F₂ i).countP (fun w =>
              decide (isWallCoord l v a (z a - (w a : ZMod L)))) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ 2 * ∑ z : T3 L,
            ((10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) *
            (∑ c : Fin 3, sqn (hopVec h c z)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) zero_le_two
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact_mod_cast wall_countP_sum_le hl1 (by omega) v a (z a) F₂ hF₂_len
            (fun i w hw => hdom_mem i w (Or.inr hw)) hoff₂
      _ = (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot := by
          dsimp [K_tot]
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
  have hmul_l : (l : ℝ) * S_wall ≤
      (l : ℝ) * (wallPairConst * (l : ℝ) * K_tot) := by
    have hlhs : (l : ℝ) * S_wall = ∑ _i : Fin l, S_wall := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs]
    calc
      (∑ i : Fin l, S_wall)
        ≤ ∑ i : Fin l, ((n_loop : ℝ) / 4) *
            ((∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₁ i).map (fun w => x + Plaquette.toTorus w))) +
             (∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₂ i).map (fun w => x + Plaquette.toTorus w)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp [S_wall]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hc : Body.cellIdx l v x = Body.cellIdx l v (x + ee a)
          · simp [hc]
          · simp only [ite_eq_right hc]
            exact hpt i x
      _ = ((n_loop : ℝ) / 4) *
            ((∑ i : Fin l, ∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₁ i).map (fun w => x + Plaquette.toTorus w))) +
             (∑ i : Fin l, ∑ x : T3 L,
              if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
              else hPathCost h (x + Plaquette.toTorus (0 : Fin 3 → ℤ))
                ((Γ₂ i).map (fun w => x + Plaquette.toTorus w)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ((n_loop : ℝ) / 4) *
            ((2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot +
             (2 * (10 * (2 * (391 * l) + 36 * l) : ℕ) : ℝ) * K_tot) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hsum_F₁ hsum_F₂) (by positivity)
      _ ≤ (l : ℝ) * (wallPairConst * (l : ℝ) * K_tot) :=
          le_of_eq (by dsimp [n_loop, wallPairConst]; push_cast; ring)
  exact le_of_mul_le_mul_left hmul_l hl_pos

open Classical in
/-- Fixed-shift wall singlet bound: summing `pairE (x + u) (x + u') (h x)` over wall sites
`cellIdx l v x ≠ cellIdx l v (x + ee a)` gains a factor `1 / l` relative to the full torus sum,
costing `O(l) * K(h)` instead of `O(l²) * K(h)` for every translation `v` and arbitrary `h`. -/
theorem wall_pairE_offsets_le {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ)
    {u u' : Fin 3 → ℤ}
    (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
    (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ))
    (hu0 : u ≠ 0) (hu'0 : u' ≠ 0) (hne : u ≠ u') :
    (∑ x : T3 L,
      if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)) ≤
    wallPairConst * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  by_cases hbc : u (axisB a) ≠ u' (axisB a) ∨ u (axisC a) ≠ u' (axisC a)
  · exact wall_pairE_ordered hl hL v a h hu hu' hu0 hu'0 (Or.inl hbc)
  · push Not at hbc
    have ha_ne : u a ≠ u' a := by
      intro ha_eq
      apply hne
      rw [← mkPt_self a u, ← mkPt_self a u', ha_eq, hbc.1, hbc.2]
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · have hswap :
          (∑ x : T3 L,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (h x)) =
          (∑ x : T3 L,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else pairE (x + Plaquette.toTorus u') (x + Plaquette.toTorus u) (h x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pairE_symm]
      rw [hswap]
      exact wall_pairE_ordered hl hL v a h hu' hu hu'0 hu0 (Or.inr hlt)
    · exact wall_pairE_ordered hl hL v a h hu hu' hu0 hu'0 (Or.inr hgt)

/-! ### Covering `sitePairs` and `nearPairs` on walls -/

private abbrev boxOffsets (l : ℕ) : Type := Fin 3 → Fin (8 * l + 1)

private def boxOffset (l : ℕ) (idx : boxOffsets l) : Fin 3 → ℤ :=
  fun j => ((idx j).1 : ℤ) - ((4 * l : ℕ) : ℤ)

private lemma boxOffset_bound (l : ℕ) (idx : boxOffsets l) (j : Fin 3) :
    |boxOffset l idx j| ≤ ((4 * l : ℕ) : ℤ) := by
  dsimp [boxOffset]
  have := (idx j).2
  rw [abs_le]; constructor <;> omega

private lemma boxOffsets_card (l : ℕ) (hl : 1 ≤ l) :
    (Fintype.card (boxOffsets l) : ℝ) ≤ 729 * (l : ℝ) ^ 3 := by
  have hcard : (Fintype.card (boxOffsets l) : ℝ) = (((8 * l + 1 : ℕ) : ℝ) ^ 3) := by
    simp [boxOffsets]
  have hlr : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hh : ((8 * l + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by push_cast; linarith
  calc
    (Fintype.card (boxOffsets l) : ℝ) = (((8 * l + 1 : ℕ) : ℝ) ^ 3) := hcard
    _ ≤ (9 * (l : ℝ)) ^ 3 := by gcongr
    _ = 729 * (l : ℝ) ^ 3 := by ring

private lemma near_to_boxOffset {L : ℕ} (l : ℕ) (x q : T3 L) (h : Body.Near (4 * l) x q) :
    ∃ idx : boxOffsets l, x + Plaquette.toTorus (boxOffset l idx) = q := by
  obtain ⟨u, hu, hq⟩ := h
  let idx : boxOffsets l := fun j =>
    ⟨(u j + ((4 * l : ℕ) : ℤ)).toNat, by
      have hj := abs_le.mp (hu j); omega⟩
  have hi : boxOffset l idx = u := by
    funext j; dsimp [boxOffset, idx]; have hj := abs_le.mp (hu j); omega
  refine ⟨idx, ?_⟩
  rw [hi]
  exact hq.symm

private lemma sum_cover_fin {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (p : β → α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hcover : ∀ a, f a ≠ 0 → ∃ b, p b = a) :
    (∑ a, f a) ≤ ∑ b, f (p b) := by
  have hpt (a : α) : f a ≤ ∑ b : β, if p b = a then f a else 0 := by
    by_cases ha : f a = 0
    · simp [ha]
    · obtain ⟨b, hb⟩ := hcover a ha
      have hle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun b' : β => if p b' = a then f a else 0)
        (fun b' _ => by split_ifs; exact hf a; exact le_rfl)
        (Finset.mem_univ b)
      rwa [ite_eq_left hb] at hle
  calc
    (∑ a, f a) ≤ ∑ a : α, ∑ b : β, if p b = a then f a else 0 :=
      Finset.sum_le_sum fun a _ => hpt a
    _ = ∑ b : β, ∑ a : α, if p b = a then f a else 0 := Finset.sum_comm
    _ = ∑ b : β, f (p b) := by simp

private lemma pairE_nonneg_pt {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V) (Ψ : Cfg V → ℂ) : 0 ≤ pairE p q Ψ :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

private lemma sitePairs_nonneg_pt {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T3 L)) (x y : T3 L) (Ψ : Cfg (T3 L) → ℂ) :
    0 ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact pairE_nonneg_pt y q Ψ
  · exact le_rfl

open Classical in
private lemma sitePairs_le_boxOffsets {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T3 L)) (x : T3 L) (u : Fin 3 → ℤ) (Ψ : Cfg (T3 L) → ℂ) :
    sitePairs l Y x (x + Plaquette.toTorus u) Ψ ≤
      ∑ idx : boxOffsets l,
        if u ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u ≠ boxOffset l idx then
          pairE (x + Plaquette.toTorus u) (x + Plaquette.toTorus (boxOffset l idx)) Ψ
        else 0 := by
  let y : T3 L := x + Plaquette.toTorus u
  let F (q : T3 L) : ℝ :=
    if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Body.Near (4 * l) x q then
      pairE y q Ψ else 0
  have hF : ∀ q, 0 ≤ F q := fun q => by
    dsimp [F]; split_ifs; exact pairE_nonneg_pt y q Ψ; exact le_rfl
  have hcov : ∀ q, F q ≠ 0 → ∃ idx : boxOffsets l, x + Plaquette.toTorus (boxOffset l idx) = q := by
    intro q hq
    have hc : y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Body.Near (4 * l) x q := by
      by_contra hh; exact hq (ite_eq_right hh)
    exact near_to_boxOffset l x q hc.2.2.2
  have hF0 : (Plaquette.toTorus (0 : Fin 3 → ℤ) : T3 L) = 0 := by
    funext j; simp [Plaquette.toTorus]
  calc
    sitePairs l Y x y Ψ = ∑ q : T3 L, F q := rfl
    _ ≤ ∑ idx : boxOffsets l, F (x + Plaquette.toTorus (boxOffset l idx)) :=
        sum_cover_fin _ F hF hcov
    _ ≤ _ := by
        refine Finset.sum_le_sum fun idx _ => ?_
        dsimp [F]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          refine ⟨?_, ?_, ?_⟩
          · intro hu0; subst hu0; simp [y, hF0] at h1
          · intro hi0; rw [hi0, hF0, add_zero] at h1; exact h1.2.2.1 (Finset.mem_insert_self x Y)
          · intro heq; rw [← heq] at h1; exact h1.1 rfl
        · exact pairE_nonneg_pt _ _ Ψ
        · exact le_rfl

open Classical in
private lemma nearPairs_le_boxOffsets {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T3 L)) (x : T3 L) (Ψ : Cfg (T3 L) → ℂ) :
    nearPairs l Y x Ψ ≤
      ∑ idx₁ : boxOffsets l, ∑ idx₂ : boxOffsets l,
        if boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧ boxOffset l idx₁ ≠ boxOffset l idx₂ then
          pairE (x + Plaquette.toTorus (boxOffset l idx₁))
            (x + Plaquette.toTorus (boxOffset l idx₂)) Ψ
        else 0 := by
  let G (p : T3 L) : ℝ := if Body.Near (4 * l) x p then sitePairs l Y x p Ψ else 0
  have hG : ∀ p, 0 ≤ G p := fun p => by
    dsimp [G]; split_ifs; exact sitePairs_nonneg_pt l Y x p Ψ; exact le_rfl
  have hcov : ∀ p, G p ≠ 0 → ∃ idx : boxOffsets l, x + Plaquette.toTorus (boxOffset l idx) = p := by
    intro p hp
    have hn : Body.Near (4 * l) x p := by by_contra hh; exact hp (ite_eq_right hh)
    exact near_to_boxOffset l x p hn
  calc
    nearPairs l Y x Ψ = ∑ p : T3 L, G p := rfl
    _ ≤ ∑ idx₁ : boxOffsets l, G (x + Plaquette.toTorus (boxOffset l idx₁)) :=
        sum_cover_fin _ G hG hcov
    _ ≤ ∑ idx₁ : boxOffsets l, sitePairs l Y x (x + Plaquette.toTorus (boxOffset l idx₁)) Ψ := by
        refine Finset.sum_le_sum fun idx₁ _ => ?_
        dsimp [G]; split_ifs; exact le_rfl; exact sitePairs_nonneg_pt _ _ _ _ _
    _ ≤ _ := Finset.sum_le_sum fun idx₁ _ => sitePairs_le_boxOffsets l Y x (boxOffset l idx₁) Ψ

open Classical in
/-- Wall-restricted `sitePairs` sum for an arbitrary one-hole family `h`, gaining a factor `1 / l`:
bounded by `729 * wallPairConst * l * K(h)`. -/
theorem wall_sitePairs_le {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ) :
    (∑ x : T3 L,
      if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else sitePairs l Y x (x + ee a) (h x)) / (l : ℝ) ^ 3 ≤
    (729 * wallPairConst) * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  let u_a : Fin 3 → ℤ := Pi.single a 1
  have hu_eq : (Plaquette.toTorus u_a : T3 L) = ee a := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [Plaquette.toTorus, u_a, ee]
    · simp [Plaquette.toTorus, u_a, ee, hja]
  have hu_bd : ∀ j, |u_a j| ≤ ((4 * l : ℕ) : ℤ) := by
    intro j
    by_cases hja : j = a
    · subst hja; simp [u_a]; omega
    · simp [u_a, hja]
  let K_tot : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z)
  have hK0 : 0 ≤ K_tot :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase : 0 ≤ wallPairConst * (l : ℝ) * K_tot := by
    have := wallPairConst_pos; positivity
  have hl3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := by
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hnum :
      (∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else sitePairs l Y x (x + ee a) (h x)) ≤
      (729 * (l : ℝ) ^ 3) * (wallPairConst * (l : ℝ) * K_tot) := by
    calc
      _ = ∑ x : T3 L,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else sitePairs l Y x (x + Plaquette.toTorus u_a) (h x) := by
          simp_rw [hu_eq]
      _ ≤ ∑ x : T3 L, ∑ idx : boxOffsets l,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else (if u_a ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u_a ≠ boxOffset l idx then
              pairE (x + Plaquette.toTorus u_a) (x + Plaquette.toTorus (boxOffset l idx)) (h x)
              else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hc : Body.cellIdx l v x = Body.cellIdx l v (x + ee a)
          · simp [hc]
          · simp only [ite_eq_right hc]
            exact sitePairs_le_boxOffsets l Y x u_a (h x)
      _ = ∑ idx : boxOffsets l,
            if u_a ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u_a ≠ boxOffset l idx then
              (∑ x : T3 L,
                if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                else pairE (x + Plaquette.toTorus u_a)
                  (x + Plaquette.toTorus (boxOffset l idx)) (h x))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hcond : u_a ≠ 0 ∧ boxOffset l idx ≠ 0 ∧ u_a ≠ boxOffset l idx
          · simp [hcond]
          · simp [hcond]
      _ ≤ ∑ _idx : boxOffsets l, (wallPairConst * (l : ℝ) * K_tot) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          split_ifs with hcond
          · exact wall_pairE_offsets_le hl hL v a h hu_bd (boxOffset_bound l idx)
              hcond.1 hcond.2.1 hcond.2.2
          · exact hbase
      _ = (Fintype.card (boxOffsets l) : ℝ) * (wallPairConst * (l : ℝ) * K_tot) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (729 * (l : ℝ) ^ 3) * (wallPairConst * (l : ℝ) * K_tot) :=
          mul_le_mul_of_nonneg_right (boxOffsets_card l (by omega)) hbase
  calc
    _ ≤ ((729 * (l : ℝ) ^ 3) * (wallPairConst * (l : ℝ) * K_tot)) / (l : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hnum hl3_pos.le
    _ = (729 * wallPairConst) * (l : ℝ) * K_tot := by
        field_simp [hl3_pos.ne']

open Classical in
/-- Wall-restricted `nearPairs` sum for an arbitrary one-hole family `h`, gaining a factor `1 / l`:
bounded by `729² * wallPairConst * l * K(h)`. -/
theorem wall_nearPairs_le {L : ℕ} [NeZero L] {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (h : T3 L → Cfg (T3 L) → ℂ) :
    (∑ x : T3 L,
      if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
      else nearPairs l Y x (h x)) / (l : ℝ) ^ 6 ≤
    (531441 * wallPairConst) * (l : ℝ) * ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z) := by
  let K_tot : ℝ := ∑ c : Fin 3, ∑ z : T3 L, sqn (hopVec h c z)
  have hK0 : 0 ≤ K_tot :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase : 0 ≤ wallPairConst * (l : ℝ) * K_tot := by
    have := wallPairConst_pos; positivity
  have hl6_pos : (0 : ℝ) < (l : ℝ) ^ 6 := by
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hcard1 := boxOffsets_card l (by omega)
  have hcard0 : (0 : ℝ) ≤ Fintype.card (boxOffsets l) := Nat.cast_nonneg _
  have hcard2 :
      (Fintype.card (boxOffsets l) : ℝ) * (Fintype.card (boxOffsets l) : ℝ) ≤
        531441 * (l : ℝ) ^ 6 := by
    calc
      (Fintype.card (boxOffsets l) : ℝ) * (Fintype.card (boxOffsets l) : ℝ)
        ≤ (729 * (l : ℝ) ^ 3) * (729 * (l : ℝ) ^ 3) :=
          mul_le_mul hcard1 hcard1 hcard0 (by positivity)
      _ = 531441 * (l : ℝ) ^ 6 := by ring
  have hnum :
      (∑ x : T3 L,
        if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
        else nearPairs l Y x (h x)) ≤
      (531441 * (l : ℝ) ^ 6) * (wallPairConst * (l : ℝ) * K_tot) := by
    calc
      _ ≤ ∑ x : T3 L, ∑ idx₁ : boxOffsets l, ∑ idx₂ : boxOffsets l,
            if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
            else (if boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧
                boxOffset l idx₁ ≠ boxOffset l idx₂ then
              pairE (x + Plaquette.toTorus (boxOffset l idx₁))
                (x + Plaquette.toTorus (boxOffset l idx₂)) (h x)
              else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hc : Body.cellIdx l v x = Body.cellIdx l v (x + ee a)
          · simp [hc]
          · simp only [ite_eq_right hc]
            exact nearPairs_le_boxOffsets l Y x (h x)
      _ = ∑ idx₁ : boxOffsets l, ∑ idx₂ : boxOffsets l,
            if boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧
                boxOffset l idx₁ ≠ boxOffset l idx₂ then
              (∑ x : T3 L,
                if Body.cellIdx l v x = Body.cellIdx l v (x + ee a) then 0
                else pairE (x + Plaquette.toTorus (boxOffset l idx₁))
                  (x + Plaquette.toTorus (boxOffset l idx₂)) (h x))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx₂ _ => ?_
          by_cases hcond :
              boxOffset l idx₁ ≠ 0 ∧ boxOffset l idx₂ ≠ 0 ∧
                boxOffset l idx₁ ≠ boxOffset l idx₂
          · simp [hcond]
          · simp [hcond]
      _ ≤ ∑ _idx₁ : boxOffsets l, ∑ _idx₂ : boxOffsets l, (wallPairConst * (l : ℝ) * K_tot) := by
          refine Finset.sum_le_sum fun idx₁ _ => Finset.sum_le_sum fun idx₂ _ => ?_
          split_ifs with hcond
          · exact wall_pairE_offsets_le hl hL v a h
              (boxOffset_bound l idx₁) (boxOffset_bound l idx₂)
              hcond.1 hcond.2.1 hcond.2.2
          · exact hbase
      _ = ((Fintype.card (boxOffsets l) : ℝ) * (Fintype.card (boxOffsets l) : ℝ)) *
            (wallPairConst * (l : ℝ) * K_tot) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (531441 * (l : ℝ) ^ 6) * (wallPairConst * (l : ℝ) * K_tot) :=
          mul_le_mul_of_nonneg_right hcard2 hbase
  calc
    _ ≤ ((531441 * (l : ℝ) ^ 6) * (wallPairConst * (l : ℝ) * K_tot)) / (l : ℝ) ^ 6 :=
        div_le_div_of_nonneg_right hnum hl6_pos.le
    _ = (531441 * wallPairConst) * (l : ℝ) * K_tot := by
        field_simp [hl6_pos.ne']

end WallPairs

end WeakExchange.FixedWeak
