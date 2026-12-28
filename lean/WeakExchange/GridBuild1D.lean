-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Neighbors
import Mathlib

/-!
# One-dimensional symmetric periodic cutoffs

Explicit sine-cosine transition profiles on the one-dimensional periodic
lattice `ZMod L`, together with partition of unity, support, overlap,
reflection symmetry, mass, Lipschitz regularity, face localization, and
aggregation over coarser blocks.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

/-- Sine transition profile on `0, 1, ..., 2r + 1`, reaching `1` at `2r + 1`. -/
def trigRamp (r s : ℕ) : ℝ :=
  Real.sin ((Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1))

/-- Complementary cosine profile on `0, 1, ..., 2r + 1`. -/
def cosRamp (r s : ℕ) : ℝ :=
  Real.cos ((Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1))

/-- Equivalent square-root normalized form of the squared profile on `[0, 2r + 1]`. -/
def sqrtTrigRamp (r s : ℕ) : ℝ :=
  Real.sqrt (trigRamp r s ^ 2)

lemma trigRamp_zero (r : ℕ) : trigRamp r 0 = 0 := by
  simp [trigRamp]

lemma trigRamp_top (r : ℕ) : trigRamp r (2 * r + 1) = 1 := by
  unfold trigRamp
  have hpos : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
  rw [hcast, mul_div_cancel_right₀ _ hpos, Real.sin_pi_div_two]

private lemma trigRamp_angle_bounds {r s : ℕ} (hs : s ≤ 2 * r + 1) :
    0 ≤ (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1) ∧
      (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1) ≤ Real.pi / 2 := by
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hs' : (s : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hs
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hden]
  nlinarith [Real.pi_pos]

lemma trigRamp_mem_Icc {r s : ℕ} (hs : s ≤ 2 * r + 1) :
    trigRamp r s ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, hpi2⟩ := trigRamp_angle_bounds hs
  unfold trigRamp
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]),
    Real.sin_le_one _⟩

lemma sqrtTrigRamp_eq {r s : ℕ} (hs : s ≤ 2 * r + 1) :
    sqrtTrigRamp r s = trigRamp r s :=
  Real.sqrt_sq (trigRamp_mem_Icc hs).1

lemma trigRamp_pos {r s : ℕ} (hs0 : 0 < s) (hs : s ≤ 2 * r + 1) :
    0 < trigRamp r s := by
  obtain ⟨_, hpi2⟩ := trigRamp_angle_bounds hs
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hpos : 0 < (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1) := by
    have := Real.pi_pos
    positivity
  unfold trigRamp
  exact Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])

lemma trigRamp_reflect {r s : ℕ} (hs : s ≤ 2 * r + 1) :
    trigRamp r (2 * r + 1 - s) = cosRamp r s := by
  unfold trigRamp cosRamp
  have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hsub : ((2 * r + 1 - s : ℕ) : ℝ) = (2 * (r : ℝ) + 1) - (s : ℝ) := by
    rw [Nat.cast_sub hs]; push_cast; ring
  have hang : (Real.pi / 2) * ((2 * r + 1 - s : ℕ) : ℝ) / (2 * (r : ℝ) + 1) =
      Real.pi / 2 - (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1) := by
    rw [hsub]
    field_simp
  rw [hang, Real.sin_pi_div_two_sub]

lemma trigRamp_sq_add_reflect_sq {r s : ℕ} (hs : s ≤ 2 * r + 1) :
    trigRamp r s ^ 2 + trigRamp r (2 * r + 1 - s) ^ 2 = 1 := by
  rw [trigRamp_reflect hs]
  exact Real.sin_sq_add_cos_sq _

lemma trigRamp_mono {r s t : ℕ} (hst : s ≤ t) (ht : t ≤ 2 * r + 1) :
    trigRamp r s ≤ trigRamp r t := by
  obtain ⟨_, _⟩ := trigRamp_angle_bounds (hst.trans ht)
  obtain ⟨_, ht2⟩ := trigRamp_angle_bounds ht
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  unfold trigRamp
  refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht2 ?_
  gcongr

lemma trigRamp_on_interior {r s : ℕ} (hlo : r + 1 ≤ s) (hhi : s ≤ 2 * r + 1) :
    (1 : ℝ) / 2 ≤ trigRamp r s ^ 2 := by
  obtain ⟨_, hpi2⟩ := trigRamp_angle_bounds hhi
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hlo' : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hlo
  have hpi4 : Real.pi / 4 ≤ (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1) := by
    rw [le_div_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin (Real.pi / 4) ≤ trigRamp r s := by
    unfold trigRamp
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi2 hpi4
  rw [Real.sin_pi_div_four] at hsin
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← hsq2]
  exact pow_le_pow_left₀ (by positivity) hsin 2

lemma trigRamp_step_diff {q s t : ℕ} (hq : 0 < q)
    (h1 : s ≤ t + 1) (h2 : t ≤ s + 1) :
    |trigRamp (q / 4) s - trigRamp (q / 4) t| ≤ 8 / (q : ℝ) := by
  let r := q / 4
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hst : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h1' : (s : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h1
    have h2' : (t : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  have hlip : |trigRamp r s - trigRamp r t| ≤ (Real.pi / 2) / (2 * (r : ℝ) + 1) := by
    unfold trigRamp
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    have hdiff : (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1) -
        (Real.pi / 2) * (t : ℝ) / (2 * (r : ℝ) + 1) =
        ((Real.pi / 2) / (2 * (r : ℝ) + 1)) * ((s : ℝ) - (t : ℝ)) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by have := Real.pi_pos; positivity)]
    exact mul_le_of_le_one_right (by have := Real.pi_pos; positivity) hst
  refine hlip.trans ?_
  have hqr_nat : q ≤ 4 * (2 * r + 1) := by unfold r; omega
  have hqr : (q : ℝ) ≤ 4 * (2 * (r : ℝ) + 1) := by exact_mod_cast hqr_nat
  rw [div_le_div_iff₀ hden hq']
  nlinarith [Real.pi_le_four]

lemma trigRamp_le_two_mul {r s t : ℕ} (hs : 1 ≤ s) (hs_le : s ≤ 2 * r + 1)
    (ht : t ≤ 2 * r + 1) (hts : t ≤ s + 1) :
    trigRamp r t ≤ 2 * trigRamp r s := by
  by_cases htop : s = 2 * r + 1
  · subst htop
    have h0 := (trigRamp_mem_Icc hs_le).1
    linarith [trigRamp_mono ht le_rfl]
  · have hs1 : s + 1 ≤ 2 * r + 1 := by omega
    refine (trigRamp_mono hts hs1).trans ?_
    let θ := (Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1)
    let θ' := (Real.pi / 2) * ((s + 1 : ℕ) : ℝ) / (2 * (r : ℝ) + 1)
    have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
    have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hθ_le : θ' ≤ 2 * θ := by
      unfold θ θ'
      rw [div_le_iff₀ hden]
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have : 2 * ((Real.pi / 2) * (s : ℝ) / (2 * (r : ℝ) + 1)) * (2 * (r : ℝ) + 1) =
          2 * (Real.pi / 2) * (s : ℝ) := by field_simp
      rw [this]
      nlinarith [Real.pi_pos]
    obtain ⟨hθ0, hθpi2⟩ := trigRamp_angle_bounds hs_le
    obtain ⟨hθ'0, _⟩ := trigRamp_angle_bounds hs1
    by_cases h2θ : 2 * θ ≤ Real.pi / 2
    · have hsin : Real.sin θ' ≤ Real.sin (2 * θ) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2θ hθ_le
      rw [Real.sin_two_mul] at hsin
      have hsin0 : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
      have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      change Real.sin θ' ≤ 2 * Real.sin θ
      nlinarith
    · have hpi6 : Real.pi / 6 ≤ θ := by linarith [Real.pi_pos]
      have hhalf : (1 : ℝ) / 2 ≤ Real.sin θ := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθpi2 hpi6
      have h1 : Real.sin θ' ≤ 1 := Real.sin_le_one θ'
      change Real.sin θ' ≤ 2 * Real.sin θ
      linarith

/-- Piecewise linear integer ramp index on `ZMod L` for an interval `[0, b)`
with symmetric transition radius `r` across both faces `-1/2` and `b - 1/2`. -/
def rampIndex (L b r : ℕ) (u : ZMod L) : ℕ :=
  let n := u.val
  if n < r then r + 1 + n
  else if n < b - r then 2 * r + 1
  else if n < b + r then b + r - n
  else if n < L - r then 0
  else n + r + 1 - L

section RampIndex
variable {L b r : ℕ} [NeZero L]

lemma rampIndex_le (hb : 2 * r < b) (_hL : b + 2 * r < L) (u : ZMod L) :
    rampIndex L b r u ≤ 2 * r + 1 := by
  have hu := u.val_lt
  unfold rampIndex
  dsimp only
  split_ifs <;> omega

omit [NeZero L] in
lemma rampIndex_on_interval {u : ZMod L} (hu : u.val < b) :
    r + 1 ≤ rampIndex L b r u := by
  unfold rampIndex
  dsimp only
  split_ifs <;> omega

lemma rampIndex_ne_zero_iff (hb : 2 * r < b) (hL : b + 2 * r < L) (u : ZMod L) :
    rampIndex L b r u ≠ 0 ↔ u.val < b + r ∨ L - r ≤ u.val := by
  have hu := u.val_lt
  unfold rampIndex
  dsimp only
  split_ifs <;> omega

lemma rampIndex_symm (hb : 2 * r < b) (hL : b + 2 * r < L) (u : ZMod L) :
    rampIndex L b r (((b - 1 : ℕ) : ZMod L) - u) = rampIndex L b r u := by
  have hu := u.val_lt
  have hb1 : (((b - 1 : ℕ) : ZMod L)).val = b - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  by_cases hle : u.val ≤ b - 1
  · have hval : ((((b - 1 : ℕ) : ZMod L) - u)).val = (b - 1) - u.val := by
      rw [ZMod.val_sub (by omega), hb1]
    unfold rampIndex
    dsimp only
    rw [hval]
    split_ifs <;> omega
  · have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hle
      omega
    let _ : NeZero u := ⟨hu0⟩
    have hneg : (-u).val = L - u.val := ZMod.val_neg_of_ne_zero u
    have hval : ((((b - 1 : ℕ) : ZMod L) - u)).val = b - 1 + (L - u.val) := by
      rw [sub_eq_add_neg, ZMod.val_add_of_lt (by rw [hb1, hneg]; omega), hb1, hneg]
    unfold rampIndex
    dsimp only
    rw [hval]
    split_ifs <;> omega

private lemma val_add_one_cases (hL : 1 < L) (u : ZMod L) :
    (u.val + 1 < L ∧ (u + 1).val = u.val + 1) ∨
      (u.val + 1 = L ∧ (u + 1).val = 0) := by
  have hu := u.val_lt
  have h1 : (1 : ZMod L).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hL]
  by_cases hlt : u.val + 1 < L
  · left
    refine ⟨hlt, ?_⟩
    rw [ZMod.val_add_of_lt (by rw [h1]; exact hlt), h1]
  · right
    have heq : u.val + 1 = L := by omega
    refine ⟨heq, ?_⟩
    rw [ZMod.val_add_of_le (by rw [h1]; omega), h1, heq, Nat.sub_self]

lemma rampIndex_add_one (hb : 2 * r < b) (hL : b + 2 * r < L) (u : ZMod L) :
    rampIndex L b r u ≤ rampIndex L b r (u + 1) + 1 ∧
      rampIndex L b r (u + 1) ≤ rampIndex L b r u + 1 := by
  have hu := u.val_lt
  rcases val_add_one_cases (by omega) u with ⟨_, hval⟩ | ⟨_, hval⟩
  · unfold rampIndex
    dsimp only
    rw [hval]
    split_ifs <;> omega
  · unfold rampIndex
    dsimp only
    rw [hval]
    split_ifs <;> omega

lemma rampIndex_face_step (hb : 2 * r < b) (hL : b + 2 * r < L) {u : ZMod L}
    (h0 : rampIndex L b r u = 0) :
    (rampIndex L b r (u + 1) ≠ 0 → u = -((r + 1 : ℕ) : ZMod L)) ∧
      (rampIndex L b r (u - 1) ≠ 0 → u = ((b + r : ℕ) : ZMod L)) := by
  have hu := u.val_lt
  have hrange : b + r ≤ u.val ∧ u.val < L - r := by
    have := (rampIndex_ne_zero_iff hb hL u).not
    omega
  constructor
  · intro hnext
    rcases val_add_one_cases (by omega) u with ⟨_, hval⟩ | ⟨_, hval⟩
    · have hnext' := (rampIndex_ne_zero_iff hb hL (u + 1)).mp hnext
      rw [hval] at hnext'
      have huval : u.val = L - r - 1 := by omega
      have hr1 : ((r + 1 : ℕ) : ZMod L).val = r + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hne : ((r + 1 : ℕ) : ZMod L) ≠ 0 := by
        intro hz; rw [hz, ZMod.val_zero] at hr1; omega
      let _ : NeZero ((r + 1 : ℕ) : ZMod L) := ⟨hne⟩
      have hneg_val : (-((r + 1 : ℕ) : ZMod L)).val = L - r - 1 := by
        rw [ZMod.val_neg_of_ne_zero, hr1]; omega
      exact ZMod.val_injective L (huval.trans hneg_val.symm)
    · have hnext' := (rampIndex_ne_zero_iff hb hL (u + 1)).mp hnext
      rw [hval] at hnext'
      have hr0 : r = 0 := by omega
      have huval : u.val = L - 1 := by omega
      subst hr0
      simp only [Nat.zero_add, Nat.cast_one]
      have h1 : (1 : ZMod L).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hne : (1 : ZMod L) ≠ 0 := by
        intro hz; rw [hz, ZMod.val_zero] at h1; omega
      let _ : NeZero (1 : ZMod L) := ⟨hne⟩
      have hneg_val : (-(1 : ZMod L)).val = L - 1 := by
        rw [ZMod.val_neg_of_ne_zero, h1]
      exact ZMod.val_injective L (huval.trans hneg_val.symm)
  · intro hprev
    have h1 : (1 : ZMod L).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hsub : (u - 1).val = u.val - 1 := by
      rw [ZMod.val_sub (by rw [h1]; omega), h1]
    have hprev' := (rampIndex_ne_zero_iff hb hL (u - 1)).mp hprev
    rw [hsub] at hprev'
    have huval : u.val = b + r := by omega
    rw [← huval, ZMod.natCast_zmod_val]

end RampIndex

/-- One-dimensional support set of the shifted ramp `x ↦ rampIndex L b r (x - a)`. -/
def supp1D (L b r : ℕ) [NeZero L] (a : ZMod L) : Finset (ZMod L) :=
  Finset.univ.filter fun x => rampIndex L b r (x - a) ≠ 0

lemma card_supp1D {L b r : ℕ} [NeZero L] (hb : 2 * r < b) (hL : b + 2 * r < L) (a : ZMod L) :
    (supp1D L b r a).card = b + 2 * r := by
  let S0 : Finset (ZMod L) := Finset.univ.filter fun u => rampIndex L b r u ≠ 0
  have hshift : (supp1D L b r a).card = S0.card := by
    refine Finset.card_bij (fun x _ => x - a) ?_ ?_ ?_
    · intro x hx
      simp only [supp1D, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro u hu
      refine ⟨u + a, ?_, add_sub_cancel_right u a⟩
      simp only [supp1D, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rwa [add_sub_cancel_right]
  rw [hshift]
  let I : Finset ℕ := Finset.range (b + r) ∪ Finset.Ico (L - r) L
  have hdisj : Disjoint (Finset.range (b + r)) (Finset.Ico (L - r) L) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2
    omega
  have hI_card : I.card = b + 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
    omega
  have hbij : S0 = I.image (fun n : ℕ => (n : ZMod L)) := by
    ext u
    simp only [S0, I, Finset.mem_filter, Finset.mem_univ, true_and,
      rampIndex_ne_zero_iff hb hL, Finset.mem_image, Finset.mem_union,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro h
      refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
      have := u.val_lt
      omega
    · rintro ⟨n, hn, rfl⟩
      have hlt : n < L := by omega
      have hval : (n : ZMod L).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval]
      omega
  rw [hbij, Finset.card_image_of_injOn, hI_card]
  intro n₁ hn₁ n₂ hn₂ heq
  simp only [I, Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hn₁ hn₂
  dsimp only at heq
  have h1 : (n₁ : ZMod L).val = n₁ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2 : (n₂ : ZMod L).val = n₂ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [← h1, ← h2, heq]

/-- Periodic 1D distance on `ZMod L`. -/
def torusDist1D {L : ℕ} (x y : ZMod L) : ℕ :=
  min (x - y).val (L - (x - y).val)

/-- One-dimensional corners: multiples of `q` in `ZMod L`. -/
def corners1D (L q : ℕ) [NeZero L] : Finset (ZMod L) :=
  Finset.univ.filter fun z => q ∣ z.val

/-- One-dimensional base cutoff centered on `[a, a + q)` with transition width `q / 4`. -/
def cutoff1D (L q : ℕ) (a x : ZMod L) : ℝ :=
  trigRamp (q / 4) (rampIndex L q (q / 4) (x - a))

/-- One-dimensional block cutoff on `[a, a + b)` with transition width `q / 4`.
When `L ≤ b` (a top-level block covering the entire torus), the cutoff is `1`. -/
def blockCutoff1D (L q b : ℕ) (a x : ZMod L) : ℝ :=
  if L ≤ b then 1
  else trigRamp (q / 4) (rampIndex L b (q / 4) (x - a))

/-- Two-site outer boundary shell of a 1D block cutoff `[a, a + b)`. -/
def face1D (L q b : ℕ) (a : ZMod L) : Finset (ZMod L) :=
  if L ≤ b then ∅
  else {a + ((b + q / 4 : ℕ) : ZMod L), a - ((q / 4 + 1 : ℕ) : ZMod L)}

section OneDimGrid
variable {L q b : ℕ} [NeZero L]

omit [NeZero L] in
lemma card_face1D (a : ZMod L) : (face1D L q b a).card ≤ 2 := by
  unfold face1D
  split_ifs
  · exact Nat.zero_le 2
  · exact Finset.card_le_two

lemma card_corners1D (hq : 0 < q) (hL : q ∣ L) :
    (corners1D L q).card = L / q := by
  have heq : corners1D L q = (Finset.range (L / q)).image (fun k : ℕ => ((k * q : ℕ) : ZMod L)) := by
    ext z
    simp only [corners1D, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk⟩
      have hlt : q * k < q * (L / q) := by
        rw [Nat.mul_div_cancel' hL, ← hk]
        exact z.val_lt
      have hk_lt : k < L / q := Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨k, hk_lt, ?_⟩
      rw [mul_comm k q, ← hk, ZMod.natCast_zmod_val]
    · rintro ⟨k, hk, rfl⟩
      have hlt : k * q < L := by
        calc k * q < (L / q) * q := Nat.mul_lt_mul_of_pos_right hk hq
        _ = L := Nat.div_mul_cancel hL
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact dvd_mul_left q k
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  dsimp only at h
  have h1 : k₁ * q < L := by
    calc k₁ * q < (L / q) * q := Nat.mul_lt_mul_of_pos_right hk₁ hq
    _ = L := Nat.div_mul_cancel hL
  have h2 : k₂ * q < L := by
    calc k₂ * q < (L / q) * q := Nat.mul_lt_mul_of_pos_right hk₂ hq
    _ = L := Nat.div_mul_cancel hL
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
  exact Nat.eq_of_mul_eq_mul_right hq hv

omit [NeZero L] in
private lemma quarter_bounds (hq : 0 < q) (h2q : 2 * q ≤ L) :
    2 * (q / 4) < q ∧ q + 2 * (q / 4) < L := by
  omega

omit [NeZero L] in
lemma blockCutoff1D_self (h2q : 2 * q ≤ L) (hq : 0 < q) (a x : ZMod L) :
    blockCutoff1D L q q a x = cutoff1D L q a x := by
  unfold blockCutoff1D cutoff1D
  rw [ite_eq_right (by omega)]

lemma cutoff1D_mem_Icc (hq : 0 < q) (h2q : 2 * q ≤ L) (a x : ZMod L) :
    cutoff1D L q a x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  exact trigRamp_mem_Icc (rampIndex_le hb hLb (x - a))

lemma cutoff1D_symm (hq : 0 < q) (h2q : 2 * q ≤ L) (a u : ZMod L) :
    cutoff1D L q a (a + (((q - 1 : ℕ) : ZMod L) - u)) = cutoff1D L q a (a + u) := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  unfold cutoff1D
  rw [add_sub_cancel_left, add_sub_cancel_left, rampIndex_symm hb hLb u]

lemma cutoff1D_on_interval (hq : 0 < q) (h2q : 2 * q ≤ L) (a x : ZMod L)
    (hx : (x - a).val < q) :
    (1 : ℝ) / 2 ≤ cutoff1D L q a x ^ 2 := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  exact trigRamp_on_interior (rampIndex_on_interval hx) (rampIndex_le hb hLb (x - a))

lemma cutoff1D_support (hq : 0 < q) (h2q : 2 * q ≤ L) (a x : ZMod L)
    (hne : cutoff1D L q a x ≠ 0) :
    ∃ y : ZMod L, (y - a).val < q ∧ torusDist1D x y ≤ q / 4 := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  have hramp : rampIndex L q (q / 4) (x - a) ≠ 0 := by
    intro h0
    apply hne
    unfold cutoff1D
    rw [h0, trigRamp_zero]
  have hcases := (rampIndex_ne_zero_iff hb hLb (x - a)).mp hramp
  by_cases hlt : (x - a).val < q
  · refine ⟨x, hlt, ?_⟩
    simp [torusDist1D]
  · rcases hcases with hright | hleft
    · refine ⟨a + ((q - 1 : ℕ) : ZMod L), ?_, ?_⟩
      · rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hdiff : x - (a + ((q - 1 : ℕ) : ZMod L)) = (x - a) - ((q - 1 : ℕ) : ZMod L) := by
          abel
        have hq1 : ((q - 1 : ℕ) : ZMod L).val = q - 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hval : ((x - a) - ((q - 1 : ℕ) : ZMod L)).val = (x - a).val - (q - 1) := by
          rw [ZMod.val_sub (by rw [hq1]; omega), hq1]
        unfold torusDist1D
        rw [hdiff, hval]
        exact (min_le_left _ _).trans (by omega)
    · refine ⟨a, ?_, ?_⟩
      · rw [sub_self, ZMod.val_zero]
        exact hq
      · have := (x - a).val_lt
        unfold torusDist1D
        exact (min_le_right _ _).trans (by omega)

lemma cutoff1D_step (hq : 0 < q) (h2q : 2 * q ≤ L) (a x : ZMod L) :
    |cutoff1D L q a (x + 1) - cutoff1D L q a x| ≤ 8 / (q : ℝ) := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  have heq : (x + 1) - a = (x - a) + 1 := by abel
  obtain ⟨h1, h2⟩ := rampIndex_add_one hb hLb (x - a)
  unfold cutoff1D
  rw [heq]
  exact trigRamp_step_diff hq h2 h1

/-- Unique 1D corner containing `x` in `[a, a + q)`. -/
def baseCorner1D {L : ℕ} [NeZero L] (q : ℕ) (x : ZMod L) : ZMod L :=
  (((x.val / q) * q : ℕ) : ZMod L)

lemma baseCorner1D_mem (hq : 0 < q) (x : ZMod L) :
    baseCorner1D q x ∈ corners1D L q ∧ (x - baseCorner1D q x).val = x.val % q ∧
      (x - baseCorner1D q x).val < q := by
  have hle : (x.val / q) * q ≤ x.val := Nat.div_mul_le_self x.val q
  have hlt : (x.val / q) * q < L := hle.trans_lt x.val_lt
  have hval : (baseCorner1D q x).val = (x.val / q) * q := by
    unfold baseCorner1D
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hsub : (x - baseCorner1D q x).val = x.val % q := by
    rw [ZMod.val_sub (by rw [hval]; exact hle), hval, Nat.mod_eq_sub_mul_div,
      mul_comm q (x.val / q)]
  refine ⟨?_, hsub, hsub ▸ Nat.mod_lt x.val hq⟩
  simp only [corners1D, Finset.mem_filter, Finset.mem_univ, true_and, hval]
  exact dvd_mul_left q (x.val / q)

omit [NeZero L] in
private lemma zmod_eq_of_val_sub_zero {u v : ZMod L} (h : (u - v).val = 0) : u = v :=
  sub_eq_zero.mp ((ZMod.val_eq_zero (u - v)).mp h)

/-- Helper bounds for nonzero multiples of `q` in `{0, ..., L - 1}` when `q ∣ L`. -/
private lemma dvd_val_bounds {u : ZMod L} (hL : q ∣ L)
    (hdvd : q ∣ u.val) (hne0 : u ≠ 0) :
    q ≤ u.val ∧ u.val ≤ L - q := by
  have hv_pos : 0 < u.val := Nat.pos_of_ne_zero fun hz => hne0 ((ZMod.val_eq_zero u).mp hz)
  have hlo : q ≤ u.val := Nat.le_of_dvd hv_pos hdvd
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨t, ht⟩ := hL
  have hlt : q * k < q * t := by rw [← hk, ← ht]; exact u.val_lt
  have hkt : k + 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  have hmul : q * k + q ≤ L := by
    calc q * k + q = q * (k + 1) := by ring
    _ ≤ q * t := Nat.mul_le_mul_left q hkt
    _ = L := ht.symm
  rw [← hk] at hmul
  exact ⟨hlo, by omega⟩

omit [NeZero L] in
private lemma dvd_val_two_mul_le {u : ZMod L} (hdvd : q ∣ u.val)
    (hne0 : u ≠ 0) (hneq : u.val ≠ q) :
    2 * q ≤ u.val := by
  have hv_pos : 0 < u.val := Nat.pos_of_ne_zero fun hz => hne0 ((ZMod.val_eq_zero u).mp hz)
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := fun h0 => by rw [hk, h0, mul_zero] at hv_pos; omega
  have hk1 : k ≠ 1 := fun h1 => hneq (by rw [hk, h1, mul_one])
  have hk2 : 2 ≤ k := by omega
  calc 2 * q = q * 2 := mul_comm 2 q
  _ ≤ q * k := Nat.mul_le_mul_left q hk2
  _ = u.val := hk.symm

private lemma dvd_val_le_sub_two_mul {u : ZMod L} (_hq : 0 < q) (hL : q ∣ L)
    (hdvd : q ∣ u.val) (hneLq : u.val ≠ L - q) :
    u.val ≤ L - 2 * q := by
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨t, ht⟩ := hL
  have hlt : q * k < q * t := by rw [← hk, ← ht]; exact u.val_lt
  have hkt : k + 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  have hne_t1 : k + 1 ≠ t := by
    intro heq
    apply hneLq
    have hmul : q * k + q = L := by
      calc q * k + q = q * (k + 1) := by ring
      _ = q * t := by rw [heq]
      _ = L := ht.symm
    omega
  have hk2 : k + 2 ≤ t := by omega
  have hmul2 : q * k + 2 * q ≤ L := by
    calc q * k + 2 * q = q * (k + 2) := by ring
    _ ≤ q * t := Nat.mul_le_mul_left q hk2
    _ = L := ht.symm
  rw [← hk] at hmul2
  omega

/-- Exact description of `rampIndex L q (q / 4) (x - c)` across all 1D corners `c`
relative to `a = baseCorner1D q x`: at most two adjacent corners can be nonzero,
and their indices always sum to `2 * (q / 4) + 1`. -/
private lemma corner_ramp_cases (hq : 0 < q) (hL : q ∣ L) (h2q : 2 * q ≤ L) (x : ZMod L) :
    let a := baseCorner1D q x
    let r := q / 4
    let m := (x - a).val
    (m < r →
      a - (q : ZMod L) ∈ corners1D L q ∧ a - (q : ZMod L) ≠ a ∧
      rampIndex L q r (x - a) + rampIndex L q r (x - (a - (q : ZMod L))) = 2 * r + 1 ∧
      ∀ c ∈ corners1D L q, c ≠ a → c ≠ a - (q : ZMod L) → rampIndex L q r (x - c) = 0) ∧
    (r ≤ m → m < q - r →
      rampIndex L q r (x - a) = 2 * r + 1 ∧
      ∀ c ∈ corners1D L q, c ≠ a → rampIndex L q r (x - c) = 0) ∧
    (q - r ≤ m →
      a + (q : ZMod L) ∈ corners1D L q ∧ a + (q : ZMod L) ≠ a ∧
      rampIndex L q r (x - a) + rampIndex L q r (x - (a + (q : ZMod L))) = 2 * r + 1 ∧
      ∀ c ∈ corners1D L q, c ≠ a → c ≠ a + (q : ZMod L) → rampIndex L q r (x - c) = 0) := by
  dsimp only
  obtain ⟨ha_mem, _, hm_lt⟩ := baseCorner1D_mem (L := L) hq x
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  have ha_dvd : q ∣ (baseCorner1D q x).val := (Finset.mem_filter.mp ha_mem).2
  have hq_val : (q : ZMod L).val = q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hq_ne : (q : ZMod L) ≠ 0 := by
    intro hz; rw [hz, ZMod.val_zero] at hq_val; omega
  let _ : NeZero (q : ZMod L) := ⟨hq_ne⟩
  have hneg_q : (-(q : ZMod L)).val = L - q := by
    rw [ZMod.val_neg_of_ne_zero, hq_val]
  have hshift_val : ∀ c ∈ corners1D L q, c ≠ baseCorner1D q x →
      q ≤ (baseCorner1D q x - c).val ∧ (baseCorner1D q x - c).val ≤ L - q ∧
      (x - c).val = (x - baseCorner1D q x).val + (baseCorner1D q x - c).val := by
    intro c hc hca
    have hc_dvd : q ∣ c.val := (Finset.mem_filter.mp hc).2
    have hdvd : q ∣ (baseCorner1D q x - c).val := divides_difference hL ha_dvd hc_dvd
    have hac_ne : baseCorner1D q x - c ≠ 0 := fun hz => hca (sub_eq_zero.mp hz).symm
    obtain ⟨hlo, hhi⟩ := dvd_val_bounds hL hdvd hac_ne
    have hxc : x - c = (x - baseCorner1D q x) + (baseCorner1D q x - c) := by abel
    refine ⟨hlo, hhi, ?_⟩
    rw [hxc, ZMod.val_add_of_lt (by omega)]
  have hamq_mem : baseCorner1D q x - (q : ZMod L) ∈ corners1D L q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact divides_difference hL ha_dvd (by rw [hq_val])
  have hapq_mem : baseCorner1D q x + (q : ZMod L) ∈ corners1D L q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have heq : baseCorner1D q x + (q : ZMod L) = baseCorner1D q x - (-(q : ZMod L)) := by abel
    rw [heq]
    exact divides_difference hL ha_dvd (by rw [hneg_q]; exact Nat.dvd_sub hL (dvd_refl q))
  refine ⟨?_, ?_, ?_⟩
  · intro hmr
    have hne_amq : baseCorner1D q x - (q : ZMod L) ≠ baseCorner1D q x := by
      intro h; exact hq_ne (sub_eq_self.mp h)
    have hval_amq : (x - (baseCorner1D q x - (q : ZMod L))).val =
        (x - baseCorner1D q x).val + q := by
      have h1 : x - (baseCorner1D q x - (q : ZMod L)) =
          (x - baseCorner1D q x) + (q : ZMod L) := by abel
      rw [h1, ZMod.val_add_of_lt (by rw [hq_val]; omega), hq_val]
    refine ⟨hamq_mem, hne_amq, ?_, ?_⟩
    · unfold rampIndex
      dsimp only
      rw [hval_amq]
      split_ifs <;> omega
    · intro c hc hca hcamq
      obtain ⟨_, hhi, hxc⟩ := hshift_val c hc hca
      have hne_q : (baseCorner1D q x - c).val ≠ q := by
        intro heq
        apply hcamq
        have hac : baseCorner1D q x - c = (q : ZMod L) :=
          ZMod.val_injective L (heq.trans hq_val.symm)
        calc c = baseCorner1D q x - (baseCorner1D q x - c) := by abel
        _ = baseCorner1D q x - (q : ZMod L) := by rw [hac]
      have hdvd : q ∣ (baseCorner1D q x - c).val :=
        divides_difference hL ha_dvd (Finset.mem_filter.mp hc).2
      have hac_ne : baseCorner1D q x - c ≠ 0 := fun hz => hca (sub_eq_zero.mp hz).symm
      have h2q_le := dvd_val_two_mul_le hdvd hac_ne hne_q
      unfold rampIndex
      dsimp only
      rw [hxc]
      split_ifs <;> omega
  · intro hlo_m hhi_m
    refine ⟨?_, ?_⟩
    · unfold rampIndex
      dsimp only
      split_ifs <;> omega
    · intro c hc hca
      obtain ⟨hlo, hhi, hxc⟩ := hshift_val c hc hca
      unfold rampIndex
      dsimp only
      rw [hxc]
      split_ifs <;> omega
  · intro hlo_m
    have hne_apq : baseCorner1D q x + (q : ZMod L) ≠ baseCorner1D q x := by
      intro h; exact hq_ne (add_eq_left.mp h)
    have hval_apq : (x - (baseCorner1D q x + (q : ZMod L))).val =
        (x - baseCorner1D q x).val + (L - q) := by
      have h1 : x - (baseCorner1D q x + (q : ZMod L)) =
          (x - baseCorner1D q x) + (-(q : ZMod L)) := by abel
      rw [h1, ZMod.val_add_of_lt (by rw [hneg_q]; omega), hneg_q]
    refine ⟨hapq_mem, hne_apq, ?_, ?_⟩
    · unfold rampIndex
      dsimp only
      rw [hval_apq]
      split_ifs <;> omega
    · intro c hc hca hcapq
      obtain ⟨hlo, _, hxc⟩ := hshift_val c hc hca
      have hne_Lq : (baseCorner1D q x - c).val ≠ L - q := by
        intro heq
        apply hcapq
        have hac : baseCorner1D q x - c = -(q : ZMod L) :=
          ZMod.val_injective L (heq.trans hneg_q.symm)
        calc c = baseCorner1D q x - (baseCorner1D q x - c) := by abel
        _ = baseCorner1D q x + (q : ZMod L) := by rw [hac, sub_neg_eq_add]
      have hdvd : q ∣ (baseCorner1D q x - c).val :=
        divides_difference hL ha_dvd (Finset.mem_filter.mp hc).2
      have hhi2 := dvd_val_le_sub_two_mul hq hL hdvd hne_Lq
      unfold rampIndex
      dsimp only
      rw [hxc]
      split_ifs <;> omega

lemma cutoff1D_partition (hq : 0 < q) (hL : q ∣ L) (h2q : 2 * q ≤ L) (x : ZMod L) :
    ∑ c ∈ corners1D L q, cutoff1D L q c x ^ 2 = 1 := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  obtain ⟨ha_mem, _, hm_lt⟩ := baseCorner1D_mem (L := L) hq x
  obtain ⟨hleft, hmid, hright⟩ := corner_ramp_cases hq hL h2q x
  by_cases hm1 : (x - baseCorner1D q x).val < q / 4
  · obtain ⟨hb_mem, hne, hsum_idx, hzero⟩ := hleft hm1
    have hsub : ({baseCorner1D q x, baseCorner1D q x - (q : ZMod L)} : Finset (ZMod L)) ⊆
        corners1D L q := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne.symm]
      unfold cutoff1D
      have hs_le := rampIndex_le hb hLb (x - baseCorner1D q x)
      have href : rampIndex L q (q / 4) (x - (baseCorner1D q x - (q : ZMod L))) =
          2 * (q / 4) + 1 - rampIndex L q (q / 4) (x - baseCorner1D q x) := by omega
      rw [href]
      exact trigRamp_sq_add_reflect_sq hs_le
    · intro c hc hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      unfold cutoff1D
      rw [hzero c hc hnot.1 hnot.2, trigRamp_zero, sq, mul_zero]
  · by_cases hm2 : (x - baseCorner1D q x).val < q - q / 4
    · obtain ⟨htop_idx, hzero⟩ := hmid (by omega) hm2
      rw [Finset.sum_eq_single (baseCorner1D q x)]
      · unfold cutoff1D
        rw [htop_idx, trigRamp_top, one_pow]
      · intro c hc hca
        unfold cutoff1D
        rw [hzero c hc hca, trigRamp_zero, sq, mul_zero]
      · intro ha_not; exact (ha_not ha_mem).elim
    · obtain ⟨hb_mem, hne, hsum_idx, hzero⟩ := hright (by omega)
      have hsub : ({baseCorner1D q x, baseCorner1D q x + (q : ZMod L)} : Finset (ZMod L)) ⊆
          corners1D L q := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne.symm]
        unfold cutoff1D
        have hs_le := rampIndex_le hb hLb (x - baseCorner1D q x)
        have href : rampIndex L q (q / 4) (x - (baseCorner1D q x + (q : ZMod L))) =
            2 * (q / 4) + 1 - rampIndex L q (q / 4) (x - baseCorner1D q x) := by omega
        rw [href]
        exact trigRamp_sq_add_reflect_sq hs_le
      · intro c hc hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        unfold cutoff1D
        rw [hzero c hc hnot.1 hnot.2, trigRamp_zero, sq, mul_zero]

lemma cutoff1D_overlap (hq : 0 < q) (hL : q ∣ L) (h2q : 2 * q ≤ L) (x : ZMod L) :
    ((corners1D L q).filter fun c => cutoff1D L q c x ≠ 0).card ≤ 2 := by
  obtain ⟨hleft, hmid, hright⟩ := corner_ramp_cases hq hL h2q x
  by_cases hm1 : (x - baseCorner1D q x).val < q / 4
  · obtain ⟨_, _, _, hzero⟩ := hleft hm1
    refine (Finset.card_le_card
      (t := {baseCorner1D q x, baseCorner1D q x - (q : ZMod L)}) ?_).trans Finset.card_le_two
    intro c hc
    obtain ⟨hc_mem, hne⟩ := Finset.mem_filter.mp hc
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hne
    unfold cutoff1D
    rw [hzero c hc_mem hnot.1 hnot.2, trigRamp_zero]
  · by_cases hm2 : (x - baseCorner1D q x).val < q - q / 4
    · obtain ⟨_, hzero⟩ := hmid (by omega) hm2
      refine (Finset.card_le_card (t := {baseCorner1D q x}) ?_).trans (by simp)
      intro c hc
      obtain ⟨hc_mem, hne⟩ := Finset.mem_filter.mp hc
      by_contra hnot
      rw [Finset.mem_singleton] at hnot
      apply hne
      unfold cutoff1D
      rw [hzero c hc_mem hnot, trigRamp_zero]
    · obtain ⟨_, _, _, hzero⟩ := hright (by omega)
      refine (Finset.card_le_card
        (t := {baseCorner1D q x, baseCorner1D q x + (q : ZMod L)}) ?_).trans Finset.card_le_two
      intro c hc
      obtain ⟨hc_mem, hne⟩ := Finset.mem_filter.mp hc
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      apply hne
      unfold cutoff1D
      rw [hzero c hc_mem hnot.1 hnot.2, trigRamp_zero]

lemma cutoff1D_mass (hq : 0 < q) (hL : q ∣ L) (h2q : 2 * q ≤ L) (a : ZMod L) :
    ∑ x : ZMod L, cutoff1D L q a x ^ 2 = (q : ℝ) := by
  have htrans : ∀ c : ZMod L,
      ∑ x : ZMod L, cutoff1D L q c x ^ 2 = ∑ u : ZMod L, cutoff1D L q 0 u ^ 2 := by
    intro c
    have hcomp := (Equiv.subRight c).sum_comp
      (fun u : ZMod L => trigRamp (q / 4) (rampIndex L q (q / 4) u) ^ 2)
    simpa only [cutoff1D, sub_zero, Equiv.subRight_apply] using hcomp
  have htot : ∑ c ∈ corners1D L q, ∑ x : ZMod L, cutoff1D L q c x ^ 2 = (L : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ x : ZMod L, ∑ c ∈ corners1D L q, cutoff1D L q c x ^ 2
        = ∑ _x : ZMod L, (1 : ℝ) := Finset.sum_congr rfl fun x _ => cutoff1D_partition hq hL h2q x
      _ = (L : ℝ) := by simp [ZMod.card]
  have hconst : ∑ c ∈ corners1D L q, ∑ x : ZMod L, cutoff1D L q c x ^ 2 =
      ((L / q : ℕ) : ℝ) * ∑ u : ZMod L, cutoff1D L q 0 u ^ 2 := by
    calc ∑ c ∈ corners1D L q, ∑ x : ZMod L, cutoff1D L q c x ^ 2
        = ∑ _c ∈ corners1D L q, ∑ u : ZMod L, cutoff1D L q 0 u ^ 2 :=
            Finset.sum_congr rfl fun c _ => htrans c
      _ = _ := by rw [Finset.sum_const, card_corners1D hq hL, nsmul_eq_mul]
  have hLq_pos : 0 < L / q := Nat.div_pos (by omega) hq
  have hLq_ne : ((L / q : ℕ) : ℝ) ≠ 0 := by positivity
  have hL_eq : (L : ℝ) = ((L / q : ℕ) : ℝ) * (q : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hL).symm
  rw [htrans a]
  apply mul_left_cancel₀ hLq_ne
  rw [← hconst, htot, hL_eq]

private lemma block_quarter_bounds (_hq : 0 < q) (hqb : q ∣ b) (hbL : b ∣ L) (hlt : b < L) :
    2 * b ≤ L ∧ q ≤ b ∧ 2 * (q / 4) < b ∧ b + 2 * (q / 4) < L := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hbL
    exact NeZero.ne L hbL
  have hqb_le : q ≤ b := Nat.le_of_dvd hb_pos hqb
  obtain ⟨k, hk⟩ := hbL
  have hk_lt : b * 1 < b * k := by rw [mul_one, ← hk]; exact hlt
  have hk2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hk_lt)
  have h2b : 2 * b ≤ L := by
    calc 2 * b = b * 2 := mul_comm 2 b
    _ ≤ b * k := Nat.mul_le_mul_left b hk2
    _ = L := hk.symm
  exact ⟨h2b, hqb_le, by omega, by omega⟩

lemma blockCutoff1D_mem_Icc (hq : 0 < q) (hqb : q ∣ b) (hbL : b ∣ L) (a x : ZMod L) :
    blockCutoff1D L q b a x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hge : L ≤ b
  · simp [blockCutoff1D, hge, zero_le_one]
  · obtain ⟨_, _, hb, hLb⟩ := block_quarter_bounds hq hqb hbL (by omega)
    simp only [blockCutoff1D, ite_eq_right hge]
    exact trigRamp_mem_Icc (rampIndex_le hb hLb (x - a))

lemma blockCutoff1D_step (hq : 0 < q) (hqb : q ∣ b) (hbL : b ∣ L) (a x : ZMod L) :
    |blockCutoff1D L q b a (x + 1) - blockCutoff1D L q b a x| ≤ 8 / (q : ℝ) := by
  by_cases hge : L ≤ b
  · simp only [blockCutoff1D, ite_eq_left hge, sub_self, abs_zero]
    positivity
  · obtain ⟨_, _, hb, hLb⟩ := block_quarter_bounds hq hqb hbL (by omega)
    simp only [blockCutoff1D, ite_eq_right hge]
    have heq : (x + 1) - a = (x - a) + 1 := by abel
    obtain ⟨h1, h2⟩ := rampIndex_add_one hb hLb (x - a)
    rw [heq]
    exact trigRamp_step_diff hq h2 h1

lemma blockCutoff1D_rel (hq : 0 < q) (hqb : q ∣ b) (hbL : b ∣ L) (a x y : ZMod L)
    (hadj : y = x + 1 ∨ x = y + 1) (hx : x ∉ face1D L q b a) :
    blockCutoff1D L q b a y ≤ 2 * blockCutoff1D L q b a x := by
  by_cases hge : L ≤ b
  · simp only [blockCutoff1D, ite_eq_left hge]
    norm_num
  · obtain ⟨_, _, hb, hLb⟩ := block_quarter_bounds hq hqb hbL (by omega)
    simp only [blockCutoff1D, ite_eq_right hge]
    simp only [face1D, ite_eq_right hge] at hx
    have hsx_le : rampIndex L b (q / 4) (x - a) ≤ 2 * (q / 4) + 1 :=
      rampIndex_le hb hLb (x - a)
    have hsy_le : rampIndex L b (q / 4) (y - a) ≤ 2 * (q / 4) + 1 :=
      rampIndex_le hb hLb (y - a)
    have hstep : rampIndex L b (q / 4) (y - a) ≤ rampIndex L b (q / 4) (x - a) + 1 := by
      rcases hadj with rfl | rfl
      · have heq : (x + 1) - a = (x - a) + 1 := by abel
        rw [heq]
        exact (rampIndex_add_one hb hLb (x - a)).2
      · have heq : (y + 1) - a = (y - a) + 1 := by abel
        rw [heq]
        exact (rampIndex_add_one hb hLb (y - a)).1
    by_cases hsx : 1 ≤ rampIndex L b (q / 4) (x - a)
    · exact trigRamp_le_two_mul hsx hsx_le hsy_le hstep
    · have hsx0 : rampIndex L b (q / 4) (x - a) = 0 := by omega
      have hsy0 : rampIndex L b (q / 4) (y - a) = 0 := by
        by_contra hne
        obtain ⟨hf1, hf2⟩ := rampIndex_face_step hb hLb hsx0
        apply hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with hy | hx_eq
        · right
          have heq : y - a = (x - a) + 1 := by rw [hy]; abel
          have := hf1 (by rwa [← heq])
          calc x = a + (x - a) := by abel
          _ = a - ((q / 4 + 1 : ℕ) : ZMod L) := by rw [this, sub_eq_add_neg]
        · left
          have heq : y - a = (x - a) - 1 := by rw [hx_eq]; abel
          have := hf2 (by rwa [← heq])
          calc x = a + (x - a) := by abel
          _ = a + ((b + q / 4 : ℕ) : ZMod L) := by rw [this]
      rw [hsx0, hsy0, trigRamp_zero, mul_zero]

/-- Squaring a 1D block cutoff recovers the sum of squared base cube cutoffs inside it. -/
lemma blockCutoff1D_sq_eq_sum (hq : 0 < q) (h2q : 2 * q ≤ L) (hqb : q ∣ b) (hbL : b ∣ L)
    {a : ZMod L} (ha : a ∈ corners1D L b) (x : ZMod L) :
    blockCutoff1D L q b a x ^ 2 =
      ∑ c ∈ (corners1D L q).filter (fun c => (c - a).val < b), cutoff1D L q c x ^ 2 := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hbL
    exact NeZero.ne L hbL
  by_cases hge : L ≤ b
  · have hb_eq : b = L := Nat.le_antisymm (Nat.le_of_dvd (NeZero.pos L) hbL) hge
    subst hb_eq
    simp only [blockCutoff1D, ite_eq_left le_rfl, one_pow]
    have hfilt : (corners1D b q).filter (fun c => (c - a).val < b) = corners1D b q :=
      Finset.filter_eq_self.mpr fun c _ => (c - a).val_lt
    rw [hfilt, cutoff1D_partition hq hqb h2q x]
  · obtain ⟨h2b, hqb_le, hb_q, hLb⟩ := block_quarter_bounds hq hqb hbL (by omega)
    have hL : q ∣ L := hqb.trans hbL
    have ha_dvd_q : q ∣ a.val := hqb.trans (Finset.mem_filter.mp ha).2
    simp only [blockCutoff1D, ite_eq_right hge]
    -- Helper: for any `c ∈ corners1D L q`, `(c - a).val` is a multiple of `q`
    have hc_step : ∀ c ∈ corners1D L q,
        ((c - a).val < b → (c - a).val + q ≤ b) ∧
        (c ≠ a → q ≤ (c - a).val ∧ (c - a).val ≤ L - q) := by
      intro c hc
      have hdvd : q ∣ (c - a).val :=
        divides_difference hL (Finset.mem_filter.mp hc).2 ha_dvd_q
      refine ⟨fun hlt => ?_, fun hne =>
        dvd_val_bounds hL hdvd (fun hz => hne (sub_eq_zero.mp hz))⟩
      obtain ⟨k1, hk1⟩ := hdvd
      obtain ⟨k2, hk2⟩ := hqb
      have hlt' : q * k1 < q * k2 := by rw [← hk1, ← hk2]; exact hlt
      have hle' : k1 + 1 ≤ k2 := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt')
      calc (c - a).val + q = q * k1 + q := by rw [hk1]
      _ = q * (k1 + 1) := by ring
      _ ≤ q * k2 := Nat.mul_le_mul_left q hle'
      _ = b := hk2.symm
    -- Helper: compute `(x - c).val` from `(x - a).val` and `(c - a).val`
    have hxc_val : ∀ c : ZMod L,
        ((c - a).val ≤ (x - a).val → (x - c).val = (x - a).val - (c - a).val) ∧
        ((x - a).val < (c - a).val → (x - c).val = L + (x - a).val - (c - a).val) := by
      intro c
      have hdiff : x - c = (x - a) - (c - a) := by abel
      refine ⟨fun hle => by rw [hdiff, ZMod.val_sub hle], fun hlt => ?_⟩
      have hca_ne : c - a ≠ 0 := by
        intro hz; rw [hz, ZMod.val_zero] at hlt; omega
      let _ : NeZero (c - a) := ⟨hca_ne⟩
      have hneg : (-(c - a)).val = L - (c - a).val := ZMod.val_neg_of_ne_zero (c - a)
      have := (c - a).val_lt
      rw [hdiff, sub_eq_add_neg, ZMod.val_add_of_lt (by rw [hneg]; omega), hneg]
      omega
    have ha_in : a ∈ (corners1D L q).filter (fun c => (c - a).val < b) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_dvd_q⟩,
          by rw [sub_self, ZMod.val_zero]; exact hb_pos⟩
    have hxa_lt : (x - a).val < L := (x - a).val_lt
    -- 4 clean cases on `(x - a).val`:
    by_cases hleft_face : (x - a).val < q / 4 ∨ L - q / 4 ≤ (x - a).val
    · -- Case 1: Left face of `B` (`(x - a).val < r` or `L - r ≤ (x - a).val`): only `c = a` contributes
      rw [Finset.sum_eq_single a]
      · unfold cutoff1D
        have hidx : rampIndex L b (q / 4) (x - a) = rampIndex L q (q / 4) (x - a) := by
          unfold rampIndex; dsimp only; split_ifs <;> omega
        rw [hidx]
      · intro c hc hne
        obtain ⟨hc_mem, hc_lt⟩ := Finset.mem_filter.mp hc
        have h1 := (hc_step c hc_mem).1 hc_lt
        have h2 := ((hc_step c hc_mem).2 hne).1
        obtain ⟨hsub1, hsub2⟩ := hxc_val c
        have hidx0 : rampIndex L q (q / 4) (x - c) = 0 := by
          rcases hleft_face with hlo | hhi
          · have hval := hsub2 (by omega)
            unfold rampIndex; dsimp only; rw [hval]; split_ifs <;> omega
          · have hval := hsub1 (by omega)
            unfold rampIndex; dsimp only; rw [hval]; split_ifs <;> omega
        unfold cutoff1D
        rw [hidx0, trigRamp_zero, sq, mul_zero]
      · intro hnot; exact (hnot ha_in).elim
    · by_cases hplat : (x - a).val < b - q / 4
      · -- Case 2: Interior plateau of `B` (`r ≤ (x - a).val < b - r`): all nonzero corners lie in `B`
        have hidx_top : rampIndex L b (q / 4) (x - a) = 2 * (q / 4) + 1 := by
          unfold rampIndex; dsimp only; split_ifs <;> omega
        rw [hidx_top, trigRamp_top, one_pow, ← cutoff1D_partition hq hL h2q x]
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro c hc hnot
        have hc_ge : b ≤ (c - a).val := by
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr ⟨hc, by omega⟩)
        have hne : c ≠ a := by
          intro rfl; rw [sub_self, ZMod.val_zero] at hc_ge; omega
        have hhi := ((hc_step c hc).2 hne).2
        have hval := (hxc_val c).2 (by omega)
        have hidx0 : rampIndex L q (q / 4) (x - c) = 0 := by
          unfold rampIndex; dsimp only; rw [hval]; split_ifs <;> omega
        unfold cutoff1D
        rw [hidx0, trigRamp_zero, sq, mul_zero]
      · by_cases hright_face : (x - a).val < b + q / 4
        · -- Case 3: Right face of `B` (`b - r ≤ (x - a).val < b + r`): only `c = a + (b - q)` contributes
          let clast := a + ((b - q : ℕ) : ZMod L)
          have hbq_val : ((b - q : ℕ) : ZMod L).val = b - q := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hclast_diff : clast - a = ((b - q : ℕ) : ZMod L) := add_sub_cancel_left a _
          have hclast_mem : clast ∈ (corners1D L q).filter (fun c => (c - a).val < b) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have heq : clast = a - (-((b - q : ℕ) : ZMod L)) := by unfold clast; abel
              by_cases hbq0 : ((b - q : ℕ) : ZMod L) = 0
              · unfold clast; rw [hbq0, add_zero]; exact ha_dvd_q
              · let _ : NeZero ((b - q : ℕ) : ZMod L) := ⟨hbq0⟩
                rw [heq]
                exact divides_difference hL ha_dvd_q (by
                  rw [ZMod.val_neg_of_ne_zero, hbq_val]
                  exact Nat.dvd_sub hL (Nat.dvd_sub hqb (dvd_refl q)))
            · rw [hclast_diff, hbq_val]; omega
          rw [Finset.sum_eq_single clast]
          · unfold cutoff1D
            have hval := (hxc_val clast).1 (by rw [hclast_diff, hbq_val]; omega)
            rw [hclast_diff, hbq_val] at hval
            have hidx : rampIndex L b (q / 4) (x - a) = rampIndex L q (q / 4) (x - clast) := by
              unfold rampIndex; dsimp only; rw [hval]; split_ifs <;> omega
            rw [hidx]
          · intro c hc hne
            obtain ⟨hc_mem, hc_lt⟩ := Finset.mem_filter.mp hc
            have h1 := (hc_step c hc_mem).1 hc_lt
            have hne_bq : (c - a).val ≠ b - q := by
              intro heq
              apply hne
              have hca : c - a = ((b - q : ℕ) : ZMod L) := by
                rw [← heq, ZMod.natCast_zmod_val]
              calc c = a + (c - a) := by abel
              _ = clast := by rw [hca]
            have h2q_step : (c - a).val + 2 * q ≤ b := by
              have hdvd : q ∣ (c - a).val :=
                divides_difference hL (Finset.mem_filter.mp hc_mem).2 ha_dvd_q
              obtain ⟨k1, hk1⟩ := hdvd
              obtain ⟨k2, hk2⟩ := hqb
              have hlt' : q * k1 < q * k2 := by rw [← hk1, ← hk2]; exact hc_lt
              have hle' : k1 + 1 ≤ k2 := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt')
              have hne' : k1 + 1 ≠ k2 := by
                intro heq
                apply hne_bq
                have : q * k1 + q = b := by
                  calc q * k1 + q = q * (k1 + 1) := by ring
                  _ = q * k2 := by rw [heq]
                  _ = b := hk2.symm
                omega
              have hle2 : k1 + 2 ≤ k2 := by omega
              calc (c - a).val + 2 * q = q * (k1 + 2) := by rw [hk1]; ring
              _ ≤ q * k2 := Nat.mul_le_mul_left q hle2
              _ = b := hk2.symm
            have hval := (hxc_val c).1 (by omega)
            have hidx0 : rampIndex L q (q / 4) (x - c) = 0 := by
              unfold rampIndex; dsimp only; rw [hval]; split_ifs <;> omega
            unfold cutoff1D
            rw [hidx0, trigRamp_zero, sq, mul_zero]
          · intro hnot; exact (hnot hclast_mem).elim
        · -- Case 4: Exterior zero zone of `B` (`b + r ≤ (x - a).val < L - r`): all `c ∈ B` give `0`
          have hidx0_b : rampIndex L b (q / 4) (x - a) = 0 := by
            unfold rampIndex; dsimp only; split_ifs <;> omega
          rw [hidx0_b, trigRamp_zero, sq, mul_zero]
          refine (Finset.sum_eq_zero fun c hc => ?_).symm
          obtain ⟨hc_mem, hc_lt⟩ := Finset.mem_filter.mp hc
          have h1 := (hc_step c hc_mem).1 hc_lt
          have hval := (hxc_val c).1 (by omega)
          have hidx0 : rampIndex L q (q / 4) (x - c) = 0 := by
            unfold rampIndex; dsimp only; rw [hval]; split_ifs <;> omega
          unfold cutoff1D
          rw [hidx0, trigRamp_zero, sq, mul_zero]

lemma blockCutoff1D_partition (hq : 0 < q) (h2q : 2 * q ≤ L) (hqb : q ∣ b) (hbL : b ∣ L)
    (x : ZMod L) :
    ∑ a ∈ corners1D L b, blockCutoff1D L q b a x ^ 2 = 1 := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hbL
    exact NeZero.ne L hbL
  have hL : q ∣ L := hqb.trans hbL
  calc ∑ a ∈ corners1D L b, blockCutoff1D L q b a x ^ 2
      = ∑ a ∈ corners1D L b,
          ∑ c ∈ (corners1D L q).filter (fun c => (c - a).val < b), cutoff1D L q c x ^ 2 :=
        Finset.sum_congr rfl fun a ha => blockCutoff1D_sq_eq_sum hq h2q hqb hbL ha x
    _ = ∑ c ∈ (corners1D L b).biUnion
          (fun a => (corners1D L q).filter (fun c => (c - a).val < b)), cutoff1D L q c x ^ 2 := by
        rw [Finset.sum_biUnion]
        intro a₁ ha₁ a₂ ha₂ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro c hc₁ hc₂
        have hd₁ : (c - a₁).val < b := (Finset.mem_filter.mp hc₁).2
        have hd₂ : (c - a₂).val < b := (Finset.mem_filter.mp hc₂).2
        have ha₁_dvd : b ∣ a₁.val := (Finset.mem_filter.mp ha₁).2
        have ha₂_dvd : b ∣ a₂.val := (Finset.mem_filter.mp ha₂).2
        rcases le_total (c - a₂).val (c - a₁).val with hle | hle
        · have hdiff_eq : a₂ - a₁ = (c - a₁) - (c - a₂) := by abel
          have hval : (a₂ - a₁).val = (c - a₁).val - (c - a₂).val := by
            rw [hdiff_eq, ZMod.val_sub hle]
          have hdvd : b ∣ (a₂ - a₁).val := divides_difference hbL ha₂_dvd ha₁_dvd
          have hlt_b : (a₂ - a₁).val < b := by omega
          have hz : (a₂ - a₁).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_b
          exact hne (zmod_eq_of_val_sub_zero hz).symm
        · have hdiff_eq : a₁ - a₂ = (c - a₂) - (c - a₁) := by abel
          have hval : (a₁ - a₂).val = (c - a₂).val - (c - a₁).val := by
            rw [hdiff_eq, ZMod.val_sub hle]
          have hdvd : b ∣ (a₁ - a₂).val := divides_difference hbL ha₁_dvd ha₂_dvd
          have hlt_b : (a₁ - a₂).val < b := by omega
          have hz : (a₁ - a₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_b
          exact hne (zmod_eq_of_val_sub_zero hz)
    _ = ∑ c ∈ corners1D L q, cutoff1D L q c x ^ 2 := by
        congr 1
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hc, _⟩; exact hc
        · intro hc
          obtain ⟨ha_mem, _, hlt⟩ := baseCorner1D_mem (L := L) hb_pos c
          exact ⟨baseCorner1D b c, ha_mem, hc, hlt⟩
    _ = 1 := cutoff1D_partition hq hL h2q x

/-- Explicit sine and cosine symmetry across the 1D cube face `a - 1/2` on the transition layer. -/
lemma cutoff1D_face_cos (hq : 0 < q) (h2q : 2 * q ≤ L) (a : ZMod L) {k : ℕ} (hk : k < q / 4) :
    cutoff1D L q a (a + (k : ZMod L)) = trigRamp (q / 4) (q / 4 + 1 + k) ∧
      cutoff1D L q a (a - ((k + 1 : ℕ) : ZMod L)) = cosRamp (q / 4) (q / 4 + 1 + k) := by
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  have hk_val : (k : ZMod L).val = k := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hk1_val : ((k + 1 : ℕ) : ZMod L).val = k + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hk1_ne : ((k + 1 : ℕ) : ZMod L) ≠ 0 := by
    intro hz; rw [hz, ZMod.val_zero] at hk1_val; omega
  let _ : NeZero ((k + 1 : ℕ) : ZMod L) := ⟨hk1_ne⟩
  have hneg_val : (-((k + 1 : ℕ) : ZMod L)).val = L - (k + 1) := by
    rw [ZMod.val_neg_of_ne_zero, hk1_val]
  constructor
  · unfold cutoff1D
    rw [add_sub_cancel_left]
    have hidx : rampIndex L q (q / 4) (k : ZMod L) = q / 4 + 1 + k := by
      unfold rampIndex; dsimp only; rw [hk_val, ite_eq_left hk]
    rw [hidx]
  · unfold cutoff1D
    have hsub : a - ((k + 1 : ℕ) : ZMod L) - a = -((k + 1 : ℕ) : ZMod L) := by abel
    rw [hsub]
    have hidx : rampIndex L q (q / 4) (-((k + 1 : ℕ) : ZMod L)) =
        2 * (q / 4) + 1 - (q / 4 + 1 + k) := by
      unfold rampIndex; dsimp only; rw [hneg_val]; split_ifs <;> omega
    rw [hidx, trigRamp_reflect (by omega)]

/-- Number of 1D sub-block corners of scale `b₁` inside a block `[a, a + b₂)`. -/
lemma card_subcorners1D {b₁ b₂ : ℕ} (hb₁₂ : b₁ ∣ b₂) (hb₂L : b₂ ∣ L)
    {a : ZMod L} (ha : a ∈ corners1D L b₂) :
    ((corners1D L b₁).filter (fun m => (m - a).val < b₂)).card = b₂ / b₁ := by
  have hb₂_pos : 0 < b₂ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hb₂L; exact NeZero.ne L hb₂L
  have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hb₁₂; omega
  have hb₁L : b₁ ∣ L := hb₁₂.trans hb₂L
  have hb₂_le_L : b₂ ≤ L := Nat.le_of_dvd (NeZero.pos L) hb₂L
  have ha_b₁ : b₁ ∣ a.val := hb₁₂.trans (Finset.mem_filter.mp ha).2
  have heq : (corners1D L b₁).filter (fun m => (m - a).val < b₂) =
      (Finset.range (b₂ / b₁)).image (fun k : ℕ => a + ((k * b₁ : ℕ) : ZMod L)) := by
    ext m
    simp only [Finset.mem_filter, corners1D, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hm_dvd, hm_lt⟩
      obtain ⟨k, hk⟩ := divides_difference hb₁L hm_dvd ha_b₁
      have hlt : b₁ * k < b₁ * (b₂ / b₁) := by
        rw [Nat.mul_div_cancel' hb₁₂, ← hk]; exact hm_lt
      refine ⟨k, Nat.lt_of_mul_lt_mul_left hlt, ?_⟩
      calc a + ((k * b₁ : ℕ) : ZMod L)
          = a + (((m - a).val : ℕ) : ZMod L) := by rw [mul_comm k b₁, ← hk]
        _ = m := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    · rintro ⟨k, hk, rfl⟩
      have hkb_lt_b₂ : k * b₁ < b₂ := by
        calc k * b₁ < (b₂ / b₁) * b₁ := Nat.mul_lt_mul_of_pos_right hk hb₁_pos
        _ = b₂ := Nat.div_mul_cancel hb₁₂
      have hkb_val : ((k * b₁ : ℕ) : ZMod L).val = k * b₁ := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hkb_lt_b₂.trans_le hb₂_le_L)]
      refine ⟨?_, by rw [add_sub_cancel_left, hkb_val]; exact hkb_lt_b₂⟩
      by_cases h0 : ((k * b₁ : ℕ) : ZMod L) = 0
      · rw [h0, add_zero]; exact ha_b₁
      · let _ : NeZero ((k * b₁ : ℕ) : ZMod L) := ⟨h0⟩
        have hsub : a + ((k * b₁ : ℕ) : ZMod L) = a - (-((k * b₁ : ℕ) : ZMod L)) := by abel
        rw [hsub]
        exact divides_difference hb₁L ha_b₁ (by
          rw [ZMod.val_neg_of_ne_zero, hkb_val]
          exact Nat.dvd_sub hb₁L (dvd_mul_left b₁ k))
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  dsimp only at h
  have heq_cast := add_left_cancel h
  have h1 : k₁ * b₁ < L :=
    (Nat.mul_lt_mul_of_pos_right hk₁ hb₁_pos).trans_le ((Nat.div_mul_cancel hb₁₂).le.trans hb₂_le_L)
  have h2 : k₂ * b₁ < L :=
    (Nat.mul_lt_mul_of_pos_right hk₂ hb₁_pos).trans_le ((Nat.div_mul_cancel hb₁₂).le.trans hb₂_le_L)
  have hv := congrArg ZMod.val heq_cast
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
  exact Nat.eq_of_mul_eq_mul_right hb₁_pos hv

/-- Hierarchical subdivision of squared 1D block cutoffs across any intermediate scale `b₁ ∣ b₂`. -/
lemma blockCutoff1D_sq_eq_sum_subblocks {b₁ b₂ : ℕ} (hq : 0 < q) (h2q : 2 * q ≤ L)
    (hqb₁ : q ∣ b₁) (hb₁₂ : b₁ ∣ b₂) (hb₂L : b₂ ∣ L)
    {a : ZMod L} (ha : a ∈ corners1D L b₂) (x : ZMod L) :
    blockCutoff1D L q b₂ a x ^ 2 =
      ∑ m ∈ (corners1D L b₁).filter (fun m => (m - a).val < b₂),
        blockCutoff1D L q b₁ m x ^ 2 := by
  have hb₂_pos : 0 < b₂ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hb₂L; exact NeZero.ne L hb₂L
  have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hb₁₂; omega
  have hb₁L : b₁ ∣ L := hb₁₂.trans hb₂L
  have hqb₂ : q ∣ b₂ := hqb₁.trans hb₁₂
  have hL : q ∣ L := hqb₂.trans hb₂L
  have hb₂_le_L : b₂ ≤ L := Nat.le_of_dvd (NeZero.pos L) hb₂L
  have ha_b₁ : b₁ ∣ a.val := hb₁₂.trans (Finset.mem_filter.mp ha).2
  rw [blockCutoff1D_sq_eq_sum hq h2q hqb₂ hb₂L ha x]
  calc ∑ c ∈ (corners1D L q).filter (fun c => (c - a).val < b₂), cutoff1D L q c x ^ 2
      = ∑ c ∈ ((corners1D L b₁).filter (fun m => (m - a).val < b₂)).biUnion
          (fun m => (corners1D L q).filter (fun c => (c - m).val < b₁)),
          cutoff1D L q c x ^ 2 := by
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hc_mem, hc_lt⟩
          obtain ⟨hm_mem, _, hcm_lt⟩ := baseCorner1D_mem (L := L) hb₁_pos c
          set m := baseCorner1D b₁ c
          refine ⟨m, ⟨hm_mem, ?_⟩, hc_mem, hcm_lt⟩
          -- Show `(m - a).val < b₂`: since `c - a = (c - m) + (m - a)` and `b₁ ∣ (m - a).val`
          have hm_diff_dvd : b₁ ∣ (m - a).val :=
            divides_difference hb₁L (Finset.mem_filter.mp hm_mem).2 ha_b₁
          obtain ⟨k, hk⟩ := hm_diff_dvd
          obtain ⟨t, ht⟩ := hb₁L
          have hkt : k < t := by
            have := (m - a).val_lt
            rw [hk, ht] at this
            exact Nat.lt_of_mul_lt_mul_left this
          have hsum_lt : (c - m).val + (m - a).val < L := by
            have h1 : b₁ * (k + 1) ≤ b₁ * t := Nat.mul_le_mul_left b₁ (Nat.succ_le_of_lt hkt)
            have h2 : b₁ * k + b₁ ≤ L := by rw [ht]; linarith
            omega
          have hca_eq : c - a = (c - m) + (m - a) := by abel
          have hca_val : (c - a).val = (c - m).val + (m - a).val := by
            rw [hca_eq, ZMod.val_add_of_lt hsum_lt]
          omega
        · rintro ⟨m, ⟨hm_mem, hm_lt⟩, hc_mem, hcm_lt⟩
          refine ⟨hc_mem, ?_⟩
          have hm_diff_dvd : b₁ ∣ (m - a).val :=
            divides_difference hb₁L (Finset.mem_filter.mp hm_mem).2 ha_b₁
          obtain ⟨k1, hk1⟩ := hm_diff_dvd
          obtain ⟨k2, hk2⟩ := hb₁₂
          have hlt' : b₁ * k1 < b₁ * k2 := by rw [← hk1, ← hk2]; exact hm_lt
          have hstep : (m - a).val + b₁ ≤ b₂ := by
            have : k1 + 1 ≤ k2 := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt')
            calc (m - a).val + b₁ = b₁ * (k1 + 1) := by rw [hk1]; ring
            _ ≤ b₁ * k2 := Nat.mul_le_mul_left b₁ this
            _ = b₂ := hk2.symm
          have hca_eq : c - a = (c - m) + (m - a) := by abel
          rw [hca_eq, ZMod.val_add_of_lt (by omega)]
          omega
    _ = ∑ m ∈ (corners1D L b₁).filter (fun m => (m - a).val < b₂),
          ∑ c ∈ (corners1D L q).filter (fun c => (c - m).val < b₁), cutoff1D L q c x ^ 2 := by
        rw [Finset.sum_biUnion]
        intro m₁ hm₁ m₂ hm₂ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro c hc₁ hc₂
        have hd₁ : (c - m₁).val < b₁ := (Finset.mem_filter.mp hc₁).2
        have hd₂ : (c - m₂).val < b₁ := (Finset.mem_filter.mp hc₂).2
        have hm₁_dvd : b₁ ∣ m₁.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).2
        have hm₂_dvd : b₁ ∣ m₂.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).2
        rcases le_total (c - m₂).val (c - m₁).val with hle | hle
        · have hdiff_eq : m₂ - m₁ = (c - m₁) - (c - m₂) := by abel
          have hval : (m₂ - m₁).val = (c - m₁).val - (c - m₂).val := by
            rw [hdiff_eq, ZMod.val_sub hle]
          have hdvd : b₁ ∣ (m₂ - m₁).val := divides_difference hb₁L hm₂_dvd hm₁_dvd
          have hz : (m₂ - m₁).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact hne (zmod_eq_of_val_sub_zero hz).symm
        · have hdiff_eq : m₁ - m₂ = (c - m₂) - (c - m₁) := by abel
          have hval : (m₁ - m₂).val = (c - m₂).val - (c - m₁).val := by
            rw [hdiff_eq, ZMod.val_sub hle]
          have hdvd : b₁ ∣ (m₁ - m₂).val := divides_difference hb₁L hm₁_dvd hm₂_dvd
          have hz : (m₁ - m₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact hne (zmod_eq_of_val_sub_zero hz)
    _ = ∑ m ∈ (corners1D L b₁).filter (fun m => (m - a).val < b₂),
          blockCutoff1D L q b₁ m x ^ 2 :=
        Finset.sum_congr rfl fun m hm =>
          (blockCutoff1D_sq_eq_sum hq h2q hqb₁ hb₁L (Finset.mem_filter.mp hm).1 x).symm

/-- Every site in the 1D support or outer face shell of `[a, a + q)` (with `4 ≤ q`)
belongs to `[c, c + q)` for a 1D corner `c` within periodic distance `q` of `a`. -/
lemma baseCorner1D_dist_le (hq4 : 4 ≤ q) (hL : q ∣ L) (h2q : 2 * q ≤ L)
    {a : ZMod L} (ha : a ∈ corners1D L q) {x : ZMod L}
    (hx : rampIndex L q (q / 4) (x - a) ≠ 0 ∨ x ∈ face1D L q q a) :
    torusDist1D (baseCorner1D q x) a ≤ q := by
  have hq : 0 < q := by omega
  obtain ⟨hb, hLb⟩ := quarter_bounds hq h2q
  have hx_range : (x - a).val < 2 * q ∨ L - q ≤ (x - a).val := by
    rcases hx with hramp | hface
    · have hc := (rampIndex_ne_zero_iff hb hLb (x - a)).mp hramp
      omega
    · simp only [face1D, ite_eq_right (show ¬ L ≤ q by omega),
        Finset.mem_insert, Finset.mem_singleton] at hface
      rcases hface with heq1 | heq2
      · left
        have h1 : x - a = ((q + q / 4 : ℕ) : ZMod L) := by rw [heq1]; abel
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        have h1 : x - a = -((q / 4 + 1 : ℕ) : ZMod L) := by rw [heq2]; abel
        have hr1_val : ((q / 4 + 1 : ℕ) : ZMod L).val = q / 4 + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hr1_ne : ((q / 4 + 1 : ℕ) : ZMod L) ≠ 0 := by
          intro hz; rw [hz, ZMod.val_zero] at hr1_val; omega
        let _ : NeZero ((q / 4 + 1 : ℕ) : ZMod L) := ⟨hr1_ne⟩
        rw [h1, ZMod.val_neg_of_ne_zero, hr1_val]
        omega
  obtain ⟨hc_mem, _, hxc_lt⟩ := baseCorner1D_mem (L := L) hq x
  set c := baseCorner1D q x
  have hdvd : q ∣ (c - a).val :=
    divides_difference hL (Finset.mem_filter.mp hc_mem).2 (Finset.mem_filter.mp ha).2
  unfold torusDist1D
  by_contra hgt
  have hgt1 : q < (c - a).val := by omega
  have hgt2 : (c - a).val < L - q := by omega
  have hne0 : c - a ≠ 0 := by
    intro hz; rw [hz, ZMod.val_zero] at hgt1; omega
  have hlo2 : 2 * q ≤ (c - a).val := dvd_val_two_mul_le hdvd hne0 (by omega)
  have hhi2 : (c - a).val ≤ L - 2 * q := dvd_val_le_sub_two_mul hq hL hdvd (by omega)
  have heq : x - a = (x - c) + (c - a) := by abel
  have hxa_val : (x - a).val = (x - c).val + (c - a).val := by
    rw [heq, ZMod.val_add_of_lt (by omega)]
  omega

end OneDimGrid
end WeakExchange
