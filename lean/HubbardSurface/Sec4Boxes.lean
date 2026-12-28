-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.Tensor.JoinTJ
public import HubbardPlane.Main.Strong
public import HubbardTexture.Main.Strong
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 4: Holes in an Open Box (`eq:AQ`, Hook E2, Lemma 4.1, and Proposition 4.2)

Proves:
- `box_exchange_bounds` (`eq:AQ`): open-box undoped exchange bounds up to boundary `O(q^{d-1})`.
- `exchange_excision_two_sided` (Hook E2): two-sided undoped exchange excision estimate for
  pairwise disjoint boxes on an even torus.
- `lemma_4_1_state` & `lemma_4_1` (`lem:insert`): inserting `m` disjoint translates of an open box
  with `n` holes into an even torus, both at the density-operator level and for ground energies.
- `proposition_4_2_of_few` (`prop:box`): volume-plus-surface lower bound for `n` holes in a box of
  side scale `M R`, parameterized by Proposition 3.1 (`hprop31`).
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec4

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.ExDensity HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace ENNReal

/-! ### Bipartiteness and identification of `latUndopedMax` with `regMax` -/

lemma latSubGraph_bipartite {d : ℕ} (S : Finset (Fin d → ℤ)) : Bipartite (latSubGraph S) := by
  let parity : (Fin d → ℤ) → Bool := fun x => decide ((∑ j : Fin d, x j) % 2 = 0)
  refine ⟨fun x => parity x.1, ?_⟩
  rintro x y ⟨j, hj | hj⟩
  · have hsum : ∑ k : Fin d, y.1 k = (∑ k : Fin d, x.1 k) + 1 := by
      rw [hj]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j (fun k _ hk => Pi.single_eq_of_ne hk 1) (by simp),
        Pi.single_eq_same]
    dsimp only [parity]
    rw [hsum]
    intro heq
    have hiff : ((∑ k : Fin d, x.1 k) % 2 = 0) ↔ (((∑ k : Fin d, x.1 k) + 1) % 2 = 0) := by
      simpa using of_decide_eq_true (beq_iff_eq.mpr heq)
    omega
  · have hsum : ∑ k : Fin d, x.1 k = (∑ k : Fin d, y.1 k) + 1 := by
      rw [hj]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j (fun k _ hk => Pi.single_eq_of_ne hk 1) (by simp),
        Pi.single_eq_same]
    dsimp only [parity]
    rw [hsum]
    intro heq
    have hiff : (((∑ k : Fin d, y.1 k) + 1) % 2 = 0) ↔ ((∑ k : Fin d, y.1 k) % 2 = 0) := by
      simpa using of_decide_eq_true (beq_iff_eq.mpr heq)
    omega

lemma latUndopedMax_eq_regMax {d : ℕ} (S : Finset (Fin d → ℤ)) :
    latUndopedMax S = regMax S := by
  unfold latUndopedMax
  rw [undopedMax_eq (latSubGraph S) (latSubGraph_bipartite S)]
  exact exMax_congr (Equiv.refl ↥S) fun _ _ => Iff.rfl

lemma box_sites_eq_latBox {d : ℕ} (Q : Box d) : Q.sites = latBox Q.lo Q.side := rfl

lemma latBoundaryCard_eq_latBoundary {d : ℕ} (S : Finset (Fin d → ℤ)) :
    latBoundaryCard S = latBoundary S := rfl

lemma box_card_le_pow {d q : ℕ} (Q : Box d) (hQ : ∀ j, Q.side j ≤ 2 * q) :
    Q.sites.card ≤ (2 * q) ^ d := by
  rw [box_sites_eq_latBox, card_latBox]
  calc ∏ j : Fin d, Q.side j
      ≤ ∏ _j : Fin d, (2 * q) := Finset.prod_le_prod fun j _ => hQ j
    _ = (2 * q) ^ d := by simp

lemma box_boundary_le_pow (d : Dim) {q : ℕ} (hq : 1 ≤ q) (Q : Box d.toNat)
    (hQ : ∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) :
    (latBoundaryCard Q.sites : ℝ) ≤
      (2 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat) * (q : ℝ) ^ (d.toNat - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbdry := latBoundary_box_le Q.lo (l := q) fun j => (hQ j).1
  rw [← box_sites_eq_latBox, ← latBoundaryCard_eq_latBoundary] at hbdry
  have hcard : (Q.sites.card : ℝ) ≤ (2 : ℝ) ^ d.toNat * (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
    have hnat : (Q.sites.card : ℝ) ≤ ((2 * q : ℕ) : ℝ) ^ d.toNat := by
      exact_mod_cast box_card_le_pow Q fun j => (hQ j).2
    have hsplit : ((2 * q : ℕ) : ℝ) ^ d.toNat =
        (2 : ℝ) ^ d.toNat * (q : ℝ) * (q : ℝ) ^ (d.toNat - 1) := by
      push_cast
      rw [mul_pow]
      cases d <;> simp [Dim.toNat, pow_succ] <;> ring
    exact hnat.trans_eq hsplit
  rw [← mul_le_mul_iff_right₀ hq_pos]
  calc (q : ℝ) * (latBoundaryCard Q.sites : ℝ)
      ≤ 2 * (d.toNat : ℝ) * (Q.sites.card : ℝ) := hbdry
    _ ≤ 2 * (d.toNat : ℝ) * ((2 : ℝ) ^ d.toNat * (q : ℝ) * (q : ℝ) ^ (d.toNat - 1)) := by gcongr
    _ = (q : ℝ) * ((2 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat) * (q : ℝ) ^ (d.toNat - 1)) := by ring

/-- **Equation (4.1) (`eq:AQ`):** Open-box undoped exchange bounds for boxes with sides in `[q, 2q]`. -/
theorem box_exchange_bounds (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) (Q : Box d.toNat),
        1 ≤ q → (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
        latUndopedMax Q.sites ≤ exchangeDensity d.toNat * (Q.sites.card : ℝ) ∧
        exchangeDensity d.toNat * (Q.sites.card : ℝ) ≤
          latUndopedMax Q.sites + C * (q : ℝ) ^ (d.toNat - 1) := by
  refine ⟨4 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat, by cases d <;> norm_num [Dim.toNat], ?_⟩
  intro q Q hq hQ
  rw [latUndopedMax_eq_regMax, Sec1.exchangeDensity_eq_boxDensity d, box_sites_eq_latBox]
  refine ⟨regMax_box_le Q.lo Q.side_pos, ?_⟩
  have h1 := boxDensity_mul_le Q.lo Q.side_pos
  have h2 := box_boundary_le_pow d hq Q hQ
  rw [box_sites_eq_latBox, latBoundaryCard_eq_latBoundary] at h2
  linarith

/-! ### Isometric graph embedding of open boxes of side `< L` into the torus -/

lemma mem_box_sites_iff {d : ℕ} {Q : Box d} {x : Fin d → ℤ} :
    x ∈ Q.sites ↔ ∀ j : Fin d, Q.lo j ≤ x j ∧ x j < Q.lo j + (Q.side j : ℤ) := by
  simp [Box.sites, Fintype.mem_piFinset, Finset.mem_Ico]

lemma int_eq_zero_of_dvd_of_abs_lt {L : ℕ} {z : ℤ} (hdvd : (L : ℤ) ∣ z)
    (hlo : -(L : ℤ) < z) (hhi : z < (L : ℤ)) : z = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hL : (0 : ℤ) < (L : ℤ) := by omega
  have hk1 : -1 < k := by nlinarith
  have hk2 : k < 1 := by nlinarith
  have hk0 : k = 0 := by omega
  simp [hk0]

lemma box_toTorus_injOn {d L : ℕ} (Q : Box d) (hside : ∀ j, Q.side j < L) :
    Set.InjOn (toTorus L) (Q.sites : Set (Fin d → ℤ)) := by
  intro x hx y hy hxy
  have hx' := mem_box_sites_iff.mp hx
  have hy' := mem_box_sites_iff.mp hy
  funext j
  have hj : ((x j - y j : ℤ) : ZMod L) = 0 := by
    have h1 := congrFun hxy j
    dsimp only [toTorus] at h1
    push_cast
    exact sub_eq_zero.mpr h1
  have hdvd : (L : ℤ) ∣ (x j - y j) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj
  have hs := hside j
  have hdiff : x j - y j = 0 :=
    int_eq_zero_of_dvd_of_abs_lt hdvd (by linarith [(hx' j).1, (hy' j).2])
      (by linarith [(hx' j).2, (hy' j).1])
  linarith

lemma toTorus_add {d L : ℕ} (x y : Fin d → ℤ) :
    toTorus L (x + y) = toTorus L x + toTorus L y := by
  funext j; simp [toTorus]

lemma toTorus_sub {d L : ℕ} (x y : Fin d → ℤ) :
    toTorus L (x - y) = toTorus L x - toTorus L y := by
  funext j; simp [toTorus]

lemma toTorus_single_one {d L : ℕ} (j : Fin d) :
    toTorus L (Pi.single j (1 : ℤ)) = Pi.single j (1 : ZMod L) := by
  funext k
  unfold toTorus
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma box_toTorus_adj_iff {d L : ℕ} (Q : Box d) (_hL3 : 3 ≤ L) (hside : ∀ j, Q.side j < L)
    (x y : ↥Q.sites) :
    (latSubGraph Q.sites).Adj x y ↔ (torusGraph d L).Adj (toTorus L x.1) (toTorus L y.1) := by
  have hinj := box_toTorus_injOn Q hside
  constructor
  · intro hadj
    have hne : toTorus L x.1 ≠ toTorus L y.1 := fun h =>
      (latSubGraph Q.sites).ne_of_adj hadj (Subtype.ext (hinj x.2 y.2 h))
    refine ⟨hne, ?_⟩
    rcases hadj with ⟨j, hj | hj⟩
    · exact ⟨j, Or.inl (by rw [hj, toTorus_add, toTorus_single_one])⟩
    · exact ⟨j, Or.inr (by rw [hj, toTorus_add, toTorus_single_one])⟩
  · rintro ⟨_, j, hj | hj⟩
    · refine ⟨j, Or.inl ?_⟩
      funext k
      have hxk := mem_box_sites_iff.mp x.2 k
      have hyk := mem_box_sites_iff.mp y.2 k
      have hsk := hside k
      have hjk := congrFun hj k
      dsimp only [toTorus, Pi.add_apply] at hjk ⊢
      by_cases hkj : k = j
      · subst hkj
        simp only [Pi.single_eq_same] at hjk ⊢
        have hdvd : (L : ℤ) ∣ (y.1 k - x.1 k - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          linear_combination hjk
        have hz := int_eq_zero_of_dvd_of_abs_lt hdvd
          (by omega) (by omega)
        omega
      · simp only [Pi.single_eq_of_ne hkj, add_zero] at hjk ⊢
        have hdvd : (L : ℤ) ∣ (y.1 k - x.1 k) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr hjk
        have hz := int_eq_zero_of_dvd_of_abs_lt hdvd (by omega) (by omega)
        omega
    · refine ⟨j, Or.inr ?_⟩
      funext k
      have hxk := mem_box_sites_iff.mp x.2 k
      have hyk := mem_box_sites_iff.mp y.2 k
      have hsk := hside k
      have hjk := congrFun hj k
      dsimp only [toTorus, Pi.add_apply] at hjk ⊢
      by_cases hkj : k = j
      · subst hkj
        simp only [Pi.single_eq_same] at hjk ⊢
        have hdvd : (L : ℤ) ∣ (x.1 k - y.1 k - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          linear_combination hjk
        have hz := int_eq_zero_of_dvd_of_abs_lt hdvd (by omega) (by omega)
        omega
      · simp only [Pi.single_eq_of_ne hkj, add_zero] at hjk ⊢
        have hdvd : (L : ℤ) ∣ (x.1 k - y.1 k) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr hjk
        have hz := int_eq_zero_of_dvd_of_abs_lt hdvd (by omega) (by omega)
        omega

/-! ### Hook E2: Two-sided undoped exchange excision estimate on an even torus -/

private def boxImgEquiv {d L : ℕ} (Q : Box d) (hside : ∀ j, Q.side j < L)
    (W : Type*) (π : W → Site d L) (hπ_inj : Function.Injective π)
    (p : W → Prop) [DecidablePred p]
    (hp_to : ∀ u ∈ Q.sites, ∃ w : W, p w ∧ π w = toTorus L u)
    (hp_from : ∀ w : W, p w → π w ∈ toTorus L '' (Q.sites : Set (Fin d → ℤ))) :
    ↥Q.sites ≃ {w : W // p w} :=
  Equiv.ofBijective
    (fun u => ⟨Classical.choose (hp_to u.1 u.2), (Classical.choose_spec (hp_to u.1 u.2)).1⟩)
    ⟨fun u₁ u₂ h => by
      have h1 := (Classical.choose_spec (hp_to u₁.1 u₁.2)).2
      have h2 := (Classical.choose_spec (hp_to u₂.1 u₂.2)).2
      have heq : Classical.choose (hp_to u₁.1 u₁.2) = Classical.choose (hp_to u₂.1 u₂.2) :=
        congrArg Subtype.val h
      rw [heq, h2] at h1
      exact Subtype.ext (box_toTorus_injOn Q hside u₁.2 u₂.2 h1.symm),
     fun ⟨w, hw⟩ => by
      rcases hp_from w hw with ⟨u, hu, hπw⟩
      refine ⟨⟨u, hu⟩, Subtype.ext (hπ_inj ?_)⟩
      rw [(Classical.choose_spec (hp_to u hu)).2, hπw]⟩

private lemma box_cut_le_two_latBoundary {d L : ℕ} [NeZero L] (Q : Box d)
    (hside : ∀ j, Q.side j < L) (U : Finset (Site d L))
    (hsub : Q.sites.image (toTorus L) ⊆ U) :
    let G_U := subGraph (torusGraph d L) (fun x => x ∈ U)
    let p : {x : Site d L // x ∈ U} → Prop := fun x => x.1 ∈ Q.sites.image (toTorus L)
    (cutSize G_U p : ℝ) ≤ 2 * (latBoundary Q.sites : ℝ) := by
  intro G_U p
  have hcut_eq : (cutSize G_U p : ℝ) =
      2 * ∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
        if G_U.Adj x y ∧ p x ∧ ¬p y then (1 : ℝ) else 0 := by
    have h1 : (cutSize G_U p : ℝ) =
        ∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
          if G_U.Adj x y ∧ ¬(p x ↔ p y) then (1 : ℝ) else 0 := by
      unfold cutSize
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      simp
    have h2 : ∀ x y : {x // x ∈ U},
        (if G_U.Adj x y ∧ ¬(p x ↔ p y) then (1 : ℝ) else 0) =
          (if G_U.Adj x y ∧ p x ∧ ¬p y then 1 else 0) +
          (if G_U.Adj y x ∧ p y ∧ ¬p x then 1 else 0) := by
      intro x y
      by_cases hadj : G_U.Adj x y
      · have hadj' : G_U.Adj y x := hadj.symm
        by_cases hx : p x <;> by_cases hy : p y <;> simp [hadj, hadj', hx, hy]
      · have hadj' : ¬G_U.Adj y x := fun h => hadj h.symm
        simp [hadj, hadj']
    rw [h1]
    simp_rw [h2, Finset.sum_add_distrib]
    have hcomm : (∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
        if G_U.Adj y x ∧ p y ∧ ¬p x then (1 : ℝ) else 0) =
      ∑ x : {x // x ∈ U}, ∑ y : {x // x ∈ U},
        if G_U.Adj x y ∧ p x ∧ ¬p y then (1 : ℝ) else 0 := Finset.sum_comm
    rw [hcomm, two_mul]
  rw [hcut_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hp_to : ∀ u ∈ Q.sites, ∃ w : {x : Site d L // x ∈ U}, p w ∧ w.1 = toTorus L u :=
    fun u hu => ⟨⟨toTorus L u, hsub (Finset.mem_image_of_mem _ hu)⟩,
      Finset.mem_image_of_mem _ hu, rfl⟩
  let e := boxImgEquiv Q hside {x : Site d L // x ∈ U} Subtype.val Subtype.val_injective p hp_to
    (fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨u, hu, h⟩
      exact ⟨u, hu, h⟩)
  have he_val : ∀ u : ↥Q.sites, ((e u).1 : Site d L) = toTorus L u.1 := fun u =>
    (Classical.choose_spec (hp_to u.1 u.2)).2
  have hrow : ∀ x : {x // x ∈ U},
      (∑ y : {x // x ∈ U}, if G_U.Adj x y ∧ p x ∧ ¬p y then (1 : ℝ) else 0) =
        if p x then
          ∑ y : {x // x ∈ U}, if G_U.Adj x y ∧ ¬p y then (1 : ℝ) else 0
        else 0 := by
    intro x
    by_cases hx : p x <;> simp [hx]
  simp_rw [hrow]
  have hsum_sub :
      (∑ x : {x // x ∈ U}, if p x then
          ∑ y : {x // x ∈ U}, (if G_U.Adj x y ∧ ¬p y then (1 : ℝ) else 0) else 0) =
      ∑ w : {x : {x // x ∈ U} // p x},
        ∑ y : {x // x ∈ U}, if G_U.Adj w.1 y ∧ ¬p y then (1 : ℝ) else 0 := by
    symm
    refine Fintype.sum_of_injective (fun w : {x : {x // x ∈ U} // p x} => w.1)
      Subtype.val_injective _ _ (fun x hx => ite_eq_right fun h => hx ⟨⟨x, h⟩, rfl⟩)
      (fun w => (ite_eq_left w.2).symm)
  rw [hsum_sub, ← e.sum_comp, latBoundary_eq, ← Finset.sum_coe_sort Q.sites]
  refine Finset.sum_le_sum fun u _ => ?_
  refine sum_dir_le Subtype.val Subtype.val_injective _
    (fun j => toTorus L u.1 + Pi.single j 1)
    (fun j => toTorus L u.1 - Pi.single j 1)
    (fun j => u.1 + Pi.single j 1 ∉ Q.sites)
    (fun j => u.1 - Pi.single j 1 ∉ Q.sites) ?_
  rintro y ⟨⟨_, j, hj | hj⟩, hnotp⟩
  · rw [he_val u] at hj
    refine ⟨j, Or.inl ⟨hj, fun hmem => hnotp ?_⟩⟩
    change y.1 ∈ Q.sites.image (toTorus L)
    rw [hj, ← toTorus_single_one, ← toTorus_add]
    exact Finset.mem_image_of_mem _ hmem
  · rw [he_val u] at hj
    have hy : y.1 = toTorus L u.1 - Pi.single j 1 := by rw [hj, add_sub_cancel_right]
    refine ⟨j, Or.inr ⟨hy, fun hmem => hnotp ?_⟩⟩
    change y.1 ∈ Q.sites.image (toTorus L)
    rw [hy, ← toTorus_single_one, ← toTorus_sub]
    exact Finset.mem_image_of_mem _ hmem

/-- Excising a family `I` of pairwise disjoint boxes from `torusGraph`: two-sided `exMax` comparison. -/
lemma exMax_excise_finset {d L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    {m : ℕ} (Qs : Fin m → Box d) (hside : ∀ i j, (Qs i).side j < L)
    (hdisj : Pairwise fun i₁ i₂ =>
      Disjoint ((Qs i₁).sites.image (toTorus L)) ((Qs i₂).sites.image (toTorus L)))
    (I : Finset (Fin m)) :
    let V_I := I.biUnion fun i => (Qs i).sites.image (toTorus L)
    exMax (subGraph (torusGraph d L) (fun x => x ∉ V_I)) +
        ∑ i ∈ I, regMax (Qs i).sites ≤ exMax (torusGraph d L) ∧
      exMax (torusGraph d L) ≤
        exMax (subGraph (torusGraph d L) (fun x => x ∉ V_I)) +
          ∑ i ∈ I, regMax (Qs i).sites +
          2 * ∑ i ∈ I, (latBoundary (Qs i).sites : ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    dsimp only
    have heq : exMax (subGraph (torusGraph d L)
        (fun x => x ∉ (∅ : Finset (Fin m)).biUnion fun i => (Qs i).sites.image (toTorus L))) =
        exMax (torusGraph d L) :=
      exMax_congr
        { toFun := Subtype.val, invFun := fun x => ⟨x, by simp⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        fun _ _ => Iff.rfl
    rw [heq]
    simp
  | insert i₀ I hi₀ ih =>
    set img : Fin m → Finset (Site d L) := fun i => (Qs i).sites.image (toTorus L)
    set V_I : Finset (Site d L) := I.biUnion img
    set V_ins : Finset (Site d L) := (insert i₀ I).biUnion img
    have hV_ins : V_ins = img i₀ ∪ V_I := Finset.biUnion_insert
    have himg_sub : img i₀ ⊆ Finset.univ.filter (fun x : Site d L => x ∉ V_I) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨i, hi, hxi⟩
      have hne : i₀ ≠ i := fun h => hi₀ (h ▸ hi)
      exact Finset.disjoint_left.mp (hdisj hne) hx hxi
    let U_fin : Finset (Site d L) := Finset.univ.filter fun x => x ∉ V_I
    let G_I := subGraph (torusGraph d L) (fun x => x ∉ V_I)
    let G_U := subGraph (torusGraph d L) (fun x => x ∈ U_fin)
    have hGI_eq : exMax G_I = exMax G_U :=
      exMax_congr
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        fun _ _ => Iff.rfl
    let p : {x : Site d L // x ∈ U_fin} → Prop := fun x => x.1 ∈ img i₀
    have hlo_step := exMax_sub_add_le G_U p
    have hhi_step := exMax_le_sub_add G_U p
    have hcut := box_cut_le_two_latBoundary (Qs i₀) (hside i₀) U_fin himg_sub
    have hp_to : ∀ u ∈ (Qs i₀).sites, ∃ w : {x : Site d L // x ∈ U_fin}, p w ∧ w.1 = toTorus L u :=
      fun u hu => ⟨⟨toTorus L u, himg_sub (Finset.mem_image_of_mem _ hu)⟩,
        Finset.mem_image_of_mem _ hu, rfl⟩
    let e_box := boxImgEquiv (Qs i₀) (hside i₀) {x : Site d L // x ∈ U_fin}
      Subtype.val Subtype.val_injective p hp_to
      (fun w hw => by rcases Finset.mem_image.mp hw with ⟨u, hu, h⟩; exact ⟨u, hu, h⟩)
    have hp_eq : exMax (subGraph G_U p) = regMax (Qs i₀).sites := by
      symm
      refine exMax_congr e_box fun u₁ u₂ => ?_
      have hu1 : ((e_box u₁).1 : Site d L) = toTorus L u₁.1 :=
        (Classical.choose_spec (hp_to u₁.1 u₁.2)).2
      have hu2 : ((e_box u₂).1 : Site d L) = toTorus L u₂.1 :=
        (Classical.choose_spec (hp_to u₂.1 u₂.2)).2
      change (latSubGraph (Qs i₀).sites).Adj u₁ u₂ ↔
        (torusGraph d L).Adj ((e_box u₁).1 : Site d L) ((e_box u₂).1 : Site d L)
      rw [hu1, hu2]
      exact box_toTorus_adj_iff (Qs i₀) hL3 (hside i₀) u₁ u₂
    have hnp_eq : exMax (subGraph G_U (fun x => ¬p x)) =
        exMax (subGraph (torusGraph d L) (fun x => x ∉ V_ins)) := by
      refine exMax_congr
        { toFun := fun x => ⟨x.1.1, by
            rw [hV_ins, Finset.mem_union, not_or]
            exact ⟨x.2, (Finset.mem_filter.mp x.1.2).2⟩⟩
          invFun := fun y => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => by
                let yv : Site d L := y.1
                have hy : yv ∉ V_ins := y.2
                rw [hV_ins] at hy
                exact hy (Finset.mem_union_right _ h)⟩⟩,
            fun h => by
              let yv : Site d L := y.1
              have hy : yv ∉ V_ins := y.2
              rw [hV_ins] at hy
              exact hy (Finset.mem_union_left _ h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        fun _ _ => Iff.rfl
    rw [hp_eq, hnp_eq, ← hGI_eq] at hlo_step hhi_step
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    constructor <;> linarith [ih.1, ih.2]

/-- **Hook E2 (`exchange_excision_two_sided`):** Two-sided undoped exchange excision estimate for
pairwise disjoint boxes of side `< L` on an even torus. -/
theorem exchange_excision_two_sided (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (m : ℕ) (Qs : Fin m → Box d.toNat),
        IsEvenTorusSize L →
        (∀ i j, (Qs i).side j < L) →
        let img : Fin m → Finset (Site d.toNat L) := fun i => (Qs i).sites.image (toTorus L)
        let V : Finset (Site d.toNat L) := Finset.univ.biUnion img
        Pairwise (fun i₁ i₂ => Disjoint (img i₁) (img i₂)) →
        |undopedMax (torusGraph d.toNat L) -
            undopedMax ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∉ V}) -
            exchangeDensity d.toNat * (V.card : ℝ)| ≤
          C * ∑ i : Fin m, (latBoundaryCard (Qs i).sites : ℝ) := by
  refine ⟨2, by norm_num, ?_⟩
  intro L _ m Qs hL hside img V hdisj
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hbip_tor : Bipartite (torusGraph d.toNat L) := torus_bipartite d.toNat L hL.2
  have hbip_ind : Bipartite ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∉ V}) := by
    rcases hbip_tor with ⟨ε, hε⟩
    exact ⟨fun x => ε x.1, fun x y hxy => hε x.1 y.1 hxy⟩
  rw [undopedMax_eq _ hbip_tor, undopedMax_eq _ hbip_ind, Sec1.exchangeDensity_eq_boxDensity d]
  have hind_eq : exMax ((torusGraph d.toNat L).induce {x : Site d.toNat L | x ∉ V}) =
      exMax (subGraph (torusGraph d.toNat L) (fun x => x ∉ V)) :=
    exMax_congr (Equiv.refl {x : Site d.toNat L // x ∉ V}) fun _ _ => Iff.rfl
  rw [hind_eq]
  obtain ⟨hexc_lo, hexc_hi⟩ := exMax_excise_finset hL3 Qs hside hdisj Finset.univ
  have hV_card : (V.card : ℝ) = ∑ i : Fin m, ((Qs i).sites.card : ℝ) := by
    dsimp only [V]
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hdisj hne), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [img]
    rw [Finset.card_image_of_injOn (box_toTorus_injOn (Qs i) (hside i))]
  rw [hV_card, Finset.mul_sum]
  have hbox_lo : ∑ i : Fin m, regMax (Qs i).sites ≤
      ∑ i : Fin m, boxDensity d.toNat * ((Qs i).sites.card : ℝ) :=
    Finset.sum_le_sum fun i _ => by
      rw [box_sites_eq_latBox]
      exact regMax_box_le (Qs i).lo (Qs i).side_pos
  have hbox_hi : ∑ i : Fin m, boxDensity d.toNat * ((Qs i).sites.card : ℝ) ≤
      ∑ i : Fin m, regMax (Qs i).sites +
        2 * ∑ i : Fin m, (latBoundary (Qs i).sites : ℝ) := by
    have h1 : ∀ i : Fin m, boxDensity d.toNat * ((Qs i).sites.card : ℝ) ≤
        regMax (Qs i).sites + 2 * (latBoundary (Qs i).sites : ℝ) := fun i => by
      rw [box_sites_eq_latBox]
      exact boxDensity_mul_le (Qs i).lo (Qs i).side_pos
    calc ∑ i : Fin m, boxDensity d.toNat * ((Qs i).sites.card : ℝ)
        ≤ ∑ i : Fin m, (regMax (Qs i).sites + 2 * (latBoundary (Qs i).sites : ℝ)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i : Fin m, regMax (Qs i).sites +
          2 * ∑ i : Fin m, (latBoundary (Qs i).sites : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [latBoundaryCard_eq_latBoundary]
  rw [abs_le]
  constructor <;> linarith

/-! ### Lemma 4.1 (`lem:insert`) and state-level companion `lemma_4_1_state` -/

section Lemma41

private def pureState {ι : Type*} [Fintype ι] (ψ : Fock ι) : Module.End ℂ (Fock ι) where
  toFun χ := ⟪ψ, χ⟫_ℂ • ψ
  map_add' χ₁ χ₂ := by simp [add_smul]
  map_smul' z χ := by simp [mul_smul]

private lemma pureState_isPositive {ι : Type*} [Fintype ι] (ψ : Fock ι) :
    (pureState ψ).IsPositive := by
  refine ⟨fun u v => ?_, fun x => ?_⟩
  · simp only [pureState, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  · change 0 ≤ (⟪⟪ψ, x⟫_ℂ • ψ, x⟫_ℂ).re
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

private lemma isPositive_sum_pureState {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → Fock ι) : (∑ k ∈ s, pureState (f k)).IsPositive := by
  refine ⟨fun u v => ?_, fun x => ?_⟩
  · simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun k _ => (pureState_isPositive (f k)).1 u v
  · change 0 ≤ (⟪(∑ k ∈ s, pureState (f k)) x, x⟫_ℂ).re
    simp only [LinearMap.sum_apply, sum_inner, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => (pureState_isPositive (f k)).2 x

private lemma trace_pureState {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : Fock ι) :
    LinearMap.trace ℂ (Fock ι) (pureState ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  let b : OrthonormalBasis (Finset ι) ℂ (Fock ι) := EuclideanSpace.basisFun (Finset ι) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ S : Finset ι,
      ⟪b S, pureState ψ (b S)⟫_ℂ = ((‖ψ S‖ ^ 2 : ℝ) : ℂ) := fun S => by
    have hb : b S = EuclideanSpace.single S (1 : ℂ) := EuclideanSpace.basisFun_apply (Finset ι) ℂ S
    rw [hb]
    simp only [pureState, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]

private lemma stateExpect_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) :
    stateExpect A (pureState ψ) = (⟪ψ, A ψ⟫_ℂ).re := by
  unfold stateExpect
  let b : OrthonormalBasis (Finset ι) ℂ (Fock ι) := EuclideanSpace.basisFun (Finset ι) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ S : Finset ι,
      ⟪b S, (A * pureState ψ) (b S)⟫_ℂ = starRingEnd ℂ (ψ S) * (A ψ) S := fun S => by
    have hb : b S = EuclideanSpace.single S (1 : ℂ) := EuclideanSpace.basisFun_apply (Finset ι) ℂ S
    rw [hb, Module.End.mul_apply]
    simp only [pureState, LinearMap.coe_mk, AddHom.coe_mk, map_smul, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul]
  simp_rw [hterm]
  have hinn : ⟪ψ, A ψ⟫_ℂ = ∑ S : Finset ι, starRingEnd ℂ (ψ S) * (A ψ) S := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun S _ => RCLike.inner_apply' _ _
  rw [← hinn]

private lemma basisProb_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Fock ι) (S : Finset ι) :
    basisProb (pureState ψ) S = ‖ψ S‖ ^ 2 := by
  unfold basisProb pureState
  simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma stateExpect_sum_right' {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (s : Finset κ) (f : κ → Module.End ℂ (Fock ι)) :
    stateExpect A (∑ k ∈ s, f k) = ∑ k ∈ s, stateExpect A (f k) := by
  unfold stateExpect
  rw [Finset.mul_sum, map_sum, Complex.re_sum]

private lemma basisProb_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (∑ k ∈ s, f k) S = ∑ k ∈ s, basisProb (f k) S := by
  unfold basisProb
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]

private lemma state_eq_sum_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive) :
    ∃ (K : ℕ) (ξ : Fin K → Fock ι),
      (∀ k, ξ k ∈ LinearMap.range ρ) ∧
      ρ = ∑ k : Fin K, pureState (ξ k) := by
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let l := hpos.isSymmetric.eigenvalues rfl
  have hl : ∀ k, 0 ≤ l k := fun k => hpos.nonneg_eigenvalues rfl k
  have hb : ∀ k, ρ (b k) = (l k : ℂ) • b k := fun k =>
    hpos.isSymmetric.apply_eigenvectorBasis rfl k
  refine ⟨_, fun k => ((√(l k) : ℝ) : ℂ) • b k, fun k => ?_, ?_⟩
  · by_cases h : l k = 0
    · refine ⟨0, ?_⟩
      simp [h]
    · refine ⟨((√(l k) * (l k)⁻¹ : ℝ) : ℂ) • b k, ?_⟩
      rw [map_smul, hb, smul_smul, ← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ h, mul_one]
  · ext1 v
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, hb, pureState, LinearMap.coe_mk,
      AddHom.coe_mk, inner_smul_left, Complex.conj_ofReal, smul_smul]
    congr 1
    have hsq : ((√(l k) : ℝ) : ℂ) * ((√(l k) : ℝ) : ℂ) = (l k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl k)]
    linear_combination ⟪b k, v⟫_ℂ * hsq.symm

private lemma groundEnergy_bddBelow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (W : Submodule ℂ (Fock ι)) :
    BddBelow {r : ℝ | ∃ v : Fock ι, v ∈ W ∧ ‖v‖ = 1 ∧ r = (⟪v, A v⟫_ℂ).re} := by
  let b : OrthonormalBasis (Finset ι) ℂ (Fock ι) := EuclideanSpace.basisFun (Finset ι) ℂ
  refine ⟨-∑ S : Finset ι, ‖A (b S)‖, ?_⟩
  rintro r ⟨v, _, hv1, rfl⟩
  have hv_eq : A v = ∑ S : Finset ι, ⟪b S, v⟫_ℂ • A (b S) := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun S _ => map_smul A _ _
  have hAv : ‖A v‖ ≤ ∑ S : Finset ι, ‖A (b S)‖ := by
    rw [hv_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [norm_smul]
    calc ‖⟪b S, v⟫_ℂ‖ * ‖A (b S)‖
        ≤ (‖b S‖ * ‖v‖) * ‖A (b S)‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖A (b S)‖ := by rw [b.norm_eq_one S, hv1, mul_one, one_mul]
  have hinn : ‖⟪v, A v⟫_ℂ‖ ≤ ∑ S : Finset ι, ‖A (b S)‖ := by
    calc ‖⟪v, A v⟫_ℂ‖ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm _ _
      _ = ‖A v‖ := by rw [hv1, one_mul]
      _ ≤ ∑ S : Finset ι, ‖A (b S)‖ := hAv
  have hre : -‖⟪v, A v⟫_ℂ‖ ≤ (⟪v, A v⟫_ℂ).re :=
    (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
  linarith

private lemma le_stateExpect_of_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (W : Submodule ℂ (Fock ι))
    {ρ : Module.End ℂ (Fock ι)} (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) (hrange : LinearMap.range ρ ≤ W) :
    groundEnergy A W ≤ stateExpect A ρ := by
  obtain ⟨K, ξ, hξ_mem, hρ_eq⟩ := state_eq_sum_pureState hpos
  have hsum_norm : ∑ k : Fin K, ‖ξ k‖ ^ 2 = 1 := by
    have htr' := htr
    rw [hρ_eq, map_sum] at htr'
    simp_rw [trace_pureState] at htr'
    rw [← Complex.ofReal_sum] at htr'
    exact Complex.ofReal_injective (htr'.trans Complex.ofReal_one.symm)
  have hterm : ∀ k : Fin K, groundEnergy A W * ‖ξ k‖ ^ 2 ≤ (⟪ξ k, A (ξ k)⟫_ℂ).re := by
    intro k
    by_cases hk : ‖ξ k‖ = 0
    · have hz : ξ k = 0 := norm_eq_zero.mp hk
      simp [hz]
    · have hk_pos : 0 < ‖ξ k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk)
      let u : Fock ι := ((‖ξ k‖⁻¹ : ℝ) : ℂ) • ξ k
      have huW : u ∈ W := W.smul_mem _ (hrange (hξ_mem k))
      have hu1 : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
          inv_mul_cancel₀ hk]
      have hge : groundEnergy A W ≤ (⟪u, A u⟫_ℂ).re :=
        csInf_le (groundEnergy_bddBelow A W) ⟨u, huW, hu1, rfl⟩
      have hexp : (⟪u, A u⟫_ℂ).re = (‖ξ k‖ ^ 2)⁻¹ * (⟪ξ k, A (ξ k)⟫_ℂ).re := by
        dsimp only [u]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← inv_pow, sq]
      rw [hexp, le_inv_mul_iff₀ (sq_pos_of_pos hk_pos)] at hge
      linarith
  rw [hρ_eq, stateExpect_sum_right']
  simp_rw [stateExpect_pureState]
  calc groundEnergy A W
      = groundEnergy A W * ∑ k : Fin K, ‖ξ k‖ ^ 2 := by rw [hsum_norm, mul_one]
    _ = ∑ k : Fin K, groundEnergy A W * ‖ξ k‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin K, (⟪ξ k, A (ξ k)⟫_ℂ).re := Finset.sum_le_sum fun k _ => hterm k

/-! #### Shifted boxes on the torus -/

private def shiftVec {d L : ℕ} (s : Site d L) : Fin d → ℤ := fun j => ((s j).val : ℤ)

private def shiftBox {d L : ℕ} (s : Site d L) (Q : Box d) : Box d where
  lo := fun j => Q.lo j + shiftVec s j
  side := Q.side
  side_pos := Q.side_pos

private lemma toTorus_shiftVec {d L : ℕ} [NeZero L] (s : Site d L) :
    toTorus L (shiftVec s) = s := by
  funext j
  change (((s j).val : ℤ) : ZMod L) = s j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma mem_shiftBox_iff {d L : ℕ} (s : Site d L) (Q : Box d) (y : Fin d → ℤ) :
    y ∈ (shiftBox s Q).sites ↔ y - shiftVec s ∈ Q.sites := by
  simp only [mem_box_sites_iff, shiftBox, Pi.sub_apply]
  refine forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩,
    fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩

private lemma shiftBox_image_toTorus {d L : ℕ} [NeZero L] (s : Site d L) (Q : Box d) :
    (shiftBox s Q).sites.image (toTorus L) =
      Q.sites.image (fun x => s + toTorus L x) := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - shiftVec s, (mem_shiftBox_iff s Q y).mp hy, ?_⟩
    have hy' : toTorus L y = toTorus L ((y - shiftVec s) + shiftVec s) :=
      congrArg (toTorus L) (sub_add_cancel y _).symm
    rw [hy', toTorus_add, toTorus_shiftVec, add_comm]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + shiftVec s, (mem_shiftBox_iff s Q _).mpr (by rwa [add_sub_cancel_right]), ?_⟩
    rw [toTorus_add, toTorus_shiftVec, add_comm]

private lemma latBoundaryCard_shiftBox {d L : ℕ} (s : Site d L) (Q : Box d) :
    latBoundaryCard (shiftBox s Q).sites = latBoundaryCard Q.sites := by
  unfold latBoundaryCard
  refine Finset.sum_nbij' (fun y => y - shiftVec s) (fun x => x + shiftVec s)
    (fun y hy => (mem_shiftBox_iff s Q y).mp hy)
    (fun x hx => (mem_shiftBox_iff s Q _).mpr (by rwa [add_sub_cancel_right]))
    (fun y _ => sub_add_cancel y _)
    (fun x _ => add_sub_cancel_right x _) ?_
  intro y _
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : y + Pi.single j 1 ∈ (shiftBox s Q).sites ↔
      (y - shiftVec s) + Pi.single j 1 ∈ Q.sites := by
    rw [mem_shiftBox_iff]
    have : y + Pi.single j 1 - shiftVec s = y - shiftVec s + Pi.single j 1 := by abel
    rw [this]
  have h2 : y - Pi.single j 1 ∈ (shiftBox s Q).sites ↔
      (y - shiftVec s) - Pi.single j 1 ∈ Q.sites := by
    rw [mem_shiftBox_iff]
    have : y - Pi.single j 1 - shiftVec s = y - shiftVec s - Pi.single j 1 := by abel
    rw [this]
  simp only [h1, h2]

private lemma shift_toTorus_injOn {d L : ℕ} (s : Site d L) (Q : Box d)
    (hside : ∀ j, Q.side j < L) :
    Set.InjOn (fun x => s + toTorus L x) (Q.sites : Set (Fin d → ℤ)) := by
  intro x hx y hy hxy
  exact box_toTorus_injOn Q hside hx hy (add_left_cancel hxy)

private lemma shift_toTorus_adj_iff {d L : ℕ} (s : Site d L) (Q : Box d)
    (hL3 : 3 ≤ L) (hside : ∀ j, Q.side j < L) (u v : ↥Q.sites) :
    (latSubGraph Q.sites).Adj u v ↔
      (torusGraph d L).Adj (s + toTorus L u.1) (s + toTorus L v.1) := by
  rw [box_toTorus_adj_iff Q hL3 hside u v]
  unfold torusGraph
  simp only [ne_eq, add_assoc, add_right_inj]

/-! #### Undoped vectors attaining `undopedMax` and `torusF d L U 0 = -J * undopedMax` -/

private lemma eTJ_zero_eq_neg_mul_exMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J : ℝ} (hJ : 0 ≤ J) :
    eTJ G J 0 = -J * exMax G := by
  have hhop0 : ∀ (η' η : TJConf V), (holes η).card = 0 → tjHopMat (stdSign V) G η' η = 0 := by
    intro η' η hη
    have h0 : ∀ x, η x ≠ none := by
      intro x hx
      have hmem : x ∈ holes η := by simp [holes, hx]
      rw [Finset.card_eq_zero.mp hη] at hmem
      exact Finset.notMem_empty x hmem
    unfold tjHopMat
    simp [h0]
  have hqf_eq : ∀ ψ : TJConf V → ℝ, SuppOn (fun η => (holes η).card = 0) ψ →
      qf (tjMat (stdSign V) G J) ψ = -J * qf (exchangeMat G) ψ := by
    intro ψ hψ
    unfold qf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h0 : (holes η).card = 0
    · unfold tjMat
      rw [hhop0 η' η h0]
      ring
    · rw [hψ η h0]
      simp
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ_supp, hφ_norm, hφ_ex⟩ := exists_exMax G
    unfold eTJ
    have htrial := bot_le_of_trial (A := tjMat (stdSign V) G J)
      (c := qf (tjMat (stdSign V) G J) φ) hφ_supp
      (by rw [hφ_norm]; exact one_pos) (by rw [hφ_norm, mul_one])
    rw [hqf_eq φ hφ_supp, hφ_ex] at htrial
    exact htrial
  · obtain ⟨ψ, hψ_supp, hψ_norm, hψ_min⟩ :=
      exists_minimizer (tjMat (stdSign V) G J) (exists_no_holes (V := V))
    unfold eTJ
    rw [← hψ_min, hqf_eq ψ hψ_supp]
    have hle := le_exMax G hψ_supp hψ_norm
    nlinarith

private lemma torusF_zero_eq_neg_mul_undopedMax (d : Dim) (L : ℕ) [NeZero L]
    (hL : IsEvenTorusSize L) {U : ℝ} (hU : 0 < U) :
    torusF d L U 0 = -exchangeJ U * undopedMax (torusGraph d.toNat L) := by
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  unfold torusF
  rw [Nat.sub_zero, ← hcard, ← Nat.sub_zero (Fintype.card (Site d.toNat L)),
    tJEnergy_eq (torusGraph d.toNat L) (torus_bipartite _ _ hL.2) (exchangeJ U) 0 (Nat.zero_le _),
    eTJ_zero_eq_neg_mul_exMax _ (by unfold exchangeJ; positivity),
    undopedMax_eq _ (torus_bipartite _ _ hL.2)]

private lemma exists_undoped_max_vec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) :
    ∃ ψ : Fock (V × Fin 2),
      (∀ T : Finset (V × Fin 2), ψ T ≠ 0 → NoDouble T ∧ T.card = Fintype.card V) ∧
      ‖ψ‖ ^ 2 = 1 ∧
      (⟪ψ, exchangeOp G ψ⟫_ℂ).re = undopedMax G := by
  obtain ⟨g, hg1, hg2, hg3⟩ := vacancy_gauge G hb (stdSign (V × Fin 2)) (stdSign V)
  have hg : IsVacancyGauge G g := ⟨hg1, hg2, hg3⟩
  obtain ⟨χ, hχ_supp, hχ_norm, hχ_ex⟩ := exists_exMax G
  let ψ : Fock (V × Fin 2) :=
    WithLp.toLp 2 (Function.extend emb (fun η => ((g η * χ η : ℝ) : ℂ)) (fun _ => 0))
  have hψ_emb : ∀ η : TJConf V, ψ (emb η) = ((g η * χ η : ℝ) : ℂ) := fun η =>
    emb_injective.extend_apply (fun η => ((g η * χ η : ℝ) : ℂ)) (fun _ => 0) η
  have hψ_not : ∀ T : Finset (V × Fin 2), (¬∃ η : TJConf V, emb η = T) → ψ T = 0 :=
    fun T hex => Function.extend_apply' (fun η => ((g η * χ η : ℝ) : ℂ)) (fun _ => 0) T hex
  have hsupp : ∀ T : Finset (V × Fin 2), ψ T ≠ 0 → NoDouble T ∧ T.card = Fintype.card V := by
    intro T hT
    by_cases hex : ∃ η : TJConf V, emb η = T
    · rcases hex with ⟨η, rfl⟩
      rw [hψ_emb] at hT
      have h0 : (holes η).card = 0 := by_contra fun hne => hT (by simp [hχ_supp η hne])
      refine ⟨noDouble_emb η, ?_⟩
      have hce := card_emptySites_of_noDouble (noDouble_emb η)
      have hem : emptySites (emb η) = holes η := by
        ext x
        simp only [emptySites, holes, Finset.mem_filter, Finset.mem_univ, true_and, mem_emb]
        cases η x with
        | none => simp
        | some σ => fin_cases σ <;> simp
      rw [hem, h0, zero_add] at hce
      exact hce
    · exact absurd (hψ_not T hex) hT
  have hnorm : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_of_injective emb emb_injective
      (fun η => ‖ψ (emb η)‖ ^ 2) (fun T => ‖ψ T‖ ^ 2)
      (fun T hT => by simp [hψ_not T hT])
      (fun _ => rfl)]
    rw [← hχ_norm]
    unfold nsq
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [hψ_emb, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, sq (g η), hg1 η, one_mul,
      Real.norm_eq_abs, sq_abs]
  have hexp : (⟪ψ, exchangeOp G ψ⟫_ℂ).re = undopedMax G := by
    rw [undopedMax_eq G hb, ← hχ_ex]
    have hex_apply : ∀ η' : TJConf V,
        exchangeOp G ψ (emb η') =
          ∑ η : TJConf V, ((g η' * g η * exchangeMat G η' η : ℝ) : ℂ) * ψ (emb η) := by
      intro η'
      unfold exchangeOp exchangeMat
      have hite : ∀ x y : V,
          (if G.Adj x y then singletOp x y else 0) ψ (emb η') =
            ∑ η : TJConf V,
              ((g η' * g η * if G.Adj x y then singletMat x y η' η else 0 : ℝ) : ℂ) *
                ψ (emb η) := fun x y => by
        by_cases h : G.Adj x y
        · have hs := singlet_sum hg ψ η' x y
          rw [ite_eq_left h] at hs ⊢
          simp_rw [ite_eq_left h] at hs ⊢
          exact hs.symm
        · rw [ite_eq_right h]
          simp [h]
      rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, end_sum_apply]
      simp_rw [end_sum_apply, hite]
      conv_lhs => enter [2, 2, x]; rw [Finset.sum_comm]
      conv_lhs => enter [2]; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      symm
      rw [← mul_assoc (g η' * g η) (1 / 2 : ℝ), mul_comm (g η' * g η) (1 / 2 : ℝ),
        mul_assoc (1 / 2 : ℝ), Finset.mul_sum]
      push_cast
      rw [mul_assoc ((1 / 2 : ℂ)), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [PiLp.inner_apply, Complex.re_sum]
    rw [← Fintype.sum_of_injective emb emb_injective
      (fun η' => (⟪ψ (emb η'), exchangeOp G ψ (emb η')⟫_ℂ).re)
      (fun T => (⟪ψ T, exchangeOp G ψ T⟫_ℂ).re)
      (fun T hT => by simp [hψ_not T hT])
      (fun _ => rfl)]
    unfold qf
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [hex_apply η', inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [hψ_emb η', hψ_emb η]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1 := hg1 η'
    have h2 := hg1 η
    linear_combination (exchangeMat G η' η * χ η' * χ η * (g η * g η)) * h1 +
      (exchangeMat G η' η * χ η' * χ η) * h2
  exact ⟨ψ, hsupp, hnorm, hexp⟩

private lemma singletOp_re_nonneg_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hb : Bipartite G)
    {x y : V} (hadj : G.Adj x y) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    0 ≤ (⟪ψ, singletOp x y ψ⟫_ℂ).re := by
  obtain ⟨g, hg1, hg2, hg3⟩ := vacancy_gauge G hb (stdSign (V × Fin 2)) (stdSign V)
  have hg : IsVacancyGauge G g := ⟨hg1, hg2, hg3⟩
  let φR : TJConf V → ℝ := fun η => g η * (ψ (emb η)).re
  let φI : TJConf V → ℝ := fun η => g η * (ψ (emb η)).im
  have hre : (⟪ψ, singletOp x y ψ⟫_ℂ).re =
      qf (singletMat x y) φR + qf (singletMat x y) φI := by
    rw [PiLp.inner_apply, Complex.re_sum]
    rw [← Fintype.sum_of_injective emb emb_injective
      (fun η' => (⟪ψ (emb η'), singletOp x y ψ (emb η')⟫_ℂ).re)
      (fun T => (⟪ψ T, singletOp x y ψ T⟫_ℂ).re)
      (fun T hT => by
        have hnd : ¬NoDouble T := fun h => by
          rcases exists_emb_of_noDouble h with ⟨η, hη⟩
          exact hT ⟨η, hη⟩
        simp [hψ T hnd])
      (fun _ => rfl)]
    unfold qf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η' _ => ?_
    have hsing := singlet_sum hg ψ η' x y
    rw [ite_eq_left hadj] at hsing
    simp_rw [ite_eq_left hadj] at hsing
    rw [← hsing, inner_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    simp only [Complex.star_def, φR, φI, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  exact add_nonneg (Tensor.qf_singletMat_nonneg x y φR) (Tensor.qf_singletMat_nonneg x y φI)

/-! #### Multi-box Fock tiling and `IsBoxLift` / `IsComplLift` -/

private def boxImg {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L) (i : Fin m) :
    Finset (Site d L) :=
  Q.sites.image fun x => shifts i + toTorus L x

private def unionImg {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L) :
    Finset (Site d L) :=
  Finset.univ.biUnion (boxImg Q shifts)

private def embBoxSite {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L)
    (i : Fin m) (u : ↥Q.sites) : Site d L :=
  shifts i + toTorus L u.1

private lemma embBoxSite_mem_boxImg {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L)
    (i : Fin m) (u : ↥Q.sites) :
    embBoxSite Q shifts i u ∈ boxImg Q shifts i :=
  Finset.mem_image_of_mem _ u.2

private lemma embBoxSite_mem_unionImg {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L)
    (i : Fin m) (u : ↥Q.sites) :
    embBoxSite Q shifts i u ∈ unionImg Q shifts :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, embBoxSite_mem_boxImg Q shifts i u⟩

private lemma embBoxSite_inj {d L m : ℕ} {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂)) :
    Function.Injective (fun p : Fin m × ↥Q.sites => embBoxSite Q shifts p.1 p.2) := by
  rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
  dsimp only at h
  have hi : i₁ = i₂ := by
    by_contra hne
    have hm1 := embBoxSite_mem_boxImg Q shifts i₁ u₁
    have hm2 := embBoxSite_mem_boxImg Q shifts i₂ u₂
    rw [h] at hm1
    exact Finset.disjoint_left.mp (hdisj hne) hm1 hm2
  subst hi
  have hu : u₁.1 = u₂.1 :=
    shift_toTorus_injOn (shifts i₁) Q hside u₁.2 u₂.2 h
  exact Prod.ext rfl (Subtype.ext hu)

private abbrev ComplSite {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L) : Type :=
  {x : Site d L | x ∉ unionImg Q shifts}

private def sitePartsEquiv {d L m : ℕ} {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂)) :
    (Fin m × ↥Q.sites) ⊕ ComplSite Q shifts ≃ Site d L :=
  Equiv.ofBijective (Sum.elim (fun p => embBoxSite Q shifts p.1 p.2) Subtype.val)
    ⟨by
      rintro (p₁ | w₁) (p₂ | w₂) h
      · dsimp only [Sum.elim] at h
        exact congrArg Sum.inl (embBoxSite_inj hside hdisj h)
      · dsimp only [Sum.elim] at h
        exact absurd (h ▸ embBoxSite_mem_unionImg Q shifts p₁.1 p₁.2) w₂.2
      · dsimp only [Sum.elim] at h
        exact absurd (h.symm ▸ embBoxSite_mem_unionImg Q shifts p₂.1 p₂.2) w₁.2
      · dsimp only [Sum.elim] at h
        exact congrArg Sum.inr (Subtype.ext h),
     fun x => by
      by_cases hx : x ∈ unionImg Q shifts
      · rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        rcases Finset.mem_image.mp hxi with ⟨u, hu, rfl⟩
        exact ⟨Sum.inl (i, ⟨u, hu⟩), rfl⟩
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩⟩

private def pullBoxCfg {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L) (i : Fin m)
    (R : Finset (Site d L × Fin 2)) : Finset (↥Q.sites × Fin 2) :=
  Finset.univ.filter fun p => (embBoxSite Q shifts i p.1, p.2) ∈ R

private def pullComplCfg {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (R : Finset (Site d L × Fin 2)) : Finset (ComplSite Q shifts × Fin 2) :=
  Finset.univ.filter fun p => (p.1.1, p.2) ∈ R

private def cfgPartsEquiv {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂)) :
    Finset (Site d L × Fin 2) ≃
      (Fin m → Finset (↥Q.sites × Fin 2)) × Finset (ComplSite Q shifts × Fin 2) where
  toFun R := (fun i => pullBoxCfg Q shifts i R, pullComplCfg Q shifts R)
  invFun ST :=
    (Finset.univ.biUnion fun i : Fin m =>
      (ST.1 i).image fun p => (embBoxSite Q shifts i p.1, p.2)) ∪
    (ST.2.image fun p => (p.1.1, p.2))
  left_inv R := by
    ext ⟨x, σ⟩
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, pullBoxCfg, pullComplCfg, Finset.mem_filter]
    constructor
    · rintro (⟨i, ⟨u, τ⟩, huR, heq⟩ | ⟨⟨w, τ⟩, hwR, heq⟩)
      · rwa [heq] at huR
      · rwa [heq] at hwR
    · intro hR
      by_cases hx : x ∈ unionImg Q shifts
      · rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        rcases Finset.mem_image.mp hxi with ⟨u, hu, rfl⟩
        exact Or.inl ⟨i, (⟨u, hu⟩, σ), hR, rfl⟩
      · exact Or.inr ⟨(⟨x, hx⟩, σ), hR, rfl⟩
  right_inv := by
    rintro ⟨S, T⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · ext ⟨u, σ⟩
      simp only [pullBoxCfg, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro (⟨j, ⟨v, τ⟩, hvS, heq⟩ | ⟨⟨w, τ⟩, _, heq⟩)
        · rcases Prod.mk.inj heq with ⟨h1, rfl⟩
          rcases Prod.mk.inj (embBoxSite_inj hside hdisj (a₁ := (j, v)) (a₂ := (i, u)) h1)
            with ⟨rfl, rfl⟩
          exact hvS
        · exact absurd ((Prod.mk.inj heq).1.symm ▸ embBoxSite_mem_unionImg Q shifts i u) w.2
      · intro huS
        exact Or.inl ⟨i, (u, σ), huS, rfl⟩
    · ext ⟨w, σ⟩
      simp only [pullComplCfg, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro (⟨j, ⟨v, τ⟩, _, heq⟩ | ⟨⟨w', τ⟩, hwT, heq⟩)
        · exact absurd ((Prod.mk.inj heq).1 ▸ embBoxSite_mem_unionImg Q shifts j v) w.2
        · rcases Prod.mk.inj heq with ⟨h1, rfl⟩
          have hw_eq : w' = w := Subtype.ext h1
          rwa [hw_eq] at hwT
      · intro hwT
        exact Or.inr ⟨(w, σ), hwT, rfl⟩

private lemma sum_cfg_prod {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {M : Type*} [CommSemiring M]
    (α : Fin m → Finset (↥Q.sites × Fin 2) → M)
    (β : Finset (ComplSite Q shifts × Fin 2) → M) :
    (∑ R : Finset (Site d L × Fin 2),
        (∏ i : Fin m, α i (pullBoxCfg Q shifts i R)) * β (pullComplCfg Q shifts R)) =
      (∏ i : Fin m, ∑ S : Finset (↥Q.sites × Fin 2), α i S) *
        (∑ T : Finset (ComplSite Q shifts × Fin 2), β T) := by
  let e := cfgPartsEquiv hside hdisj
  have h1 : (∑ R : Finset (Site d L × Fin 2),
      (∏ i : Fin m, α i (pullBoxCfg Q shifts i R)) * β (pullComplCfg Q shifts R)) =
    ∑ ST : (Fin m → Finset (↥Q.sites × Fin 2)) × Finset (ComplSite Q shifts × Fin 2),
      (∏ i : Fin m, α i (ST.1 i)) * β ST.2 :=
    e.sum_comp (fun ST => (∏ i : Fin m, α i (ST.1 i)) * β ST.2)
  rw [h1, Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Fintype.prod_sum]

private def boxMultiSign {d : ℕ} (m : ℕ) (Q : Box d) :
    SignRule ((Fin m × ↥Q.sites) × Fin 2) where
  sgn a b :=
    if a.1.1 = b.1.1 then (stdSign (↥Q.sites × Fin 2)).sgn (a.1.2, a.2) (b.1.2, b.2)
    else if a.1.1 < b.1.1 then -1 else 1
  sq_one a b := by
    split_ifs
    · exact (stdSign (↥Q.sites × Fin 2)).sq_one _ _
    · norm_num
    · norm_num
  anti a b hab := by
    by_cases h1 : a.1.1 = b.1.1
    · simp only [h1, ite_true]
      refine (stdSign (↥Q.sites × Fin 2)).anti _ _ fun h2 => hab ?_
      rcases a with ⟨⟨ia, ua⟩, σa⟩
      rcases b with ⟨⟨ib, ub⟩, σb⟩
      dsimp only at h1
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      subst h1
      rfl
    · have h1' : b.1.1 ≠ a.1.1 := Ne.symm h1
      simp only [h1, h1', ite_false]
      rcases lt_trichotomy a.1.1 b.1.1 with hlt | heq | hgt
      · have hnot : ¬(b.1.1 < a.1.1) := asymm hlt
        simp [hlt, hnot]
      · exact absurd heq h1
      · have hnot : ¬(a.1.1 < b.1.1) := asymm hgt
        simp [hgt, hnot]

private def tiledSignRule {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂)) :
    SignRule (Site d L × Fin 2) :=
  Tensor.glue (Tensor.orb (sitePartsEquiv hside hdisj))
    (boxMultiSign m Q) (stdSign (ComplSite Q shifts × Fin 2))

private lemma hopAmp_tiled_box {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    (i : Fin m) (a b : ↥Q.sites × Fin 2) (R : Finset (Site d L × Fin 2)) :
    hopAmp (tiledSignRule hside hdisj)
        (embBoxSite Q shifts i a.1, a.2) (embBoxSite Q shifts i b.1, b.2) R =
      hopAmp (stdSign (↥Q.sites × Fin 2)) a b (pullBoxCfg Q shifts i R) := by
  unfold hopAmp
  let emb_i : ↥Q.sites × Fin 2 → Site d L × Fin 2 := fun p => (embBoxSite Q shifts i p.1, p.2)
  have hemb_inj : Function.Injective emb_i := fun p₁ p₂ h => by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have hu := embBoxSite_inj hside hdisj (a₁ := (i, p₁.1)) (a₂ := (i, p₂.1)) h1
    exact Prod.ext (Prod.mk.inj hu).2 h2
  let s₁ := ((pullBoxCfg Q shifts i R).erase b).image emb_i
  have hs_sub : s₁ ⊆ R.erase (emb_i b) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_erase.mp hp with ⟨hne, hmem⟩
    exact Finset.mem_erase.mpr ⟨fun h => hne (hemb_inj h), (Finset.mem_filter.mp hmem).2⟩
  let E := Tensor.orb (sitePartsEquiv hside hdisj)
  have hE_inl : ∀ (j : Fin m) (p : ↥Q.sites × Fin 2),
      (embBoxSite Q shifts j p.1, p.2) = E (Sum.inl ((j, p.1), p.2)) := fun _ _ => rfl
  rw [← Finset.prod_subset hs_sub]
  · rw [Finset.prod_image (fun p₁ _ p₂ _ h => hemb_inj h)]
    refine Finset.prod_congr rfl fun p _ => ?_
    change (tiledSignRule hside hdisj).sgn (emb_i p) (emb_i a) *
        (tiledSignRule hside hdisj).sgn (emb_i p) (emb_i b) = _
    dsimp only [emb_i]
    rw [hE_inl i p, hE_inl i a, hE_inl i b]
    unfold tiledSignRule
    rw [Tensor.glue_ll, Tensor.glue_ll]
    simp [boxMultiSign]
  · intro q hq hnot
    obtain ⟨hq_ne, hq_R⟩ := Finset.mem_erase.mp hq
    obtain ⟨k, rfl⟩ := E.surjective q
    rw [hE_inl i a, hE_inl i b]
    unfold tiledSignRule
    rcases k with ⟨⟨j, w⟩, ν⟩ | ⟨w, ν⟩
    · rw [Tensor.glue_ll, Tensor.glue_ll]
      have hji : j ≠ i := by
        intro hji
        refine hnot (Finset.mem_image.mpr ⟨(w, ν), Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩)
        · intro heq
          dsimp only [emb_i] at hq_ne
          rcases b with ⟨ub, σb⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hq_ne (by rw [hji, ← hE_inl i (w, ν)])
        · rw [← hji]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_R⟩
        · dsimp only [emb_i]
          rw [← hji]
          exact hE_inl j (w, ν)
      simp only [boxMultiSign, hji, ite_false]
      split_ifs <;> norm_num
    · rw [Tensor.glue_rl, Tensor.glue_rl]
      norm_num

private lemma hopAmp_tiled_compl {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    (a b : ComplSite Q shifts × Fin 2) (R : Finset (Site d L × Fin 2)) :
    hopAmp (tiledSignRule hside hdisj) (a.1.1, a.2) (b.1.1, b.2) R =
      hopAmp (stdSign (ComplSite Q shifts × Fin 2)) a b (pullComplCfg Q shifts R) := by
  unfold hopAmp
  let emb_c : ComplSite Q shifts × Fin 2 → Site d L × Fin 2 := fun p => (p.1.1, p.2)
  have hemb_inj : Function.Injective emb_c := fun p₁ p₂ h => by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) h2
  let s₁ := ((pullComplCfg Q shifts R).erase b).image emb_c
  have hs_sub : s₁ ⊆ R.erase (emb_c b) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_erase.mp hp with ⟨hne, hmem⟩
    exact Finset.mem_erase.mpr ⟨fun h => hne (hemb_inj h), (Finset.mem_filter.mp hmem).2⟩
  let E := Tensor.orb (sitePartsEquiv hside hdisj)
  have hE_inr : ∀ p : ComplSite Q shifts × Fin 2,
      (p.1.1, p.2) = E (Sum.inr p) := fun _ => rfl
  rw [← Finset.prod_subset hs_sub]
  · rw [Finset.prod_image (fun p₁ _ p₂ _ h => hemb_inj h)]
    refine Finset.prod_congr rfl fun p _ => ?_
    change (tiledSignRule hside hdisj).sgn (emb_c p) (emb_c a) *
        (tiledSignRule hside hdisj).sgn (emb_c p) (emb_c b) = _
    dsimp only [emb_c]
    rw [hE_inr p, hE_inr a, hE_inr b]
    unfold tiledSignRule
    rw [Tensor.glue_rr, Tensor.glue_rr]
  · intro q hq hnot
    obtain ⟨hq_ne, hq_R⟩ := Finset.mem_erase.mp hq
    obtain ⟨k, rfl⟩ := E.surjective q
    rw [hE_inr a, hE_inr b]
    unfold tiledSignRule
    rcases k with ⟨⟨j, w⟩, ν⟩ | p
    · rw [Tensor.glue_lr, Tensor.glue_lr]
      norm_num
    · exfalso
      refine hnot (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
      · intro heq
        dsimp only [emb_c] at hq_ne
        exact hq_ne (by rw [heq, hE_inr b])
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_R⟩

private def tileVec {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ)
    (φ : Fin m → Fock (↥Q.sites × Fin 2))
    (ψ_c : Fock (ComplSite Q shifts × Fin 2)) : Fock (Site d L × Fin 2) :=
  WithLp.toLp 2 fun R =>
    (g R : ℂ) * (∏ i : Fin m, φ i (pullBoxCfg Q shifts i R)) * ψ_c (pullComplCfg Q shifts R)

private lemma tileVec_inner {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg : ∀ R, g R * g R = 1)
    (φ₁ φ₂ : Fin m → Fock (↥Q.sites × Fin 2))
    (ψ₁ ψ₂ : Fock (ComplSite Q shifts × Fin 2)) :
    ⟪tileVec Q shifts g φ₁ ψ₁, tileVec Q shifts g φ₂ ψ₂⟫_ℂ =
      (∏ i : Fin m, ⟪φ₁ i, φ₂ i⟫_ℂ) * ⟪ψ₁, ψ₂⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ R : Finset (Site d L × Fin 2),
      ⟪tileVec Q shifts g φ₁ ψ₁ R, tileVec Q shifts g φ₂ ψ₂ R⟫_ℂ =
        (∏ i : Fin m, starRingEnd ℂ (φ₁ i (pullBoxCfg Q shifts i R)) *
          φ₂ i (pullBoxCfg Q shifts i R)) *
        (starRingEnd ℂ (ψ₁ (pullComplCfg Q shifts R)) * ψ₂ (pullComplCfg Q shifts R)) := by
    intro R
    rw [RCLike.inner_apply']
    dsimp only [tileVec]
    rw [map_mul, map_mul, Complex.conj_ofReal, map_prod]
    have hg2 : (g R : ℂ) * (g R : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hg R, Complex.ofReal_one]
    have hpm : (∏ i, starRingEnd ℂ (φ₁ i (pullBoxCfg Q shifts i R))) *
        (∏ i, φ₂ i (pullBoxCfg Q shifts i R)) =
      ∏ i, starRingEnd ℂ (φ₁ i (pullBoxCfg Q shifts i R)) *
        φ₂ i (pullBoxCfg Q shifts i R) := Finset.prod_mul_distrib.symm
    linear_combination ((∏ i, starRingEnd ℂ (φ₁ i (pullBoxCfg Q shifts i R))) *
        (∏ i, φ₂ i (pullBoxCfg Q shifts i R)) *
        starRingEnd ℂ (ψ₁ (pullComplCfg Q shifts R)) * ψ₂ (pullComplCfg Q shifts R)) * hg2 +
      (starRingEnd ℂ (ψ₁ (pullComplCfg Q shifts R)) * ψ₂ (pullComplCfg Q shifts R)) * hpm
  simp_rw [hterm]
  rw [sum_cfg_prod hside hdisj
    (fun i S => starRingEnd ℂ (φ₁ i S) * φ₂ i S)
    (fun T => starRingEnd ℂ (ψ₁ T) * ψ₂ T)]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun S _ => (RCLike.inner_apply' _ _).symm
  · rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun T _ => (RCLike.inner_apply' _ _).symm

private lemma tileVec_norm_sq {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg : ∀ R, g R * g R = 1)
    (φ : Fin m → Fock (↥Q.sites × Fin 2))
    (ψ_c : Fock (ComplSite Q shifts × Fin 2)) :
    ‖tileVec Q shifts g φ ψ_c‖ ^ 2 = (∏ i : Fin m, ‖φ i‖ ^ 2) * ‖ψ_c‖ ^ 2 := by
  have h1 := congrArg Complex.re (tileVec_inner hside hdisj hg φ φ ψ_c ψ_c)
  have hself1 : ⟪tileVec Q shifts g φ ψ_c, tileVec Q shifts g φ ψ_c⟫_ℂ =
      ((‖tileVec Q shifts g φ ψ_c‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hself2 : ⟪ψ_c, ψ_c⟫_ℂ = ((‖ψ_c‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hprod : (∏ i : Fin m, ⟪φ i, φ i⟫_ℂ) = (((∏ i : Fin m, ‖φ i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hself1, hprod, hself2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h1
  exact h1

private def IsBoxLift {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ) (i : Fin m)
    (A_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2)))
    (A : Module.End ℂ (Fock (Site d L × Fin 2))) : Prop :=
  ∀ (φ : Fin m → Fock (↥Q.sites × Fin 2)) (ψ_c : Fock (ComplSite Q shifts × Fin 2)),
    A (tileVec Q shifts g φ ψ_c) = tileVec Q shifts g (Function.update φ i (A_Q (φ i))) ψ_c

private lemma isBoxLift_zero {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ) (i : Fin m) :
    IsBoxLift Q shifts g i 0 0 := by
  intro φ ψ_c
  ext R
  simp only [LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, tileVec]
  have hz : (∏ j : Fin m, Function.update φ i 0 j (pullBoxCfg Q shifts j R)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  simp [hz]

private lemma isBoxLift_one {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ) (i : Fin m) :
    IsBoxLift Q shifts g i 1 1 := by
  intro φ ψ_c
  simp [Module.End.one_apply, Function.update_eq_self]

private lemma prod_pullBoxCfg_update {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L)
    (φ : Fin m → Fock (↥Q.sites × Fin 2)) (i : Fin m) (v : Fock (↥Q.sites × Fin 2))
    (R : Finset (Site d L × Fin 2)) :
    (∏ j : Fin m, Function.update φ i v j (pullBoxCfg Q shifts j R)) =
      v (pullBoxCfg Q shifts i R) *
        ∏ j ∈ Finset.univ.erase i, φ j (pullBoxCfg Q shifts j R) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma isBoxLift_add {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} {i : Fin m}
    {A_Q B_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {A B : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsBoxLift Q shifts g i A_Q A) (hB : IsBoxLift Q shifts g i B_Q B) :
    IsBoxLift Q shifts g i (A_Q + B_Q) (A + B) := by
  intro φ ψ_c
  rw [LinearMap.add_apply, hA, hB]
  ext R
  simp only [PiLp.add_apply, tileVec, LinearMap.add_apply]
  rw [prod_pullBoxCfg_update, prod_pullBoxCfg_update, prod_pullBoxCfg_update]
  simp only [PiLp.add_apply]
  ring

private lemma isBoxLift_sub {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} {i : Fin m}
    {A_Q B_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {A B : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsBoxLift Q shifts g i A_Q A) (hB : IsBoxLift Q shifts g i B_Q B) :
    IsBoxLift Q shifts g i (A_Q - B_Q) (A - B) := by
  intro φ ψ_c
  rw [LinearMap.sub_apply, hA, hB]
  ext R
  simp only [PiLp.sub_apply, tileVec, LinearMap.sub_apply]
  rw [prod_pullBoxCfg_update, prod_pullBoxCfg_update, prod_pullBoxCfg_update]
  simp only [PiLp.sub_apply]
  ring

private lemma isBoxLift_neg {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} {i : Fin m}
    {A_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {A : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsBoxLift Q shifts g i A_Q A) :
    IsBoxLift Q shifts g i (-A_Q) (-A) := by
  simpa using isBoxLift_sub (isBoxLift_zero Q shifts g i) hA

private lemma isBoxLift_smul {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} {i : Fin m} (z : ℂ)
    {A_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {A : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsBoxLift Q shifts g i A_Q A) :
    IsBoxLift Q shifts g i (z • A_Q) (z • A) := by
  intro φ ψ_c
  rw [LinearMap.smul_apply, hA]
  ext R
  simp only [PiLp.smul_apply, smul_eq_mul, tileVec, LinearMap.smul_apply]
  rw [prod_pullBoxCfg_update, prod_pullBoxCfg_update]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma isBoxLift_mul {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} {i : Fin m}
    {A_Q B_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {A B : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsBoxLift Q shifts g i A_Q A) (hB : IsBoxLift Q shifts g i B_Q B) :
    IsBoxLift Q shifts g i (A_Q * B_Q) (A * B) := by
  intro φ ψ_c
  rw [Module.End.mul_apply, hB, hA, Function.update_self, Function.update_idem,
    Module.End.mul_apply]

private lemma isBoxLift_sum {α : Type*} {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} {i : Fin m} (s : Finset α)
    {f_Q : α → Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {f : α → Module.End ℂ (Fock (Site d L × Fin 2))}
    (hf : ∀ a ∈ s, IsBoxLift Q shifts g i (f_Q a) (f a)) :
    IsBoxLift Q shifts g i (∑ a ∈ s, f_Q a) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoxLift_zero Q shifts g i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isBoxLift_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma pullBoxCfg_hopTo_same {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    (i : Fin m) (a b : ↥Q.sites × Fin 2) (R : Finset (Site d L × Fin 2)) :
    pullBoxCfg Q shifts i (hopTo (embBoxSite Q shifts i a.1, a.2)
      (embBoxSite Q shifts i b.1, b.2) R) =
      hopTo a b (pullBoxCfg Q shifts i R) := by
  ext p
  simp only [pullBoxCfg, hopTo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase, ne_eq]
  have heq : ∀ q : ↥Q.sites × Fin 2,
      (embBoxSite Q shifts i p.1, p.2) = (embBoxSite Q shifts i q.1, q.2) ↔ p = q := by
    intro q
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have hu := embBoxSite_inj hside hdisj (a₁ := (i, p.1)) (a₂ := (i, q.1)) h1
    exact Prod.ext (Prod.mk.inj hu).2 h2
  rw [heq a, heq b]

private lemma pullBoxCfg_hopTo_other {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {i j : Fin m} (hij : j ≠ i) (a b : ↥Q.sites × Fin 2) (R : Finset (Site d L × Fin 2)) :
    pullBoxCfg Q shifts j (hopTo (embBoxSite Q shifts i a.1, a.2)
      (embBoxSite Q shifts i b.1, b.2) R) = pullBoxCfg Q shifts j R := by
  ext p
  simp only [pullBoxCfg, hopTo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  have hne : ∀ q : ↥Q.sites × Fin 2,
      (embBoxSite Q shifts j p.1, p.2) ≠ (embBoxSite Q shifts i q.1, q.2) := by
    intro q h
    have hu := embBoxSite_inj hside hdisj (a₁ := (j, p.1)) (a₂ := (i, q.1)) (Prod.mk.inj h).1
    exact hij (Prod.mk.inj hu).1
  simp [hne a, hne b]

private lemma pullComplCfg_hopTo_box {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (i : Fin m) (a b : ↥Q.sites × Fin 2) (R : Finset (Site d L × Fin 2)) :
    pullComplCfg Q shifts (hopTo (embBoxSite Q shifts i a.1, a.2)
      (embBoxSite Q shifts i b.1, b.2) R) = pullComplCfg Q shifts R := by
  ext p
  simp only [pullComplCfg, hopTo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  have hne : ∀ q : ↥Q.sites × Fin 2,
      (p.1.1, p.2) ≠ (embBoxSite Q shifts i q.1, q.2) := by
    intro q h
    exact p.1.2 ((Prod.mk.inj h).1 ▸ embBoxSite_mem_unionImg Q shifts i q.1)
  simp [hne a, hne b]

private lemma isBoxLift_create_annihilate {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    (hg_hop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign (Site d L × Fin 2)) a b R =
        g (hopTo a b R) * g R * hopAmp (tiledSignRule hside hdisj) a b R)
    (i : Fin m) (u v : ↥Q.sites) (σ τ : Fin 2) :
    IsBoxLift Q shifts g i (create (u, σ) * annihilate (v, τ))
      (create (embBoxSite Q shifts i u, σ) * annihilate (embBoxSite Q shifts i v, τ)) := by
  intro φ ψ_c
  ext R
  by_cases hab : ((u, σ) : ↥Q.sites × Fin 2) = (v, τ)
  · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    rw [create_annihilate_self_apply]
    dsimp only [tileVec]
    rw [prod_pullBoxCfg_update, create_annihilate_self_apply]
    have hmem : (embBoxSite Q shifts i u, σ) ∈ R ↔ (u, σ) ∈ pullBoxCfg Q shifts i R := by
      simp [pullBoxCfg]
    by_cases hm : (u, σ) ∈ pullBoxCfg Q shifts i R
    · rw [ite_eq_left (hmem.mpr hm), ite_eq_left hm,
        Finset.mul_prod_erase Finset.univ (fun j => φ j (pullBoxCfg Q shifts j R))
          (Finset.mem_univ i)]
    · rw [ite_eq_right (mt hmem.mp hm), ite_eq_right hm, zero_mul, mul_zero, zero_mul]
  · have hab' : (embBoxSite Q shifts i u, σ) ≠ (embBoxSite Q shifts i v, τ) := fun h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hu := embBoxSite_inj hside hdisj (a₁ := (i, u)) (a₂ := (i, v)) h1
      exact hab (Prod.ext (Prod.mk.inj hu).2 h2)
    rw [create_annihilate_apply hab']
    dsimp only [tileVec]
    rw [prod_pullBoxCfg_update, create_annihilate_apply hab]
    have hmem_u : (embBoxSite Q shifts i u, σ) ∈ R ↔ (u, σ) ∈ pullBoxCfg Q shifts i R := by
      simp [pullBoxCfg]
    have hmem_v : (embBoxSite Q shifts i v, τ) ∈ R ↔ (v, τ) ∈ pullBoxCfg Q shifts i R := by
      simp [pullBoxCfg]
    by_cases hcond : (u, σ) ∈ pullBoxCfg Q shifts i R ∧ (v, τ) ∉ pullBoxCfg Q shifts i R
    · have hcond' : (embBoxSite Q shifts i u, σ) ∈ R ∧ (embBoxSite Q shifts i v, τ) ∉ R :=
        ⟨hmem_u.mpr hcond.1, mt hmem_v.mp hcond.2⟩
      rw [ite_eq_left hcond', ite_eq_left hcond,
        pullComplCfg_hopTo_box Q shifts i (v, τ) (u, σ) R,
        ← Finset.mul_prod_erase Finset.univ
          (fun j => φ j (pullBoxCfg Q shifts j (hopTo (embBoxSite Q shifts i v, τ)
            (embBoxSite Q shifts i u, σ) R)))
          (Finset.mem_univ i),
        pullBoxCfg_hopTo_same hside hdisj i (v, τ) (u, σ) R]
      have hother : (∏ j ∈ Finset.univ.erase i,
          φ j (pullBoxCfg Q shifts j (hopTo (embBoxSite Q shifts i v, τ)
            (embBoxSite Q shifts i u, σ) R))) =
        ∏ j ∈ Finset.univ.erase i, φ j (pullBoxCfg Q shifts j R) :=
        Finset.prod_congr rfl fun j hj => by
          rw [pullBoxCfg_hopTo_other hside hdisj (Finset.ne_of_mem_erase hj) (v, τ) (u, σ) R]
      rw [hother]
      have hsign : hopAmp (stdSign (Site d L × Fin 2))
            (embBoxSite Q shifts i v, τ) (embBoxSite Q shifts i u, σ) R *
          g (hopTo (embBoxSite Q shifts i v, τ) (embBoxSite Q shifts i u, σ) R) =
        g R * hopAmp (stdSign (↥Q.sites × Fin 2)) (v, τ) (u, σ) (pullBoxCfg Q shifts i R) := by
        rw [hg_hop _ _ R hcond'.1 hcond'.2,
          hopAmp_tiled_box hside hdisj i (v, τ) (u, σ) R]
        have hg1 := hg_sq (hopTo (embBoxSite Q shifts i v, τ) (embBoxSite Q shifts i u, σ) R)
        linear_combination (g R * hopAmp (stdSign (↥Q.sites × Fin 2)) (v, τ) (u, σ)
          (pullBoxCfg Q shifts i R)) * hg1
      have hsignC := congrArg (fun r : ℝ => (r : ℂ)) hsign
      push_cast at hsignC
      linear_combination (φ i (hopTo (v, τ) (u, σ) (pullBoxCfg Q shifts i R)) *
        (∏ x ∈ Finset.univ.erase i, φ x (pullBoxCfg Q shifts x R)) *
        ψ_c (pullComplCfg Q shifts R)) * hsignC
    · have hcond' : ¬((embBoxSite Q shifts i u, σ) ∈ R ∧ (embBoxSite Q shifts i v, τ) ∉ R) :=
        fun h => hcond ⟨hmem_u.mp h.1, mt hmem_v.mpr h.2⟩
      rw [ite_eq_right hcond', ite_eq_right hcond, zero_mul, mul_zero, zero_mul]

private lemma isBoxLift_singletOp {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    (hg_hop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign (Site d L × Fin 2)) a b R =
        g (hopTo a b R) * g R * hopAmp (tiledSignRule hside hdisj) a b R)
    (i : Fin m) (u v : ↥Q.sites) :
    IsBoxLift Q shifts g i (singletOp u v)
      (singletOp (embBoxSite Q shifts i u) (embBoxSite Q shifts i v)) := by
  have hsite : ∀ w : ↥Q.sites,
      IsBoxLift Q shifts g i (siteNumber w) (siteNumber (embBoxSite Q shifts i w)) := fun w =>
    isBoxLift_sum Finset.univ fun σ _ => isBoxLift_create_annihilate hside hdisj hg_sq hg_hop i w w σ σ
  have h2 : IsBoxLift Q shifts g i 2 2 := by
    rw [show (2 : Module.End ℂ (Fock (↥Q.sites × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm,
      show (2 : Module.End ℂ (Fock (Site d L × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm]
    exact isBoxLift_add (isBoxLift_one Q shifts g i) (isBoxLift_one Q shifts g i)
  have hsingle : ∀ w : ↥Q.sites,
      IsBoxLift Q shifts g i (singleOp w) (singleOp (embBoxSite Q shifts i w)) := fun w =>
    isBoxLift_mul (hsite w) (isBoxLift_sub h2 (hsite w))
  have hspin : ∀ (a : Fin 3) (w : ↥Q.sites),
      IsBoxLift Q shifts g i (spinOp a w) (spinOp a (embBoxSite Q shifts i w)) := fun a w =>
    isBoxLift_sum Finset.univ fun σ _ => isBoxLift_sum Finset.univ fun τ _ =>
      isBoxLift_smul _ (isBoxLift_create_annihilate hside hdisj hg_sq hg_hop i w w σ τ)
  exact isBoxLift_sub (isBoxLift_smul _ (isBoxLift_mul (hsingle u) (hsingle v)))
    (isBoxLift_sum Finset.univ fun a _ => isBoxLift_mul (hspin a u) (hspin a v))

private lemma isBoxLift_boxSpinSq {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    (hg_hop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign (Site d L × Fin 2)) a b R =
        g (hopTo a b R) * g R * hopAmp (tiledSignRule hside hdisj) a b R)
    (i : Fin m) (W_Q : Finset ↥Q.sites) :
    IsBoxLift Q shifts g i (boxSpinSq W_Q) (boxSpinSq (W_Q.image (embBoxSite Q shifts i))) := by
  have hspin : ∀ (a : Fin 3) (w : ↥Q.sites),
      IsBoxLift Q shifts g i (spinOp a w) (spinOp a (embBoxSite Q shifts i w)) := fun a w =>
    isBoxLift_sum Finset.univ fun σ _ => isBoxLift_sum Finset.univ fun τ _ =>
      isBoxLift_smul _ (isBoxLift_create_annihilate hside hdisj hg_sq hg_hop i w w σ τ)
  have hinj : Function.Injective (embBoxSite Q shifts i) := fun u₁ u₂ h =>
    (Prod.mk.inj (embBoxSite_inj hside hdisj (a₁ := (i, u₁)) (a₂ := (i, u₂)) h)).2
  unfold boxSpinSq
  refine isBoxLift_sum Finset.univ fun a _ => ?_
  have hcomp : boxSpinComp (W_Q.image (embBoxSite Q shifts i)) a =
      ∑ w ∈ W_Q, spinOp a (embBoxSite Q shifts i w) := by
    unfold boxSpinComp
    exact Finset.sum_image fun u₁ _ u₂ _ h => hinj h
  rw [hcomp]
  exact isBoxLift_mul (isBoxLift_sum W_Q fun w _ => hspin a w)
    (isBoxLift_sum W_Q fun w _ => hspin a w)

private lemma isBoxLift_holeSetProj {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ) (i : Fin m) (X_Q : Finset ↥Q.sites) :
    IsBoxLift Q shifts g i (holeSetProj X_Q)
      (∑ X : Finset (Site d L) with
          (Finset.univ.filter fun u : ↥Q.sites => embBoxSite Q shifts i u ∈ X) = X_Q,
        holeSetProj X) := by
  intro φ ψ_c
  ext R
  rw [end_sum_apply]
  dsimp only [tileVec]
  rw [prod_pullBoxCfg_update]
  have hempty : (Finset.univ.filter fun u : ↥Q.sites => embBoxSite Q shifts i u ∈ emptySites R) =
      emptySites (pullBoxCfg Q shifts i R) := by
    ext u
    simp [emptySites, pullBoxCfg]
  by_cases hX : emptySites (pullBoxCfg Q shifts i R) = X_Q
  · have hmem : emptySites R ∈ Finset.univ.filter
        (fun X : Finset (Site d L) =>
          (Finset.univ.filter fun u : ↥Q.sites => embBoxSite Q shifts i u ∈ X) = X_Q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty.trans hX⟩
    rw [Finset.sum_eq_single (emptySites R)]
    · change (if emptySites R = emptySites R then _ else 0) =
        (g R : ℂ) * ((if emptySites (pullBoxCfg Q shifts i R) = X_Q then _ else 0) * _) * _
      rw [ite_eq_left rfl, ite_eq_left hX,
        Finset.mul_prod_erase Finset.univ (fun j => φ j (pullBoxCfg Q shifts j R))
          (Finset.mem_univ i)]
    · intro X _ hne
      change (if emptySites R = X then _ else 0) = 0
      exact ite_eq_right (Ne.symm hne)
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · change (0 : ℂ) =
        (g R : ℂ) * ((if emptySites (pullBoxCfg Q shifts i R) = X_Q then _ else 0) * _) * _
      rw [ite_eq_right hX, zero_mul, mul_zero, zero_mul]
    · intro X hXf
      have hne : emptySites R ≠ X := fun he => by
        have hfilt := (Finset.mem_filter.mp hXf).2
        rw [← he, hempty] at hfilt
        exact hX hfilt
      change (if emptySites R = X then _ else 0) = 0
      exact ite_eq_right hne

/-! #### Complement operator lifting `IsComplLift` -/

private def IsComplLift {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ)
    (A_c : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2)))
    (A : Module.End ℂ (Fock (Site d L × Fin 2))) : Prop :=
  ∀ (φ : Fin m → Fock (↥Q.sites × Fin 2)) (ψ_c : Fock (ComplSite Q shifts × Fin 2)),
    A (tileVec Q shifts g φ ψ_c) = tileVec Q shifts g φ (A_c ψ_c)

private lemma isComplLift_zero {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ) :
    IsComplLift Q shifts g 0 0 := fun _ _ => by ext R; simp [tileVec]

private lemma isComplLift_one {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ) :
    IsComplLift Q shifts g 1 1 := fun _ _ => rfl

private lemma isComplLift_add {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ}
    {A_c B_c : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2))}
    {A B : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsComplLift Q shifts g A_c A) (hB : IsComplLift Q shifts g B_c B) :
    IsComplLift Q shifts g (A_c + B_c) (A + B) := by
  intro φ ψ_c; rw [LinearMap.add_apply, hA, hB]; ext R; simp [tileVec]; ring

private lemma isComplLift_sub {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ}
    {A_c B_c : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2))}
    {A B : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsComplLift Q shifts g A_c A) (hB : IsComplLift Q shifts g B_c B) :
    IsComplLift Q shifts g (A_c - B_c) (A - B) := by
  intro φ ψ_c; rw [LinearMap.sub_apply, hA, hB]; ext R; simp [tileVec]; ring

private lemma isComplLift_smul {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} (z : ℂ)
    {A_c : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2))}
    {A : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsComplLift Q shifts g A_c A) :
    IsComplLift Q shifts g (z • A_c) (z • A) := by
  intro φ ψ_c; rw [LinearMap.smul_apply, hA]; ext R; simp [tileVec]; ring

private lemma isComplLift_mul {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ}
    {A_c B_c : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2))}
    {A B : Module.End ℂ (Fock (Site d L × Fin 2))}
    (hA : IsComplLift Q shifts g A_c A) (hB : IsComplLift Q shifts g B_c B) :
    IsComplLift Q shifts g (A_c * B_c) (A * B) := by
  intro φ ψ_c; rw [Module.End.mul_apply, hB, hA, Module.End.mul_apply]

private lemma isComplLift_sum {α : Type*} {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} (s : Finset α)
    {f_c : α → Module.End ℂ (Fock (ComplSite Q shifts × Fin 2))}
    {f : α → Module.End ℂ (Fock (Site d L × Fin 2))}
    (hf : ∀ a ∈ s, IsComplLift Q shifts g (f_c a) (f a)) :
    IsComplLift Q shifts g (∑ a ∈ s, f_c a) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isComplLift_zero Q shifts g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isComplLift_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma pullComplCfg_hopTo_same {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (a b : ComplSite Q shifts × Fin 2) (R : Finset (Site d L × Fin 2)) :
    pullComplCfg Q shifts (hopTo (a.1.1, a.2) (b.1.1, b.2) R) =
      hopTo a b (pullComplCfg Q shifts R) := by
  ext p
  simp only [pullComplCfg, hopTo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase, ne_eq]
  have heq : ∀ q : ComplSite Q shifts × Fin 2, (p.1.1, p.2) = (q.1.1, q.2) ↔ p = q :=
    fun q => ⟨fun h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2, fun h => h ▸ rfl⟩
  rw [heq a, heq b]

private lemma pullBoxCfg_hopTo_compl {d L m : ℕ} [NeZero L] (Q : Box d) (shifts : Fin m → Site d L)
    (i : Fin m) (a b : ComplSite Q shifts × Fin 2) (R : Finset (Site d L × Fin 2)) :
    pullBoxCfg Q shifts i (hopTo (a.1.1, a.2) (b.1.1, b.2) R) = pullBoxCfg Q shifts i R := by
  ext p
  simp only [pullBoxCfg, hopTo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  have hne : ∀ q : ComplSite Q shifts × Fin 2,
      (embBoxSite Q shifts i p.1, p.2) ≠ (q.1.1, q.2) :=
    fun q h => q.1.2 ((Prod.mk.inj h).1 ▸ embBoxSite_mem_unionImg Q shifts i p.1)
  simp [hne a, hne b]

private lemma isComplLift_create_annihilate {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    (hg_hop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign (Site d L × Fin 2)) a b R =
        g (hopTo a b R) * g R * hopAmp (tiledSignRule hside hdisj) a b R)
    (w₁ w₂ : ComplSite Q shifts) (σ τ : Fin 2) :
    IsComplLift Q shifts g (create (w₁, σ) * annihilate (w₂, τ))
      (create (w₁.1, σ) * annihilate (w₂.1, τ)) := by
  intro φ ψ_c
  ext R
  by_cases hab : ((w₁, σ) : ComplSite Q shifts × Fin 2) = (w₂, τ)
  · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    rw [create_annihilate_self_apply]
    dsimp only [tileVec]
    rw [create_annihilate_self_apply]
    have hmem : (w₁.1, σ) ∈ R ↔ (w₁, σ) ∈ pullComplCfg Q shifts R := by simp [pullComplCfg]
    by_cases hm : (w₁, σ) ∈ pullComplCfg Q shifts R
    · rw [ite_eq_left (hmem.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hmem.mp hm), ite_eq_right hm, mul_zero]
  · have hab' : (w₁.1, σ) ≠ (w₂.1, τ) := fun h =>
      hab (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    rw [create_annihilate_apply hab']
    dsimp only [tileVec]
    rw [create_annihilate_apply hab]
    have hmem1 : (w₁.1, σ) ∈ R ↔ (w₁, σ) ∈ pullComplCfg Q shifts R := by simp [pullComplCfg]
    have hmem2 : (w₂.1, τ) ∈ R ↔ (w₂, τ) ∈ pullComplCfg Q shifts R := by simp [pullComplCfg]
    by_cases hcond : (w₁, σ) ∈ pullComplCfg Q shifts R ∧ (w₂, τ) ∉ pullComplCfg Q shifts R
    · have hcond' : (w₁.1, σ) ∈ R ∧ (w₂.1, τ) ∉ R := ⟨hmem1.mpr hcond.1, mt hmem2.mp hcond.2⟩
      rw [ite_eq_left hcond', ite_eq_left hcond,
        pullComplCfg_hopTo_same Q shifts (w₂, τ) (w₁, σ) R]
      have hboxes : (∏ i : Fin m, φ i (pullBoxCfg Q shifts i (hopTo (w₂.1, τ) (w₁.1, σ) R))) =
          ∏ i : Fin m, φ i (pullBoxCfg Q shifts i R) :=
        Finset.prod_congr rfl fun i _ => by rw [pullBoxCfg_hopTo_compl Q shifts i (w₂, τ) (w₁, σ) R]
      rw [hboxes]
      have hsign : hopAmp (stdSign (Site d L × Fin 2)) (w₂.1, τ) (w₁.1, σ) R *
            g (hopTo (w₂.1, τ) (w₁.1, σ) R) =
          g R * hopAmp (stdSign (ComplSite Q shifts × Fin 2)) (w₂, τ) (w₁, σ)
            (pullComplCfg Q shifts R) := by
        rw [hg_hop _ _ R hcond'.1 hcond'.2, hopAmp_tiled_compl hside hdisj (w₂, τ) (w₁, σ) R]
        have hg1 := hg_sq (hopTo (w₂.1, τ) (w₁.1, σ) R)
        linear_combination (g R * hopAmp (stdSign (ComplSite Q shifts × Fin 2)) (w₂, τ) (w₁, σ)
          (pullComplCfg Q shifts R)) * hg1
      have hsignC := congrArg (fun r : ℝ => (r : ℂ)) hsign
      push_cast at hsignC
      linear_combination ((∏ i : Fin m, φ i (pullBoxCfg Q shifts i R)) *
        ψ_c (hopTo (w₂, τ) (w₁, σ) (pullComplCfg Q shifts R))) * hsignC
    · have hcond' : ¬((w₁.1, σ) ∈ R ∧ (w₂.1, τ) ∉ R) :=
        fun h => hcond ⟨hmem1.mp h.1, mt hmem2.mpr h.2⟩
      rw [ite_eq_right hcond', ite_eq_right hcond, mul_zero]

private lemma isComplLift_singletOp {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    (hg_hop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign (Site d L × Fin 2)) a b R =
        g (hopTo a b R) * g R * hopAmp (tiledSignRule hside hdisj) a b R)
    (w₁ w₂ : ComplSite Q shifts) :
    IsComplLift Q shifts g (singletOp w₁ w₂) (singletOp w₁.1 w₂.1) := by
  have hsite : ∀ w : ComplSite Q shifts,
      IsComplLift Q shifts g (siteNumber w) (siteNumber w.1) := fun w =>
    isComplLift_sum Finset.univ fun σ _ =>
      isComplLift_create_annihilate hside hdisj hg_sq hg_hop w w σ σ
  have h2 : IsComplLift Q shifts g 2 2 := by
    rw [show (2 : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2))) = 1 + 1 from
        one_add_one_eq_two.symm,
      show (2 : Module.End ℂ (Fock (Site d L × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm]
    exact isComplLift_add (isComplLift_one Q shifts g) (isComplLift_one Q shifts g)
  have hsingle : ∀ w : ComplSite Q shifts,
      IsComplLift Q shifts g (singleOp w) (singleOp w.1) := fun w =>
    isComplLift_mul (hsite w) (isComplLift_sub h2 (hsite w))
  have hspin : ∀ (a : Fin 3) (w : ComplSite Q shifts),
      IsComplLift Q shifts g (spinOp a w) (spinOp a w.1) := fun a w =>
    isComplLift_sum Finset.univ fun σ _ => isComplLift_sum Finset.univ fun τ _ =>
      isComplLift_smul _ (isComplLift_create_annihilate hside hdisj hg_sq hg_hop w w σ τ)
  exact isComplLift_sub (isComplLift_smul _ (isComplLift_mul (hsingle w₁) (hsingle w₂)))
    (isComplLift_sum Finset.univ fun a _ => isComplLift_mul (hspin a w₁) (hspin a w₂))

/-! #### Commutation of `holeSetProj` and `boxSpinSq`, and `holeSetProb * condBoxSpinSq` -/

private lemma emptySites_hopTo_same_site {V : Type*} [Fintype V] [DecidableEq V]
    {z : V} {σ τ : Fin 2} {S : Finset (V × Fin 2)} (hσ : (z, σ) ∈ S) :
    emptySites (hopTo (z, τ) (z, σ) S) = emptySites S := by
  ext w
  simp only [emptySites, Finset.mem_filter, Finset.mem_univ, true_and, hopTo,
    Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
  by_cases hw : w = z
  · subst hw
    constructor
    · rintro ⟨h0, h1⟩
      fin_cases τ
      · exact absurd (Or.inl ⟨rfl, rfl⟩) h0
      · exact absurd (Or.inl ⟨rfl, rfl⟩) h1
    · rintro ⟨h0, h1⟩
      fin_cases σ
      · exact absurd hσ h0
      · exact absurd hσ h1
  · simp [hw]

private lemma create_annihilate_same_site_comm_holeSetProj {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (σ τ : Fin 2) (X : Finset V) :
    (create (z, σ) * annihilate (z, τ)) * holeSetProj X =
      holeSetProj X * (create (z, σ) * annihilate (z, τ)) := by
  ext1 ψ
  ext S
  change (create (z, σ) * annihilate (z, τ)) (holeSetProj X ψ) S =
    holeSetProj X ((create (z, σ) * annihilate (z, τ)) ψ) S
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply]
    change (if (z, σ) ∈ S then if emptySites S = X then ψ S else 0 else 0) =
      if emptySites S = X then (create (z, σ) * annihilate (z, σ)) ψ S else 0
    rw [create_annihilate_self_apply]
    by_cases h1 : (z, σ) ∈ S <;> by_cases h2 : emptySites S = X <;> simp [h1, h2]
  · have hne : ((z, σ) : V × Fin 2) ≠ (z, τ) := fun h => hστ (Prod.mk.inj h).2
    rw [create_annihilate_apply hne]
    change (if (z, σ) ∈ S ∧ (z, τ) ∉ S then
        (hopAmp (stdSign (V × Fin 2)) (z, τ) (z, σ) S : ℂ) *
          (if emptySites (hopTo (z, τ) (z, σ) S) = X then ψ (hopTo (z, τ) (z, σ) S) else 0)
      else 0) =
      if emptySites S = X then (create (z, σ) * annihilate (z, τ)) ψ S else 0
    rw [create_annihilate_apply hne]
    by_cases h1 : (z, σ) ∈ S ∧ (z, τ) ∉ S
    · rw [ite_eq_left h1, emptySites_hopTo_same_site h1.1]
      by_cases h2 : emptySites S = X <;> simp [h1, h2]
    · by_cases h2 : emptySites S = X <;> simp [h1, h2]

private lemma spinOp_comm_holeSetProj {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (z : V) (X : Finset V) :
    spinOp a z * holeSetProj X = holeSetProj X * spinOp a z := by
  unfold spinOp
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    create_annihilate_same_site_comm_holeSetProj]

private lemma boxSpinSq_comm_holeSetProj {V : Type*} [Fintype V] [DecidableEq V]
    (W X : Finset V) :
    boxSpinSq W * holeSetProj X = holeSetProj X * boxSpinSq W := by
  have hcomp : ∀ a : Fin 3, boxSpinComp W a * holeSetProj X = holeSetProj X * boxSpinComp W a := by
    intro a
    unfold boxSpinComp
    simp_rw [Finset.sum_mul, Finset.mul_sum, spinOp_comm_holeSetProj]
  unfold boxSpinSq
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, hcomp a, ← mul_assoc, hcomp a, mul_assoc]

private lemma holeSetProj_idem {V : Type*} [Fintype V] [DecidableEq V] (X : Finset V) :
    holeSetProj X * holeSetProj X = holeSetProj X := by
  ext1 ψ; ext S
  change (if emptySites S = X then if emptySites S = X then ψ S else 0 else 0) =
    if emptySites S = X then ψ S else 0
  split_ifs <;> rfl

private lemma holeSetProj_mul_boxSpinSq_mul_holeSetProj {V : Type*} [Fintype V] [DecidableEq V]
    (X W : Finset V) :
    holeSetProj X * boxSpinSq W * holeSetProj X = holeSetProj X * boxSpinSq W := by
  rw [mul_assoc, boxSpinSq_comm_holeSetProj W X, ← mul_assoc, holeSetProj_idem]

private lemma holeSetProb_mul_condBoxSpinSq {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Module.End ℂ (Fock (V × Fin 2))} (hpos : ρ.IsPositive) (X W : Finset V) :
    holeSetProb ρ X * condBoxSpinSq ρ X W = stateExpect (holeSetProj X * boxSpinSq W) ρ := by
  rw [← holeSetProj_mul_boxSpinSq_mul_holeSetProj]
  unfold condBoxSpinSq
  by_cases h0 : holeSetProb ρ X = 0
  · rw [ite_eq_left h0, mul_zero]
    obtain ⟨K, ξ, _, hρ_eq⟩ := state_eq_sum_pureState hpos
    have hprob_eq : holeSetProb ρ X = ∑ k : Fin K, ‖holeSetProj X (ξ k)‖ ^ 2 := by
      unfold holeSetProb
      change (∑ S : Finset (V × Fin 2), if emptySites S = X then basisProb ρ S else 0) = _
      rw [hρ_eq]
      simp_rw [basisProb_sum, basisProb_pureState]
      have hite : ∀ S : Finset (V × Fin 2),
          (if emptySites S = X then ∑ k : Fin K, ‖ξ k S‖ ^ 2 else 0) =
            ∑ k : Fin K, if emptySites S = X then ‖ξ k S‖ ^ 2 else 0 := fun S => by
        split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun S _ => ?_
      change _ = ‖if emptySites S = X then ξ k S else 0‖ ^ 2
      split_ifs <;> simp
    rw [hprob_eq] at h0
    have hξ0 : ∀ k : Fin K, holeSetProj X (ξ k) = 0 := fun k => by
      have hle := Finset.single_le_sum (f := fun j : Fin K => ‖holeSetProj X (ξ j)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [h0] at hle
      have hsq0 : ‖holeSetProj X (ξ k)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [hρ_eq, stateExpect_sum_right']
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [stateExpect_pureState, Module.End.mul_apply, hξ0 k, map_zero, inner_zero_right,
      Complex.zero_re]
  · rw [ite_eq_right h0, mul_div_cancel₀ _ h0]

/-! #### Cross-hopping and undoped-complement hopping vanish on `tileVec` -/

private lemma hop_compl_undoped_zero {W : Type*} [Fintype W] [DecidableEq W]
    {ψ_c : Fock (W × Fin 2)}
    (hsupp : ∀ T : Finset (W × Fin 2), ψ_c T ≠ 0 → NoDouble T ∧ T.card = Fintype.card W)
    {w₁ w₂ : W} (hne : w₁ ≠ w₂) (σ : Fin 2) :
    ⟪ψ_c, (create (w₁, σ) * annihilate (w₂, σ)) ψ_c⟫_ℂ = 0 := by
  have hne' : ((w₁, σ) : W × Fin 2) ≠ (w₂, σ) := fun h => hne (Prod.mk.inj h).1
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : ψ_c T = 0
  · simp [hT]
  · obtain ⟨hndT, hcardT⟩ := hsupp T hT
    rw [create_annihilate_apply hne']
    by_cases hc : (w₁, σ) ∈ T ∧ (w₂, σ) ∉ T
    · rw [ite_eq_left hc]
      have hT'_zero : ψ_c (hopTo (w₂, σ) (w₁, σ) T) = 0 := by
        by_contra hT'
        obtain ⟨hndT', _⟩ := hsupp _ hT'
        have hem : emptySites T = ∅ := by
          rw [← Finset.card_eq_zero]
          have hsum := card_emptySites_of_noDouble hndT
          omega
        have hw₂_not_empty : w₂ ∉ emptySites T := by simp [hem]
        simp only [emptySites, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hw₂_not_empty
        fin_cases σ
        · rcases hw₂_not_empty with h0 | h1
          · exact absurd h0 hc.2
          · refine hndT' w₂ ⟨Finset.mem_insert_self _ _, ?_⟩
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), h1⟩)
        · rcases hw₂_not_empty with h0 | h1
          · refine hndT' w₂ ⟨?_, Finset.mem_insert_self _ _⟩
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), h0⟩)
          · exact absurd h1 hc.2
      simp [hT'_zero]
    · simp [hc]

private lemma mem_pullBoxCfg {d L m : ℕ} (Q : Box d) (shifts : Fin m → Site d L)
    (i : Fin m) (p : ↥Q.sites × Fin 2) (R : Finset (Site d L × Fin 2)) :
    p ∈ pullBoxCfg Q shifts i R ↔ (shifts i + toTorus L p.1.1, p.2) ∈ R := by
  unfold pullBoxCfg
  rw [Finset.mem_filter]
  simp [embBoxSite]

private lemma hop_cross_part_zero {d L m : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    {g : Finset (Site d L × Fin 2) → ℝ}
    {φ : Fin m → Fock (↥Q.sites × Fin 2)} {k_Q : ℕ}
    (hφ : ∀ (i : Fin m) (S : Finset (↥Q.sites × Fin 2)), φ i S ≠ 0 → S.card = k_Q)
    (ψ_c : Fock (ComplSite Q shifts × Fin 2))
    {x y : Site d L} {i : Fin m}
    (hcross : (x ∈ boxImg Q shifts i ∧ y ∉ boxImg Q shifts i) ∨
      (x ∉ boxImg Q shifts i ∧ y ∈ boxImg Q shifts i))
    (σ : Fin 2) :
    ⟪tileVec Q shifts g φ ψ_c,
      (create (x, σ) * annihilate (y, σ)) (tileVec Q shifts g φ ψ_c)⟫_ℂ = 0 := by
  have hxy : x ≠ y := by
    rintro rfl
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  have hne : ((x, σ) : Site d L × Fin 2) ≠ (y, σ) := fun h => hxy (Prod.mk.inj h).1
  set Ψ := tileVec Q shifts g φ ψ_c
  have hΨ_card : ∀ R : Finset (Site d L × Fin 2), Ψ R ≠ 0 →
      (pullBoxCfg Q shifts i R).card = k_Q := by
    intro R hR
    have hfi : φ i (pullBoxCfg Q shifts i R) ≠ 0 := fun hz => hR (by
      dsimp only [Ψ, tileVec]
      have hpz : (∏ j : Fin m, φ j (pullBoxCfg Q shifts j R)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      simp [hpz])
    exact hφ i _ hfi
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun R _ => ?_
  by_cases hR : Ψ R = 0
  · simp [hR]
  · rw [create_annihilate_apply hne]
    by_cases hc : (x, σ) ∈ R ∧ (y, σ) ∉ R
    · rw [ite_eq_left hc]
      have hcardR := hΨ_card R hR
      have hR' : Ψ (hopTo (y, σ) (x, σ) R) = 0 := by
        by_contra hR'_ne
        have hcardR' := hΨ_card _ hR'_ne
        rcases hcross with ⟨hx_in, hy_out⟩ | ⟨hx_out, hy_in⟩
        · rcases Finset.mem_image.mp hx_in with ⟨u, hu, rfl⟩
          let u₀ : ↥Q.sites := ⟨u, hu⟩
          have hu₀_mem : (u₀, σ) ∈ pullBoxCfg Q shifts i R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩
          have hpull : pullBoxCfg Q shifts i (hopTo (y, σ) (shifts i + toTorus L u, σ) R) =
              (pullBoxCfg Q shifts i R).erase (u₀, σ) := by
            ext p
            rw [Finset.mem_erase, mem_pullBoxCfg, mem_pullBoxCfg, hopTo, Finset.mem_insert,
              Finset.mem_erase]
            have hvy : (shifts i + toTorus L p.1.1, p.2) ≠ (y, σ) :=
              fun he => hy_out ((Prod.mk.inj he).1 ▸ Finset.mem_image_of_mem _ p.1.2)
            have hvu : (shifts i + toTorus L p.1.1, p.2) = (shifts i + toTorus L u, σ) ↔
                p = (u₀, σ) := by
              refine ⟨fun he => ?_, fun he => by rw [he]⟩
              rcases p with ⟨v, τ⟩
              rcases Prod.mk.inj he with ⟨h1, rfl⟩
              exact Prod.ext (Subtype.ext (shift_toTorus_injOn (shifts i) Q hside v.2 hu h1)) rfl
            simp only [ne_eq, hvy, hvu, false_or]
          rw [hpull] at hcardR'
          have hpos : 1 ≤ (pullBoxCfg Q shifts i R).card := Finset.card_pos.mpr ⟨(u₀, σ), hu₀_mem⟩
          rw [Finset.card_erase_of_mem hu₀_mem] at hcardR'
          omega
        · rcases Finset.mem_image.mp hy_in with ⟨v, hv, rfl⟩
          let v₀ : ↥Q.sites := ⟨v, hv⟩
          have hv₀_not : (v₀, σ) ∉ pullBoxCfg Q shifts i R :=
            fun hm => hc.2 (Finset.mem_filter.mp hm).2
          have hpull : pullBoxCfg Q shifts i (hopTo (shifts i + toTorus L v, σ) (x, σ) R) =
              insert (v₀, σ) (pullBoxCfg Q shifts i R) := by
            ext p
            rw [Finset.mem_insert, mem_pullBoxCfg, mem_pullBoxCfg, hopTo, Finset.mem_insert,
              Finset.mem_erase]
            have hwx : (shifts i + toTorus L p.1.1, p.2) ≠ (x, σ) :=
              fun he => hx_out ((Prod.mk.inj he).1 ▸ Finset.mem_image_of_mem _ p.1.2)
            have hwv : (shifts i + toTorus L p.1.1, p.2) = (shifts i + toTorus L v, σ) ↔
                p = (v₀, σ) := by
              refine ⟨fun he => ?_, fun he => by rw [he]⟩
              rcases p with ⟨w, τ⟩
              rcases Prod.mk.inj he with ⟨h1, rfl⟩
              exact Prod.ext (Subtype.ext (shift_toTorus_injOn (shifts i) Q hside w.2 hv h1)) rfl
            simp only [ne_eq, hwx, hwv, not_false_eq_true, true_and]
          rw [hpull, Finset.card_insert_of_notMem hv₀_not] at hcardR'
          omega
      simp [hR']
    · simp [hc]

/-! #### Proof of `lemma_4_1_state` and `lemma_4_1` -/

private lemma projected_exchangeOp_ge_parts {d L m : ℕ} [NeZero L]
    (hL : IsEvenTorusSize L) (Q : Box d) (shifts : Fin m → Site d L)
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {Ψ : Fock (Site d L × Fin 2)} (hΨ_proj : Ψ ∈ projectedSpace (Site d L)) :
    let G_tor := torusGraph d L
    let G_compl := G_tor.induce {x : Site d L | x ∉ unionImg Q shifts}
    (∑ i : Fin m, (⟪Ψ, (((1 / 2 : ℝ) : ℂ) • ∑ u : ↥Q.sites, ∑ v : ↥Q.sites,
        if (latSubGraph Q.sites).Adj u v then
          singletOp (embBoxSite Q shifts i u) (embBoxSite Q shifts i v)
        else 0) Ψ⟫_ℂ).re) +
      (⟪Ψ, (((1 / 2 : ℝ) : ℂ) • ∑ w₁ : ComplSite Q shifts, ∑ w₂ : ComplSite Q shifts,
        if G_compl.Adj w₁ w₂ then singletOp w₁.1 w₂.1 else 0) Ψ⟫_ℂ).re ≤
      (⟪Ψ, exchangeOp G_tor Ψ⟫_ℂ).re := by
  intro G_tor G_compl
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hbip_tor : Bipartite G_tor := torus_bipartite d L hL.2
  unfold exchangeOp
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum,
    Complex.re_ofReal_mul, Complex.re_sum, ← Finset.mul_sum]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let e := sitePartsEquiv hside hdisj
  have he_inl : ∀ (i : Fin m) (u : ↥Q.sites),
      e (Sum.inl (i, u)) = embBoxSite Q shifts i u := fun _ _ => rfl
  have he_inr : ∀ w : ComplSite Q shifts, e (Sum.inr w) = w.1 := fun _ => rfl
  let F_pair : Site d L → Site d L → ℝ := fun x y =>
    if G_tor.Adj x y then (⟪Ψ, singletOp x y Ψ⟫_ℂ).re else 0
  have hF_nn : ∀ x y, 0 ≤ F_pair x y := fun x y => by
    dsimp only [F_pair]
    by_cases hadj : G_tor.Adj x y
    · rw [ite_eq_left hadj]
      exact singletOp_re_nonneg_of_bipartite hbip_tor hadj hΨ_proj
    · rw [ite_eq_right hadj]
  have hrhs : (∑ x : Site d L, ∑ y : Site d L,
      (⟪Ψ, (if G_tor.Adj x y then singletOp x y else 0) Ψ⟫_ℂ).re) =
    ∑ x : Site d L, ∑ y : Site d L, F_pair x y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [F_pair]
    by_cases hadj : G_tor.Adj x y
    · rw [ite_eq_left hadj, ite_eq_left hadj]
    · rw [ite_eq_right hadj, ite_eq_right hadj, LinearMap.zero_apply, inner_zero_right,
        Complex.zero_re]
  rw [hrhs, ← e.sum_comp]
  conv_rhs => enter [2, a]; rw [← e.sum_comp]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hnn1 : 0 ≤ ∑ p₁ : Fin m × ↥Q.sites, ∑ w₂ : ComplSite Q shifts,
      F_pair (e (Sum.inl p₁)) (e (Sum.inr w₂)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF_nn _ _
  have hnn2 : 0 ≤ ∑ w₁ : ComplSite Q shifts, ∑ p₂ : Fin m × ↥Q.sites,
      F_pair (e (Sum.inr w₁)) (e (Sum.inl p₂)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF_nn _ _
  have hcompl_eq : (∑ w₁ : ComplSite Q shifts, ∑ w₂ : ComplSite Q shifts,
      (⟪Ψ, (if G_compl.Adj w₁ w₂ then singletOp w₁.1 w₂.1 else 0) Ψ⟫_ℂ).re) =
    ∑ w₁ : ComplSite Q shifts, ∑ w₂ : ComplSite Q shifts,
      F_pair (e (Sum.inr w₁)) (e (Sum.inr w₂)) := by
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    have hadj_c : G_compl.Adj w₁ w₂ ↔ G_tor.Adj w₁.1 w₂.1 := Iff.rfl
    dsimp only [F_pair]
    rw [he_inr w₁, he_inr w₂]
    by_cases h : G_tor.Adj w₁.1 w₂.1
    · rw [ite_eq_left (hadj_c.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hadj_c.mp h), ite_eq_right h, LinearMap.zero_apply,
        inner_zero_right, Complex.zero_re]
  have hboxes_le : (∑ i : Fin m, ∑ u : ↥Q.sites, ∑ v : ↥Q.sites,
      (⟪Ψ, (if (latSubGraph Q.sites).Adj u v then
        singletOp (embBoxSite Q shifts i u) (embBoxSite Q shifts i v) else 0) Ψ⟫_ℂ).re) ≤
    ∑ p₁ : Fin m × ↥Q.sites, ∑ p₂ : Fin m × ↥Q.sites,
      F_pair (e (Sum.inl p₁)) (e (Sum.inl p₂)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j : Fin m => ∑ p₁ : ↥Q.sites, ∑ p₂ : ↥Q.sites,
        F_pair (e (Sum.inl (i, p₁))) (e (Sum.inl (j, p₂))))
      (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF_nn _ _)
      (Finset.mem_univ i))
    refine le_of_eq (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
    have hadj_iff : (latSubGraph Q.sites).Adj u v ↔
        G_tor.Adj (embBoxSite Q shifts i u) (embBoxSite Q shifts i v) :=
      shift_toTorus_adj_iff (shifts i) Q hL3 hside u v
    dsimp only [F_pair]
    rw [he_inl i u, he_inl i v]
    by_cases h : (latSubGraph Q.sites).Adj u v
    · rw [ite_eq_left h, ite_eq_left (hadj_iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hadj_iff.mpr h), LinearMap.zero_apply,
        inner_zero_right, Complex.zero_re]
  linarith

private lemma tileVec_supp {d L m n : ℕ} [NeZero L] {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    (hnQ : n ≤ Q.sites.card)
    (g : Finset (Site d L × Fin 2) → ℝ)
    {φ : Fin m → Fock (↥Q.sites × Fin 2)}
    (hφ_supp : ∀ (i : Fin m) (S : Finset (↥Q.sites × Fin 2)),
      φ i S ≠ 0 → NoDouble S ∧ S.card = Q.sites.card - n)
    {ψ_c : Fock (ComplSite Q shifts × Fin 2)}
    (hψc_supp : ∀ T : Finset (ComplSite Q shifts × Fin 2),
      ψ_c T ≠ 0 → NoDouble T ∧ T.card = Fintype.card (ComplSite Q shifts))
    (R : Finset (Site d L × Fin 2)) (hR : tileVec Q shifts g φ ψ_c R ≠ 0) :
    NoDouble R ∧ R.card = Fintype.card (Site d L) - m * n ∧
      emptySites R ⊆ unionImg Q shifts := by
  have hbox_nz : ∀ i : Fin m, φ i (pullBoxCfg Q shifts i R) ≠ 0 := fun i hz => hR (by
    dsimp only [tileVec]
    have hpz : (∏ j : Fin m, φ j (pullBoxCfg Q shifts j R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [hpz])
  have hc_nz : ψ_c (pullComplCfg Q shifts R) ≠ 0 := fun hz => hR (by
    dsimp only [tileVec]; simp [hz])
  have hbox_s : ∀ i : Fin m,
      NoDouble (pullBoxCfg Q shifts i R) ∧
        (pullBoxCfg Q shifts i R).card = Q.sites.card - n :=
    fun i => hφ_supp i _ (hbox_nz i)
  obtain ⟨hc_nd, hc_card⟩ := hψc_supp _ hc_nz
  have hcard_Compl_eq : Fintype.card (Site d L) =
      m * Q.sites.card + Fintype.card (ComplSite Q shifts) := by
    have h1 := (Fintype.card_congr (sitePartsEquiv hside hdisj)).symm
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨hx0, hx1⟩
    obtain ⟨p, rfl⟩ := (sitePartsEquiv hside hdisj).surjective x
    rcases p with ⟨i, u⟩ | w
    · exact (hbox_s i).1 u ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
    · exact hc_nd w ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
  · have hcard_R : R.card =
        (∑ i : Fin m, (pullBoxCfg Q shifts i R).card) + (pullComplCfg Q shifts R).card := by
      let E := Tensor.orb (sitePartsEquiv hside hdisj)
      have hbij : R.card = (Finset.univ.filter fun q :
          ((Fin m × ↥Q.sites) × Fin 2) ⊕ (ComplSite Q shifts × Fin 2) => E q ∈ R).card := by
        symm
        refine Finset.card_nbij' E E.symm
          (fun q hq => (Finset.mem_filter.mp hq).2)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [E.apply_symm_apply]; exact hr⟩)
          (fun q _ => E.symm_apply_apply q)
          (fun r _ => E.apply_symm_apply r)
      rw [hbij]
      have hsum_card :
          (Finset.univ.filter fun q :
            ((Fin m × ↥Q.sites) × Fin 2) ⊕ (ComplSite Q shifts × Fin 2) => E q ∈ R).card =
          (Finset.univ.filter fun a : (Fin m × ↥Q.sites) × Fin 2 =>
            E (Sum.inl a) ∈ R).card +
          (Finset.univ.filter fun b : ComplSite Q shifts × Fin 2 =>
            E (Sum.inr b) ∈ R).card := by
        simp only [Finset.card_filter, Fintype.sum_sum_type]
      rw [hsum_card]
      congr 1
      rw [Finset.card_filter]
      let e_prod : ((Fin m × ↥Q.sites) × Fin 2) ≃ (Fin m × (↥Q.sites × Fin 2)) :=
        Equiv.prodAssoc _ _ _
      rw [← e_prod.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pullBoxCfg, Finset.card_filter]
      rfl
    rw [hcard_R, Finset.sum_congr rfl (fun i _ => (hbox_s i).2), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hc_card]
    have hsub : m * (Q.sites.card - n) = m * Q.sites.card - m * n := Nat.mul_sub _ _ _
    have hmn_mq : m * n ≤ m * Q.sites.card := Nat.mul_le_mul_left m hnQ
    omega
  · intro x hx
    by_contra hxV
    let w : ComplSite Q shifts := ⟨x, hxV⟩
    have hem_c : emptySites (pullComplCfg Q shifts R) = ∅ := by
      rw [← Finset.card_eq_zero]
      have hsum := card_emptySites_of_noDouble hc_nd
      omega
    have hw_not : w ∉ emptySites (pullComplCfg Q shifts R) := by simp [hem_c]
    have hxe := (Finset.mem_filter.mp hx).2
    refine hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · intro h0; exact hxe.1 (Finset.mem_filter.mp h0).2
    · intro h1; exact hxe.2 (Finset.mem_filter.mp h1).2

private lemma tileVec_hoppingOp_eq {d L m k_Q : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    (hg_hop : ∀ a b R, b ∈ R → a ∉ R →
      hopAmp (stdSign (Site d L × Fin 2)) a b R =
        g (hopTo a b R) * g R * hopAmp (tiledSignRule hside hdisj) a b R)
    {φ : Fin m → Fock (↥Q.sites × Fin 2)}
    (hφ_card : ∀ (i : Fin m) (S : Finset (↥Q.sites × Fin 2)), φ i S ≠ 0 → S.card = k_Q)
    {ψ_c : Fock (ComplSite Q shifts × Fin 2)}
    (hψc_supp : ∀ T : Finset (ComplSite Q shifts × Fin 2),
      ψ_c T ≠ 0 → NoDouble T ∧ T.card = Fintype.card (ComplSite Q shifts)) :
    let Ψ := tileVec Q shifts g φ ψ_c
    ⟪Ψ, hoppingOp (torusGraph d L) Ψ⟫_ℂ =
      ∑ i : Fin m, ⟪Ψ,
        (-∑ u : ↥Q.sites, ∑ v : ↥Q.sites, if (latSubGraph Q.sites).Adj u v then
          ∑ σ : Fin 2,
            create (embBoxSite Q shifts i u, σ) * annihilate (embBoxSite Q shifts i v, σ)
        else 0) Ψ⟫_ℂ := by
  intro Ψ
  unfold hoppingOp
  rw [LinearMap.neg_apply, inner_neg_right]
  simp_rw [LinearMap.neg_apply, inner_neg_right]
  rw [Finset.sum_neg_distrib]
  congr 1
  simp_rw [LinearMap.sum_apply, inner_sum]
  let e := sitePartsEquiv hside hdisj
  have he_inr : ∀ w : ComplSite Q shifts, e (Sum.inr w) = w.1 := fun _ => rfl
  rw [← e.sum_comp]
  conv_lhs => enter [2, a]; rw [← e.sum_comp]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hinl_inr : (∑ p₁ : Fin m × ↥Q.sites, ∑ w₂ : ComplSite Q shifts,
      ⟪Ψ, (if (torusGraph d L).Adj (e (Sum.inl p₁)) (e (Sum.inr w₂)) then
        ∑ σ : Fin 2, create (e (Sum.inl p₁), σ) * annihilate (e (Sum.inr w₂), σ) else 0) Ψ⟫_ℂ) =
      0 := by
    refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun w₂ _ => ?_
    by_cases hadj : (torusGraph d L).Adj (e (Sum.inl p₁)) (e (Sum.inr w₂))
    · rw [ite_eq_left hadj, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact hop_cross_part_zero hside hφ_card ψ_c
        (Or.inl ⟨embBoxSite_mem_boxImg Q shifts p₁.1 p₁.2,
          fun hm => w₂.2 (Finset.mem_biUnion.mpr ⟨p₁.1, Finset.mem_univ _, hm⟩)⟩) σ
    · rw [ite_eq_right hadj, LinearMap.zero_apply, inner_zero_right]
  have hinr_inl : (∑ w₁ : ComplSite Q shifts, ∑ p₂ : Fin m × ↥Q.sites,
      ⟪Ψ, (if (torusGraph d L).Adj (e (Sum.inr w₁)) (e (Sum.inl p₂)) then
        ∑ σ : Fin 2, create (e (Sum.inr w₁), σ) * annihilate (e (Sum.inl p₂), σ) else 0) Ψ⟫_ℂ) =
      0 := by
    refine Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
    by_cases hadj : (torusGraph d L).Adj (e (Sum.inr w₁)) (e (Sum.inl p₂))
    · rw [ite_eq_left hadj, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact hop_cross_part_zero hside hφ_card ψ_c
        (Or.inr ⟨fun hm => w₁.2 (Finset.mem_biUnion.mpr ⟨p₂.1, Finset.mem_univ _, hm⟩),
          embBoxSite_mem_boxImg Q shifts p₂.1 p₂.2⟩) σ
    · rw [ite_eq_right hadj, LinearMap.zero_apply, inner_zero_right]
  have hinr_inr : (∑ w₁ : ComplSite Q shifts, ∑ w₂ : ComplSite Q shifts,
      ⟪Ψ, (if (torusGraph d L).Adj (e (Sum.inr w₁)) (e (Sum.inr w₂)) then
        ∑ σ : Fin 2, create (e (Sum.inr w₁), σ) * annihilate (e (Sum.inr w₂), σ) else 0) Ψ⟫_ℂ) =
      0 := by
    refine Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => ?_
    by_cases hadj : (torusGraph d L).Adj (e (Sum.inr w₁)) (e (Sum.inr w₂))
    · rw [ite_eq_left hadj, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hne_w : w₁ ≠ w₂ := fun he => (torusGraph d L).ne_of_adj hadj (congrArg Subtype.val he)
      have hcl := isComplLift_create_annihilate hside hdisj hg_sq hg_hop w₁ w₂ σ σ
      rw [he_inr w₁, he_inr w₂]
      dsimp only [Ψ]
      rw [hcl, tileVec_inner hside hdisj hg_sq, hop_compl_undoped_zero hψc_supp hne_w σ, mul_zero]
    · rw [ite_eq_right hadj, LinearMap.zero_apply, inner_zero_right]
  rw [hinl_inr, add_zero, hinr_inl, hinr_inr, add_zero, add_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hadj_iff : (torusGraph d L).Adj (e (Sum.inl (i, u))) (e (Sum.inl (i, v))) ↔
        (latSubGraph Q.sites).Adj u v :=
      (shift_toTorus_adj_iff (shifts i) Q hL3 hside u v).symm
    by_cases h : (latSubGraph Q.sites).Adj u v
    · rw [ite_eq_left (hadj_iff.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (mt hadj_iff.mp h), ite_eq_right h]
  · intro j _ hji
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hadj : (torusGraph d L).Adj (e (Sum.inl (i, u))) (e (Sum.inl (j, v)))
    · rw [ite_eq_left hadj, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      exact hop_cross_part_zero hside hφ_card ψ_c
        (Or.inl ⟨embBoxSite_mem_boxImg Q shifts i u, fun hm =>
          Finset.disjoint_left.mp (hdisj hji.symm) hm (embBoxSite_mem_boxImg Q shifts j v)⟩) σ
    · rw [ite_eq_right hadj, LinearMap.zero_apply, inner_zero_right]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma tJOp_stateExpect_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (J : ℝ)
    (ρ : Module.End ℂ (Fock (W × Fin 2))) :
    stateExpect (tJOp G J) ρ =
      stateExpect (projectionOp W * hoppingOp G * projectionOp W) ρ -
        J * stateExpect (exchangeOp G) ρ := by
  have hrew : tJOp G J = projectionOp W * hoppingOp G * projectionOp W -
      (J : ℂ) • exchangeOp G := by
    unfold tJOp exchangeOp
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    push_cast
    ring
  rw [hrew]
  unfold stateExpect
  rw [sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul]

private lemma stateExpect_projection_sandwich {W : Type*} [Fintype W] [DecidableEq W]
    (A : Module.End ℂ (Fock (W × Fin 2)))
    {ρ : Module.End ℂ (Fock (W × Fin 2))} (hpos : ρ.IsPositive)
    (hrange : LinearMap.range ρ ≤ projectedSpace W) :
    stateExpect (projectionOp W * A * projectionOp W) ρ = stateExpect A ρ := by
  obtain ⟨K, ξ, hξ_mem, hρ_eq⟩ := state_eq_sum_pureState hpos
  rw [hρ_eq, stateExpect_sum_right', stateExpect_sum_right']
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ξ k ∈ projectedSpace W := hrange (hξ_mem k)
  rw [stateExpect_pureState, stateExpect_pureState, Module.End.mul_apply,
    Module.End.mul_apply, projectionOp_eq_self hk, PiLp.inner_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have hprojS : projectionOp W (A (ξ k)) S = if NoDouble S then A (ξ k) S else 0 := rfl
  rw [hprojS]
  by_cases hnd : NoDouble S
  · rw [ite_eq_left hnd]
  · rw [ite_eq_right hnd, hk S hnd, inner_zero_left, inner_zero_left]

private def tiledDensityOp {d L m K : ℕ} [NeZero L]
    (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ)
    (ξ : Fin K → Fock (↥Q.sites × Fin 2))
    (ψ_c : Fock (ComplSite Q shifts × Fin 2)) :
    Module.End ℂ (Fock (Site d L × Fin 2)) :=
  ∑ α : Fin m → Fin K, pureState (tileVec Q shifts g (fun i => ξ (α i)) ψ_c)

private lemma tiledDensityOp_isPositive {d L m K : ℕ} [NeZero L]
    (Q : Box d) (shifts : Fin m → Site d L)
    (g : Finset (Site d L × Fin 2) → ℝ)
    (ξ : Fin K → Fock (↥Q.sites × Fin 2))
    (ψ_c : Fock (ComplSite Q shifts × Fin 2)) :
    (tiledDensityOp Q shifts g ξ ψ_c).IsPositive :=
  isPositive_sum_pureState Finset.univ _

private lemma tiledDensityOp_trace {d L m K : ℕ} [NeZero L]
    {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    {ξ : Fin K → Fock (↥Q.sites × Fin 2)} (hξ_norm : ∑ k : Fin K, ‖ξ k‖ ^ 2 = 1)
    {ψ_c : Fock (ComplSite Q shifts × Fin 2)} (hψc_norm : ‖ψ_c‖ ^ 2 = 1) :
    LinearMap.trace ℂ (Fock (Site d L × Fin 2)) (tiledDensityOp Q shifts g ξ ψ_c) = 1 := by
  unfold tiledDensityOp
  rw [map_sum]
  simp_rw [trace_pureState, tileVec_norm_sq hside hdisj hg_sq, hψc_norm, mul_one]
  rw [← Complex.ofReal_sum, ← Fintype.prod_sum (fun (_ : Fin m) (k : Fin K) => ‖ξ k‖ ^ 2)]
  simp [hξ_norm]

private lemma tiledDensityOp_expect_boxLift {d L m K : ℕ} [NeZero L]
    {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    {σ_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {ξ : Fin K → Fock (↥Q.sites × Fin 2)}
    (hσ_eq : σ_Q = ∑ k : Fin K, pureState (ξ k))
    (hξ_norm : ∑ k : Fin K, ‖ξ k‖ ^ 2 = 1)
    {ψ_c : Fock (ComplSite Q shifts × Fin 2)} (hψc_norm : ‖ψ_c‖ ^ 2 = 1)
    (i : Fin m)
    (A_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2)))
    (A : Module.End ℂ (Fock (Site d L × Fin 2)))
    (hlift : IsBoxLift Q shifts g i A_Q A) :
    stateExpect A (tiledDensityOp Q shifts g ξ ψ_c) = stateExpect A_Q σ_Q := by
  unfold tiledDensityOp
  rw [stateExpect_sum_right', hσ_eq, stateExpect_sum_right']
  simp_rw [stateExpect_pureState]
  let F : Fin m → Fin K → ℝ := fun j k =>
    if j = i then (⟪ξ k, A_Q (ξ k)⟫_ℂ).re else ‖ξ k‖ ^ 2
  have hψc_inn : ⟪ψ_c, ψ_c⟫_ℂ = 1 := by
    have h1 : ‖ψ_c‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hψc_norm
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  have hterm : ∀ α : Fin m → Fin K,
      (⟪tileVec Q shifts g (fun j => ξ (α j)) ψ_c,
        A (tileVec Q shifts g (fun j => ξ (α j)) ψ_c)⟫_ℂ).re =
        ∏ j : Fin m, F j (α j) := fun α => by
    rw [hlift, tileVec_inner hside hdisj hg_sq, hψc_inn, mul_one,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have herase : (∏ j ∈ Finset.univ.erase i,
        ⟪ξ (α j), Function.update (fun j' => ξ (α j')) i (A_Q (ξ (α i))) j⟫_ℂ) =
      (((∏ j ∈ Finset.univ.erase i, ‖ξ (α j)‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [herase, mul_comm, Complex.re_ofReal_mul, mul_comm,
      ← Finset.mul_prod_erase Finset.univ (fun j => F j (α j)) (Finset.mem_univ i)]
    dsimp only [F]
    rw [ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∑ k : Fin K, F i k) = ∑ k : Fin K, (⟪ξ k, A_Q (ξ k)⟫_ℂ).re := by simp [F]
  have hj_one : (∏ j ∈ Finset.univ.erase i, ∑ k : Fin K, F j k) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp [F, Finset.ne_of_mem_erase hj, hξ_norm]
  rw [hi, hj_one, mul_one]

private lemma tiledDensityOp_expect_complLift {d L m K : ℕ} [NeZero L]
    {Q : Box d} {shifts : Fin m → Site d L}
    (hside : ∀ j, Q.side j < L)
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (boxImg Q shifts i₁) (boxImg Q shifts i₂))
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    {ξ : Fin K → Fock (↥Q.sites × Fin 2)} (hξ_norm : ∑ k : Fin K, ‖ξ k‖ ^ 2 = 1)
    (ψ_c : Fock (ComplSite Q shifts × Fin 2))
    (A_c : Module.End ℂ (Fock (ComplSite Q shifts × Fin 2)))
    (A : Module.End ℂ (Fock (Site d L × Fin 2)))
    (hlift : IsComplLift Q shifts g A_c A) :
    stateExpect A (tiledDensityOp Q shifts g ξ ψ_c) = (⟪ψ_c, A_c ψ_c⟫_ℂ).re := by
  unfold tiledDensityOp
  rw [stateExpect_sum_right']
  simp_rw [stateExpect_pureState]
  have hterm : ∀ α : Fin m → Fin K,
      (⟪tileVec Q shifts g (fun j => ξ (α j)) ψ_c,
        A (tileVec Q shifts g (fun j => ξ (α j)) ψ_c)⟫_ℂ).re =
        (∏ j : Fin m, ‖ξ (α j)‖ ^ 2) * (⟪ψ_c, A_c ψ_c⟫_ℂ).re := fun α => by
    rw [hlift, tileVec_inner hside hdisj hg_sq]
    have hprod : (∏ j : Fin m, ⟪ξ (α j), ξ (α j)⟫_ℂ) =
        (((∏ j : Fin m, ‖ξ (α j)‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hprod, Complex.re_ofReal_mul]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (k : Fin K) => ‖ξ k‖ ^ 2)]
  simp [hξ_norm]

private lemma tiledDensityOp_basisProb {d L m K : ℕ} [NeZero L]
    {Q : Box d} {shifts : Fin m → Site d L}
    {g : Finset (Site d L × Fin 2) → ℝ} (hg_sq : ∀ R, g R * g R = 1)
    {σ_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))}
    {ξ : Fin K → Fock (↥Q.sites × Fin 2)}
    (hσ_eq : σ_Q = ∑ k : Fin K, pureState (ξ k))
    (ψ_c : Fock (ComplSite Q shifts × Fin 2))
    (R : Finset (Site d L × Fin 2)) :
    basisProb (tiledDensityOp Q shifts g ξ ψ_c) R =
      (∏ j : Fin m, basisProb σ_Q (pullBoxCfg Q shifts j R)) *
        ‖ψ_c (pullComplCfg Q shifts R)‖ ^ 2 := by
  unfold tiledDensityOp
  rw [basisProb_sum]
  simp_rw [basisProb_pureState]
  have hterm : ∀ α : Fin m → Fin K,
      ‖tileVec Q shifts g (fun j => ξ (α j)) ψ_c R‖ ^ 2 =
        (∏ j : Fin m, ‖ξ (α j) (pullBoxCfg Q shifts j R)‖ ^ 2) *
          ‖ψ_c (pullComplCfg Q shifts R)‖ ^ 2 := fun α => by
    dsimp only [tileVec]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sq (g R), hg_sq R, one_mul, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  rw [← Finset.sum_mul,
    ← Fintype.prod_sum (fun (j : Fin m) (k : Fin K) => ‖ξ k (pullBoxCfg Q shifts j R)‖ ^ 2)]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hσ_eq, basisProb_sum]
  simp_rw [basisProb_pureState]

/-- **State-level Lemma 4.1 (`lemma_4_1_state`):**
Tiles `m ≥ 1` disjoint translates of an `n`-hole projected state `σ_Q` on an open box `Q`
(with sides in `[q, 2q]`) together with an optimal undoped state on the complement into an even
torus `Λ` of side `L > 2q`, bounding `stateDopingY` and preserving marginal occupation and
conditional spin expectations on every translate. -/
theorem lemma_4_1_state (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q m n L : ℕ) [NeZero L] (U : ℝ) (Q : Box d.toNat)
        (shifts : Fin m → Site d.toNat L)
        (σ_Q : Module.End ℂ (Fock (↥Q.sites × Fin 2))),
        1 ≤ q → (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
        1 ≤ m → 1 ≤ n → n ≤ Q.sites.card →
        IsEvenTorusSize L → 2 * q < L → 0 < U →
        Pairwise (fun i₁ i₂ => Disjoint
          (Q.sites.image fun x => shifts i₁ + toTorus L x)
          (Q.sites.image fun x => shifts i₂ + toTorus L x)) →
        σ_Q.IsPositive →
        LinearMap.trace ℂ (Fock (↥Q.sites × Fin 2)) σ_Q = 1 →
        LinearMap.range σ_Q ≤
          projectedSpace ↥Q.sites ⊓
            electronSector (↥Q.sites × Fin 2) (Q.sites.card - n) →
        ∃ ρ_tiled : Module.End ℂ (Fock (Site d.toNat L × Fin 2)),
          m * n ≤ torusSites d L ∧
          ρ_tiled.IsPositive ∧
          LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ_tiled = 1 ∧
          LinearMap.range ρ_tiled ≤
            projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - m * n) ∧
          stateDopingY d L U (m * n) ρ_tiled ≤
            (m : ℝ) * (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ_Q +
              exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) +
              C * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ∧
          (∀ S : Finset (Site d.toNat L × Fin 2), basisProb ρ_tiled S ≠ 0 →
            emptySites S ⊆ Finset.univ.biUnion
              (fun i : Fin m => Q.sites.image fun x => shifts i + toTorus L x)) ∧
          (∀ (i : Fin m) (S_Q : Finset (↥Q.sites × Fin 2)),
            (∑ S : Finset (Site d.toNat L × Fin 2) with
                (Finset.univ.filter fun p : ↥Q.sites × Fin 2 =>
                  (shifts i + toTorus L p.1.1, p.2) ∈ S) = S_Q,
              basisProb ρ_tiled S) = basisProb σ_Q S_Q) ∧
          (∀ (i : Fin m) (X_Q W_Q : Finset ↥Q.sites),
            (∑ X : Finset (Site d.toNat L) with
                (Finset.univ.filter fun u : ↥Q.sites =>
                  shifts i + toTorus L u.1 ∈ X) = X_Q,
              holeSetProb ρ_tiled X *
                condBoxSpinSq ρ_tiled X
                  (W_Q.image fun u : ↥Q.sites => shifts i + toTorus L u.1)) =
            holeSetProb σ_Q X_Q * condBoxSpinSq σ_Q X_Q W_Q) := by
  obtain ⟨C_exc, hC_exc, hexc⟩ := exchange_excision_two_sided d
  let C_bdry : ℝ := 2 * (d.toNat : ℝ) * (2 : ℝ) ^ d.toNat
  have hC_bdry_pos : 0 < C_bdry := by
    dsimp only [C_bdry]; cases d <;> norm_num [Dim.toNat]
  refine ⟨C_exc * C_bdry, mul_pos hC_exc hC_bdry_pos, ?_⟩
  intro q m n L _ U Q shifts σ_Q hq hQ hm hn1 hnQ hL h2qL hU hdisj hpos_Q htr_Q hsupp_Q
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hside : ∀ j, Q.side j < L := fun j => lt_of_le_of_lt (hQ j).2 h2qL
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  set V := unionImg Q shifts
  have hcard_Site : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard_V : V.card = m * Q.sites.card := by
    dsimp only [V, unionImg]
    rw [Finset.card_biUnion (s := Finset.univ) (t := boxImg Q shifts)
      (fun i₁ _ i₂ _ hne => hdisj hne)]
    have h1 : ∀ i : Fin m, (boxImg Q shifts i).card = Q.sites.card := fun i =>
      Finset.card_image_of_injOn (shift_toTorus_injOn (shifts i) Q hside)
    simp [h1]
  have hV_le_N : V.card ≤ torusSites d L := by
    rw [← hcard_Site]
    exact Finset.card_le_univ V
  have hmn_le_N : m * n ≤ torusSites d L :=
    (Nat.mul_le_mul_left m hnQ).trans (hcard_V ▸ hV_le_N)
  -- Decompose `σ_Q` into eigenvectors `ξ k` and pick an optimal undoped vector `ψ_c` on `Vᶜ`
  obtain ⟨K, ξ, hξ_range, hσ_eq⟩ := state_eq_sum_pureState hpos_Q
  have hξ_norm : ∑ k : Fin K, ‖ξ k‖ ^ 2 = 1 := by
    have htr' := htr_Q
    rw [hσ_eq, map_sum] at htr'
    simp_rw [trace_pureState] at htr'
    rw [← Complex.ofReal_sum] at htr'
    exact Complex.ofReal_injective (htr'.trans Complex.ofReal_one.symm)
  have hξ_supp : ∀ (k : Fin K) (S : Finset (↥Q.sites × Fin 2)),
      ξ k S ≠ 0 → NoDouble S ∧ S.card = Q.sites.card - n := by
    intro k S hS
    have hm_sub := Submodule.mem_inf.mp (hsupp_Q (hξ_range k))
    exact ⟨by_contra fun hnd => hS (hm_sub.1 S hnd),
      by_contra fun hc => hS (hm_sub.2 S hc)⟩
  let G_tor := torusGraph d.toNat L
  let G_compl := G_tor.induce {x : Site d.toNat L | x ∉ V}
  have hbip_tor : Bipartite G_tor := torus_bipartite d.toNat L hL.2
  have hbip_compl : Bipartite G_compl := by
    rcases hbip_tor with ⟨ε, hε⟩
    exact ⟨fun x => ε x.1, fun x y hxy => hε x.1 y.1 hxy⟩
  obtain ⟨ψ_c, hψc_supp, hψc_norm, hψc_ex⟩ := exists_undoped_max_vec G_compl hbip_compl
  -- Gauge between `tiledSignRule` and `stdSign`
  obtain ⟨g, hg_sq, hg_hop⟩ :=
    exists_hopGauge (tiledSignRule hside hdisj) (stdSign (Site d.toNat L × Fin 2))
  let Ψ_vec : (Fin m → Fin K) → Fock (Site d.toNat L × Fin 2) :=
    fun α => tileVec Q shifts g (fun i => ξ (α i)) ψ_c
  -- Support of each `Ψ_vec α`
  have hΨ_supp : ∀ (α : Fin m → Fin K) (R : Finset (Site d.toNat L × Fin 2)),
      Ψ_vec α R ≠ 0 →
        NoDouble R ∧ R.card = torusSites d L - m * n ∧
        emptySites R ⊆ V := fun α R hR => by
    rw [← hcard_Site]
    exact tileVec_supp hside hdisj hnQ g (fun i => hξ_supp (α i)) hψc_supp R hR
  have hΨ_mem : ∀ α : Fin m → Fin K,
      Ψ_vec α ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - m * n) := by
    intro α
    refine ⟨fun R hnd => by_contra fun hnz => hnd (hΨ_supp α R hnz).1,
      fun R hc => by_contra fun hnz => hc (hΨ_supp α R hnz).2.1⟩
  -- Positivity, trace = 1, and range of `tiledDensityOp Q shifts g ξ ψ_c`
  have hpos_tiled : (tiledDensityOp Q shifts g ξ ψ_c).IsPositive :=
    tiledDensityOp_isPositive Q shifts g ξ ψ_c
  have htr_tiled : LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2))
      (tiledDensityOp Q shifts g ξ ψ_c) = 1 :=
    tiledDensityOp_trace hside hdisj hg_sq hξ_norm hψc_norm
  have hrange_tiled : LinearMap.range (tiledDensityOp Q shifts g ξ ψ_c) ≤
      projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - m * n) := by
    rintro _ ⟨v, rfl⟩
    unfold tiledDensityOp
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun α _ => ?_
    dsimp only [pureState, LinearMap.coe_mk, AddHom.coe_mk]
    exact Submodule.smul_mem _ _ (hΨ_mem α)
  -- Property 6: `basisProb (tiledDensityOp ...) S ≠ 0 → emptySites S ⊆ V`
  have hprop_holes : ∀ S : Finset (Site d.toNat L × Fin 2),
      basisProb (tiledDensityOp Q shifts g ξ ψ_c) S ≠ 0 → emptySites S ⊆ V := by
    intro S hnz
    unfold tiledDensityOp at hnz
    rw [basisProb_sum] at hnz
    obtain ⟨α, _, hα_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [basisProb_pureState] at hα_nz
    have hΨ_nz : Ψ_vec α S ≠ 0 := fun hz => hα_nz (by simp [Ψ_vec, hz])
    exact (hΨ_supp α S hΨ_nz).2.2
  -- Property 7: marginal `basisProb` on box `i`
  have hprop_marginal : ∀ (i : Fin m) (S_Q : Finset (↥Q.sites × Fin 2)),
      (∑ S : Finset (Site d.toNat L × Fin 2) with pullBoxCfg Q shifts i S = S_Q,
        basisProb (tiledDensityOp Q shifts g ξ ψ_c) S) = basisProb σ_Q S_Q := by
    intro i S_Q
    rw [Finset.sum_filter]
    let α_fn : Fin m → Finset (↥Q.sites × Fin 2) → ℝ := fun j S =>
      if j = i then (if S = S_Q then basisProb σ_Q S else 0) else basisProb σ_Q S
    have hrew : ∀ R : Finset (Site d.toNat L × Fin 2),
        (if pullBoxCfg Q shifts i R = S_Q then
          basisProb (tiledDensityOp Q shifts g ξ ψ_c) R else 0) =
          (∏ j : Fin m, α_fn j (pullBoxCfg Q shifts j R)) *
            ‖ψ_c (pullComplCfg Q shifts R)‖ ^ 2 := by
      intro R
      rw [tiledDensityOp_basisProb hg_sq hσ_eq ψ_c R,
        ← Finset.mul_prod_erase Finset.univ (fun j => α_fn j (pullBoxCfg Q shifts j R))
          (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => basisProb σ_Q (pullBoxCfg Q shifts j R))
          (Finset.mem_univ i)]
      have her : (∏ j ∈ Finset.univ.erase i, α_fn j (pullBoxCfg Q shifts j R)) =
          ∏ j ∈ Finset.univ.erase i, basisProb σ_Q (pullBoxCfg Q shifts j R) :=
        Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [her]
      dsimp only [α_fn]
      rw [ite_eq_left rfl]
      by_cases h : pullBoxCfg Q shifts i R = S_Q <;> simp [h, mul_assoc]
    simp_rw [hrew]
    rw [sum_cfg_prod hside hdisj α_fn (fun T => ‖ψ_c T‖ ^ 2),
      ← EuclideanSpace.norm_sq_eq, hψc_norm, mul_one,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_eq : (∑ S : Finset (↥Q.sites × Fin 2), α_fn i S) = basisProb σ_Q S_Q := by
      simp [α_fn]
    have her_one : (∏ j ∈ Finset.univ.erase i, ∑ S : Finset (↥Q.sites × Fin 2), α_fn j S) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne := Finset.ne_of_mem_erase hj
      simp only [α_fn, hne, ite_false]
      exact sum_basisProb_eq_one htr_Q
    rw [hi_eq, her_one, mul_one]
  -- Property 8: marginal `holeSetProb * condBoxSpinSq` on box `i`
  have hprop_spin : ∀ (i : Fin m) (X_Q W_Q : Finset ↥Q.sites),
      (∑ X : Finset (Site d.toNat L) with
          (Finset.univ.filter fun u : ↥Q.sites => embBoxSite Q shifts i u ∈ X) = X_Q,
        holeSetProb (tiledDensityOp Q shifts g ξ ψ_c) X *
          condBoxSpinSq (tiledDensityOp Q shifts g ξ ψ_c) X
            (W_Q.image (embBoxSite Q shifts i))) =
      holeSetProb σ_Q X_Q * condBoxSpinSq σ_Q X_Q W_Q := by
    intro i X_Q W_Q
    simp_rw [holeSetProb_mul_condBoxSpinSq hpos_tiled, holeSetProb_mul_condBoxSpinSq hpos_Q]
    have hsum_exp :
        (∑ X : Finset (Site d.toNat L) with
            (Finset.univ.filter fun u : ↥Q.sites => embBoxSite Q shifts i u ∈ X) = X_Q,
          stateExpect (holeSetProj X * boxSpinSq (W_Q.image (embBoxSite Q shifts i)))
            (tiledDensityOp Q shifts g ξ ψ_c)) =
        stateExpect
          ((∑ X : Finset (Site d.toNat L) with
              (Finset.univ.filter fun u : ↥Q.sites => embBoxSite Q shifts i u ∈ X) = X_Q,
            holeSetProj X) * boxSpinSq (W_Q.image (embBoxSite Q shifts i)))
          (tiledDensityOp Q shifts g ξ ψ_c) := by
      unfold stateExpect
      rw [← Complex.re_sum, ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsum_exp]
    exact tiledDensityOp_expect_boxLift hside hdisj hg_sq hσ_eq hξ_norm hψc_norm i
      (holeSetProj X_Q * boxSpinSq W_Q) _
      (isBoxLift_mul (isBoxLift_holeSetProj Q shifts g i X_Q)
        (isBoxLift_boxSpinSq hside hdisj hg_sq hg_hop i W_Q))
  -- Property 5: Energy bound on `stateDopingY d L U (m * n) (tiledDensityOp ...)`
  have henergy_bound :
      stateDopingY d L U (m * n) (tiledDensityOp Q shifts g ξ ψ_c) ≤
        (m : ℝ) * (stateExpect (boxHamiltonian Q (exchangeJ U) n) σ_Q +
          exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) +
          (C_exc * C_bdry) * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) := by
    let hopBoxOp (i : Fin m) : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      -∑ u : ↥Q.sites, ∑ v : ↥Q.sites, if (latSubGraph Q.sites).Adj u v then
        ∑ σ : Fin 2, create (embBoxSite Q shifts i u, σ) * annihilate (embBoxSite Q shifts i v, σ)
      else 0
    have hhop_lift : ∀ i : Fin m,
        IsBoxLift Q shifts g i (hoppingOp (latSubGraph Q.sites)) (hopBoxOp i) := fun i => by
      unfold hoppingOp hopBoxOp
      refine isBoxLift_neg (isBoxLift_sum Finset.univ fun u _ =>
        isBoxLift_sum Finset.univ fun v _ => ?_)
      by_cases hadj : (latSubGraph Q.sites).Adj u v
      · simp only [hadj, ite_true]
        exact isBoxLift_sum Finset.univ fun σ _ =>
          isBoxLift_create_annihilate hside hdisj hg_sq hg_hop i u v σ σ
      · simp only [hadj, ite_false]
        exact isBoxLift_zero Q shifts g i
    have hhop_Ψ : ∀ α : Fin m → Fin K,
        ⟪Ψ_vec α, hoppingOp G_tor (Ψ_vec α)⟫_ℂ =
          ∑ i : Fin m, ⟪Ψ_vec α, hopBoxOp i (Ψ_vec α)⟫_ℂ :=
      fun α => tileVec_hoppingOp_eq hL3 hside hdisj hg_sq hg_hop
        (fun j S hS => (hξ_supp (α j) S hS).2) hψc_supp
    have hhop_expect :
        stateExpect (projectionOp (Site d.toNat L) * hoppingOp G_tor *
            projectionOp (Site d.toNat L)) (tiledDensityOp Q shifts g ξ ψ_c) =
          (m : ℝ) * stateExpect (projectionOp ↥Q.sites * hoppingOp (latSubGraph Q.sites) *
            projectionOp ↥Q.sites) σ_Q := by
      rw [stateExpect_projection_sandwich _ hpos_tiled (hrange_tiled.trans inf_le_left),
        stateExpect_projection_sandwich _ hpos_Q (hsupp_Q.trans inf_le_left)]
      have h1 : stateExpect (hoppingOp G_tor) (tiledDensityOp Q shifts g ξ ψ_c) =
          ∑ i : Fin m, stateExpect (hopBoxOp i) (tiledDensityOp Q shifts g ξ ψ_c) := by
        unfold tiledDensityOp
        rw [stateExpect_sum_right']
        simp_rw [stateExpect_pureState]
        change (∑ α : Fin m → Fin K, (⟪Ψ_vec α, hoppingOp G_tor (Ψ_vec α)⟫_ℂ).re) = _
        simp_rw [hhop_Ψ, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [stateExpect_sum_right']
        simp_rw [stateExpect_pureState]
        rfl
      rw [h1, Finset.sum_congr rfl fun i _ =>
        tiledDensityOp_expect_boxLift hside hdisj hg_sq hσ_eq hξ_norm hψc_norm i
          (hoppingOp (latSubGraph Q.sites)) (hopBoxOp i) (hhop_lift i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let exchBoxOp (i : Fin m) : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      ((1 / 2 : ℝ) : ℂ) • ∑ u : ↥Q.sites, ∑ v : ↥Q.sites,
        if (latSubGraph Q.sites).Adj u v then
          singletOp (embBoxSite Q shifts i u) (embBoxSite Q shifts i v)
        else 0
    let exchComplOp : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
      ((1 / 2 : ℝ) : ℂ) • ∑ w₁ : ComplSite Q shifts, ∑ w₂ : ComplSite Q shifts,
        if G_compl.Adj w₁ w₂ then singletOp w₁.1 w₂.1 else 0
    have hexchBox_lift : ∀ i : Fin m,
        IsBoxLift Q shifts g i (exchangeOp (latSubGraph Q.sites)) (exchBoxOp i) := fun i => by
      unfold exchangeOp exchBoxOp
      refine isBoxLift_smul _ (isBoxLift_sum Finset.univ fun u _ =>
        isBoxLift_sum Finset.univ fun v _ => ?_)
      by_cases hadj : (latSubGraph Q.sites).Adj u v
      · simp only [hadj, ite_true]
        exact isBoxLift_singletOp hside hdisj hg_sq hg_hop i u v
      · simp only [hadj, ite_false]
        exact isBoxLift_zero Q shifts g i
    have hexchCompl_lift :
        IsComplLift Q shifts g (exchangeOp G_compl) exchComplOp := by
      unfold exchangeOp exchComplOp
      refine isComplLift_smul _ (isComplLift_sum Finset.univ fun w₁ _ =>
        isComplLift_sum Finset.univ fun w₂ _ => ?_)
      by_cases hadj : G_compl.Adj w₁ w₂
      · simp only [hadj, ite_true]
        exact isComplLift_singletOp hside hdisj hg_sq hg_hop w₁ w₂
      · simp only [hadj, ite_false]
        exact isComplLift_zero Q shifts g
    have hexch_ge :
        (m : ℝ) * stateExpect (exchangeOp (latSubGraph Q.sites)) σ_Q +
            undopedMax G_compl ≤
          stateExpect (exchangeOp G_tor) (tiledDensityOp Q shifts g ξ ψ_c) := by
      have hΨ_exch : ∀ α : Fin m → Fin K,
          (∑ i : Fin m, (⟪Ψ_vec α, exchBoxOp i (Ψ_vec α)⟫_ℂ).re) +
              (⟪Ψ_vec α, exchComplOp (Ψ_vec α)⟫_ℂ).re ≤
            (⟪Ψ_vec α, exchangeOp G_tor (Ψ_vec α)⟫_ℂ).re :=
        fun α => projected_exchangeOp_ge_parts hL Q shifts hside hdisj (hΨ_mem α).1
      have hsum_α :
          (∑ i : Fin m, stateExpect (exchBoxOp i) (tiledDensityOp Q shifts g ξ ψ_c)) +
              stateExpect exchComplOp (tiledDensityOp Q shifts g ξ ψ_c) ≤
            stateExpect (exchangeOp G_tor) (tiledDensityOp Q shifts g ξ ψ_c) := by
        unfold tiledDensityOp
        simp_rw [stateExpect_sum_right', stateExpect_pureState]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun α _ => hΨ_exch α
      have h1 : (∑ i : Fin m, stateExpect (exchBoxOp i) (tiledDensityOp Q shifts g ξ ψ_c)) =
          (m : ℝ) * stateExpect (exchangeOp (latSubGraph Q.sites)) σ_Q := by
        rw [Finset.sum_congr rfl fun i _ =>
          tiledDensityOp_expect_boxLift hside hdisj hg_sq hσ_eq hξ_norm hψc_norm i
            (exchangeOp (latSubGraph Q.sites)) (exchBoxOp i) (hexchBox_lift i),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : stateExpect exchComplOp (tiledDensityOp Q shifts g ξ ψ_c) =
          undopedMax G_compl := by
        rw [tiledDensityOp_expect_complLift hside hdisj hg_sq hξ_norm ψ_c _ _ hexchCompl_lift,
          hψc_ex]
      linarith
    have hboxH_eq :
        stateExpect (boxHamiltonian Q (exchangeJ U) n) σ_Q =
          stateExpect (tJOp (latSubGraph Q.sites) (exchangeJ U)) σ_Q +
            2 * d.toReal * (n : ℝ) := by
      unfold boxHamiltonian stateExpect
      have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
      rw [hd, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, htr_Q, smul_eq_mul, mul_one,
        Complex.add_re, Complex.ofReal_re]
    have hexc_inst := hexc L m (fun i => shiftBox (shifts i) Q) hL (fun _ j => hside j)
    have himg_eq : (fun i : Fin m => (shiftBox (shifts i) Q).sites.image (toTorus L)) =
        boxImg Q shifts := by
      funext i; exact shiftBox_image_toTorus (shifts i) Q
    dsimp only at hexc_inst
    rw [himg_eq] at hexc_inst
    have hdisj_shift : Pairwise fun i₁ i₂ : Fin m =>
        Disjoint ((shiftBox (shifts i₁) Q).sites.image (toTorus L))
          ((shiftBox (shifts i₂) Q).sites.image (toTorus L)) := by
      intro i₁ i₂ hne
      rw [shiftBox_image_toTorus, shiftBox_image_toTorus]
      exact hdisj hne
    have hexc_applied := (abs_le.mp (hexc_inst hdisj_shift)).2
    change undopedMax G_tor - undopedMax G_compl - exchangeDensity d.toNat * (V.card : ℝ) ≤
      C_exc * ∑ i : Fin m, (latBoundaryCard (shiftBox (shifts i) Q).sites : ℝ) at hexc_applied
    simp_rw [latBoundaryCard_shiftBox] at hexc_applied
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_V,
      Nat.cast_mul] at hexc_applied
    have hbdry_pow := box_boundary_le_pow d hq Q hQ
    have hexc_diff :
        undopedMax G_tor - undopedMax G_compl ≤
          (m : ℝ) * (exchangeDensity d.toNat * (Q.sites.card : ℝ) +
            (C_exc * C_bdry) * (q : ℝ) ^ (d.toNat - 1)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul : C_exc * ((m : ℝ) * (latBoundaryCard Q.sites : ℝ)) ≤
          (m : ℝ) * ((C_exc * C_bdry) * (q : ℝ) ^ (d.toNat - 1)) := by
        calc C_exc * ((m : ℝ) * (latBoundaryCard Q.sites : ℝ))
            = (m : ℝ) * (C_exc * (latBoundaryCard Q.sites : ℝ)) := by ring
          _ ≤ (m : ℝ) * (C_exc * (C_bdry * (q : ℝ) ^ (d.toNat - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbdry_pow hC_exc.le) hm_nn
          _ = (m : ℝ) * ((C_exc * C_bdry) * (q : ℝ) ^ (d.toNat - 1)) := by ring
      linarith
    unfold stateDopingY
    rw [tJOp_stateExpect_eq G_tor (exchangeJ U) (tiledDensityOp Q shifts g ξ ψ_c), hhop_expect,
      torusF_zero_eq_neg_mul_undopedMax d L hL hU, hboxH_eq,
      tJOp_stateExpect_eq (latSubGraph Q.sites) (exchangeJ U) σ_Q, Nat.cast_mul]
    have hJ_exch := mul_le_mul_of_nonneg_left hexch_ge hJ_pos.le
    have hJ_diff := mul_le_mul_of_nonneg_left hexc_diff hJ_pos.le
    linarith
  exact ⟨tiledDensityOp Q shifts g ξ ψ_c, hmn_le_N, hpos_tiled, htr_tiled, hrange_tiled,
    henergy_bound, hprop_holes, hprop_marginal, hprop_spin⟩

/-- **Lemma 4.1 (`lem:insert`):**
Inserting `m ≥ 1` disjoint translates of a box `Q` (with sides in `[q, 2q]`) into an even torus
`Λ` of side `L > 2q`. -/
theorem lemma_4_1 (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q m n L : ℕ) [NeZero L] (U : ℝ) (Q : Box d.toNat)
        (shifts : Fin m → Site d.toNat L),
        1 ≤ q → (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
        1 ≤ m → 1 ≤ n → n ≤ Q.sites.card →
        IsEvenTorusSize L → 2 * q < L → 0 < U →
        Pairwise (fun i₁ i₂ => Disjoint
          (Q.sites.image fun x => shifts i₁ + toTorus L x)
          (Q.sites.image fun x => shifts i₂ + toTorus L x)) →
        (1 / (m : ℝ)) * torusY d L U (m * n) - C * exchangeJ U * (q : ℝ) ^ (d.toNat - 1) ≤
          boxEnergy Q (exchangeJ U) n + exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) := by
  obtain ⟨C, hC, hstate⟩ := lemma_4_1_state d
  refine ⟨C, hC, ?_⟩
  intro q m n L _ U Q shifts hq hQ hm hn1 hnQ hL h2qL hU hdisj
  let W := projectedSpace ↥Q.sites ⊓
    electronSector (↥Q.sites × Fin 2) (Q.sites.card - n)
  have hne_W : ({r : ℝ | ∃ v : Fock (↥Q.sites × Fin 2),
      v ∈ W ∧ ‖v‖ = 1 ∧ r = (⟪v, boxHamiltonian Q (exchangeJ U) n v⟫_ℂ).re}).Nonempty := by
    have hle_univ : Q.sites.card - n ≤ (Finset.univ : Finset ↥Q.sites).card := by
      rw [Finset.card_univ, Fintype.card_coe]; omega
    obtain ⟨A_occ, -, hA_card⟩ := Finset.exists_subset_card_eq hle_univ
    let S₀ : Finset (↥Q.sites × Fin 2) := A_occ.image fun u => (u, (0 : Fin 2))
    have hS₀_nd : NoDouble S₀ := by
      rintro u ⟨_, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      cases (Prod.mk.inj heq).2
    have hS₀_card : S₀.card = Q.sites.card - n := by
      rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.mk.inj h).1), hA_card]
    let v₀ : Fock (↥Q.sites × Fin 2) := EuclideanSpace.single S₀ (1 : ℂ)
    have hv₀_W : v₀ ∈ W := by
      refine ⟨fun S hnd => ?_, fun S hc => ?_⟩
      · by_cases h : S = S₀
        · subst h; exact absurd hS₀_nd hnd
        · simp [v₀, h]
      · by_cases h : S = S₀
        · subst h; exact absurd hS₀_card hc
        · simp [v₀, h]
    have hv₀_unit : ‖v₀‖ = 1 := by simp [v₀]
    exact ⟨_, v₀, hv₀_W, hv₀_unit, rfl⟩
  have hbound : (1 / (m : ℝ)) * torusY d L U (m * n) -
      C * exchangeJ U * (q : ℝ) ^ (d.toNat - 1) -
      exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) ≤
      boxEnergy Q (exchangeJ U) n := by
    unfold boxEnergy groundEnergy
    refine le_csInf hne_W ?_
    rintro r ⟨v, hvW, hv1, rfl⟩
    let σ_Q := pureState v
    have hpos_Q : σ_Q.IsPositive := pureState_isPositive v
    have htr_Q : LinearMap.trace ℂ (Fock (↥Q.sites × Fin 2)) σ_Q = 1 := by
      dsimp only [σ_Q]; rw [trace_pureState, hv1, one_pow, Complex.ofReal_one]
    have hrange_Q : LinearMap.range σ_Q ≤ W := by
      rintro _ ⟨χ, rfl⟩; exact W.smul_mem _ hvW
    obtain ⟨ρ_tiled, _, hpos_t, htr_t, hrange_t, henergy_t, -, -, -⟩ :=
      hstate q m n L U Q shifts σ_Q hq hQ hm hn1 hnQ hL h2qL hU hdisj hpos_Q htr_Q hrange_Q
    dsimp only [σ_Q] at henergy_t
    rw [stateExpect_pureState] at henergy_t
    have hY_le : torusY d L U (m * n) ≤ stateDopingY d L U (m * n) ρ_tiled := by
      unfold torusY excessY stateDopingY torusF tJEnergy
      have hF_le := le_stateExpect_of_range
        (tJOp (torusGraph d.toNat L) (exchangeJ U))
        (projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - m * n))
        hpos_t htr_t hrange_t
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdiv : (1 / (m : ℝ)) * torusY d L U (m * n) ≤
        (⟪v, boxHamiltonian Q (exchangeJ U) n v⟫_ℂ).re +
          exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ) +
          C * exchangeJ U * (q : ℝ) ^ (d.toNat - 1) := by
      rw [one_div, inv_mul_le_iff₀ hm_pos]
      exact hY_le.trans henergy_t
    linarith
  linarith

end Lemma41


/-! ### Constant equivalences with `HubbardDoping` (`weylK`, `rhoStar`, `kappa`) -/

private lemma weyl_ballVol_eq_unitBallVol (d : Dim) :
    HubbardDoping.Weyl.ballVol d.toNat = unitBallVol d := by
  unfold HubbardDoping.Weyl.ballVol unitBallVol
  cases d with
  | d2 =>
    change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = Real.pi
    rw [EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  | d3 =>
    change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal = 4 * Real.pi / 3
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring

lemma weylK_eq_kinConstK (d : Dim) :
    HubbardDoping.Weyl.weylK d.toNat = kinConstK d := by
  unfold HubbardDoping.Weyl.weylK kinConstK
  rw [weyl_ballVol_eq_unitBallVol d]
  have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  rw [hd]

lemma doping_rhoStar_eq_rhoStarConst (d : Dim) :
    HubbardDoping.rhoStar d = rhoStarConst d := by
  unfold HubbardDoping.rhoStar
  rw [weylK_eq_kinConstK d, ← Sec1.rhoStar_eq_formula d]

lemma doping_kappa_eq_kappaConst (d : Dim) :
    HubbardDoping.kappa d = kappaConst d := by
  unfold HubbardDoping.kappa
  rw [weylK_eq_kinConstK d, doping_rhoStar_eq_rhoStarConst d]
  have h1 := Sec1.kinConstK_mul_rhoStar_rpow d
  have hd := Sec1.dim_toReal_pos d
  calc (1 + 2 / d.toReal) * kinConstK d * rhoStarConst d ^ (2 / d.toReal)
      = (1 + 2 / d.toReal) * (kinConstK d * rhoStarConst d ^ ((2 : ℝ) / d.toReal)) := by ring
    _ = (1 + 2 / d.toReal) * ((d.toReal / (d.toReal + 2)) * kappaConst d) := by rw [h1]
    _ = kappaConst d := by
        field_simp [hd.ne', (show d.toReal + 2 ≠ 0 by linarith)]

/-! ### Proposition 4.2 (`prop:box`, parameterized by `hprop31`) -/

private lemma rpow_sub_inv_le_quarter {d : Dim} {c₂ ζ : ℝ} (hc₂ : 0 < c₂) (hζ : 0 < ζ)
    {n : ℕ} (hn_ge : ((4 * c₂ / ζ) ^ d.toNat : ℝ) ≤ (n : ℝ)) (hn1 : 1 ≤ n) :
    c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) ≤ (ζ / 4) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : 0 < d.toReal := Sec1.dim_toReal_pos d
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have hpow_eq : ((n : ℝ) ^ (1 / d.toReal)) ^ d.toNat = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, hd_eq, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hroot_ge : 4 * c₂ / ζ ≤ (n : ℝ) ^ (1 / d.toReal) := by
    refine le_of_not_gt fun hlt => ?_
    have hd_ne : d.toNat ≠ 0 := by cases d <;> decide
    have hlt_pow : ((n : ℝ) ^ (1 / d.toReal)) ^ d.toNat < (4 * c₂ / ζ) ^ d.toNat :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) hd_ne
    rw [hpow_eq] at hlt_pow
    linarith
  have hc₂_le : c₂ ≤ (ζ / 4) * (n : ℝ) ^ (1 / d.toReal) := by
    have := mul_le_mul_of_nonneg_left hroot_ge (by positivity : (0 : ℝ) ≤ ζ / 4)
    have hcancel : (ζ / 4) * (4 * c₂ / ζ) = c₂ := by field_simp [hζ.ne']
    linarith
  have hprod : (n : ℝ) ^ (1 / d.toReal) * (n : ℝ) ^ (1 - 1 / d.toReal) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    have : 1 / d.toReal + (1 - 1 / d.toReal) = 1 := by ring
    rw [this, Real.rpow_one]
  calc c₂ * (n : ℝ) ^ (1 - 1 / d.toReal)
      ≤ ((ζ / 4) * (n : ℝ) ^ (1 / d.toReal)) * (n : ℝ) ^ (1 - 1 / d.toReal) :=
        mul_le_mul_of_nonneg_right hc₂_le (Real.rpow_nonneg hn_pos.le _)
    _ = (ζ / 4) * ((n : ℝ) ^ (1 / d.toReal) * (n : ℝ) ^ (1 - 1 / d.toReal)) := by ring
    _ = (ζ / 4) * (n : ℝ) := by rw [hprod]

private lemma scaled_boundary_err_le (d : Dim) {U M C : ℝ} (hU : 0 < U) (hM : 1 ≤ M)
    (hC : 0 < C) (hR1 : 1 ≤ polaronR d U) :
    let q : ℕ := Nat.ceil (M * polaronR d U)
    polaronR d U ^ 2 * (C * exchangeJ U * (q : ℝ) ^ (d.toNat - 1)) ≤
      (C * (2 * M) ^ (d.toNat - 1)) / polaronR d U := by
  intro q
  set R := polaronR d U
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hJ : exchangeJ U = (R ^ (d.toNat + 2))⁻¹ := exchangeJ_eq_inv_pow d hU
  have hMR1 : 1 ≤ M * R := one_le_mul_of_one_le_of_one_le hM hR1
  have hq_le : (q : ℝ) ≤ 2 * M * R := by
    have h1 : (q : ℝ) < M * R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hq_pow : (q : ℝ) ^ (d.toNat - 1) ≤ (2 * M) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
    calc (q : ℝ) ^ (d.toNat - 1)
        ≤ (2 * M * R) ^ (d.toNat - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _
      _ = (2 * M) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := mul_pow _ _ _
  have hR_pow : R ^ (d.toNat + 2) = R ^ 2 * R ^ (d.toNat - 1) * R := by
    cases d <;> simp [Dim.toNat] <;> ring
  rw [hJ, hR_pow]
  have hR2_pos : 0 < R ^ 2 := by positivity
  have hRd1_pos : 0 < R ^ (d.toNat - 1) := by positivity
  calc R ^ 2 * (C * (R ^ 2 * R ^ (d.toNat - 1) * R)⁻¹ * (q : ℝ) ^ (d.toNat - 1))
      = C * (q : ℝ) ^ (d.toNat - 1) / (R ^ (d.toNat - 1) * R) := by
          field_simp [hR2_pos.ne', hRd1_pos.ne', hR_pos.ne']
    _ ≤ C * ((2 * M) ^ (d.toNat - 1) * R ^ (d.toNat - 1)) / (R ^ (d.toNat - 1) * R) := by
          gcongr
    _ = (C * (2 * M) ^ (d.toNat - 1)) / R := by
          field_simp [hRd1_pos.ne', hR_pos.ne']

private lemma theorem_1_2_tJ_tendsto (d : Dim) (c : ℝ) (hc : 0 < c)
    (hc' : c < rhoStarConst d) (S : HubbardDoping.ScalingSequence d c) :
    Tendsto (S.scaledEnergy .tJ) atTop (𝓝 (kappaConst d)) := by
  rw [← doping_kappa_eq_kappaConst d]
  rw [← doping_rhoStar_eq_rhoStarConst d] at hc'
  cases d with
  | d2 => exact HubbardPlane.theorem_1_2_energy .tJ c hc hc' S
  | d3 => exact HubbardTexture.theorem_1_2_energy .tJ c hc hc' S

/-- **Proposition 4.2 (`prop:box`, parameterized by Proposition 3.1 `hprop31`):**
For every `M ≥ 1` and `0 < ζ < 1`, there exists `R₀ > 0` such that for `R ≥ R₀`,
`q = ⌈M R⌉₊`, every box `Q` with sides in `[q, 2q]`, and every `1 ≤ n ≤ |Q|`,
`R^2 (E_Q(n) + a J |Q|) ≥ κ_d n + c₂ n^{1 - 1/d} - ζ n`. -/
theorem proposition_4_2_of_few (d : Dim) (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hprop31 : ∀ (n : ℕ), 1 ≤ n → ∀ (ζ B₀ : ℝ), 0 < ζ → ζ < 1 → 1 ≤ B₀ →
      ∃ B R₀ : ℝ, B₀ ≤ B ∧ 0 < R₀ ∧
        ∀ (U : ℝ), 0 < U → R₀ ≤ polaronR d U →
          let L' : ℕ := 2 * Nat.ceil (B * polaronR d U)
          ∀ [NeZero L'],
            kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
              polaronR d U ^ 2 * torusY d L' U n) :
    ∀ (M ζ : ℝ), 1 ≤ M → 0 < ζ → ζ < 1 →
      ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ (U : ℝ), 0 < U → R₀ ≤ polaronR d U →
          let q : ℕ := Nat.ceil (M * polaronR d U)
          ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
            ∀ (n : ℕ), 1 ≤ n → n ≤ Q.sites.card →
              kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
                polaronR d U ^ 2 * (boxEnergy Q (exchangeJ U) n +
                  exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) := by
  intro M ζ hM hζ0 hζ1
  obtain ⟨C_ins, hC_ins, hlem41⟩ := lemma_4_1 d
  let K_err : ℝ := C_ins * (2 * M) ^ (d.toNat - 1)
  have hK_err : 0 < K_err := by dsimp only [K_err]; positivity
  let H : ℕ := max 1 (Nat.ceil ((4 * c₂ / ζ) ^ d.toNat))
  have hH1 : 1 ≤ H := le_max_left _ _
  -- Case 1: Fixed `n ≥ 1` (used for finitely many `1 ≤ n ≤ H`)
  have hfixed_n : ∀ n : ℕ, 1 ≤ n →
      ∃ R_n : ℝ, 1 ≤ R_n ∧
        ∀ (U : ℝ), 0 < U → R_n ≤ polaronR d U →
          let q : ℕ := Nat.ceil (M * polaronR d U)
          ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
            n ≤ Q.sites.card →
              kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
                polaronR d U ^ 2 * (boxEnergy Q (exchangeJ U) n +
                  exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) := by
    intro n hn1
    obtain ⟨B, R₁, hB, hR₁, hfew⟩ :=
      hprop31 n hn1 (ζ / 2) (3 * M) (by linarith) (by linarith) (by linarith)
    refine ⟨max 1 (max R₁ (2 * K_err / ζ)), le_max_left _ _, ?_⟩
    intro U hU hR_ge q Q hQ hnQ
    set R := polaronR d U
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_ge
    have hRR1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
    have hRK : 2 * K_err / ζ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    let L' : ℕ := 2 * Nat.ceil (B * R)
    have hBR3 : (3 : ℝ) ≤ B * R := by nlinarith
    have hceil3 : 3 ≤ Nat.ceil (B * R) := by
      have := hBR3.trans (Nat.le_ceil (B * R))
      exact_mod_cast this
    have hL'4 : 4 ≤ L' := by dsimp only [L']; omega
    have hL'_even : IsEvenTorusSize L' := ⟨hL'4, ⟨Nat.ceil (B * R), by dsimp only [L']; ring⟩⟩
    have : NeZero L' := ⟨by omega⟩
    have h2qL' : 2 * q < L' := by
      have hq_lt : (q : ℝ) < M * R + 1 := Nat.ceil_lt_add_one (by positivity)
      have hL'_ge : 6 * M * R ≤ (L' : ℝ) := by
        have h1 : B * R ≤ (Nat.ceil (B * R) : ℝ) := Nat.le_ceil _
        dsimp only [L']
        push_cast
        nlinarith
      have hlt_real : (2 * q : ℝ) < (L' : ℝ) := by nlinarith
      exact_mod_cast hlt_real
    have hins := hlem41 q 1 n L' U Q (fun _ => 0) hq1 hQ le_rfl hn1 hnQ hL'_even h2qL' hU
      (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
    simp only [Nat.cast_one, div_self one_ne_zero, one_mul] at hins
    have herr := scaled_boundary_err_le d hU hM hC_ins hR1
    have herr_ζ : K_err / R ≤ (ζ / 2) * (n : ℝ) := by
      have h1 : K_err / R ≤ ζ / 2 := by
        rw [div_le_iff₀ hR_pos]
        have := (div_le_iff₀ hζ0).mp hRK
        linarith
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hfew_inst := hfew U hU hRR1
    have hmul_ins := mul_le_mul_of_nonneg_left hins (sq_nonneg R)
    rw [mul_sub] at hmul_ins
    linarith
  let R_fn : ℕ → ℝ := fun n =>
    if hn : 1 ≤ n then Classical.choose (hfixed_n n hn) else 1
  have hIcc_ne : (Finset.Icc 1 H).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩⟩
  let R_small : ℝ := max 1 ((Finset.Icc 1 H).sup' hIcc_ne R_fn)
  have hR_small_ge1 : 1 ≤ R_small := le_max_left _ _
  have hsmall_works :
      ∀ (U : ℝ), 0 < U → R_small ≤ polaronR d U →
        let q : ℕ := Nat.ceil (M * polaronR d U)
        ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
          ∀ (n : ℕ), 1 ≤ n → n ≤ H → n ≤ Q.sites.card →
            kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
              polaronR d U ^ 2 * (boxEnergy Q (exchangeJ U) n +
                exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) := by
    intro U hU hR q Q hQ n hn1 hnH hnQ
    have hmem : n ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hn1, hnH⟩
    have hle_sup : R_fn n ≤ R_small :=
      (Finset.le_sup' R_fn hmem).trans (le_max_right _ _)
    have hRn : R_fn n = Classical.choose (hfixed_n n hn1) := dite_eq_left hn1
    rw [hRn] at hle_sup
    exact (Classical.choose_spec (hfixed_n n hn1)).2 U hU (hle_sup.trans hR) Q hQ hnQ
  -- Case 2: `H < n` via contradiction, periodic box tiling, and Theorem 1.2
  have hlarge_exists :
      ∃ R_large : ℝ, 1 ≤ R_large ∧
        ∀ (U : ℝ), 0 < U → R_large ≤ polaronR d U →
          let q : ℕ := Nat.ceil (M * polaronR d U)
          ∀ (Q : Box d.toNat), (∀ j, q ≤ Q.side j ∧ Q.side j ≤ 2 * q) →
            ∀ (n : ℕ), H < n → n ≤ Q.sites.card →
              kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
                polaronR d U ^ 2 * (boxEnergy Q (exchangeJ U) n +
                  exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) := by
    by_contra hnot
    have hseq_ex : ∀ k : ℕ,
        ∃ (U : ℝ) (Q : Box d.toNat) (n : ℕ),
          0 < U ∧ ((k : ℝ) + 1 ≤ polaronR d U) ∧
          (∀ j, Nat.ceil (M * polaronR d U) ≤ Q.side j ∧
            Q.side j ≤ 2 * Nat.ceil (M * polaronR d U)) ∧
          H < n ∧ n ≤ Q.sites.card ∧
          polaronR d U ^ 2 * (boxEnergy Q (exchangeJ U) n +
            exchangeDensity d.toNat * exchangeJ U * (Q.sites.card : ℝ)) <
            kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) := by
      intro k
      by_contra hk_not
      apply hnot
      refine ⟨(k : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
      intro U hU hR q Q hQ n hnH hnQ
      exact le_of_not_gt fun hlt => hk_not ⟨U, Q, n, hU, hR, hQ, hnH, hnQ, hlt⟩
    choose U_seq Q_seq n_seq hU_seq hR_seq hQ_seq hnH_seq hnQ_seq hlt_seq using hseq_ex
    set R_seq : ℕ → ℝ := fun k => polaronR d (U_seq k)
    set q_seq : ℕ → ℕ := fun k => Nat.ceil (M * R_seq k)
    have hR1_seq : ∀ k, 1 ≤ R_seq k := fun k =>
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1).trans (hR_seq k)
    have hR_pos_seq : ∀ k, 0 < R_seq k := fun k => lt_of_lt_of_le zero_lt_one (hR1_seq k)
    have hn1_seq : ∀ k, 1 ≤ n_seq k := fun k => (hH1.trans (hnH_seq k).le)
    have hn_pos_seq : ∀ k, (0 : ℝ) < (n_seq k : ℝ) := fun k => by exact_mod_cast hn1_seq k
    -- Upper bound `< (κ_d - (3/4) ζ)` per hole along the sequence
    have hfalse_per_hole : ∀ k : ℕ,
        R_seq k ^ 2 / (n_seq k : ℝ) *
          (boxEnergy (Q_seq k) (exchangeJ (U_seq k)) (n_seq k) +
            exchangeDensity d.toNat * exchangeJ (U_seq k) * ((Q_seq k).sites.card : ℝ)) <
          kappaConst d - (3 / 4 : ℝ) * ζ := by
      intro k
      have hn_ge_pow : ((4 * c₂ / ζ) ^ d.toNat : ℝ) ≤ (n_seq k : ℝ) := by
        have hceil_le : Nat.ceil ((4 * c₂ / ζ) ^ d.toNat) ≤ H := le_max_right _ _
        have hH_le : (H : ℝ) ≤ (n_seq k : ℝ) := by exact_mod_cast (hnH_seq k).le
        exact (Nat.le_ceil _).trans ((by exact_mod_cast hceil_le : _ ≤ (H : ℝ)).trans hH_le)
      have hsurf_le := rpow_sub_inv_le_quarter (d := d) hc₂ hζ0 hn_ge_pow (hn1_seq k)
      have hlt_k := hlt_seq k
      have hlt_34 :
          R_seq k ^ 2 * (boxEnergy (Q_seq k) (exchangeJ (U_seq k)) (n_seq k) +
            exchangeDensity d.toNat * exchangeJ (U_seq k) * ((Q_seq k).sites.card : ℝ)) <
            (kappaConst d - (3 / 4 : ℝ) * ζ) * (n_seq k : ℝ) := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ (hn_pos_seq k)]
      exact hlt_34
    -- Choose `c_star = min(1 / (4 M)^d, ρ_* / 2) ∈ (0, ρ_*)`
    let c_star : ℝ := min (1 / (4 * M) ^ d.toNat) (rhoStarConst d / 2)
    have hρ_pos : 0 < rhoStarConst d := Sec1.rhoStarConst_pos d
    have hc_pos : 0 < c_star := lt_min (by positivity) (by positivity)
    have hc_lt : c_star < rhoStarConst d :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    -- Construct even common multiple `L_seq k` and hole count `h_seq k = m_seq k * n_seq k`
    let P_seq : ℕ → ℕ := fun k => (Q_seq k).sites.card
    have hP_eq_prod : ∀ k, P_seq k = ∏ j : Fin d.toNat, (Q_seq k).side j := fun k => by
      dsimp only [P_seq]; rw [box_sites_eq_latBox, card_latBox]
    have hP_pos : ∀ k, 1 ≤ P_seq k := fun k => (hn1_seq k).trans (hnQ_seq k)
    let t_seq : ℕ → ℕ := fun k => (k + 2) * (Nat.ceil (R_seq k) + 1) * n_seq k
    have ht_ge2 : ∀ k, 2 ≤ t_seq k := fun k => by
      have h1 : 2 ≤ k + 2 := by omega
      have h2 : 1 ≤ Nat.ceil (R_seq k) + 1 := by omega
      have h3 : 1 ≤ n_seq k := hn1_seq k
      calc 2 = 2 * 1 * 1 := by norm_num
        _ ≤ (k + 2) * (Nat.ceil (R_seq k) + 1) * n_seq k :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    let L_seq : ℕ → ℕ := fun k => 2 * t_seq k * P_seq k
    have hL_even : ∀ k, IsEvenTorusSize (L_seq k) := fun k => by
      refine ⟨?_, ⟨t_seq k * P_seq k, by dsimp only [L_seq]; ring⟩⟩
      have := ht_ge2 k; have := hP_pos k
      dsimp only [L_seq]; nlinarith
    have hL_ne : ∀ k, NeZero (L_seq k) := fun k => ⟨by have := (hL_even k).1; omega⟩
    let mult_seq (k : ℕ) (j : Fin d.toNat) : ℕ := L_seq k / (Q_seq k).side j
    have hside_dvd_L : ∀ k j, (Q_seq k).side j ∣ L_seq k := fun k j => by
      have hdvdP : (Q_seq k).side j ∣ P_seq k := by
        rw [hP_eq_prod k]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact dvd_trans hdvdP ⟨2 * t_seq k, by dsimp only [L_seq]; ring⟩
    have hmult_mul : ∀ k j, mult_seq k j * (Q_seq k).side j = L_seq k := fun k j =>
      Nat.div_mul_cancel (hside_dvd_L k j)
    let M_cells : ℕ → ℕ := fun k => ∏ j : Fin d.toNat, mult_seq k j
    have hM_cells_mul : ∀ k, M_cells k * P_seq k = torusSites d (L_seq k) := fun k => by
      dsimp only [M_cells]
      rw [hP_eq_prod k, ← Finset.prod_mul_distrib]
      simp_rw [hmult_mul k]
      simp [torusSites]
    let m_seq : ℕ → ℕ := fun k =>
      Nat.ceil (c_star * (torusSites d (L_seq k) : ℝ) / ((n_seq k : ℝ) * R_seq k ^ d.toNat))
    let h_seq : ℕ → ℕ := fun k => m_seq k * n_seq k
    have hm1_seq : ∀ k, 1 ≤ m_seq k := fun k => by
      have := hL_ne k
      have hN_pos : (0 : ℝ) < (torusSites d (L_seq k) : ℝ) := by
        unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L_seq k)) _
      have harg_pos : 0 < c_star * (torusSites d (L_seq k) : ℝ) /
          ((n_seq k : ℝ) * R_seq k ^ d.toNat) := by
        have := hn_pos_seq k; have := hR_pos_seq k; positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr harg_pos).ne'
    have hm_le_cells : ∀ k, m_seq k ≤ M_cells k := fun k => by
      have hq_le : (q_seq k : ℝ) ≤ 2 * M * R_seq k := by
        have hMR1 : 1 ≤ M * R_seq k := one_le_mul_of_one_le_of_one_le hM (hR1_seq k)
        have hlt : (q_seq k : ℝ) < M * R_seq k + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hP_le : (P_seq k : ℝ) ≤ (4 * M) ^ d.toNat * R_seq k ^ d.toNat := by
        have hcard_le : (P_seq k : ℝ) ≤ ((2 * q_seq k : ℕ) : ℝ) ^ d.toNat := by
          exact_mod_cast box_card_le_pow (Q_seq k) fun j => (hQ_seq k j).2
        calc (P_seq k : ℝ)
            ≤ (2 * (q_seq k : ℝ)) ^ d.toNat := by push_cast at hcard_le; exact hcard_le
          _ ≤ (2 * (2 * M * R_seq k)) ^ d.toNat :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = (4 * M) ^ d.toNat * R_seq k ^ d.toNat := by rw [← mul_pow]; ring_nf
      have hcP_le : c_star * (P_seq k : ℝ) ≤ (n_seq k : ℝ) * R_seq k ^ d.toNat := by
        have hc1 : c_star ≤ 1 / (4 * M) ^ d.toNat := min_le_left _ _
        have h1 : c_star * (P_seq k : ℝ) ≤ R_seq k ^ d.toNat := by
          calc c_star * (P_seq k : ℝ)
              ≤ (1 / (4 * M) ^ d.toNat) * ((4 * M) ^ d.toNat * R_seq k ^ d.toNat) :=
                mul_le_mul hc1 hP_le (Nat.cast_nonneg _) (by positivity)
            _ = R_seq k ^ d.toNat := by field_simp [(show (4 * M) ^ d.toNat ≠ 0 by positivity)]
        have hn1' : (1 : ℝ) ≤ (n_seq k : ℝ) := by exact_mod_cast hn1_seq k
        have hRpow_nn : 0 ≤ R_seq k ^ d.toNat := pow_nonneg (hR_pos_seq k).le _
        nlinarith
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ (mul_pos (hn_pos_seq k) (pow_pos (hR_pos_seq k) _)),
        ← hM_cells_mul k, Nat.cast_mul]
      calc c_star * ((M_cells k : ℝ) * (P_seq k : ℝ))
          = (M_cells k : ℝ) * (c_star * (P_seq k : ℝ)) := by ring
        _ ≤ (M_cells k : ℝ) * ((n_seq k : ℝ) * R_seq k ^ d.toNat) :=
            mul_le_mul_of_nonneg_left hcP_le (Nat.cast_nonneg _)
    have hh_le_N : ∀ k, h_seq k ≤ torusSites d (L_seq k) := fun k =>
      calc m_seq k * n_seq k
          ≤ M_cells k * P_seq k := Nat.mul_le_mul (hm_le_cells k) (hnQ_seq k)
        _ = torusSites d (L_seq k) := hM_cells_mul k
    -- Disjoint translates of `Q_seq k` in `Site d.toNat (L_seq k)`
    have hex_shifts : ∀ k : ℕ, ∃ shifts : Fin (m_seq k) → Site d.toNat (L_seq k),
        Pairwise fun i₁ i₂ => Disjoint
          ((Q_seq k).sites.image fun x => shifts i₁ + toTorus (L_seq k) x)
          ((Q_seq k).sites.image fun x => shifts i₂ + toTorus (L_seq k) x) := by
      intro k
      let GridCell := ∀ j : Fin d.toNat, Fin (mult_seq k j)
      have hcard_grid : Fintype.card GridCell = M_cells k := by
        dsimp only [GridCell, M_cells]; simp
      let gridShift : GridCell → Site d.toNat (L_seq k) :=
        fun g j => (((g j).val * (Q_seq k).side j : ℕ) : ZMod (L_seq k))
      have hgrid_disj : Pairwise fun g₁ g₂ : GridCell => Disjoint
          ((Q_seq k).sites.image fun x => gridShift g₁ + toTorus (L_seq k) x)
          ((Q_seq k).sites.image fun x => gridShift g₂ + toTorus (L_seq k) x) := by
        intro g₁ g₂ hne
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_image.mp hz₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hz₂ with ⟨x₂, hx₂, heq⟩
        apply hne
        funext j
        apply Fin.ext
        have hx₁j := mem_box_sites_iff.mp hx₁ j
        have hx₂j := mem_box_sites_iff.mp hx₂ j
        let s_j : ℤ := ((Q_seq k).side j : ℤ)
        have hs_pos : 0 < s_j := Nat.cast_pos.mpr ((Q_seq k).side_pos j)
        let r₁ : ℤ := x₁ j - (Q_seq k).lo j
        let r₂ : ℤ := x₂ j - (Q_seq k).lo j
        have hr₁ : 0 ≤ r₁ ∧ r₁ < s_j := ⟨by dsimp [r₁]; omega, by dsimp [r₁, s_j]; omega⟩
        have hr₂ : 0 ≤ r₂ ∧ r₂ < s_j := ⟨by dsimp [r₂]; omega, by dsimp [r₂, s_j]; omega⟩
        let A₁ : ℤ := ((g₁ j).val : ℤ) * s_j + r₁
        let A₂ : ℤ := ((g₂ j).val : ℤ) * s_j + r₂
        have hA₁_bounds : 0 ≤ A₁ ∧ A₁ < (L_seq k : ℤ) := by
          refine ⟨by
            have hg_nn : (0 : ℤ) ≤ ((g₁ j).val : ℤ) := Nat.cast_nonneg _
            dsimp only [A₁]; nlinarith [hr₁.1, hs_pos], ?_⟩
          have hg1_lt : ((g₁ j).val : ℤ) + 1 ≤ (mult_seq k j : ℤ) := by
            exact_mod_cast Nat.succ_le_of_lt (g₁ j).isLt
          calc A₁ < ((g₁ j).val : ℤ) * s_j + s_j := by dsimp [A₁]; linarith [hr₁.2]
            _ = (((g₁ j).val : ℤ) + 1) * s_j := by ring
            _ ≤ (mult_seq k j : ℤ) * s_j := mul_le_mul_of_nonneg_right hg1_lt hs_pos.le
            _ = (L_seq k : ℤ) := by dsimp only [s_j]; exact_mod_cast hmult_mul k j
        have hA₂_bounds : 0 ≤ A₂ ∧ A₂ < (L_seq k : ℤ) := by
          refine ⟨by
            have hg_nn : (0 : ℤ) ≤ ((g₂ j).val : ℤ) := Nat.cast_nonneg _
            dsimp only [A₂]; nlinarith [hr₂.1, hs_pos], ?_⟩
          have hg2_lt : ((g₂ j).val : ℤ) + 1 ≤ (mult_seq k j : ℤ) := by
            exact_mod_cast Nat.succ_le_of_lt (g₂ j).isLt
          calc A₂ < ((g₂ j).val : ℤ) * s_j + s_j := by dsimp [A₂]; linarith [hr₂.2]
            _ = (((g₂ j).val : ℤ) + 1) * s_j := by ring
            _ ≤ (mult_seq k j : ℤ) * s_j := mul_le_mul_of_nonneg_right hg2_lt hs_pos.le
            _ = (L_seq k : ℤ) := by dsimp only [s_j]; exact_mod_cast hmult_mul k j
        have hmod : ((A₁ - A₂ : ℤ) : ZMod (L_seq k)) = 0 := by
          have heqj := congrFun heq j
          dsimp only [Pi.add_apply, gridShift, toTorus] at heqj
          dsimp only [A₁, A₂, r₁, r₂, s_j]
          push_cast at heqj ⊢
          linear_combination -heqj
        have hA_eq : A₁ - A₂ = 0 :=
          int_eq_zero_of_dvd_of_abs_lt ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod)
            (by omega) (by omega)
        have hdiff_g : (((g₁ j).val : ℤ) - ((g₂ j).val : ℤ)) * s_j = r₂ - r₁ := by
          dsimp only [A₁, A₂] at hA_eq; linarith
        have hgt : -1 < ((g₁ j).val : ℤ) - ((g₂ j).val : ℤ) := by nlinarith
        have hlt : ((g₁ j).val : ℤ) - ((g₂ j).val : ℤ) < 1 := by nlinarith
        omega
      let emb_m : Fin (m_seq k) → GridCell :=
        fun i => (Fintype.equivFin GridCell).symm (Fin.castLE (hcard_grid.symm ▸ hm_le_cells k) i)
      have hemb_inj : Function.Injective emb_m := fun i₁ i₂ h =>
        Fin.castLE_injective _ ((Fintype.equivFin GridCell).symm.injective h)
      exact ⟨fun i => gridShift (emb_m i), fun i₁ i₂ hne => hgrid_disj (hemb_inj.ne hne)⟩
    -- Asymptotics of `R_seq`, `L_seq / R_seq`, and `holeDensity * R_seq ^ d`
    have hR_tendsto : Tendsto R_seq atTop atTop := by
      refine tendsto_atTop_mono hR_seq ?_
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hL_ge_kRn : ∀ k : ℕ, ((k : ℝ) + 2) * R_seq k * (n_seq k : ℝ) ≤ (L_seq k : ℝ) := by
      intro k
      have h1 : R_seq k ≤ (Nat.ceil (R_seq k) : ℝ) + 1 :=
        (Nat.le_ceil _).trans (by linarith)
      have h2 : (1 : ℝ) ≤ 2 * (P_seq k : ℝ) := by
        have : (1 : ℝ) ≤ (P_seq k : ℝ) := by exact_mod_cast hP_pos k
        linarith
      dsimp only [L_seq, t_seq]
      push_cast
      have h3 : ((k : ℝ) + 2) * R_seq k * (n_seq k : ℝ) ≤
          ((k : ℝ) + 2) * ((Nat.ceil (R_seq k) : ℝ) + 1) * (n_seq k : ℝ) := by
        gcongr
      calc ((k : ℝ) + 2) * R_seq k * (n_seq k : ℝ)
          ≤ (((k : ℝ) + 2) * ((Nat.ceil (R_seq k) : ℝ) + 1) * (n_seq k : ℝ)) * 1 := by linarith
        _ ≤ (((k : ℝ) + 2) * ((Nat.ceil (R_seq k) : ℝ) + 1) * (n_seq k : ℝ)) *
            (2 * (P_seq k : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (((k : ℝ) + 2) * ((Nat.ceil (R_seq k) : ℝ) + 1) * (n_seq k : ℝ)) *
            (P_seq k : ℝ) := by ring
    have hLR_tendsto : Tendsto (fun k => (L_seq k : ℝ) / R_seq k) atTop atTop := by
      refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) + 2) (fun k => ?_)
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have hRk := hR_pos_seq k
      rw [le_div_iff₀ hRk]
      have hn1' : (1 : ℝ) ≤ (n_seq k : ℝ) := by exact_mod_cast hn1_seq k
      have h1 : ((k : ℝ) + 2) * R_seq k ≤ ((k : ℝ) + 2) * R_seq k * (n_seq k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hn1'
      exact h1.trans (hL_ge_kRn k)
    have hstep_err_tendsto :
        Tendsto (fun k : ℕ => (n_seq k : ℝ) * R_seq k ^ d.toNat / (torusSites d (L_seq k) : ℝ))
          atTop (𝓝 0) := by
      have hinv_tendsto : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      refine squeeze_zero (fun k => by
        unfold torusSites
        have := hn_pos_seq k; have := hR_pos_seq k; positivity) (fun k => ?_) hinv_tendsto
      unfold torusSites
      push_cast
      have := hL_ne k
      have hRk := hR_pos_seq k
      have hnk := hn_pos_seq k
      have hL_pos : (0 : ℝ) < (L_seq k : ℝ) ^ d.toNat := pow_pos (by exact_mod_cast NeZero.pos (L_seq k)) _
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [div_le_div_iff₀ hL_pos hk2_pos, one_mul]
      have hpow := pow_le_pow_left₀ (by positivity) (hL_ge_kRn k) d.toNat
      rw [mul_pow, mul_pow] at hpow
      have hk_pow : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ d.toNat :=
        le_self_pow₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2) (by cases d <;> decide)
      have hn_pow : (n_seq k : ℝ) ≤ (n_seq k : ℝ) ^ d.toNat :=
        le_self_pow₀ (by exact_mod_cast hn1_seq k) (by cases d <;> decide)
      calc (n_seq k : ℝ) * R_seq k ^ d.toNat * ((k : ℝ) + 2)
          = ((k : ℝ) + 2) * R_seq k ^ d.toNat * (n_seq k : ℝ) := by ring
        _ ≤ ((k : ℝ) + 2) ^ d.toNat * R_seq k ^ d.toNat * (n_seq k : ℝ) ^ d.toNat := by
            gcongr
        _ ≤ (L_seq k : ℝ) ^ d.toNat := hpow
    have hdens_tendsto :
        Tendsto (fun k : ℕ => holeDensity d (L_seq k) (h_seq k) * R_seq k ^ d.toReal)
          atTop (𝓝 c_star) := by
      have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
      have hrpow : ∀ k, R_seq k ^ d.toReal = R_seq k ^ d.toNat := fun k => by
        rw [← hd_eq, Real.rpow_natCast]
      simp_rw [hrpow]
      have hlo : ∀ k, c_star ≤ holeDensity d (L_seq k) (h_seq k) * R_seq k ^ d.toNat := by
        intro k
        have := hL_ne k
        unfold holeDensity
        dsimp only [h_seq, m_seq]
        have hN_pos : (0 : ℝ) < (torusSites d (L_seq k) : ℝ) := by
          unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L_seq k)) _
        have h1 := Nat.le_ceil
          (c_star * (torusSites d (L_seq k) : ℝ) / ((n_seq k : ℝ) * R_seq k ^ d.toNat))
        rw [div_le_iff₀ (mul_pos (hn_pos_seq k) (pow_pos (hR_pos_seq k) _))] at h1
        rw [Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ hN_pos]
        linarith
      have hhi : ∀ k, holeDensity d (L_seq k) (h_seq k) * R_seq k ^ d.toNat ≤
          c_star + (n_seq k : ℝ) * R_seq k ^ d.toNat / (torusSites d (L_seq k) : ℝ) := by
        intro k
        have := hL_ne k
        unfold holeDensity
        dsimp only [h_seq, m_seq]
        have hN_pos : (0 : ℝ) < (torusSites d (L_seq k) : ℝ) := by
          unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L_seq k)) _
        have harg_nn : 0 ≤ c_star * (torusSites d (L_seq k) : ℝ) /
            ((n_seq k : ℝ) * R_seq k ^ d.toNat) := by
          have := hn_pos_seq k; have := hR_pos_seq k; positivity
        have h1 := (Nat.ceil_lt_add_one harg_nn).le
        have hmul := mul_le_mul_of_nonneg_right h1
          (div_nonneg (mul_nonneg (hn_pos_seq k).le (pow_nonneg (hR_pos_seq k).le d.toNat))
            hN_pos.le)
        have hlhs : ((Nat.ceil (c_star * (torusSites d (L_seq k) : ℝ) /
              ((n_seq k : ℝ) * R_seq k ^ d.toNat)) : ℝ) * (n_seq k : ℝ)) /
              (torusSites d (L_seq k) : ℝ) * R_seq k ^ d.toNat =
            (Nat.ceil (c_star * (torusSites d (L_seq k) : ℝ) /
              ((n_seq k : ℝ) * R_seq k ^ d.toNat)) : ℝ) *
              (((n_seq k : ℝ) * R_seq k ^ d.toNat) / (torusSites d (L_seq k) : ℝ)) := by ring
        have hrhs : (c_star * (torusSites d (L_seq k) : ℝ) /
              ((n_seq k : ℝ) * R_seq k ^ d.toNat) + 1) *
              (((n_seq k : ℝ) * R_seq k ^ d.toNat) / (torusSites d (L_seq k) : ℝ)) =
            c_star + (n_seq k : ℝ) * R_seq k ^ d.toNat / (torusSites d (L_seq k) : ℝ) := by
          have hnR_ne : (n_seq k : ℝ) * R_seq k ^ d.toNat ≠ 0 :=
            (mul_pos (hn_pos_seq k) (pow_pos (hR_pos_seq k) _)).ne'
          rw [add_mul, one_mul, div_mul_div_cancel₀ hnR_ne,
            mul_div_cancel_right₀ _ hN_pos.ne']
        rw [Nat.cast_mul, hlhs]
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hstep_err_tendsto) hlo hhi
    let S_seq : HubbardDoping.ScalingSequence d c_star :=
      { L := L_seq
        ne := hL_ne
        even_size := hL_even
        U := U_seq
        U_pos := hU_seq
        h := h_seq
        h_le := hh_le_N
        R_tendsto := hR_tendsto
        LR_tendsto := hLR_tendsto
        density_tendsto := hdens_tendsto }
    have hY_tendsto := theorem_1_2_tJ_tendsto d c_star hc_pos hc_lt S_seq
    have herr_tendsto : Tendsto (fun k : ℕ => K_err / R_seq k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hR_tendsto
    have hdiff_tendsto :
        Tendsto (fun k : ℕ => S_seq.scaledEnergy .tJ k - K_err / R_seq k)
          atTop (𝓝 (kappaConst d)) := by
      simpa using hY_tendsto.sub herr_tendsto
    -- Eventually `S_seq.scaledEnergy .tJ k - K_err / R_seq k > κ_d - (1/2) ζ`, contradicting Lemma 4.1!
    have hev := (tendsto_order.mp hdiff_tendsto).1 (kappaConst d - (1 / 2 : ℝ) * ζ) (by linarith)
    obtain ⟨k, hk_gt⟩ := hev.exists
    have := hL_ne k
    obtain ⟨shifts_k, hdisj_k⟩ := hex_shifts k
    have hq1_k : 1 ≤ q_seq k :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := hR_pos_seq k; positivity)).ne'
    have h2qL_k : 2 * q_seq k < L_seq k := by
      let j₀ : Fin d.toNat := ⟨0, by cases d <;> decide⟩
      have hqP : q_seq k ≤ P_seq k := by
        calc q_seq k ≤ (Q_seq k).side j₀ := (hQ_seq k j₀).1
          _ ≤ P_seq k := Nat.le_of_dvd (hP_pos k) (by
              rw [hP_eq_prod k]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀))
      have ht2 := ht_ge2 k
      dsimp only [L_seq]
      nlinarith
    have hins_k := hlem41 (q_seq k) (m_seq k) (n_seq k) (L_seq k) (U_seq k) (Q_seq k) shifts_k
      hq1_k (hQ_seq k) (hm1_seq k) (hn1_seq k) (hnQ_seq k) (hL_even k) h2qL_k (hU_seq k) hdisj_k
    have hmul_k := mul_le_mul_of_nonneg_left hins_k
      (div_nonneg (sq_nonneg (R_seq k)) (hn_pos_seq k).le)
    have hlhs_eq :
        (R_seq k ^ 2 / (n_seq k : ℝ)) *
          ((1 / (m_seq k : ℝ)) * torusY d (L_seq k) (U_seq k) (m_seq k * n_seq k) -
            C_ins * exchangeJ (U_seq k) * (q_seq k : ℝ) ^ (d.toNat - 1)) =
        S_seq.scaledEnergy .tJ k -
          (R_seq k ^ 2 * (C_ins * exchangeJ (U_seq k) * (q_seq k : ℝ) ^ (d.toNat - 1))) /
            (n_seq k : ℝ) := by
      change _ = R_seq k ^ 2 * torusY d (L_seq k) (U_seq k) (m_seq k * n_seq k) /
          ((m_seq k * n_seq k : ℕ) : ℝ) - _
      rw [Nat.cast_mul]
      have hm_ne : (m_seq k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by have := hm1_seq k; omega)).ne'
      have hn_ne : (n_seq k : ℝ) ≠ 0 := (hn_pos_seq k).ne'
      field_simp [hm_ne, hn_ne]
    rw [hlhs_eq] at hmul_k
    have herr_k :
        (R_seq k ^ 2 * (C_ins * exchangeJ (U_seq k) * (q_seq k : ℝ) ^ (d.toNat - 1))) /
          (n_seq k : ℝ) ≤ K_err / R_seq k := by
      have h1 := scaled_boundary_err_le d (hU_seq k) hM hC_ins (hR1_seq k)
      have hn1' : (1 : ℝ) ≤ (n_seq k : ℝ) := by exact_mod_cast hn1_seq k
      calc (R_seq k ^ 2 * (C_ins * exchangeJ (U_seq k) * (q_seq k : ℝ) ^ (d.toNat - 1))) /
              (n_seq k : ℝ)
          ≤ (R_seq k ^ 2 * (C_ins * exchangeJ (U_seq k) * (q_seq k : ℝ) ^ (d.toNat - 1))) / 1 :=
            div_le_div_of_nonneg_left (by have := hU_seq k; unfold exchangeJ; positivity)
              zero_lt_one hn1'
        _ = R_seq k ^ 2 * (C_ins * exchangeJ (U_seq k) * (q_seq k : ℝ) ^ (d.toNat - 1)) := div_one _
        _ ≤ K_err / R_seq k := h1
    have hbad_k := hfalse_per_hole k
    linarith
  obtain ⟨R_large, hR_large_ge1, hlarge_works⟩ := hlarge_exists
  refine ⟨max R_small R_large, lt_of_lt_of_le zero_lt_one (hR_small_ge1.trans (le_max_left _ _)), ?_⟩
  intro U hU hR q Q hQ n hn1 hnQ
  by_cases hnH : n ≤ H
  · exact hsmall_works U hU ((le_max_left _ _).trans hR) Q hQ n hn1 hnH hnQ
  · exact hlarge_works U hU ((le_max_right _ _).trans hR) Q hQ n (lt_of_not_ge hnH) hnQ

end HubbardSurface.Sec4
