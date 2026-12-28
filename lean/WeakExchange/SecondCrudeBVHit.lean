-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.SecondCrudeBV
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.SecondCrude.BV

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The second surface separates a point outside the original union from
a point within distance T of it. With the jittered partition fixed, the
origin of every active cell is thus close to a shifted grid plane. -/
theorem prob_active {T : ℕ}
    {q m l : ℕ} (hp : Geometry.ValidCellParams L m l) (D : Grid d L q)
    {R w M_shift : ℝ} (hR : 0 < R) (hw1 : 1 ≤ w)
    (hl : (l:ℝ) ≤ R) (hT : (T:ℝ) ≤ 11*w*R) (K : Cells d L R w)
    {S_O : Finset (Sites d L)} (hS_O : S_O ⊆ corners d L q)
    {weights : Fin d.toNat → Fin q → ℝ}
    (hshift : Geometry.IsBoundedShiftLaw d.toNat q M_shift weights)
    (ϖ : Geometry.PartSample d.toNat L m l) (z_Q z_K : Sites d L) :
    let O := S_O.biUnion (cube q)
    let s₁ := (q : ℝ) / R
    (Geometry.shiftLaw hshift).mean (fun τ =>
      let I := secondSurface m l T O (Geometry.shiftToSite τ) ϖ
      if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) ≤
      (d.toNat : ℝ) * M_shift * (40 * w) / s₁ := by
  intro O s₁
  have hw : 0 ≤ w := zero_le_one.trans hw1
  let r_act : ℕ := K.k + ⌊5 * w * R⌋₊ + 2 * l + T
  have hM_nn : 0 ≤ M_shift := by
    have hd_pos : 0 < d.toNat := by cases d <;> decide
    let i₀ : Fin d.toNat := ⟨0, hd_pos⟩
    let k₀ : Fin q := ⟨0, D.positive⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
    have h0 : 0 ≤ M_shift / (q : ℝ) := (hshift.nonneg i₀ k₀).trans (hshift.le_bound i₀ k₀)
    have h1 := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at h1
  have hpt : ∀ τ : Geometry.ShiftSample d.toNat q,
      (let I := secondSurface m l T O (Geometry.shiftToSite τ) ϖ
       if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) ≤
      ∑ i : Fin d.toNat, if nearBoundaryRem q r_act (z_K i) (τ i) then (1 : ℝ) else 0 := by
    intro τ
    dsimp only
    let v_τ : Sites d L := Geometry.shiftToSite τ
    let I := secondSurface m l T O v_τ ϖ
    by_cases hcond : I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q
    · rw [ite_eq_left hcond]
      obtain ⟨hI_ne, hz_act⟩ := hcond
      obtain ⟨_, x, hx_inter, hx_notI, hxu⟩ := Finset.mem_filter.mp hz_act
      have hx_box : x ∈ K.box z_K := (Finset.mem_inter.mp hx_inter).1
      obtain ⟨y, hyI, hxy_eq⟩ := GluePrice.exists_mem_distSet_eq x hI_ne
      have hxy_le : torusMaxDist x y ≤ ⌊5 * w * R⌋₊ := by
        have h1 : (GluePrice.distSet x I : ℝ) ≤ 5 * w * R :=
          (div_le_iff₀ hR).mp hxu
        rw [← hxy_eq] at h1
        exact Nat.le_floor h1
      obtain ⟨u₂, hout, hyu₂⟩ :=
        Geometry.exists_mem_shiftSet_lt_two_l_of_mem_snappedSurface hp hyI
      obtain ⟨b, hb, hxb⟩ :=
        Geometry.exists_not_mem_shiftSet_lt_two_l_of_not_mem_snappedSurface hp hx_notI
      rw [← outerSet_shiftSet] at hout hb
      have hu₂_shift : u₂ ∉ shiftSet O v_τ := fun he =>
        (Finset.mem_filter.mp hout).2 u₂ he |>.not_ge
          (by rw [Geometry.torusMaxDist_self]; exact Nat.zero_le _)
      rw [outerSet_eq_compl_thickenedSet, Finset.mem_compl, not_not] at hb
      obtain ⟨u₁, hu₁_shift, hbu₁⟩ := (Finset.mem_filter.mp hb).2
      have hzx : torusMaxDist z_K x ≤ K.k := by
        rw [GluePrice.torusMaxDist_comm', Geometry.torusMaxDist_le_iff]
        intro i
        exact (min_le_left _ _).trans ((Finset.mem_filter.mp hx_box).2 i).le
      have hzu₁ : torusMaxDist z_K u₁ ≤ r_act := by
        have ht1 := GluePrice.torusMaxDist_triangle z_K x u₁
        have ht2 := GluePrice.torusMaxDist_triangle x b u₁
        dsimp [r_act]
        omega
      have hzu₂ : torusMaxDist z_K u₂ ≤ r_act := by
        have ht1 := GluePrice.torusMaxDist_triangle z_K x u₂
        have ht2 := GluePrice.torusMaxDist_triangle x y u₂
        dsimp [r_act]
        omega
      have hex_i : ∃ i : Fin d.toNat, nearBoundaryRem q r_act (z_K i) (τ i) := by
        by_contra hall
        push Not at hall
        have hcorner_eq : Whitney.cornerOf q (u₁ - v_τ) = Whitney.cornerOf q (u₂ - v_τ) := by
          funext i
          have hd1 : Geometry.circleDist (z_K i) (u₁ i) ≤ r_act :=
            (Geometry.torusMaxDist_le_iff z_K u₁ r_act).mp hzu₁ i
          have hd2 : Geometry.circleDist (z_K i) (u₂ i) ≤ r_act :=
            (Geometry.torusMaxDist_le_iff z_K u₂ r_act).mp hzu₂ i
          have hq1 := same_quotient D.positive D.divides (hall i) hd1
          have hq2 := same_quotient D.positive D.divides (hall i) hd2
          have hdiv : ((u₁ - v_τ) i).val / q = ((u₂ - v_τ) i).val / q :=
            hq1.trans hq2.symm
          unfold Whitney.cornerOf
          rw [hdiv]
        have hu₁O : u₁ - v_τ ∈ O := (Geometry.mem_shiftSet).mp hu₁_shift
        have hu₂O : u₂ - v_τ ∉ O := mt (Geometry.mem_shiftSet).mpr hu₂_shift
        obtain ⟨c, hcS, hu₁c⟩ := Finset.mem_biUnion.mp hu₁O
        have hc_eq : c = Whitney.cornerOf q (u₂ - v_τ) :=
          (Whitney.eq_cornerOf_of_mem_cube D.divides (hS_O hcS) hu₁c).trans hcorner_eq
        exact hu₂O (Finset.mem_biUnion.mpr
          ⟨c, hcS, hc_eq ▸ Whitney.mem_cube_cornerOf D.positive (u₂ - v_τ)⟩)
      obtain ⟨i₀, hi₀⟩ := hex_i
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i : Fin d.toNat => if nearBoundaryRem q r_act (z_K i) (τ i) then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀))
      rw [ite_eq_left hi₀]
    · rw [ite_eq_right hcond]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hmean1 :
      (Geometry.shiftLaw hshift).mean (fun τ =>
        let I := secondSurface m l T O (Geometry.shiftToSite τ) ϖ
        if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) ≤
      (d.toNat : ℝ) * ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ)) := by
    refine ((Geometry.shiftLaw hshift).mean_le fun τ _ => hpt τ).trans ?_
    rw [Law.mean_sum]
    calc
      (∑ i : Fin d.toNat,
          (Geometry.shiftLaw hshift).mean
            (fun τ => if nearBoundaryRem q r_act (z_K i) (τ i) then (1 : ℝ) else 0))
          ≤ ∑ _i : Fin d.toNat, ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact window_probability D.positive D.divides hshift i (z_K i)
      _ = (d.toNat : ℝ) * ((2 * r_act : ℕ) : ℝ) * (M_shift / (q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine hmean1.trans ?_
  have h2r_le : ((2 * r_act : ℕ) : ℝ) ≤ 40 * w * R := by
    have hfl : (⌊5 * w * R⌋₊ : ℝ) ≤ 5 * w * R := Nat.floor_le (by positivity)
    dsimp only [r_act]
    push_cast
    linarith [K.size.2, mul_le_mul_of_nonneg_right hw1 hR.le]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr D.positive
  calc
    _ ≤ (d.toNat : ℝ) * (40*w*R) * (M_shift / (q:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2r_le (Nat.cast_nonneg _))
        (div_nonneg hM_nn hq_pos.le)
    _ = _ := by unfold s₁; field_simp

end WeakExchange.SecondCrude.BV
