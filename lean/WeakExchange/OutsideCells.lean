-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.OutsideLabels
public import WeakExchange.Interior
public import WeakExchange.PlanBlocks
public import WeakExchange.WhitneyGrid
public import HubbardCoexistence.Phys.Plaquette
public import HubbardCoexistence.Phys.Exclusion
public import HubbardFerro.Holes.TraceNorm
public import HubbardSurface.Sec7Palm
import Mathlib

/-!
# Local loop bounds, trace-norm cell transfer, and Lemma 4.5 (Section 4.3 & Step 3)

Proves the local and cell-level estimates for the actual states and density-matrix pairs of
Section 4.3 and Section 4.4:
* **Local Equation (4.4)** (`local_outside_lowExchange_le` and `weighted_outside_lowExchange_le`):
  bounds `𝔼_σ[Tr(1_{A \ Ω_σ} Γ_σ)]` on any region `A` whose cells are read by the local kinetic
  energy `kinetic d (thicken d r A) f` (with `r ≥ loopLen d.toNat (2 * l)`), and proves the
  cutoff-weighted analogue in terms of `weightedKinetic d R ϕ f`.
* **Step 3b selective-reading kinetic bound** (`sum_readWave_weightedKinetic_le`): bounds
  `∑ s, 𝒦[ϕ f_s]` by `(1 + δ') 𝒦[ϕ f] + C_{δ'} (R² N_read² / l^{2d}) ⟨ϕ f, ϕ f⟩`.
* **Step 3c one-body `qbar` truncation** (`qbar_scalePair_truncPair_le_rawPair`): bounds
  `(scalePair truncPair ϕ).qbar` by `(1 + δ') (scalePair rawPair ϕ).qbar` plus the weighted hole
  trace on `Ω_σᶜ`.
* **Trace-norm comparison & diagonal trace bound** (`traceNorm_raw_sub_trunc_le`,
  `abs_weighted_diag_le_matTraceNorm`, `ballKernel_site_diag_re`).
* **Lemma 4.5** (`emptyVolume_near_full_pointwise` and `spinLabelWeight_mul_emptyVolume_near_full_le`):
  bounds `K.emptyVolume η (truncPair ...) (enlarged d L q z)` whenever all `q`-cubes within
  distance `1` of `z` are `.full`.
* **Cube weight `#𝒮` bounds** (`cubeWeight`, `occupation_biUnion_le_cubeWeight`).
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace Outside

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: Local plaquette loop transport and Equation (4.4) -/

section LocalPlaquette

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by
  cases d <;> decide

private lemma torusMaxDist_adj_le_one {x y : Sites d L}
    (hadj : (torusGraph d.toNat L).Adj x y) :
    torusMaxDist x y ≤ 1 := by
  obtain ⟨_, j₀, hj₀⟩ := hadj
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => ?_
  by_cases hj : j = j₀
  · subst hj
    rcases hj₀ with h | h
    · have hd : x j - y j = -1 := by
        have := congrFun h j; simp only [Pi.add_apply, Pi.single_eq_same] at this
        linear_combination -this
      rw [Whitney.coordDist_comm]
      have hd' : y j - x j = 1 := by linear_combination -hd
      unfold Whitney.coordDist
      rw [hd']
      by_cases hL1 : L = 1
      · subst hL1; simp
      · have hL2 : 1 < L := by have := Nat.pos_of_ne_zero (NeZero.ne L); omega
        have h1 : (1 : ZMod L).val = 1 := by
          simpa using (ZMod.val_natCast_of_lt hL2)
        rw [h1]; exact min_le_left _ _
    · have hd : x j - y j = 1 := by
        have := congrFun h j; simp only [Pi.add_apply, Pi.single_eq_same] at this
        linear_combination this
      unfold Whitney.coordDist
      rw [hd]
      by_cases hL1 : L = 1
      · subst hL1; simp
      · have hL2 : 1 < L := by have := Nat.pos_of_ne_zero (NeZero.ne L); omega
        have h1 : (1 : ZMod L).val = 1 := by
          simpa using (ZMod.val_natCast_of_lt hL2)
        rw [h1]; exact min_le_left _ _
  · have hd : x j = y j := by
      rcases hj₀ with h | h
      · have := congrFun h j; simpa [hj] using this.symm
      · have := congrFun h j; simpa [hj] using this
    rw [Whitney.coordDist, hd, sub_self, ZMod.val_zero]
    simp

private lemma torusMaxDist_triangle (x y z : Sites d L) :
    torusMaxDist x z ≤ torusMaxDist x y + torusMaxDist y z := by
  rw [Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => ?_
  have h1 : Whitney.coordDist (x j) (z j) ≤
      Whitney.coordDist (x j) (y j) + Whitney.coordDist (y j) (z j) := by
    unfold Whitney.coordDist
    have hsub : x j - z j = (x j - y j) + (y j - z j) := by ring
    rw [hsub]
    let a := x j - y j
    let b := y j - z j
    rcases le_total a.val (L - a.val) with ha | ha <;>
      rcases le_total b.val (L - b.val) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, ZMod.val_add]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    · rw [min_eq_left ha, min_eq_right hb]
      by_cases hb0 : b = 0
      · change min (a + b).val (L - (a + b).val) ≤ a.val + (L - b.val)
        rw [hb0]; simp
      · let _ : NeZero b := ⟨hb0⟩
        rw [← ZMod.val_neg_of_ne_zero b]
        have hrew : a + b = a - (-b) := by ring
        rw [hrew]
        rcases le_total (-b).val a.val with hba | hab
        · have hc : ((a.val - (-b).val : ℕ) : ZMod L) = a - (-b) := by
            rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hlt : a.val - (-b).val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a)
          rw [← hc, ZMod.val_natCast_of_lt hlt]
          exact (min_le_left _ _).trans (by omega)
        · have hneg : a - (-b) = -((-b) - a) := by ring
          rw [hneg]
          by_cases heq : (-b) - a = 0
          · simp [heq]
          · let _ : NeZero ((-b) - a) := ⟨heq⟩
            rw [ZMod.val_neg_of_ne_zero]
            have hc : (((-b).val - a.val : ℕ) : ZMod L) = (-b) - a := by
              rw [Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            have hlt : (-b).val - a.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (-b))
            rw [← hc, ZMod.val_natCast_of_lt hlt]
            exact (min_le_right _ _).trans (by omega)
    · rw [min_eq_right ha, min_eq_left hb]
      by_cases ha0 : a = 0
      · change min (a + b).val (L - (a + b).val) ≤ (L - a.val) + b.val
        rw [ha0]; simp
      · let _ : NeZero a := ⟨ha0⟩
        rw [← ZMod.val_neg_of_ne_zero a]
        have hrew : a + b = b - (-a) := by ring
        rw [hrew]
        rcases le_total (-a).val b.val with hab | hba
        · have hc : ((b.val - (-a).val : ℕ) : ZMod L) = b - (-a) := by
            rw [Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hlt : b.val - (-a).val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b)
          rw [← hc, ZMod.val_natCast_of_lt hlt]
          exact (min_le_left _ _).trans (by omega)
        · have hneg : b - (-a) = -((-a) - b) := by ring
          rw [hneg]
          by_cases heq : (-a) - b = 0
          · simp [heq]
          · let _ : NeZero ((-a) - b) := ⟨heq⟩
            rw [ZMod.val_neg_of_ne_zero]
            have hc : (((-a).val - b.val : ℕ) : ZMod L) = (-a) - b := by
              rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            have hlt : (-a).val - b.val < L := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (-a))
            rw [← hc, ZMod.val_natCast_of_lt hlt]
            exact (min_le_right _ _).trans (by omega)
    · rw [min_eq_right ha, min_eq_right hb]
      change min (a + b).val (L - (a + b).val) ≤ (L - a.val) + (L - b.val)
      by_cases ha0 : a = 0
      · rw [ha0]; simp
      by_cases hb0 : b = 0
      · rw [hb0]; simp
      let _ : NeZero a := ⟨ha0⟩
      let _ : NeZero b := ⟨hb0⟩
      rw [← ZMod.val_neg_of_ne_zero a, ← ZMod.val_neg_of_ne_zero b]
      have hneg : a + b = -((-a) + (-b)) := by ring
      rw [hneg]
      by_cases hab0 : (-a) + (-b) = 0
      · simp [hab0]
      · let _ : NeZero ((-a) + (-b)) := ⟨hab0⟩
        rw [ZMod.val_neg_of_ne_zero]
        have hlt := ZMod.val_lt ((-a) + (-b))
        have hmod : ((-a) + (-b)).val ≤ (-a).val + (-b).val := by
          rw [ZMod.val_add]; exact Nat.mod_le _ _
        exact (min_le_right _ _).trans (by omega)
  exact h1.trans (add_le_add (Whitney.coordDist_le_torusMaxDist x y j)
    (Whitney.coordDist_le_torusMaxDist y z j))

omit [NeZero L] in
private lemma torusMaxDist_translate (x z y : Sites d L) :
    torusMaxDist (x + z) (x + y) = torusMaxDist z y := by
  unfold torusMaxDist
  refine Finset.sup_congr rfl fun j _ => ?_
  have h : (x + z) j - (x + y) j = z j - y j := by simp
  rw [h]

private lemma sum_ordCost_local_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Region d L) {r : ℝ} (ψ : TJConf (Sites d L) → H)
    {z y : Sites d L} (hadj : (torusGraph d.toNat L).Adj z y)
    (hz : (torusMaxDist z 0 : ℝ) ≤ r) (hy : (torusMaxDist y 0 : ℝ) ≤ r) :
    ∑ x ∈ A, ordCost (stdSign _) (x + z) (x + y) ψ ≤ kinetic d (thicken d r A) ψ := by
  let B := thicken d r A
  have hmem : ∀ x ∈ A, (x + z, x + y) ∈ bonds d L B := by
    intro x hx
    have hxz : x + z ∈ B := by
      dsimp only [B]
      rw [thicken, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, x, hx, ?_⟩
      have h0 : torusMaxDist (x + z) x = torusMaxDist z 0 := by
        simpa using torusMaxDist_translate x z 0
      rwa [h0]
    have hxy : x + y ∈ B := by
      dsimp only [B]
      rw [thicken, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, x, hx, ?_⟩
      have h0 : torusMaxDist (x + y) x = torusMaxDist y 0 := by
        simpa using torusMaxDist_translate x y 0
      rwa [h0]
    rw [bonds, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hxz, hxy⟩, Plaquette.adj_add_left hadj⟩
  let g : Sites d L → Sites d L × Sites d L := fun x => (x + z, x + y)
  have hinj : Set.InjOn g (A : Set (Sites d L)) := by
    intro x₁ _ x₂ _ h
    exact add_right_cancel (Prod.mk.inj h).1
  calc
    ∑ x ∈ A, ordCost (stdSign _) (x + z) (x + y) ψ
      = ∑ e ∈ A.image g, ordCost (stdSign _) e.1 e.2 ψ :=
        (Finset.sum_image (f := fun e : Sites d L × Sites d L => ordCost (stdSign _) e.1 e.2 ψ)
          hinj).symm
    _ ≤ ∑ e ∈ bonds d L B, ordCost (stdSign _) e.1 e.2 ψ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
          (fun _ _ _ => ordCost_nonneg ..)
        rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
        exact hmem x hx
    _ = kinetic d B ψ := rfl

private lemma sum_pathCost_local_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Region d L) {r : ℝ} (ψ : TJConf (Sites d L) → H)
    {z : Sites d L} {w : List (Sites d L)}
    (hw : IsWalk (torusGraph d.toNat L).Adj z w)
    (hdist : (torusMaxDist z 0 : ℝ) + (w.length : ℝ) ≤ r) :
    ∑ x ∈ A, pathCost (stdSign _) ψ (x + z) (w.map (x + ·)) ≤
      (w.length : ℝ) * kinetic d (thicken d r A) ψ := by
  induction w generalizing z with
  | nil => simp [pathCost]
  | cons y w ih =>
    simp only [List.map_cons, pathCost, Finset.sum_add_distrib, List.length_cons] at hdist ⊢
    push_cast at hdist
    have hzy : torusMaxDist z y ≤ 1 := torusMaxDist_adj_le_one hw.1
    have hy0_nat : torusMaxDist y 0 ≤ torusMaxDist z 0 + 1 := by
      have ht := torusMaxDist_triangle y z 0
      have hsym : torusMaxDist y z = torusMaxDist z y := by
        unfold torusMaxDist
        exact Finset.sup_congr rfl fun j _ => Whitney.coordDist_comm (y j) (z j)
      omega
    have hy0_real : (torusMaxDist y 0 : ℝ) ≤ (torusMaxDist z 0 : ℝ) + 1 := by
      exact_mod_cast hy0_nat
    have hw_nn : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    have hz_r : (torusMaxDist z 0 : ℝ) ≤ r := by linarith
    have hy_r : (torusMaxDist y 0 : ℝ) ≤ r := by linarith
    have hstep := sum_ordCost_local_le A ψ hw.1 hz_r hy_r
    have hih := ih hw.2 (by linarith)
    push_cast
    linarith

open Classical in
/-- **Local Plaquette Transport Lemma:** Summing singlet expectations within distance `b` of a
vacancy `x ∈ A` costs at most `C * b^(d + 2) * kinetic d (thicken d r A) ψ` whenever
`(loopLen d.toNat b : ℝ) ≤ r`. -/
theorem local_plaquette_transport (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (b : ℕ) (A : Region d L) {r : ℝ} (ψ : TJConf (Sites d L) → H),
        1 ≤ b → 20 * (b + 2) ≤ L → (loopLen d.toNat b : ℝ) ≤ r →
        ∑ x ∈ A, ∑ u : Sites d L, ∑ w : Sites d L,
          (if (torusGraph d.toNat L).Adj u w ∧
              HubbardCoexistence.Phys.Near b x u ∧
              HubbardCoexistence.Phys.Near b x w then
            singletIn u w (fun η => η x = none) ψ else 0) ≤
        C * (b : ℝ) ^ (d.toNat + 2) * kinetic d (thicken d r A) ψ := by
  have hd := dim_two_le d
  have hd0 : (0 : ℝ) < d.toNat := by exact_mod_cast (by omega : 0 < d.toNat)
  refine ⟨3 ^ d.toNat * (2 * (d.toNat : ℝ) * (3 * (4 * ((d.toNat : ℝ) + 2)) ^ 2)),
    by positivity, ?_⟩
  intro L _ H _ _ b A r ψ hb hL hr
  have hk_nn : 0 ≤ kinetic d (thicken d r A) ψ :=
    Finset.sum_nonneg fun _ _ => ordCost_nonneg ..
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set K : ℝ := 3 * (loopLen d.toNat b : ℝ) ^ 2 * kinetic d (thicken d r A) ψ with hKdef
  have hK : 0 ≤ K := by positivity
  have hoff_sum : ∀ {v w : Sites d L},
      (torusGraph d.toNat L).Adj v w → Close b v → Close b w →
      ∑ x ∈ A, singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤ K := by
    intro v w hvw hv hw
    by_cases hv0 : v = 0
    · subst hv0
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hK
      refine Finset.sum_eq_zero fun η _ => ite_eq_right ?_
      rw [add_zero]; tauto
    by_cases hw0 : w = 0
    · subst hw0
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hK
      refine Finset.sum_eq_zero fun η _ => ite_eq_right ?_
      rw [add_zero]; tauto
    obtain ⟨i, j, rt, l_rt, hij, w1, hlen, a1, a2, a3, a4, hir, hi, hj, hrt⟩ :=
      exists_route hd hL hvw hv0 hw0 hv hw
    have hsym : ∀ p q, (torusGraph d.toNat L).Adj p q → (torusGraph d.toNat L).Adj q p :=
      fun _ _ h => h.symm
    have hW1 := isWalk_loop hsym w1 a1 a2 a3 a4
    have hW2 := isWalk_loop hsym w1 a4.symm a3.symm a2.symm a1.symm
    have hN1 : (loop 0 l_rt i j rt).length ≤ loopLen d.toNat b := by
      rw [length_loop, loopLen]; omega
    have hN2 : (loop 0 l_rt rt j i).length ≤ loopLen d.toNat b := by
      rw [length_loop, loopLen]; omega
    have hN1' : ((loop 0 l_rt i j rt).length : ℝ) ≤ loopLen d.toNat b := by exact_mod_cast hN1
    have hN2' : ((loop 0 l_rt rt j i).length : ℝ) ≤ loopLen d.toNat b := by exact_mod_cast hN2
    have each : ∀ x ∈ A, singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤
        (loopLen d.toNat b : ℝ) *
          (2 * pathCost (stdSign _) ψ (x + 0) ((loop 0 l_rt i j rt).map (x + ·)) +
           pathCost (stdSign _) ψ (x + 0) ((loop 0 l_rt rt j i).map (x + ·))) := by
      intro x _
      have h0 : singletIn (x + v) (x + w) (fun η => η x = none) ψ =
          singletIn (x + i) (x + j) (fun η => η x = none) ψ := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact singletIn_symm _ _ _ _
      have inj : Function.Injective (x + · : Sites d L → Sites d L) := add_right_injective x
      have hnot : ∀ {z}, z ∉ 0 :: l_rt → x + z ∉ (x + 0) :: l_rt.map (x + ·) := by
        intro z hz hin
        rw [← List.map_cons (f := (x + ·)), List.mem_map_of_injective inj] at hin
        exact hz hin
      have hrt0 : rt ≠ 0 := fun h => hrt (h ▸ List.mem_cons_self)
      have e1 := loop_map (x + ·) 0 l_rt i j rt
      have e2 := loop_map (x + ·) 0 l_rt rt j i
      rw [h0]
      have main := singletIn_le_of_loops (stdSign _) ψ
        (x := x + 0) (i := x + i) (j := x + j) (k := x + rt)
        (l₁ := loop (x + 0) (l_rt.map (x + ·)) (x + i) (x + j) (x + rt))
        (l₂ := loop (x + 0) (l_rt.map (x + ·)) (x + rt) (x + j) (x + i))
        (n := loopLen d.toNat b)
        (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
        (walkLast_loop ..) (walkLast_loop ..)
        (walkPerm_loop (hnot hi) (hnot hj) (hnot hrt) (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1))
        (walkPerm_loop (hnot hrt) (hnot hj) (hnot hi) (inj.ne a3.1.symm) (inj.ne hir.symm)
          (inj.ne a2.1.symm))
        (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1) (inj.ne hrt0) (by simp [loop])
        (fun y hy => mem_loop_symm hy)
      rw [e1, e2] at main
      simpa only [add_zero] using main
    have hd0_zero : (torusMaxDist (0 : Sites d L) 0 : ℝ) = 0 := by simp [torusMaxDist]
    have t1 := (sum_pathCost_local_le A ψ hW1 (by rw [hd0_zero, zero_add]; exact hN1'.trans hr)).trans
      (mul_le_mul_of_nonneg_right hN1' hk_nn)
    have t2 := (sum_pathCost_local_le A ψ hW2 (by rw [hd0_zero, zero_add]; exact hN2'.trans hr)).trans
      (mul_le_mul_of_nonneg_right hN2' hk_nn)
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (loopLen d.toNat b : ℝ) *
          (2 * ∑ x ∈ A, pathCost (stdSign _) ψ (x + 0) ((loop 0 l_rt i j rt).map (x + ·)) +
           ∑ x ∈ A, pathCost (stdSign _) ψ (x + 0) ((loop 0 l_rt rt j i).map (x + ·)))
        ≤ (loopLen d.toNat b : ℝ) *
            (2 * ((loopLen d.toNat b : ℝ) * kinetic d (thicken d r A) ψ) +
             (loopLen d.toNat b : ℝ) * kinetic d (thicken d r A) ψ) := by gcongr
      _ = K := by rw [hKdef]; ring
  have h1 : ∑ x ∈ A, ∑ u : Sites d L, ∑ w : Sites d L,
      (if (torusGraph d.toNat L).Adj u w ∧
          HubbardCoexistence.Phys.Near b x u ∧
          HubbardCoexistence.Phys.Near b x w then
        singletIn u w (fun η => η x = none) ψ else 0) =
      ∑ v : Sites d L, ∑ w : Sites d L,
        if (torusGraph d.toNat L).Adj v w ∧ Close b v ∧ Close b w then
          ∑ x ∈ A, singletIn (x + v) (x + w) (fun η => η x = none) ψ else 0 := by
    have e : ∀ x : Sites d L, ∑ u : Sites d L, ∑ w : Sites d L,
        (if (torusGraph d.toNat L).Adj u w ∧
            HubbardCoexistence.Phys.Near b x u ∧
            HubbardCoexistence.Phys.Near b x w then
          singletIn u w (fun η => η x = none) ψ else 0) =
        ∑ v : Sites d L, ∑ w : Sites d L,
          if (torusGraph d.toNat L).Adj v w ∧ Close b v ∧ Close b w then
            singletIn (x + v) (x + w) (fun η => η x = none) ψ else 0 := by
      intro x
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.coe_addLeft, Plaquette.adj_add_iff, Plaquette.near_add_iff]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rfl
    · simp
  rw [h1]
  have h2 : ∑ v : Sites d L, ∑ w : Sites d L,
      (if (torusGraph d.toNat L).Adj v w ∧ Close b v ∧ Close b w then
        ∑ x ∈ A, singletIn (x + v) (x + w) (fun η => η x = none) ψ else 0) ≤
      ∑ v : Sites d L, ∑ w : Sites d L,
        (if (torusGraph d.toNat L).Adj v w ∧ Close b v ∧ Close b w then K else 0) := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · exact hoff_sum h.1 h.2.1 h.2.2
    · exact le_rfl
  refine (h2.trans (Plaquette.sum_offsets_le b hK)).trans ?_
  have hlen : (loopLen d.toNat b : ℝ) ≤ 4 * ((d.toNat : ℝ) + 2) * (b : ℝ) := by
    unfold loopLen
    push_cast
    nlinarith
  calc
    (2 * (b : ℝ) + 1) ^ d.toNat * (2 * (d.toNat : ℝ) * K)
      ≤ (3 * (b : ℝ)) ^ d.toNat *
          (2 * (d.toNat : ℝ) *
            (3 * (4 * ((d.toNat : ℝ) + 2) * (b : ℝ)) ^ 2 * kinetic d (thicken d r A) ψ)) := by
        rw [hKdef]
        gcongr
        linarith
    _ = 3 ^ d.toNat * (2 * (d.toNat : ℝ) * (3 * (4 * ((d.toNat : ℝ) + 2)) ^ 2)) *
          (b : ℝ) ^ (d.toNat + 2) * kinetic d (thicken d r A) ψ := by
        rw [mul_pow, pow_add]; ring

omit [NeZero L] in
private lemma near_phys_of_body_near {r : ℕ} {x y : Sites d L}
    (h : HubbardDoping.Body.Near r x y) :
    HubbardCoexistence.Phys.Near r x y := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu, rfl⟩

open Classical in
private lemma vac_selCellOp_le_near {l : ℕ} (hl : 1 ≤ l) (hlL : l ≤ L)
    (v : Sites d L) (Y_zone : Region d L) (x : Sites d L) (f : Wave d L) :
    d.toReal * (⟪vac x (cplx f),
      selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
      1 / (2 * (l : ℝ) ^ d.toNat) * ∑ u : Sites d L, ∑ w : Sites d L,
        if (torusGraph d.toNat L).Adj u w ∧
            HubbardCoexistence.Phys.Near (2 * l) x u ∧
            HubbardCoexistence.Phys.Near (2 * l) x w then
          singletIn u w (fun η => η x = none) f else 0 := by
  have hd_pos := Sec1.dim_toReal_pos d
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  unfold selCellOp
  rw [re_inner_exOp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hsng : Crossover.sngl u w (fun η => vac x (cplx f) η) =
      singletIn u w (fun η => η x = none) f := by
    rw [PhaseMeasure.sngl_vac]
    unfold singletIn
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · have he : cplx f (swapAt u w η) - cplx f η = ((f (swapAt u w η) - f η : ℝ) : ℂ) := by
        simp [cplx_apply]
      rw [he, Complex.norm_real]
    · rfl
  rw [hsng]
  have hsn_nn : 0 ≤ singletIn u w (fun η => η x = none) f :=
    Crossover.singletIn_nonneg _ _ _ _
  by_cases hcell : (torusGraph d.toNat L).Adj u w ∧
      cellIdx l v u = cellIdx l v x ∧ cellIdx l v w = cellIdx l v x
  · have hnu : HubbardCoexistence.Phys.Near (2 * l) x u :=
      near_phys_of_body_near (near_of_same_cell l hl hlL v x u hcell.2.1.symm)
    have hnw : HubbardCoexistence.Phys.Near (2 * l) x w :=
      near_phys_of_body_near (near_of_same_cell l hl hlL v x w hcell.2.2.symm)
    rw [ite_eq_left ⟨hcell.1, hnu, hnw⟩]
    have hwt : d.toReal * selCellWt d L l v Y_zone (cellIdx l v x) u w ≤
        1 / (2 * (l : ℝ) ^ d.toNat) := by
      have h1 := selCellWt_le (d := d) hl hlL v Y_zone (cellIdx l v x) u w
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      refine h2.trans (le_of_eq ?_)
      field_simp [hd_pos.ne']
    calc
      d.toReal * (selCellWt d L l v Y_zone (cellIdx l v x) u w *
          singletIn u w (fun η => η x = none) f)
        = (d.toReal * selCellWt d L l v Y_zone (cellIdx l v x) u w) *
            singletIn u w (fun η => η x = none) f := by ring
      _ ≤ (1 / (2 * (l : ℝ) ^ d.toNat)) * singletIn u w (fun η => η x = none) f :=
          mul_le_mul_of_nonneg_right hwt hsn_nn
  · have hwt0 : selCellWt d L l v Y_zone (cellIdx l v x) u w = 0 := by
      unfold selCellWt cellExWt
      by_cases hr : isReadCell d L l v Y_zone (cellIdx l v x) <;> simp [hr, hcell]
    rw [hwt0, zero_mul, mul_zero]
    split_ifs <;> positivity

private lemma sum_readAngle_vac_le {l N_read : ℕ} [NeZero N_read] (hN : 2 ≤ N_read)
    (v : Sites d L) (Y_zone : Region d L) (x : Sites d L) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read,
      readAngle (s (cellIdx l v x)) *
        siteOccupation x (readWave d L l N_read v Y_zone s f) ≤
    (⟪vac x (cplx f),
      selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re +
      13 / (N_read : ℝ) * siteOccupation x f := by
  let A_op := selCellOp d L l v Y_zone
  let i := cellIdx l v x
  let ψ := vac x (cplx f)
  have hsite_ψ : ‖ψ‖ ^ 2 = siteOccupation x f := by
    rw [norm_sq_eq]
    unfold siteOccupation
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp only [ψ]
    rw [vac_apply]
    split_ifs <;> simp [cplx_apply]
  have hsite_s : ∀ s : Sites d L → ZMod N_read,
      siteOccupation x (readWave d L l N_read v Y_zone s f) = ‖meas A_op s ψ‖ ^ 2 := by
    intro s
    have hcomm : vac x (meas A_op s (cplx f)) = meas A_op s ψ :=
      commute_meas (fun j => vac_comm_exOp x _) s (cplx f)
    rw [norm_sq_eq, ← hcomm]
    unfold siteOccupation readWave readAmp
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [vac_apply]
    split_ifs <;> simp [A_op]
  simp_rw [hsite_s]
  have herr := sum_expect_err (N := N_read) hN (selCellOp_selfAdjoint (l := l) v Y_zone)
    (selCellOp_comm (l := l) v Y_zone) i (selCellOp_nonneg (l := l) v Y_zone i)
    (selCellOp_le_one (l := l) v Y_zone i) ψ
  have hmean : ∑ s : Sites d L → ZMod N_read, (⟪meas A_op s ψ, A_op i (meas A_op s ψ)⟫_ℂ).re =
      (⟪ψ, A_op i ψ⟫_ℂ).re := by
    have hc := congrArg Complex.re
      (sum_inner_meas_comm (N := N_read) hN (selCellOp_selfAdjoint (l := l) v Y_zone)
        (S := A_op i) (fun j => selCellOp_comm (l := l) v Y_zone i j) ψ)
    rw [Complex.re_sum] at hc
    have hsym : ∀ χ : Amp (Sites d L), (⟪A_op i χ, χ⟫_ℂ).re = (⟪χ, A_op i χ⟫_ℂ).re := fun χ => by
      rw [← inner_conj_symm, Complex.conj_re]
    simp_rw [hsym] at hc
    exact hc
  have hsub : ∑ s : Sites d L → ZMod N_read, readAngle (s i) * ‖meas A_op s ψ‖ ^ 2 -
      ∑ s : Sites d L → ZMod N_read, (⟪meas A_op s ψ, A_op i (meas A_op s ψ)⟫_ℂ).re ≤
      ∑ s : Sites d L → ZMod N_read,
        |(⟪meas A_op s ψ, A_op i (meas A_op s ψ)⟫_ℂ).re - readAngle (s i) * ‖meas A_op s ψ‖ ^ 2| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [hmean] at hsub
  rw [hsite_ψ] at herr
  linarith

/-- **Unconditional Local Equation (4.4):** For any region `A` whose touching cells are read
(`∀ x ∈ A, isReadCell d L l v Y_zone (cellIdx l v x)`), the mean hole trace outside
`Ω_{v,s} = lowExchangeRegion d L l N_read τ₀ v Y_zone s` is bounded by the local kinetic energy on
`thicken d r A` (`r ≥ loopLen d.toNat (2 * l)`) plus the reading discretization error `13 / (τ₀ N_read)`
on `occupation d A f`. -/
theorem local_outside_lowExchange_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l N_read : ℕ) [NeZero L] [NeZero N_read]
        {τ₀ R r : ℝ}, 2 ≤ N_read → 1 ≤ l → 20 * (2 * l + 2) ≤ L →
        0 < τ₀ → 0 < R → (loopLen d.toNat (2 * l) : ℝ) ≤ r →
        ∀ (v : Sites d L) (Y_zone A : Region d L),
        (∀ x ∈ A, isReadCell d L l v Y_zone (cellIdx l v x)) →
        ∀ (f : Wave d L),
        (∑ s : Sites d L → ZMod N_read,
          ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
            (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace
              (A \ lowExchangeRegion d L l N_read τ₀ v Y_zone s)
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C / τ₀) * ((l : ℝ) / R) ^ 2 * (R ^ 2 * kinetic d (thicken d r A) f) +
          (13 / (τ₀ * (N_read : ℝ))) * occupation d A f := by
  obtain ⟨C₀, hC₀, hplaq⟩ := local_plaquette_transport d
  have hd_pos := Sec1.dim_toReal_pos d
  refine ⟨C₀ * (2 : ℝ) ^ (d.toNat + 1) / d.toReal, by positivity, ?_⟩
  intro L l N_read _ _ τ₀ R r hN hl hL hτ₀ hR hr v Y_zone A hread f
  have hlL : l ≤ L := by omega
  have h1 : ∀ s : Sites d L → ZMod N_read,
      (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
        (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω).localTrace
          (A \ lowExchangeRegion d L l N_read τ₀ v Y_zone s)
        ∂allMeasure (Sites d L) (Sites d L)) =
      ∑ x ∈ A, (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
        siteOccupation x (readWave d L l N_read v Y_zone s f) := by
    intro s
    let B := A \ lowExchangeRegion d L l N_read τ₀ v Y_zone s
    let φ := readWave d L l N_read v Y_zone s f
    have htr : ∀ ω, spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace B =
        ∑ X : Finset (Sites d L), ((X ∩ B).card : ℝ) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
      intro ω
      have hloc : (rawPair d L l v φ ω).localTrace B =
          ∑ x : Sites d L, (if x ∈ B then (1 : ℝ) else 0) *
            ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re := by
        unfold Pair.localTrace
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hloc, spinLabelWeight_mul_rawPair_trace]
      refine Finset.sum_congr rfl fun X _ => ?_
      congr 1
      simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall htr),
      (integral_labelAmp_holes_expect (l := l) v φ (fun X => ((X ∩ B).card : ℝ))).2]
    change occupation d B φ = _
    rw [← sum_siteOccupation_eq B φ]
    dsimp only [B, φ]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hmark : ∀ x ∈ A,
      (∑ s : Sites d L → ZMod N_read,
        (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
          siteOccupation x (readWave d L l N_read v Y_zone s f)) ≤
      (1 / τ₀) * ∑ s : Sites d L → ZMod N_read,
        readAngle (s (cellIdx l v x)) *
          siteOccupation x (readWave d L l N_read v Y_zone s f) := by
    intro x hx
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hocc_nn := siteOccupation_nonneg x (readWave d L l N_read v Y_zone s f)
    by_cases hmem : x ∈ lowExchangeRegion d L l N_read τ₀ v Y_zone s
    · simp only [hmem, not_true_eq_false, ↓reduceIte, zero_mul]
      have hra := readAngle_nonneg (s (cellIdx l v x))
      positivity
    · simp only [hmem, not_false_eq_true, ↓reduceIte, one_mul]
      have hgt : τ₀ < readAngle (s (cellIdx l v x)) := by
        by_contra hle
        push Not at hle
        exact hmem (mem_lowExchangeRegion_iff.mpr ⟨hread x hx, hle⟩)
      have hge1 : 1 ≤ (1 / τ₀) * readAngle (s (cellIdx l v x)) := by
        rw [one_div, inv_mul_eq_div, one_le_div hτ₀]
        exact hgt.le
      calc
        siteOccupation x (readWave d L l N_read v Y_zone s f)
          ≤ ((1 / τ₀) * readAngle (s (cellIdx l v x))) *
              siteOccupation x (readWave d L l N_read v Y_zone s f) :=
            le_mul_of_one_le_left hocc_nn hge1
        _ = (1 / τ₀) * (readAngle (s (cellIdx l v x)) *
              siteOccupation x (readWave d L l N_read v Y_zone s f)) := by ring
  have hsum_A :
      (∑ x ∈ A, ∑ s : Sites d L → ZMod N_read,
        (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
          siteOccupation x (readWave d L l N_read v Y_zone s f)) ≤
      (1 / τ₀) * ∑ x ∈ A,
        ((⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re +
          13 / (N_read : ℝ) * siteOccupation x f) := by
    refine (Finset.sum_le_sum hmark).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => sum_readAngle_vac_le hN v Y_zone x f) (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_siteOccupation_eq A f] at hsum_A
  open Classical in
  have hvac_sum : ∑ x ∈ A,
      (⟪vac x (cplx f),
        selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
      (C₀ * (2 : ℝ) ^ (d.toNat + 1) / d.toReal) * (l : ℝ) ^ 2 *
        kinetic d (thicken d r A) f := by
    have hd_sum : d.toReal * ∑ x ∈ A,
        (⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
        C₀ * (2 : ℝ) ^ (d.toNat + 1) * (l : ℝ) ^ 2 * kinetic d (thicken d r A) f := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun x _ => vac_selCellOp_le_near hl hlL v Y_zone x f).trans ?_
      rw [← Finset.mul_sum]
      have hp := hplaq L (2 * l) A f (by omega) hL hr
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
      calc
        (1 / (2 * (l : ℝ) ^ d.toNat)) *
          ∑ x ∈ A, ∑ u : Sites d L, ∑ w : Sites d L,
            (if (torusGraph d.toNat L).Adj u w ∧
                HubbardCoexistence.Phys.Near (2 * l) x u ∧
                HubbardCoexistence.Phys.Near (2 * l) x w then
              singletIn u w (fun η => η x = none) f else 0)
          ≤ (1 / (2 * (l : ℝ) ^ d.toNat)) *
              (C₀ * ((2 * l : ℕ) : ℝ) ^ (d.toNat + 2) * kinetic d (thicken d r A) f) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = C₀ * (2 : ℝ) ^ (d.toNat + 1) * (l : ℝ) ^ 2 * kinetic d (thicken d r A) f := by
            push_cast
            rw [mul_pow, pow_add, pow_add (2 : ℝ) d.toNat 1, pow_one]
            field_simp [hl_pos.ne']
            ring
    have hdiv : ∑ x ∈ A,
        (⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
        C₀ * (2 : ℝ) ^ (d.toNat + 1) * (l : ℝ) ^ 2 * kinetic d (thicken d r A) f / d.toReal :=
      (le_div_iff₀ hd_pos).mpr (by rw [mul_comm]; exact hd_sum)
    refine hdiv.trans (le_of_eq (by ring))
  have hmul_τ := mul_le_mul_of_nonneg_left
    (add_le_add hvac_sum (le_refl (13 / (N_read : ℝ) * occupation d A f)))
    (show 0 ≤ 1 / τ₀ by positivity)
  have halg : (1 / τ₀) *
      ((C₀ * (2 : ℝ) ^ (d.toNat + 1) / d.toReal) * (l : ℝ) ^ 2 * kinetic d (thicken d r A) f +
        13 / (N_read : ℝ) * occupation d A f) =
      ((C₀ * (2 : ℝ) ^ (d.toNat + 1) / d.toReal) / τ₀) * ((l : ℝ) / R) ^ 2 *
        (R ^ 2 * kinetic d (thicken d r A) f) +
      (13 / (τ₀ * (N_read : ℝ))) * occupation d A f := by
    field_simp [hτ₀.ne', hR.ne']
  linarith

/-! #### Cutoff-weighted local Equation (4.4) for `weightedKinetic d R ϕ f` (Step 3c) -/

private lemma phi_sq_ordCost_le_weightedOrdCost (ϕ : Sites d L → ℝ) {D_ϕ : ℝ} (_hD : 0 ≤ D_ϕ)
    {x p q : Sites d L} (hpx : |ϕ x - ϕ p| ≤ D_ϕ) (hqx : |ϕ x - ϕ q| ≤ D_ϕ)
    (f : Wave d L) :
    ϕ x ^ 2 * ordCost (stdSign _) p q f ≤
      3 * weightedOrdCost (stdSign _) ϕ p q f +
        2 * D_ϕ ^ 2 * (siteOccupation p f + siteOccupation q f) := by
  have hpx2 : (ϕ x - ϕ p) ^ 2 ≤ D_ϕ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have hqx2 : (ϕ x - ϕ q) ^ 2 ≤ D_ϕ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqx 2
  have hswap_sum :
      (∑ η : TJConf (Sites d L), if η p = none ∧ η q ≠ none then ‖f (swapAt p q η)‖ ^ 2 else 0) ≤
        siteOccupation q f := by
    have hinv : Function.Involutive (swapAt p q : TJConf (Sites d L) → TJConf (Sites d L)) :=
      CubeTrial.swapAt_swapAt p q
    calc
      (∑ η : TJConf (Sites d L), if η p = none ∧ η q ≠ none then ‖f (swapAt p q η)‖ ^ 2 else 0)
        = ∑ ζ : TJConf (Sites d L),
            if (swapAt p q ζ) p = none ∧ (swapAt p q ζ) q ≠ none then
              ‖f (swapAt p q (swapAt p q ζ))‖ ^ 2 else 0 :=
          (Equiv.sum_comp hinv.toPerm _).symm
      _ = ∑ ζ : TJConf (Sites d L), if ζ q = none ∧ ζ p ≠ none then ‖f ζ‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun ζ _ => ?_
          rw [hinv ζ, Compare.swapAt_left, Compare.swapAt_right]
      _ ≤ siteOccupation q f := by
          unfold siteOccupation
          refine Finset.sum_le_sum fun ζ _ => ?_
          by_cases hq' : ζ q = none <;> by_cases hp' : ζ p = none
          · simp [hq', hp']; positivity
          · simp [hq', hp']
          · simp [hq', hp']
          · simp [hq', hp']
  have hpoint : ∀ η : TJConf (Sites d L),
      ϕ x ^ 2 * Exclusion.ordTerm (stdSign _) p q f η ≤
        3 * (if η p = none then
              (if η q = none then ϕ p ^ 2 * ‖f η‖ ^ 2
               else (1 / 2) * ‖ϕ q • f (swapAt p q η) -
                 (ϕ p * holeSign (stdSign _) p q η) • f η‖ ^ 2)
            else 0) +
        2 * D_ϕ ^ 2 *
          ((if η p = none then ‖f η‖ ^ 2 else 0) +
           (if η p = none ∧ η q ≠ none then ‖f (swapAt p q η)‖ ^ 2 else 0)) := by
    intro η
    unfold Exclusion.ordTerm
    by_cases hp0 : η p = none
    · by_cases hq0 : η q = none
      · simp only [hp0, hq0, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
        have h1 : ϕ x ^ 2 ≤ 3 * ϕ p ^ 2 + 2 * D_ϕ ^ 2 := by
          have h2 : ϕ x ^ 2 ≤ 2 * ϕ p ^ 2 + 2 * (ϕ x - ϕ p) ^ 2 := by
            nlinarith [sq_nonneg (ϕ p - (ϕ x - ϕ p))]
          nlinarith [sq_nonneg (ϕ p)]
        have hfn : 0 ≤ ‖f η‖ ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right h1 hfn]
      · simp only [hp0, hq0, ↓reduceIte, ne_eq, not_false_eq_true, and_self, Real.norm_eq_abs,
          sq_abs, smul_eq_mul]
        let u : ℝ := f (swapAt p q η)
        let s_η : ℝ := holeSign (stdSign _) p q η
        let w : ℝ := s_η * f η
        have hs_le : w ^ 2 ≤ (f η) ^ 2 := by
          have hs1 : s_η ^ 2 ≤ 1 := by
            rw [sq_le_one_iff_abs_le_one]; exact Compare.abs_holeSign _ p q η
          dsimp only [w]
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) hs1
        have hid : ϕ x * (u - w) =
            (ϕ q * u - ϕ p * w) + (ϕ x - ϕ q) * u - (ϕ x - ϕ p) * w := by ring
        have h3 : (ϕ x * (u - w)) ^ 2 ≤
            3 * (ϕ q * u - ϕ p * w) ^ 2 + 3 * ((ϕ x - ϕ q) ^ 2 * u ^ 2) +
              3 * ((ϕ x - ϕ p) ^ 2 * w ^ 2) := by
          rw [hid]
          nlinarith [sq_nonneg ((ϕ q * u - ϕ p * w) - (ϕ x - ϕ q) * u),
            sq_nonneg ((ϕ q * u - ϕ p * w) + (ϕ x - ϕ p) * w),
            sq_nonneg ((ϕ x - ϕ q) * u + (ϕ x - ϕ p) * w)]
        have h4 : (ϕ x - ϕ q) ^ 2 * u ^ 2 ≤ D_ϕ ^ 2 * u ^ 2 :=
          mul_le_mul_of_nonneg_right hqx2 (sq_nonneg u)
        have h5 : (ϕ x - ϕ p) ^ 2 * w ^ 2 ≤ D_ϕ ^ 2 * (f η) ^ 2 :=
          (mul_le_mul_of_nonneg_right hpx2 (sq_nonneg w)).trans
            (mul_le_mul_of_nonneg_left hs_le (sq_nonneg D_ϕ))
        have hew : ϕ p * holeSign (stdSign _) p q η * f η = ϕ p * w := by
          dsimp only [w, s_η]; ring
        have helhs : ϕ x ^ 2 * (1 / 2 * (u - w) ^ 2) = (1 / 2) * (ϕ x * (u - w)) ^ 2 := by ring
        dsimp only [u, w, s_η] at h3 h4 h5 hew helhs ⊢
        rw [hew, helhs]
        nlinarith [sq_nonneg (f (swapAt p q η)), sq_nonneg (f η), sq_nonneg D_ϕ]
    · simp [hp0]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun η _ => hpoint η
  rw [← Finset.mul_sum] at hsum
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  change ϕ x ^ 2 * ordCost (stdSign _) p q f ≤
    3 * weightedOrdCost (stdSign _) ϕ p q f +
      2 * D_ϕ ^ 2 * (siteOccupation p f +
        ∑ η, if η p = none ∧ η q ≠ none then ‖f (swapAt p q η)‖ ^ 2 else 0) at hsum
  linarith [mul_le_mul_of_nonneg_left (add_le_add_left hswap_sum (siteOccupation p f))
    (show 0 ≤ 2 * D_ϕ ^ 2 by positivity)]

private lemma sum_phi_sq_ordCost_le (A : Region d L) {r R L_ϕ D_ϕ : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D_ϕ)
    (ϕ : Sites d L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    {z y : Sites d L} (hadj : (torusGraph d.toNat L).Adj z y)
    (hz : (torusMaxDist z 0 : ℝ) ≤ r) (hy : (torusMaxDist y 0 : ℝ) ≤ r)
    (hz_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + z)| ≤ D_ϕ)
    (hy_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + y)| ≤ D_ϕ)
    (_hLϕ : 0 ≤ L_ϕ) (f : Wave d L) :
    ∑ x : Sites d L, ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) f ≤
      (3 / R ^ 2) * weightedKinetic d R ϕ f +
        4 * D_ϕ ^ 2 * occupation d (thicken d r A) f := by
  let B := thicken d r A
  have hrestrict : ∑ x : Sites d L, ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) f =
      ∑ x ∈ A, ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) f := by
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hxA => ?_
    have h0 : ϕ x = 0 := by_contra fun hne => hxA (hsupp x hne)
    simp [h0]
  rw [hrestrict]
  have hsum_A : ∑ x ∈ A, ϕ x ^ 2 * ordCost (stdSign _) (x + z) (x + y) f ≤
      3 * (∑ x ∈ A, weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f) +
        2 * D_ϕ ^ 2 * ((∑ x ∈ A, siteOccupation (x + z) f) +
          (∑ x ∈ A, siteOccupation (x + y) f)) := by
    refine (Finset.sum_le_sum fun x _ =>
      phi_sq_ordCost_le_weightedOrdCost ϕ hD (hz_lip x) (hy_lip x) f).trans (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hw_le : ∑ x ∈ A, weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f ≤
      (1 / R ^ 2) * weightedKinetic d R ϕ f := by
    let g : Sites d L → Sites d L × Sites d L := fun x => (x + z, x + y)
    have hinj : Set.InjOn g (A : Set (Sites d L)) := fun x₁ _ x₂ _ h =>
      add_right_cancel (Prod.mk.inj h).1
    have hmem : ∀ x ∈ A, g x ∈ bonds d L Finset.univ := fun x _ => by
      rw [bonds, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, Plaquette.adj_add_left hadj⟩
    have h1 : ∑ x ∈ A, weightedOrdCost (stdSign _) ϕ (x + z) (x + y) f ≤
        ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
      rw [(Finset.sum_image (f := fun e : Sites d L × Sites d L =>
        weightedOrdCost (stdSign _) ϕ e.1 e.2 f) hinj).symm]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
        (fun _ _ _ => weightedOrdCost_nonneg ..)
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      exact hmem x hx
    unfold weightedKinetic
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 : ℝ) by norm_num)
    have heq : (1 / R ^ 2) * (R ^ 2 * ∑ e ∈ bonds d L Finset.univ,
        weightedOrdCost (stdSign _) ϕ e.1 e.2 f) =
        ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
      field_simp [hR.ne']
    linarith
  have hocc_shift : ∀ u : Sites d L, (torusMaxDist u 0 : ℝ) ≤ r →
      ∑ x ∈ A, siteOccupation (x + u) f ≤ occupation d B f := by
    intro u hu
    rw [← sum_siteOccupation_eq B f]
    have hinj : Set.InjOn (fun x : Sites d L => x + u) (A : Set (Sites d L)) :=
      fun x₁ _ x₂ _ h => add_right_cancel h
    rw [(Finset.sum_image (f := fun y => siteOccupation y f) hinj).symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      (fun _ _ _ => siteOccupation_nonneg _ f)
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    dsimp only [B]
    rw [thicken, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, x, hx, ?_⟩
    have h0 : torusMaxDist (x + u) x = torusMaxDist u 0 := by
      simpa using torusMaxDist_translate x u 0
    rwa [h0]
  have ho1 := hocc_shift z hz
  have ho2 := hocc_shift y hy
  dsimp only [B] at ho1 ho2
  have hmul_o := mul_le_mul_of_nonneg_left (add_le_add ho1 ho2) (show 0 ≤ 2 * D_ϕ ^ 2 by positivity)
  have hmul_k := mul_le_mul_of_nonneg_left hw_le (show (0 : ℝ) ≤ 3 by norm_num)
  have hk_eq : 3 * (1 / R ^ 2 * weightedKinetic d R ϕ f) =
      (3 / R ^ 2) * weightedKinetic d R ϕ f := by ring
  linarith

private lemma sum_phi_sq_pathCost_le (A : Region d L) {r R L_ϕ : ℝ}
    (hR : 0 < R) (hLϕ : 0 ≤ L_ϕ)
    (ϕ : Sites d L → ℝ) (hsupp : ∀ x, ϕ x ≠ 0 → x ∈ A)
    (hlip : ∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ)
    (k : ℕ) {z : Sites d L} {w : List (Sites d L)}
    (hw : IsWalk (torusGraph d.toNat L).Adj z w)
    (hz_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + z)| ≤ (k : ℝ) * L_ϕ)
    (hdist : (torusMaxDist z 0 : ℝ) + (w.length : ℝ) ≤ r)
    (f : Wave d L) :
    ∑ x : Sites d L, ϕ x ^ 2 * pathCost (stdSign _) f (x + z) (w.map (x + ·)) ≤
      (w.length : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
        4 * (((k + w.length : ℕ) : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f) := by
  induction w generalizing z k with
  | nil => simp [pathCost]
  | cons y w ih =>
    simp only [List.map_cons, pathCost, mul_add, Finset.sum_add_distrib, List.length_cons] at hdist ⊢
    push_cast at hdist
    have hzy : torusMaxDist z y ≤ 1 := torusMaxDist_adj_le_one hw.1
    have hy0_nat : torusMaxDist y 0 ≤ torusMaxDist z 0 + 1 := by
      have ht := torusMaxDist_triangle y z 0
      have hsym : torusMaxDist y z = torusMaxDist z y := by
        unfold torusMaxDist
        exact Finset.sup_congr rfl fun j _ => Whitney.coordDist_comm (y j) (z j)
      omega
    have hy0_real : (torusMaxDist y 0 : ℝ) ≤ (torusMaxDist z 0 : ℝ) + 1 := by
      exact_mod_cast hy0_nat
    have hw_nn : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    have hz_r : (torusMaxDist z 0 : ℝ) ≤ r := by linarith
    have hy_r : (torusMaxDist y 0 : ℝ) ≤ r := by linarith
    have hy_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + y)| ≤ ((k + 1 : ℕ) : ℝ) * L_ϕ := fun x => by
      have hadj_x : (torusGraph d.toNat L).Adj (x + z) (x + y) := Plaquette.adj_add_left hw.1
      have hstep := hlip (x + z) (x + y) hadj_x
      calc
        |ϕ x - ϕ (x + y)| = |(ϕ x - ϕ (x + z)) - (ϕ (x + y) - ϕ (x + z))| := by ring_nf
        _ ≤ |ϕ x - ϕ (x + z)| + |ϕ (x + y) - ϕ (x + z)| := abs_sub _ _
        _ ≤ (k : ℝ) * L_ϕ + L_ϕ := add_le_add (hz_lip x) hstep
        _ = ((k + 1 : ℕ) : ℝ) * L_ϕ := by push_cast; ring
    let D_max : ℝ := ((k + (w.length + 1) : ℕ) : ℝ) * L_ϕ
    have hD_nn : 0 ≤ D_max := by positivity
    have hk_le : (k : ℝ) * L_ϕ ≤ D_max :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + (w.length + 1))) hLϕ
    have hk1_le : ((k + 1 : ℕ) : ℝ) * L_ϕ ≤ D_max :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ k + (w.length + 1))) hLϕ
    have hstep := sum_phi_sq_ordCost_le A hR hD_nn ϕ hsupp hw.1 hz_r hy_r
      (fun x => (hz_lip x).trans hk_le) (fun x => (hy_lip x).trans hk1_le) hLϕ f
    have hih := ih (k + 1) hw.2 hy_lip (by linarith)
    have hN_eq : k + 1 + w.length = k + (w.length + 1) := by omega
    rw [hN_eq] at hih
    dsimp only [D_max] at hstep
    push_cast at hstep hih ⊢
    linarith

/-- **Cutoff-weighted Local Equation (4.4):** For any cutoff `ϕ : Sites d L → [0, 1]` supported on `A`
with nearest-neighbor Lipschitz bound `L_ϕ`, such that every occupied site of `A` lies in a read cell,
the weighted hole trace outside `Ω_{v,s}` is bounded by `(C / τ₀) (l / R)² 𝒦[ϕ f]` plus the
Lipschitz loop remainder `(C / τ₀) l⁴ L_ϕ² ⟨n_{A⁺}⟩_f` and reading error `(13 / (τ₀ N_read)) ⟨ϕ f, ϕ f⟩`. -/
theorem weighted_outside_lowExchange_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l N_read : ℕ) [NeZero L] [NeZero N_read]
        {τ₀ R r L_ϕ : ℝ}, 2 ≤ N_read → 1 ≤ l → 20 * (2 * l + 2) ≤ L →
        0 < τ₀ → 0 < R → 0 ≤ L_ϕ →
        (loopLen d.toNat (2 * l) : ℝ) ≤ r →
        ∀ (v : Sites d L) (Y_zone A : Region d L)
        (ϕ : Sites d L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
        ∀ (f : Wave d L),
        (∀ x ∈ A, siteOccupation x f ≠ 0 → isReadCell d L l v Y_zone (cellIdx l v x)) →
        (∑ s : Sites d L → ZMod N_read,
          ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
            (scalePair (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
              (lowExchangeRegion d L l N_read τ₀ v Y_zone s)ᶜ
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
          (C / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f := by
  have hd := dim_two_le d
  have hd_pos := Sec1.dim_toReal_pos d
  let C_loop : ℝ := 3 ^ d.toNat * (2 * (d.toNat : ℝ) *
    (3 * (4 * ((d.toNat : ℝ) + 2)) ^ 2)) * (2 : ℝ) ^ (d.toNat + 1) / d.toReal
  let C_lip : ℝ := 3 ^ d.toNat * (2 * (d.toNat : ℝ) *
    (12 * (4 * ((d.toNat : ℝ) + 2)) ^ 4)) * (2 : ℝ) ^ (d.toNat + 3) / d.toReal
  refine ⟨max (3 * C_loop) C_lip, by positivity, ?_⟩
  intro L l N_read _ _ τ₀ R r L_ϕ hN hl hL hτ₀ hR hLϕ hr v Y_zone A ϕ hϕ hsupp hlip f hread
  have hlL : l ≤ L := by omega
  have h1 : ∀ s : Sites d L → ZMod N_read,
      (∫ ω, spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω *
        (scalePair (rawPair d L l v (readWave d L l N_read v Y_zone s f) ω) ϕ hϕ).localTrace
          (lowExchangeRegion d L l N_read τ₀ v Y_zone s)ᶜ
        ∂allMeasure (Sites d L) (Sites d L)) =
      ∑ x ∈ A, (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
        (ϕ x ^ 2 * siteOccupation x (readWave d L l N_read v Y_zone s f)) := by
    intro s
    let B := (lowExchangeRegion d L l N_read τ₀ v Y_zone s)ᶜ
    let φ := readWave d L l N_read v Y_zone s f
    have htr : ∀ ω, spinLabelWeight d L l v φ ω *
        (scalePair (rawPair d L l v φ ω) ϕ hϕ).localTrace B =
        ∑ X : Finset (Sites d L),
          (∑ x ∈ X, if x ∈ B then ϕ x ^ 2 else 0) * ‖labelAmp d L l v φ ω X‖ ^ 2 := by
      intro ω
      have hloc : (scalePair (rawPair d L l v φ ω) ϕ hϕ).localTrace B =
          ∑ x : Sites d L, (if x ∈ B then ϕ x ^ 2 else 0) *
            ∑ i : Fin 2, ((rawPair d L l v φ ω).Γ (x, i) (x, i)).re := by
        rw [scalePair_localTrace]
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hloc, spinLabelWeight_mul_rawPair_trace]
    rw [integral_congr_ae (Filter.Eventually.of_forall htr),
      (integral_labelAmp_holes_expect (l := l) v φ
        (fun X => ∑ x ∈ X, if x ∈ B then ϕ x ^ 2 else 0)).2]
    have hocc_B : (∑ η, (∑ x ∈ holes η, if x ∈ B then ϕ x ^ 2 else 0) * ‖φ η‖ ^ 2) =
        ∑ x : Sites d L, (if x ∈ B then ϕ x ^ 2 else 0) * siteOccupation x φ := by
      unfold siteOccupation
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun x _ => rfl
      ext x; simp
    rw [hocc_B]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [φ]
      by_cases hxB : x ∈ B
      · have hnot : x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s := Finset.mem_compl.mp hxB
        simp [hxB, hnot]
      · have hmem : x ∈ lowExchangeRegion d L l N_read τ₀ v Y_zone s := by
          simpa [B] using hxB
        simp [hxB, hmem]
    · intro x _ hxA
      have h0 : ϕ x = 0 := by_contra fun hne => hxA (hsupp x hne)
      simp [h0]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hmark : ∀ x ∈ A,
      (∑ s : Sites d L → ZMod N_read,
        (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
          (ϕ x ^ 2 * siteOccupation x (readWave d L l N_read v Y_zone s f))) ≤
      (1 / τ₀) * ϕ x ^ 2 *
        ((⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re +
          13 / (N_read : ℝ) * siteOccupation x f) := by
    intro x hx
    by_cases hocc0 : siteOccupation x f = 0
    · have hs_zero : ∀ s : Sites d L → ZMod N_read,
          siteOccupation x (readWave d L l N_read v Y_zone s f) = 0 := by
        have hsum_s : ∑ s : Sites d L → ZMod N_read,
            siteOccupation x (readWave d L l N_read v Y_zone s f) = 0 := by
          have heq_occ : ∀ g : TJConf (Sites d L) → ℂ, siteOccupation x g = occupation d {x} g := by
            intro g
            rw [← sum_siteOccupation_eq {x} g, Finset.sum_singleton]
          simp_rw [heq_occ]
          rw [sum_readWave_occupation hN v Y_zone {x} f, ← sum_siteOccupation_eq {x} f,
            Finset.sum_singleton, hocc0]
        exact fun s => (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => siteOccupation_nonneg _ _)).mp hsum_s s (Finset.mem_univ s)
      have hlhs0 : (∑ s : Sites d L → ZMod N_read,
          (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
            (ϕ x ^ 2 * siteOccupation x (readWave d L l N_read v Y_zone s f))) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hs_zero s]; ring
      rw [hlhs0, hocc0, mul_zero, add_zero]
      have hnn := selCellOp_nonneg (l := l) v Y_zone (cellIdx l v x) (vac x (cplx f))
      positivity
    · have hrc : isReadCell d L l v Y_zone (cellIdx l v x) := hread x hx hocc0
      have hle_sum :
          (∑ s : Sites d L → ZMod N_read,
            (if x ∉ lowExchangeRegion d L l N_read τ₀ v Y_zone s then (1 : ℝ) else 0) *
              (ϕ x ^ 2 * siteOccupation x (readWave d L l N_read v Y_zone s f))) ≤
          ((1 / τ₀) * ϕ x ^ 2) * ∑ s : Sites d L → ZMod N_read,
            readAngle (s (cellIdx l v x)) *
              siteOccupation x (readWave d L l N_read v Y_zone s f) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have hocc_nn := siteOccupation_nonneg x (readWave d L l N_read v Y_zone s f)
        by_cases hmem : x ∈ lowExchangeRegion d L l N_read τ₀ v Y_zone s
        · simp only [hmem, not_true_eq_false, ↓reduceIte, zero_mul]
          have hra := readAngle_nonneg (s (cellIdx l v x))
          positivity
        · simp only [hmem, not_false_eq_true, ↓reduceIte, one_mul]
          have hgt : τ₀ < readAngle (s (cellIdx l v x)) := by
            by_contra hle
            push Not at hle
            exact hmem (mem_lowExchangeRegion_iff.mpr ⟨hrc, hle⟩)
          have hge1 : 1 ≤ (1 / τ₀) * readAngle (s (cellIdx l v x)) := by
            rw [one_div, inv_mul_eq_div, one_le_div hτ₀]
            exact hgt.le
          have h2 := le_mul_of_one_le_left (mul_nonneg (sq_nonneg (ϕ x)) hocc_nn) hge1
          linarith [show ((1 / τ₀) * readAngle (s (cellIdx l v x))) *
              (ϕ x ^ 2 * siteOccupation x (readWave d L l N_read v Y_zone s f)) =
            (1 / τ₀) * ϕ x ^ 2 *
              (readAngle (s (cellIdx l v x)) *
                siteOccupation x (readWave d L l N_read v Y_zone s f)) by ring]
      exact hle_sum.trans (mul_le_mul_of_nonneg_left (sum_readAngle_vac_le hN v Y_zone x f)
        (by positivity))
  have hsum_A := Finset.sum_le_sum hmark
  have hsplit_A :
      ∑ x ∈ A, (1 / τ₀) * ϕ x ^ 2 *
        ((⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re +
          13 / (N_read : ℝ) * siteOccupation x f) ≤
      (1 / τ₀) * (∑ x : Sites d L, ϕ x ^ 2 *
        (⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re) +
        (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f := by
    have hsub_u :
        ∑ x ∈ A, ϕ x ^ 2 *
          (⟪vac x (cplx f),
            selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
        ∑ x : Sites d L, ϕ x ^ 2 *
          (⟪vac x (cplx f),
            selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ =>
        mul_nonneg (sq_nonneg _) (selCellOp_nonneg _ _ _ _)
    have hsub_w : ∑ x ∈ A, ϕ x ^ 2 * siteOccupation x f ≤ weightedOccupation ϕ f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ =>
        mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)
    have hexp :
        ∑ x ∈ A, (1 / τ₀) * ϕ x ^ 2 *
          ((⟪vac x (cplx f),
            selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re +
            13 / (N_read : ℝ) * siteOccupation x f) =
        (1 / τ₀) * (∑ x ∈ A, ϕ x ^ 2 *
          (⟪vac x (cplx f),
            selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re) +
          (13 / (τ₀ * (N_read : ℝ))) * (∑ x ∈ A, ϕ x ^ 2 * siteOccupation x f) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hexp]
    exact add_le_add (mul_le_mul_of_nonneg_left hsub_u (by positivity))
      (mul_le_mul_of_nonneg_left hsub_w (by positivity))
  -- Bound the weighted plaquette sum over `x : Sites d L`
  let b : ℕ := 2 * l
  have hb : 1 ≤ b := by omega
  let N_len : ℕ := loopLen d.toNat b
  let K_step : ℝ := 3 * (N_len : ℝ) ^ 2 *
    ((3 / R ^ 2) * weightedKinetic d R ϕ f +
      4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f)
  have hK_nn : 0 ≤ K_step := by
    have hk := weightedKinetic_nonneg (d := d) R ϕ f
    have ho : 0 ≤ occupation d (thicken d r A) f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    positivity
  have hoff_sum : ∀ {v₀ w₀ : Sites d L},
      (torusGraph d.toNat L).Adj v₀ w₀ → Close b v₀ → Close b w₀ →
      ∑ x : Sites d L, ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f ≤ K_step := by
    intro v₀ w₀ hvw hv hw
    by_cases hv0 : v₀ = 0
    · subst hv0
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hK_nn
      have h0 : singletIn (x + 0) (x + w₀) (fun η => η x = none) f = 0 :=
        Finset.sum_eq_zero fun η _ => ite_eq_right (by rw [add_zero]; tauto)
      rw [h0, mul_zero]
    by_cases hw0 : w₀ = 0
    · subst hw0
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hK_nn
      have h0 : singletIn (x + v₀) (x + 0) (fun η => η x = none) f = 0 :=
        Finset.sum_eq_zero fun η _ => ite_eq_right (by rw [add_zero]; tauto)
      rw [h0, mul_zero]
    obtain ⟨i, j, rt, l_rt, hij, w1, hlen, a1, a2, a3, a4, hir, hi, hj, hrt⟩ :=
      exists_route hd hL hvw hv0 hw0 hv hw
    have hsym : ∀ p q, (torusGraph d.toNat L).Adj p q → (torusGraph d.toNat L).Adj q p :=
      fun _ _ h => h.symm
    have hW1 := isWalk_loop hsym w1 a1 a2 a3 a4
    have hW2 := isWalk_loop hsym w1 a4.symm a3.symm a2.symm a1.symm
    have hN1 : (loop 0 l_rt i j rt).length ≤ N_len := by
      dsimp only [N_len, b]; rw [length_loop, loopLen]; omega
    have hN2 : (loop 0 l_rt rt j i).length ≤ N_len := by
      dsimp only [N_len, b]; rw [length_loop, loopLen]; omega
    have hN1' : ((loop 0 l_rt i j rt).length : ℝ) ≤ N_len := by exact_mod_cast hN1
    have hN2' : ((loop 0 l_rt rt j i).length : ℝ) ≤ N_len := by exact_mod_cast hN2
    have each : ∀ x : Sites d L,
        ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f ≤
        (N_len : ℝ) *
          (2 * (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt i j rt).map (x + ·))) +
           (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt rt j i).map (x + ·)))) := by
      intro x
      have h0 : singletIn (x + v₀) (x + w₀) (fun η => η x = none) f =
          singletIn (x + i) (x + j) (fun η => η x = none) f := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact singletIn_symm _ _ _ _
      have inj : Function.Injective (x + · : Sites d L → Sites d L) := add_right_injective x
      have hnot : ∀ {z}, z ∉ 0 :: l_rt → x + z ∉ (x + 0) :: l_rt.map (x + ·) := by
        intro z hz hin
        rw [← List.map_cons (f := (x + ·)), List.mem_map_of_injective inj] at hin
        exact hz hin
      have hrt0 : rt ≠ 0 := fun h => hrt (h ▸ List.mem_cons_self)
      have e1 := loop_map (x + ·) 0 l_rt i j rt
      have e2 := loop_map (x + ·) 0 l_rt rt j i
      rw [h0]
      have main := singletIn_le_of_loops (stdSign _) f
        (x := x + 0) (i := x + i) (j := x + j) (k := x + rt)
        (l₁ := loop (x + 0) (l_rt.map (x + ·)) (x + i) (x + j) (x + rt))
        (l₂ := loop (x + 0) (l_rt.map (x + ·)) (x + rt) (x + j) (x + i))
        (n := N_len)
        (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
        (walkLast_loop ..) (walkLast_loop ..)
        (walkPerm_loop (hnot hi) (hnot hj) (hnot hrt) (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1))
        (walkPerm_loop (hnot hrt) (hnot hj) (hnot hi) (inj.ne a3.1.symm) (inj.ne hir.symm)
          (inj.ne a2.1.symm))
        (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1) (inj.ne hrt0) (by simp [loop])
        (fun y hy => mem_loop_symm hy)
      rw [e1, e2] at main
      have main' : singletIn (x + i) (x + j) (fun η => η x = none) f ≤
          (N_len : ℝ) *
            (2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt i j rt)) +
             pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt rt j i))) := by
        simpa only [add_zero] using main
      have hm := mul_le_mul_of_nonneg_left main' (sq_nonneg (ϕ x))
      linarith [show ϕ x ^ 2 * ((N_len : ℝ) *
          (2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt i j rt)) +
           pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt rt j i)))) =
        (N_len : ℝ) *
          (2 * (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt i j rt))) +
           (ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) (List.map (x + ·) (loop 0 l_rt rt j i)))) by ring]
    have hd0_zero : (torusMaxDist (0 : Sites d L) 0 : ℝ) = 0 := by simp [torusMaxDist]
    have hz0_lip : ∀ x : Sites d L, |ϕ x - ϕ (x + 0)| ≤ ((0 : ℕ) : ℝ) * L_ϕ := fun _ => by
      rw [add_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    have hk_nn := weightedKinetic_nonneg (d := d) R ϕ f
    have ho_nn : 0 ≤ occupation d (thicken d r A) f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have t1 : ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt i j rt).map (x + ·)) ≤
        (N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
          4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f) := by
      refine (sum_phi_sq_pathCost_le A (r := r) hR hLϕ ϕ hsupp hlip 0 hW1 hz0_lip
        (by rw [hd0_zero, zero_add]; exact hN1'.trans hr) f).trans ?_
      simp only [Nat.zero_add]
      have hlen1 : ((loop 0 l_rt i j rt).length : ℝ) * L_ϕ ≤ (N_len : ℝ) * L_ϕ :=
        mul_le_mul_of_nonneg_right hN1' hLϕ
      have hsq1 : (((loop 0 l_rt i j rt).length : ℝ) * L_ϕ) ^ 2 ≤ ((N_len : ℝ) * L_ϕ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlen1 2
      refine mul_le_mul hN1' (add_le_add le_rfl ?_) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) ho_nn
    have t2 : ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt rt j i).map (x + ·)) ≤
        (N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
          4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f) := by
      refine (sum_phi_sq_pathCost_le A (r := r) hR hLϕ ϕ hsupp hlip 0 hW2 hz0_lip
        (by rw [hd0_zero, zero_add]; exact hN2'.trans hr) f).trans ?_
      simp only [Nat.zero_add]
      have hlen2 : ((loop 0 l_rt rt j i).length : ℝ) * L_ϕ ≤ (N_len : ℝ) * L_ϕ :=
        mul_le_mul_of_nonneg_right hN2' hLϕ
      have hsq2 : (((loop 0 l_rt rt j i).length : ℝ) * L_ϕ) ^ 2 ≤ ((N_len : ℝ) * L_ϕ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlen2 2
      refine mul_le_mul hN2' (add_le_add le_rfl ?_) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by norm_num)) ho_nn
    refine (Finset.sum_le_sum fun x _ => each x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (N_len : ℝ) *
          (2 * ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt i j rt).map (x + ·)) +
           ∑ x, ϕ x ^ 2 * pathCost (stdSign _) f (x + 0) ((loop 0 l_rt rt j i).map (x + ·)))
        ≤ (N_len : ℝ) *
            (2 * ((N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
              4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f)) +
             (N_len : ℝ) * ((3 / R ^ 2) * weightedKinetic d R ϕ f +
              4 * ((N_len : ℝ) * L_ϕ) ^ 2 * occupation d (thicken d r A) f)) := by gcongr
      _ = K_step := by dsimp only [K_step]; ring
  open Classical in
  have hvac_w :
      ∑ x : Sites d L, ϕ x ^ 2 *
        (⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
      (3 * C_loop) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
        C_lip * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f := by
    have hd_sum : d.toReal * ∑ x : Sites d L, ϕ x ^ 2 *
        (⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
        (1 / (2 * (l : ℝ) ^ d.toNat)) *
          ((2 * (b : ℝ) + 1) ^ d.toNat * (2 * (d.toNat : ℝ) * K_step)) := by
      rw [Finset.mul_sum]
      have heach : ∀ x : Sites d L,
          d.toReal * (ϕ x ^ 2 *
            (⟪vac x (cplx f),
              selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re) ≤
          (1 / (2 * (l : ℝ) ^ d.toNat)) *
            (ϕ x ^ 2 * ∑ u : Sites d L, ∑ w : Sites d L,
              if (torusGraph d.toNat L).Adj u w ∧
                  HubbardCoexistence.Phys.Near b x u ∧
                  HubbardCoexistence.Phys.Near b x w then
                singletIn u w (fun η => η x = none) f else 0) := by
        intro x
        have hv1 := mul_le_mul_of_nonneg_left
          (vac_selCellOp_le_near hl hlL v Y_zone x f) (sq_nonneg (ϕ x))
        linarith [show ϕ x ^ 2 * (d.toReal *
            (⟪vac x (cplx f), selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re) =
          d.toReal * (ϕ x ^ 2 *
            (⟪vac x (cplx f), selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re) by ring,
          show ϕ x ^ 2 * ((1 / (2 * (l : ℝ) ^ d.toNat)) * ∑ u : Sites d L, ∑ w : Sites d L,
            if (torusGraph d.toNat L).Adj u w ∧ HubbardCoexistence.Phys.Near b x u ∧
                HubbardCoexistence.Phys.Near b x w then
              singletIn u w (fun η => η x = none) f else 0) =
          (1 / (2 * (l : ℝ) ^ d.toNat)) * (ϕ x ^ 2 * ∑ u : Sites d L, ∑ w : Sites d L,
            if (torusGraph d.toNat L).Adj u w ∧ HubbardCoexistence.Phys.Near b x u ∧
                HubbardCoexistence.Phys.Near b x w then
              singletIn u w (fun η => η x = none) f else 0) by ring]
      refine (Finset.sum_le_sum fun x _ => heach x).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hrew : ∑ x : Sites d L, ϕ x ^ 2 * ∑ u : Sites d L, ∑ w : Sites d L,
          (if (torusGraph d.toNat L).Adj u w ∧
              HubbardCoexistence.Phys.Near b x u ∧
              HubbardCoexistence.Phys.Near b x w then
            singletIn u w (fun η => η x = none) f else 0) =
          ∑ v₀ : Sites d L, ∑ w₀ : Sites d L,
            if (torusGraph d.toNat L).Adj v₀ w₀ ∧ Close b v₀ ∧ Close b w₀ then
              ∑ x : Sites d L, ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f
            else 0 := by
        have e : ∀ x : Sites d L,
            ϕ x ^ 2 * ∑ u : Sites d L, ∑ w : Sites d L,
              (if (torusGraph d.toNat L).Adj u w ∧
                  HubbardCoexistence.Phys.Near b x u ∧
                  HubbardCoexistence.Phys.Near b x w then
                singletIn u w (fun η => η x = none) f else 0) =
            ∑ v₀ : Sites d L, ∑ w₀ : Sites d L,
              if (torusGraph d.toNat L).Adj v₀ w₀ ∧ Close b v₀ ∧ Close b w₀ then
                ϕ x ^ 2 * singletIn (x + v₀) (x + w₀) (fun η => η x = none) f else 0 := by
          intro x
          rw [← Equiv.sum_comp (Equiv.addLeft x), Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₀ _ => ?_
          rw [← Equiv.sum_comp (Equiv.addLeft x), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₀ _ => ?_
          simp only [Equiv.coe_addLeft, Plaquette.adj_add_iff, Plaquette.near_add_iff,
            mul_ite, mul_zero]
        simp_rw [e]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₀ _ => ?_
        split_ifs <;> simp
      rw [hrew]
      refine (Finset.sum_le_sum fun v₀ _ => Finset.sum_le_sum fun w₀ _ => ?_).trans
        (Plaquette.sum_offsets_le b hK_nn)
      split_ifs with h
      · exact hoff_sum h.1 h.2.1 h.2.2
      · exact le_rfl
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hlen : (N_len : ℝ) ≤ 4 * ((d.toNat : ℝ) + 2) * (b : ℝ) := by
      dsimp only [N_len]; unfold loopLen; push_cast; nlinarith
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    have hk_nn := weightedKinetic_nonneg (d := d) R ϕ f
    have ho_nn : 0 ≤ occupation d (thicken d r A) f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hrhs_le :
        (1 / (2 * (l : ℝ) ^ d.toNat)) *
          ((2 * (b : ℝ) + 1) ^ d.toNat * (2 * (d.toNat : ℝ) * K_step)) ≤
        d.toReal * ((3 * C_loop) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
          C_lip * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f) := by
      have h3b : 2 * (b : ℝ) + 1 ≤ 3 * (b : ℝ) := by linarith
      have hK_le : K_step ≤
          3 * (4 * ((d.toNat : ℝ) + 2) * (b : ℝ)) ^ 2 *
            ((3 / R ^ 2) * weightedKinetic d R ϕ f +
              4 * ((4 * ((d.toNat : ℝ) + 2) * (b : ℝ)) * L_ϕ) ^ 2 *
                occupation d (thicken d r A) f) := by
        dsimp only [K_step]
        have hlen_lip : (N_len : ℝ) * L_ϕ ≤ (4 * ((d.toNat : ℝ) + 2) * (b : ℝ)) * L_ϕ :=
          mul_le_mul_of_nonneg_right hlen hLϕ
        gcongr
      calc
        (1 / (2 * (l : ℝ) ^ d.toNat)) *
            ((2 * (b : ℝ) + 1) ^ d.toNat * (2 * (d.toNat : ℝ) * K_step))
          ≤ (1 / (2 * (l : ℝ) ^ d.toNat)) *
              ((3 * (b : ℝ)) ^ d.toNat *
                (2 * (d.toNat : ℝ) *
                  (3 * (4 * ((d.toNat : ℝ) + 2) * (b : ℝ)) ^ 2 *
                    ((3 / R ^ 2) * weightedKinetic d R ϕ f +
                      4 * ((4 * ((d.toNat : ℝ) + 2) * (b : ℝ)) * L_ϕ) ^ 2 *
                        occupation d (thicken d r A) f)))) := by gcongr
        _ = d.toReal * ((3 * C_loop) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
              C_lip * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f) := by
            dsimp only [C_loop, C_lip, b]
            push_cast
            rw [mul_pow, mul_pow (2 : ℝ) (l : ℝ) d.toNat]
            field_simp [hl_pos.ne', hd_pos.ne', hR.ne']
            ring
    exact le_of_mul_le_mul_left (hd_sum.trans hrhs_le) hd_pos
  have hk_nn := weightedKinetic_nonneg (d := d) R ϕ f
  have ho_nn : 0 ≤ occupation d (thicken d r A) f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hmax1 : 3 * C_loop ≤ max (3 * C_loop) C_lip := le_max_left _ _
  have hmax2 : C_lip ≤ max (3 * C_loop) C_lip := le_max_right _ _
  have hvac_max :
      ∑ x : Sites d L, ϕ x ^ 2 *
        (⟪vac x (cplx f),
          selCellOp d L l v Y_zone (cellIdx l v x) (vac x (cplx f))⟫_ℂ).re ≤
      max (3 * C_loop) C_lip * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
        max (3 * C_loop) C_lip * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f := by
    refine hvac_w.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax1 (sq_nonneg _)) hk_nn
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax2 (by positivity))
          (sq_nonneg _)) ho_nn
  have hcomb := hsum_A.trans (hsplit_A.trans (add_le_add
    (mul_le_mul_of_nonneg_left hvac_max (show 0 ≤ 1 / τ₀ by positivity)) le_rfl))
  linarith [show (1 / τ₀) *
      (max (3 * C_loop) C_lip * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
        max (3 * C_loop) C_lip * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f) =
    (max (3 * C_loop) C_lip / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
      (max (3 * C_loop) C_lip / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f by ring]

/-- Specialization of `weighted_outside_lowExchange_le` to `Y_zone = nonVoidZone d L q u` for any
`Grid.fits`-supported state `f`: every occupied site automatically lies in a read cell when
`2 * l ≤ q ≤ L`, so no `isReadCell` hypothesis on `A` is needed. -/
theorem weighted_outside_nonVoidZone_le (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid d L q)
        {J b τ₀ R r L_ϕ : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L →
        20 * (2 * l + 2) ≤ L →
        0 < τ₀ → 0 < R → 0 ≤ L_ϕ →
        (loopLen d.toNat (2 * l) : ℝ) ≤ r →
        ∀ (v : Sites d L) (A : Region d L)
        (ϕ : Sites d L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
        ∀ {f : Wave d L},
        (∀ η, f η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η)) →
        (∑ s : Sites d L → ZMod N_read,
          ∫ ω, spinLabelWeight d L l v (readWave d L l N_read v (nonVoidZone d L q u) s f) ω *
            (scalePair (rawPair d L l v (readWave d L l N_read v (nonVoidZone d L q u) s f) ω)
              ϕ hϕ).localTrace
              (lowExchangeRegion d L l N_read τ₀ v (nonVoidZone d L q u) s)ᶜ
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
          (C / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f := by
  obtain ⟨C, hC, hmain⟩ := weighted_outside_lowExchange_le d
  refine ⟨C, hC, fun L q l N_read _ _ D J b τ₀ R r L_ϕ u hN hl h2l hqL hL hτ₀ hR hLϕ hr
    v A ϕ hϕ hsupp hlip f hfits => ?_⟩
  refine hmain L l N_read hN hl hL hτ₀ hR hLϕ hr v (nonVoidZone d L q u) A ϕ hϕ hsupp hlip f ?_
  intro x _ hocc
  have hex : ∃ η : TJConf (Sites d L), η x = none ∧ f η ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hocc (Finset.sum_eq_zero fun η _ => ?_)
    by_cases hx : η x = none
    · simp [hx, hall η hx]
    · simp [hx]
  obtain ⟨η, hx, hfn⟩ := hex
  have hxh : x ∈ holes η := by simp [hx]
  exact fullCell_hole_isReadCell D (hfits η hfn) hl h2l hqL v hxh

end LocalPlaquette

/-! ### Part 2: Step 3b selective-reading perturbation of `weightedKinetic` -/

section WeightedReadingKinetic

variable {d : Dim} {L l N_read : ℕ} [NeZero L] [NeZero N_read]

private def weightedCovDiff {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) : Amp V →L[ℂ] Amp V :=
  (ϕ y : ℂ) • (dia (movable x y) * sw x y) - (ϕ x : ℂ) • dia (moveSign s x y)

private lemma weightedCovDiff_apply {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) (φ : Amp V) :
    weightedCovDiff s ϕ x y φ =
      (ϕ y : ℂ) • dia (movable x y) (sw x y φ) - (ϕ x : ℂ) • dia (moveSign s x y) φ := rfl

private lemma weightedOrdCost_eq_amp {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) (x y : V) (φ : Amp V) :
    weightedOrdCost s ϕ x y (fun η => φ η) =
      ‖dia (fun η => ϕ x * bothVac x y η) φ‖ ^ 2 +
        (1 / 2) * ‖weightedCovDiff s ϕ x y φ‖ ^ 2 := by
  rw [norm_dia_sq, norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [weightedCovDiff_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    dia_apply, dia_apply, sw_apply]
  unfold bothVac movable moveSign
  by_cases hx : η x = none <;> by_cases hy : η y = none
  · simp [hx, hy]
  · simp only [hx, hy, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false,
      mul_zero, sq, zero_mul, zero_add, Complex.real_smul, smul_eq_mul]
    have hvec : (ϕ y : ℂ) * φ.ofLp (swapAt x y η) - ↑(ϕ x * holeSign s x y η) * φ.ofLp η =
        (ϕ y : ℂ) * (↑(1 : ℝ) * φ.ofLp (swapAt x y η)) -
          (ϕ x : ℂ) * (↑(holeSign s x y η) * φ.ofLp η) := by
      push_cast; ring
    rw [hvec]
  · simp [hx, hy]
  · simp [hx, hy]

private lemma norm_weightedCovDiff_expI_le {V : Type*} [Fintype V] [DecidableEq V]
    (s : SignRule V) (ϕ : V → ℝ) {w : V → V → ℝ} {δ_tr : ℝ} (x y : V)
    (htr : ‖sw x y * exOp w * sw x y - exOp w‖ ≤ δ_tr) (φ : Amp V) :
    ‖weightedCovDiff s ϕ x y (expI (exOp w) φ)‖ ≤
      ‖weightedCovDiff s ϕ x y φ‖ + |ϕ x| * δ_tr * ‖vac x φ‖ := by
  have hsa := exOp_selfAdjoint w
  set w' : V → V → ℝ := fun u q => w (Equiv.swap x y u) (Equiv.swap x y q)
  have hU : sw x y * expI (exOp w) * sw x y = expI (exOp w') := by
    rw [← expI_conj (sw_mul_sw x y) (sw_mul_sw x y), sw_exOp_sw]
  have e1 : sw x y (expI (exOp w) φ) = expI (exOp w') (sw x y φ) := by
    rw [← hU]
    change _ = sw x y (expI (exOp w) ((sw x y * sw x y) φ))
    rw [sw_mul_sw]; rfl
  have c1 := congrArg (fun T : Amp V →L[ℂ] Amp V => T (sw x y φ))
    (commute_expI (dia_comm_exOp (movable_holeFun x y) w')).eq
  change dia (movable x y) (expI (exOp w') (sw x y φ)) =
    expI (exOp w') (dia (movable x y) (sw x y φ)) at c1
  have c2 := congrArg (fun T : Amp V →L[ℂ] Amp V => T φ)
    (commute_expI (dia_comm_exOp (moveSign_holeFun s x y) w)).eq
  change dia (moveSign s x y) (expI (exOp w) φ) =
    expI (exOp w) (dia (moveSign s x y) φ) at c2
  have e2 : weightedCovDiff s ϕ x y (expI (exOp w) φ) =
      expI (exOp w') (weightedCovDiff s ϕ x y φ) +
        (ϕ x : ℂ) • ((expI (exOp w') - expI (exOp w)) (dia (moveSign s x y) φ)) := by
    rw [weightedCovDiff_apply, weightedCovDiff_apply, e1, c1, c2,
      map_sub, map_smul, map_smul, sub_apply, smul_sub]
    abel
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add (norm_expI_apply (exOp_selfAdjoint w') _).le ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hδ : ‖expI (exOp w') - expI (exOp w)‖ ≤ δ_tr := by
    refine (norm_expI_sub_le (exOp_selfAdjoint w') hsa).trans ?_
    rw [← sw_exOp_sw]; exact htr
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hδ (norm_moveSign_le s x y φ) (norm_nonneg _) ((norm_nonneg _).trans hδ))

/-- **Step 3b (Selective-reading perturbation of `weightedKinetic`):**
For any cutoff `ϕ : Sites d L → ℝ`, reading resolution `N_read ≥ 2`, cell scale `1 ≤ l ≤ L`,
and parameter `δ' > 0`, summing `𝒦[ϕ f_s]` over all selective cell-exchange outcomes `s`
multiplies `𝒦[ϕ f]` by at most `1 + δ'` plus `(1 + 1 / δ') * 64 d (R² N_read² / l^{2d}) ⟨ϕ f, ϕ f⟩`. -/
theorem sum_readWave_weightedKinetic_le (hN : 2 ≤ N_read) (hl : 1 ≤ l) (hlL : l ≤ L)
    (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (v : Sites d L) (Y_zone : Region d L) (ϕ : Sites d L → ℝ) (f : Wave d L) :
    ∑ s : Sites d L → ZMod N_read,
      weightedKinetic d R ϕ (readWave d L l N_read v Y_zone s f) ≤
    (1 + δ') * weightedKinetic d R ϕ f +
      (1 + 1 / δ') * (64 * d.toReal) *
        (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
        weightedOccupation ϕ f := by
  let A_op := selCellOp d L l v Y_zone
  let φ : Amp (Sites d L) := cplx f
  let δ_tr : ℝ := 8 * (N_read : ℝ) / (l : ℝ) ^ d.toNat
  have hyoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ 2 ≤ (1 + δ') * a ^ 2 + (1 + 1 / δ') * b ^ 2 := by
    intro a b _ _
    have h1 : 0 ≤ (δ' * a - b) ^ 2 := sq_nonneg _
    have h2 : δ' * ((1 + δ') * a ^ 2 + (1 + 1 / δ') * b ^ 2 - (a + b) ^ 2) =
        (δ' * a - b) ^ 2 := by field_simp [hδ'.ne']; ring
    exact le_of_mul_le_mul_left (by linarith) hδ'
  have hmeas_eq : ∀ e : Sites d L × Sites d L,
      ∑ s : Sites d L → ZMod N_read,
        weightedOrdCost (stdSign _) ϕ e.1 e.2 (readWave d L l N_read v Y_zone s f) =
      ∑ a : Sites d L → ZMod N_read, wt a ^ 2 *
        weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) := by
    intro e
    have piece : ∀ (c : ℝ) (T : Amp (Sites d L) →L[ℂ] Amp (Sites d L)),
        ∑ s : Sites d L → ZMod N_read, c * ‖T (meas A_op s φ)‖ ^ 2 =
          ∑ a : Sites d L → ZMod N_read, wt a ^ 2 * (c * ‖T (expI (gen A_op a) φ)‖ ^ 2) := by
      intro c T
      rw [← Finset.mul_sum, sum_norm_map_meas, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    unfold readWave readAmp
    simp_rw [weightedOrdCost_eq_amp, mul_add, Finset.sum_add_distrib]
    have p1 := piece 1 (dia (fun η => ϕ e.1 * bothVac e.1 e.2 η))
    simp only [one_mul] at p1
    rw [p1, piece (1 / 2) (weightedCovDiff (stdSign _) ϕ e.1 e.2)]
  have hexpI_bond : ∀ (a : Sites d L → ZMod N_read) (e : Sites d L × Sites d L),
      weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) ≤
      (1 + δ') * weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
        (1 / 2) * (1 + 1 / δ') * δ_tr ^ 2 * (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
    intro a e
    let W_gen : Sites d L → Sites d L → ℝ :=
      fun p q => ∑ i, ((a i).val : ℝ) * selCellWt d L l v Y_zone i p q
    have hgen : gen A_op a = exOp W_gen := gen_exOp _ a
    rw [weightedOrdCost_eq_amp, hgen]
    have hhf : HoleFun (fun η : TJConf (Sites d L) => ϕ e.1 * bothVac e.1 e.2 η) :=
      fun u q η hu hq => by dsimp only; rw [bothVac_holeFun e.1 e.2 u q η hu hq]
    rw [norm_dia_expI hhf W_gen φ]
    have htr : ‖sw e.1 e.2 * exOp W_gen * sw e.1 e.2 - exOp W_gen‖ ≤ δ_tr := by
      rw [← hgen]; exact selGen_transport_le hl hlL v Y_zone a e.1 e.2
    have hcd := norm_weightedCovDiff_expI_le (stdSign _) ϕ e.1 e.2 htr φ
    have hcd_sq : ‖weightedCovDiff (stdSign _) ϕ e.1 e.2 (expI (exOp W_gen) φ)‖ ^ 2 ≤
        (1 + δ') * ‖weightedCovDiff (stdSign _) ϕ e.1 e.2 φ‖ ^ 2 +
          (1 + 1 / δ') * (|ϕ e.1| * δ_tr * ‖vac e.1 φ‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hcd 2).trans
        (hyoung _ _ (norm_nonneg _) (by positivity))
    have hvac_eq : ‖vac e.1 φ‖ ^ 2 = siteOccupation e.1 f := by
      rw [norm_sq_eq]
      unfold siteOccupation
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [vac_apply]
      split_ifs <;> simp [φ, cplx_apply]
    have hord_f : weightedOrdCost (stdSign _) ϕ e.1 e.2 f =
        ‖dia (fun η => ϕ e.1 * bothVac e.1 e.2 η) φ‖ ^ 2 +
          (1 / 2) * ‖weightedCovDiff (stdSign _) ϕ e.1 e.2 φ‖ ^ 2 := by
      have hreal_eq : weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => φ η) =
          weightedOrdCost (stdSign _) ϕ e.1 e.2 f := by
        unfold weightedOrdCost
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases h1 : η e.1 = none <;> by_cases h2 : η e.2 = none
        · simp [h1, h2, φ, cplx_apply]
        · simp only [h1, h2, ↓reduceIte]
          congr 1
          have he : ϕ e.2 • φ (swapAt e.1 e.2 η) -
              (ϕ e.1 * holeSign (stdSign _) e.1 e.2 η) • φ η =
              ((ϕ e.2 * f (swapAt e.1 e.2 η) -
                (ϕ e.1 * holeSign (stdSign _) e.1 e.2 η) * f η : ℝ) : ℂ) := by
            simp [φ, cplx_apply]
          rw [he, Complex.norm_real]
          rfl
        · simp [h1]
        · simp [h1]
      rw [← hreal_eq, weightedOrdCost_eq_amp]
    rw [hord_f]
    have hdia_le : ‖dia (fun η => ϕ e.1 * bothVac e.1 e.2 η) φ‖ ^ 2 ≤
        (1 + δ') * ‖dia (fun η => ϕ e.1 * bothVac e.1 e.2 η) φ‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    have hrem : (|ϕ e.1| * δ_tr * ‖vac e.1 φ‖) ^ 2 =
        δ_tr ^ 2 * (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
      rw [mul_pow, mul_pow, sq_abs, hvac_eq]; ring
    rw [hrem] at hcd_sq
    linarith
  have hsum_bonds :
      ∑ e ∈ bonds d L Finset.univ,
        (1 / 2) * (1 + 1 / δ') * δ_tr ^ 2 * (ϕ e.1 ^ 2 * siteOccupation e.1 f) ≤
      d.toReal * (1 + 1 / δ') * δ_tr ^ 2 * weightedOccupation ϕ f := by
    have hrew :
        ∑ e ∈ bonds d L Finset.univ, (ϕ e.1 ^ 2 * siteOccupation e.1 f) =
        ∑ x : Sites d L,
          ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ) *
            (ϕ x ^ 2 * siteOccupation x f) := by
      unfold bonds
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ e ∈ bonds d L Finset.univ,
          (1 / 2) * (1 + 1 / δ') * δ_tr ^ 2 * (ϕ e.1 ^ 2 * siteOccupation e.1 f)
        = (1 / 2) * (1 + 1 / δ') * δ_tr ^ 2 *
            ∑ e ∈ bonds d L Finset.univ, (ϕ e.1 ^ 2 * siteOccupation e.1 f) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2) * (1 + 1 / δ') * δ_tr ^ 2 *
            ((2 * d.toReal) * weightedOccupation ϕ f) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hrew, weightedOccupation, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f))
          rw [dim_toReal_eq_nat]
          exact_mod_cast torus_degLe d.toNat L x
      _ = d.toReal * (1 + 1 / δ') * δ_tr ^ 2 * weightedOccupation ϕ f := by ring
  unfold weightedKinetic
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hmeas_eq]
  rw [Finset.sum_comm]
  have ha_le : ∀ a : Sites d L → ZMod N_read,
      ∑ e ∈ bonds d L Finset.univ,
        wt a ^ 2 * weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) ≤
      wt a ^ 2 * ((1 + δ') * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
        d.toReal * (1 + 1 / δ') * δ_tr ^ 2 * weightedOccupation ϕ f) := by
    intro a
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (Finset.sum_le_sum fun e _ => hexpI_bond a e).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add le_rfl hsum_bonds
  have htot :
      ∑ a : Sites d L → ZMod N_read, ∑ e ∈ bonds d L Finset.univ,
        wt a ^ 2 * weightedOrdCost (stdSign _) ϕ e.1 e.2 (fun η => expI (gen A_op a) φ η) ≤
      (1 + δ') * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) ϕ e.1 e.2 f +
        d.toReal * (1 + 1 / δ') * δ_tr ^ 2 * weightedOccupation ϕ f := by
    refine (Finset.sum_le_sum fun a _ => ha_le a).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, sum_wt_sq hN, one_mul]
  have hmul := mul_le_mul_of_nonneg_left htot (sq_nonneg R)
  have hδ_sq : R ^ 2 * (d.toReal * (1 + 1 / δ') * δ_tr ^ 2 * weightedOccupation ϕ f) =
      (1 + 1 / δ') * (64 * d.toReal) *
        (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ (2 * d.toNat)) *
        weightedOccupation ϕ f := by
    dsimp only [δ_tr]
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    rw [div_pow, mul_pow, ← pow_mul, mul_comm d.toNat 2]
    field_simp [hl0]
    ring
  linarith

end WeightedReadingKinetic

/-! ### Part 3: Step 3c spatial truncation of `Pair.qbar` in 3D & `allMeasure` integrability -/

section OneBodyTruncationAndIntegrability

variable {L l : ℕ} [NeZero L]

private lemma sq2_add_young {δ' : ℝ} (hδ' : 0 < δ') (u r : Spinor) :
    sq2 (u + r) ≤ (1 + δ') * sq2 u + (1 + 1 / δ') * sq2 r := by
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(u + r) i‖ ^ 2 ≤ (‖u i‖ + ‖r i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (r i)) 2
  have h2 : δ' * ((1 + δ') * ‖u i‖ ^ 2 + (1 + 1 / δ') * ‖r i‖ ^ 2 - (‖u i‖ + ‖r i‖) ^ 2) =
      (δ' * ‖u i‖ - ‖r i‖) ^ 2 := by field_simp [hδ'.ne']; ring
  have h3 : (‖u i‖ + ‖r i‖) ^ 2 ≤ (1 + δ') * ‖u i‖ ^ 2 + (1 + 1 / δ') * ‖r i‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith [sq_nonneg (δ' * ‖u i‖ - ‖r i‖)]) hδ'
  exact h1.trans h3

private lemma sq2_sub_le_two (a b : Spinor) :
    sq2 (a - b) ≤ 2 * sq2 a + 2 * sq2 b := by
  have h := sq2_add_young one_pos a (-b)
  have hneg : sq2 (-b) = sq2 b := by simp [sq2]
  simpa only [sub_eq_add_neg, hneg, div_one, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- **Step 3c (`Pair.qbar` truncation from `rawPair` to `truncPair` in 3D):**
For every `δ' > 0`, replacing `rawPair` by `truncPair` on `Ω` inside `scalePair · ϕ hϕ`
increases `Pair.qbar` by at most a factor `1 + δ'` plus `12 (1 + 1 / δ') (R / W.s)²` times
the weighted hole trace of `rawPair` on `Ωᶜ`. -/
theorem qbar_scalePair_truncPair_le_rawPair (W : Window) (R : ℝ) {δ' : ℝ} (hδ' : 0 < δ')
    (v : Sites .d3 L) (Ω : Region .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ) (ω : Sites .d3 L → Label (Sites .d3 L))
    (ϕ : Sites .d3 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) :
    (scalePair (truncPair .d3 L l v Ω φ ω) ϕ hϕ).qbar W R Finset.univ ≤
      (1 + δ') * (scalePair (rawPair .d3 L l v φ ω) ϕ hϕ).qbar W R Finset.univ +
        12 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (scalePair (rawPair .d3 L l v φ ω) ϕ hϕ).localTrace Ωᶜ := by
  let p₀ := scalePair (rawPair .d3 L l v φ ω) ϕ hϕ
  let p₁ := scalePair (truncPair .d3 L l v Ω φ ω) ϕ hϕ
  have hF : ∀ (z : Sites .d3 L) (j : Fin 2) (k : Orb .d3 L),
      p₁.F (z, j) k = if z ∈ Ω then p₀.F (z, j) k else 0 := by
    intro z j k
    dsimp only [p₁, p₀]
    rw [scalePair_F_apply, scalePair_F_apply]
    unfold truncPair Pair.truncate Pair.multiplier regionInd
    simp only [Matrix.diagonal_mul]
    by_cases hz : z ∈ Ω <;> simp [hz]
  have hline : ∀ (z : Sites .d3 L) (u : Spinor),
      sq2 (p₁.line z *ᵥ u) ≤ sq2 (p₀.line z *ᵥ u) := by
    intro z u
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have hl₁ : p₁.line z = if z ∈ Ω then rankOneProj (labelSpinor .d3 L l v ω z) else 0 := by
      simp [p₁, Pair.line, hd, Pair.siteP]
    have hl₀ : p₀.line z = rankOneProj (labelSpinor .d3 L l v ω z) := by
      simp [p₀, Pair.line, hd, Pair.siteP]
    rw [hl₁, hl₀]
    by_cases hz : z ∈ Ω
    · simp [hz]
    · simp only [hz, ↓reduceIte, Matrix.zero_mulVec]
      have h0 : sq2 (0 : Spinor) = 0 := by simp [sq2]
      rw [h0]
      exact HubbardTexture.sq2_nonneg _
  have hbf_le : ∀ (x y : Sites .d3 L) (u : Spinor),
      p₁.bondForm W x y u ≤ p₀.bondForm W x y u := by
    intro x y u
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    unfold Pair.bondForm
    simp only [hd, false_and, ↓reduceIte]
    have hc : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hline x u) (hline y u)) hc)
  have hbf_young : ∀ (x y : Sites .d3 L) (u r : Spinor),
      p₀.bondForm W x y (u + r) ≤
        (1 + δ') * p₀.bondForm W x y u + (1 + 1 / δ') * sq2 r := by
    intro x y u r
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have hexp : ∀ w : Spinor, p₀.bondForm W x y w =
        W.α * sq2 w + (1 - W.α) / 2 *
          (sq2 (p₀.line x *ᵥ w) + sq2 (p₀.line y *ᵥ w)) := by
      intro w; unfold Pair.bondForm; simp [hd]
    have hy0 := sq2_add_young hδ' u r
    have hyx : sq2 (p₀.line x *ᵥ (u + r)) ≤
        (1 + δ') * sq2 (p₀.line x *ᵥ u) + (1 + 1 / δ') * sq2 (p₀.line x *ᵥ r) := by
      rw [Matrix.mulVec_add]; exact sq2_add_young hδ' _ _
    have hyy : sq2 (p₀.line y *ᵥ (u + r)) ≤
        (1 + δ') * sq2 (p₀.line y *ᵥ u) + (1 + 1 / δ') * sq2 (p₀.line y *ᵥ r) := by
      rw [Matrix.mulVec_add]; exact sq2_add_young hδ' _ _
    have hα0 : 0 ≤ W.α := W.elliptic.le
    have hc : 0 ≤ (1 - W.α) / 2 := by linarith [W.upper]
    have hstep1 : p₀.bondForm W x y (u + r) ≤
        (1 + δ') * p₀.bondForm W x y u + (1 + 1 / δ') * p₀.bondForm W x y r := by
      rw [hexp (u + r), hexp u, hexp r]
      nlinarith [mul_le_mul_of_nonneg_left hy0 hα0,
        mul_le_mul_of_nonneg_left (add_le_add hyx hyy) hc]
    exact hstep1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (p₀.bond_bounds W x y r).2 (show 0 ≤ 1 + 1 / δ' by positivity)))
  let g : Sites .d3 L → Orb .d3 L → Spinor :=
    fun z k j => if z ∈ Ω then 0 else -p₀.F (z, j) k
  have hg_sum : ∀ z : Sites .d3 L,
      ∑ k : Orb .d3 L, sq2 (g z k) =
        if z ∈ Ω then 0 else ∑ i : Fin 2, (p₀.Γ (z, i) (z, i)).re := by
    intro z
    by_cases hz : z ∈ Ω
    · simp [g, hz, sq2]
    · simp only [hz, ↓reduceIte]
      have heq : ∀ k : Orb .d3 L, sq2 (g z k) = sq2 (fun j => p₀.F (z, j) k) := fun k => by
        unfold sq2; refine Finset.sum_congr rfl fun j _ => by simp [g, hz]
      simp_rw [heq]
      exact p₀.row_identity z
  have hshift_each : ∀ (a : Fin Dim.d3.toNat) (t : ℕ), W.s ≤ t →
      p₁.shifted Finset.univ R (p₁.bondForm W) a t ≤
        (1 + δ') * p₀.shifted Finset.univ R (p₀.bondForm W) a t +
          4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
    intro a t ht
    let S : Sites .d3 L := Pi.single a (t : ZMod L)
    have hdelta : ∀ (x : Sites .d3 L) (k : Orb .d3 L),
        p₁.deltaColumn x (x + S) k =
          p₀.deltaColumn x (x + S) k + (g (x + S) k - g x k) := by
      intro x k; ext j
      simp only [Pair.deltaColumn, Pi.add_apply, Pi.sub_apply, hF, g]
      by_cases hx : x ∈ Ω <;> by_cases hy : x + S ∈ Ω
      · simp [hx, hy]
      · simp [hx, hy]; ring
      · simp [hx, hy]
      · simp [hx, hy]
    have hpoint : ∀ x : Sites .d3 L,
        ∑ k : Orb .d3 L, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) ≤
        (1 + δ') * (∑ k : Orb .d3 L, p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k)) +
          (1 + 1 / δ') *
            (2 * (if x + S ∈ Ω then 0 else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) +
             2 * (if x ∈ Ω then 0 else ∑ i, (p₀.Γ (x, i) (x, i)).re)) := by
      intro x
      calc
        ∑ k, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k)
          ≤ ∑ k, p₀.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) :=
            Finset.sum_le_sum fun k _ => hbf_le x (x + S) _
        _ ≤ ∑ k, ((1 + δ') * p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k) +
              (1 + 1 / δ') * (2 * sq2 (g (x + S) k) + 2 * sq2 (g x k))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hdelta x k]
            exact (hbf_young x (x + S) _ _).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (sq2_sub_le_two _ _) (show 0 ≤ 1 + 1 / δ' by positivity)))
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum, hg_sum]
    have hsum_x := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
    have htr_sum :
        ∑ x : Sites .d3 L,
          (2 * (if x + S ∈ Ω then 0 else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) +
           2 * (if x ∈ Ω then 0 else ∑ i, (p₀.Γ (x, i) (x, i)).re)) =
        4 * p₀.localTrace Ωᶜ := by
      have hone : ∑ x : Sites .d3 L,
          (if x ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x, i) (x, i)).re) = p₀.localTrace Ωᶜ := by
        unfold Pair.localTrace
        have hite : ∀ x : Sites .d3 L,
            (if x ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x, i) (x, i)).re) =
              if x ∈ Ωᶜ then ∑ i, (p₀.Γ (x, i) (x, i)).re else 0 := fun x => by
          by_cases hx : x ∈ Ω <;> simp [hx]
        simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      have hshift_S : ∑ x : Sites .d3 L,
          (if x + S ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (x + S, i) (x + S, i)).re) =
          p₀.localTrace Ωᶜ :=
        (Equiv.sum_comp (Equiv.addRight S)
          (fun z => if z ∈ Ω then (0 : ℝ) else ∑ i, (p₀.Γ (z, i) (z, i)).re)).trans hone
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift_S, hone]
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htr_sum] at hsum_x
    have hs_pos : (0 : ℝ) < W.s := by exact_mod_cast W.first
    have hst : (W.s : ℝ) ≤ t := by exact_mod_cast ht
    have hR_t : (R / (t : ℝ)) ^ 2 ≤ (R / (W.s : ℝ)) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (pow_le_pow_left₀ hs_pos.le hst 2)
    have htr_nn : 0 ≤ p₀.localTrace Ωᶜ :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp (p₀.positive.diag_nonneg (i := (x, i)))).1
    have hmul := mul_le_mul_of_nonneg_left hsum_x (sq_nonneg (R / (t : ℝ)))
    have hr_le : (R / (t : ℝ)) ^ 2 * ((1 + 1 / δ') * (4 * p₀.localTrace Ωᶜ)) ≤
        4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
      have h1 := mul_le_mul_of_nonneg_right hR_t
        (show 0 ≤ (1 + 1 / δ') * (4 * p₀.localTrace Ωᶜ) by positivity)
      linarith
    unfold Pair.shifted
    simp only [Finset.mem_univ, ↓reduceIte]
    change (R / (t : ℝ)) ^ 2 *
        ∑ x : Sites .d3 L, ∑ k : Orb .d3 L, p₁.bondForm W x (x + S) (p₁.deltaColumn x (x + S) k) ≤
      (1 + δ') * ((R / (t : ℝ)) ^ 2 *
        ∑ x : Sites .d3 L, ∑ k : Orb .d3 L, p₀.bondForm W x (x + S) (p₀.deltaColumn x (x + S) k)) +
        4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ
    linarith
  unfold Pair.qbar
  have ha_each : ∀ a : Fin Dim.d3.toNat,
      HubbardFerro.scaleAvg W.n W.s (p₁.shifted Finset.univ R (p₁.bondForm W) a) ≤
        (1 + δ') * HubbardFerro.scaleAvg W.n W.s (p₀.shifted Finset.univ R (p₀.bondForm W) a) +
          4 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * p₀.localTrace Ωᶜ := by
    intro a
    change HubbardTexture.scaleAvg W.n W.s _ ≤
      (1 + δ') * HubbardTexture.scaleAvg W.n W.s _ + _
    rw [← HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ => hshift_each a t htlo
  have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Dim.d3.toNat)))
    fun a _ => ha_each a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_a
  have hd3 : (Dim.d3.toNat : ℝ) = 3 := rfl
  rw [hd3] at hsum_a
  linarith

private lemma pair_localTrace_nonneg_le {d : Dim} (p : Pair d L) (Y : Region d L) :
    0 ≤ p.localTrace Y ∧ p.localTrace Y ≤ (Y.card : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  · calc
      p.localTrace Y ≤ ∑ _x ∈ Y, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => p.row_mass x
      _ = (Y.card : ℝ) := by simp

private lemma pair_q_nonneg_le {d : Dim} (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    0 ≤ p.q W R Y ∧ p.q W R Y ≤ 4 * d.toReal * R ^ 2 * (Y.card : ℝ) := by
  have hshift_bd : ∀ (a : Fin d.toNat) (t : ℕ), 1 ≤ t →
      0 ≤ p.shifted Y R (fun _ _ => sq2) a t ∧
        p.shifted Y R (fun _ _ => sq2) a t ≤ 4 * R ^ 2 * (Y.card : ℝ) := by
    intro a t ht
    constructor
    · unfold Pair.shifted
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
        dsimp only; split_ifs
        · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
        · exact le_rfl)
    · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hRt : (R / (t : ℝ)) ^ 2 ≤ R ^ 2 := by
        rw [div_pow]
        exact div_le_self (sq_nonneg R) (one_le_pow₀ ht1)
      have hper_x : ∀ x y : Sites d L, ∑ k : Orb d L, sq2 (p.deltaColumn x y k) ≤ 4 := by
        intro x y
        calc
          ∑ k, sq2 (p.deltaColumn x y k)
            ≤ ∑ k, (2 * sq2 (fun j => p.F (y, j) k) + 2 * sq2 (fun j => p.F (x, j) k)) :=
              Finset.sum_le_sum fun k _ => sq2_sub_le_two _ _
          _ = 2 * (∑ i, (p.Γ (y, i) (y, i)).re) + 2 * (∑ i, (p.Γ (x, i) (x, i)).re) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                p.row_identity, p.row_identity]
          _ ≤ 2 * 1 + 2 * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (p.row_mass y) (by norm_num))
              (mul_le_mul_of_nonneg_left (p.row_mass x) (by norm_num))
          _ = 4 := by norm_num
      unfold Pair.shifted
      calc
        (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
            (if x + Pi.single a (t : ZMod L) ∈ Y then
              ∑ k, sq2 (p.deltaColumn x (x + Pi.single a (t : ZMod L)) k) else 0)
          ≤ R ^ 2 * ∑ _x ∈ Y, (4 : ℝ) := by
            refine mul_le_mul hRt (Finset.sum_le_sum fun x _ => ?_)
              (Finset.sum_nonneg fun x _ => by
                split_ifs
                · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
                · exact le_rfl)
              (sq_nonneg R)
            split_ifs
            · exact hper_x _ _
            · norm_num
        _ = 4 * R ^ 2 * (Y.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  constructor
  · unfold Pair.q
    refine Finset.sum_nonneg fun a _ => HubbardTexture.scaleAvg_nonneg W.n W.s fun t => ?_
    unfold Pair.shifted
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      dsimp only; split_ifs
      · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl)
  · unfold Pair.q
    calc
      ∑ a : Fin d.toNat, HubbardFerro.scaleAvg W.n W.s (p.shifted Y R (fun _ _ => sq2) a)
        ≤ ∑ _a : Fin d.toNat, (4 * R ^ 2 * (Y.card : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          change HubbardTexture.scaleAvg W.n W.s _ ≤ _
          have hconst : 4 * R ^ 2 * (Y.card : ℝ) =
              HubbardTexture.scaleAvg W.n W.s (fun _ => 4 * R ^ 2 * (Y.card : ℝ)) := by
            have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ))
              0 (4 * R ^ 2 * (Y.card : ℝ))
            simpa using h.symm
          rw [hconst]
          exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
            (hshift_bd a t (W.first.trans htlo)).2
      _ = 4 * d.toReal * R ^ 2 * (Y.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← dim_toReal_eq_nat]
          ring

private lemma measurable_pair_family_3d
    (p : (Sites .d3 L → Label (Sites .d3 L)) → Pair .d3 L)
    (Ω₀ : Region .d3 L) (hΩ : ∀ ω, (p ω).Ω = Ω₀)
    (v : Sites .d3 L) (hχ : ∀ ω, (p ω).χ = labelSpinor .d3 L l v ω)
    (hΓ : ∀ a b : Orb .d3 L, Measurable fun ω => (p ω).Γ a b)
    (W : Window) (R μ : ℝ) (Y : Region .d3 L) :
    Measurable (fun ω => (p ω).localTrace Y) ∧
    Measurable (fun ω => (p ω).q W R Y) ∧
    Measurable (fun ω => (p ω).qbar W R Y) ∧
    Measurable (fun ω => (p ω).excess W R μ Y) := by
  have hre : ∀ a b : Orb .d3 L, Measurable fun ω => ((p ω).Γ a b).re := fun a b =>
    Complex.continuous_re.measurable.comp (hΓ a b)
  have htr : Measurable fun ω => (p ω).localTrace Y := by
    unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => hre (x, i) (x, i)
  have hline_meas : ∀ (z : Sites .d3 L) (i j : Fin 2),
      Measurable fun ω => (p ω).line z i j := by
    intro z i j
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have heq : (fun ω => (p ω).line z i j) =
        fun ω => if z ∈ Ω₀ then rankOneProj (labelSpinor .d3 L l v ω z) i j else 0 := by
      funext ω
      by_cases hz : z ∈ Ω₀ <;> simp [Pair.line, hd, Pair.siteP, hΩ ω, hχ ω, hz]
    rw [heq]
    by_cases hz : z ∈ Ω₀
    · simp only [hz, ↓reduceIte, rankOneProj, Matrix.of_apply, RCLike.star_def]
      exact (measurable_labelSpinor v z i).mul
        (Complex.continuous_conj.measurable.comp (measurable_labelSpinor v z j))
    · simp only [hz, ↓reduceIte]; exact measurable_const
  have hmulVec_meas : ∀ (M : (Sites .d3 L → Label (Sites .d3 L)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, Measurable fun ω => M ω i j) →
      ∀ x y : Sites .d3 L,
        Measurable fun ω => ∑ k : Orb .d3 L, sq2 (M ω *ᵥ (p ω).deltaColumn x y k) := by
    intro M hM x y
    have heq : (fun ω => ∑ k : Orb .d3 L, sq2 (M ω *ᵥ (p ω).deltaColumn x y k)) =
        fun ω => ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          M ω i j₁ * star (M ω i j₂) *
            ((p ω).Γ (y, j₁) (y, j₂) - (p ω).Γ (y, j₁) (x, j₂) -
             (p ω).Γ (x, j₁) (y, j₂) + (p ω).Γ (x, j₁) (x, j₂))).re := by
      funext ω; exact sum_sq2_mulVec_deltaColumn (p ω) (M ω) x y
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun j₁ _ => Finset.measurable_sum _ fun j₂ _ => ?_
    refine ((hM i j₁).mul (Complex.continuous_conj.measurable.comp (hM i j₂))).mul ?_
    exact (((hΓ (y, j₁) (y, j₂)).sub (hΓ (y, j₁) (x, j₂))).sub (hΓ (x, j₁) (y, j₂))).add
      (hΓ (x, j₁) (x, j₂))
  have hsq2_meas : ∀ x y : Sites .d3 L,
      Measurable fun ω => ∑ k : Orb .d3 L, sq2 ((p ω).deltaColumn x y k) := by
    intro x y
    simpa using hmulVec_meas (fun _ => 1) (fun _ _ => measurable_const) x y
  have hbf_meas : ∀ x y : Sites .d3 L,
      Measurable fun ω => ∑ k : Orb .d3 L,
        (p ω).bondForm W x y ((p ω).deltaColumn x y k) := by
    intro x y
    have hd : (Dim.d3 : Dim) ≠ .d2 := by decide
    have heq : (fun ω => ∑ k : Orb .d3 L, (p ω).bondForm W x y ((p ω).deltaColumn x y k)) =
        fun ω => W.α * (∑ k, sq2 ((p ω).deltaColumn x y k)) +
          (1 - W.α) / 2 *
            ((∑ k, sq2 ((p ω).line x *ᵥ (p ω).deltaColumn x y k)) +
             (∑ k, sq2 ((p ω).line y *ᵥ (p ω).deltaColumn x y k))) := by
      funext ω
      simp only [Pair.bondForm, hd, false_and, ↓reduceIte, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [heq]
    exact (measurable_const.mul (hsq2_meas x y)).add
      (measurable_const.mul ((hmulVec_meas (fun ω => (p ω).line x) (hline_meas x) x y).add
        (hmulVec_meas (fun ω => (p ω).line y) (hline_meas y) x y)))
  have hq : Measurable fun ω => (p ω).q W R Y := by
    unfold Pair.q HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hsq2_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hqbar : Measurable fun ω => (p ω).qbar W R Y := by
    unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hbf_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hexcess : Measurable fun ω => (p ω).excess W R μ Y := by
    have heq : (fun ω => (p ω).excess W R μ Y) =
        fun ω => (p ω).qbar W R Y - R ^ 2 * μ * (p ω).localTrace Y +
          exchangeDensity Dim.d3.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d3.toNat := by
      funext ω; simp [Pair.excess, hΩ ω]
    rw [heq]
    exact (hqbar.sub (measurable_const.mul htr)).add measurable_const
  exact ⟨htr, hq, hqbar, hexcess⟩

private lemma integrable_weighted_bounded (v : Sites .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ)
    {Φ : (Sites .d3 L → Label (Sites .d3 L)) → ℝ}
    (hmeas : Measurable Φ) {M : ℝ} (_hM : 0 ≤ M) (hbd : ∀ ω, |Φ ω| ≤ M) :
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * Φ ω)
      (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
  refine (((integral_spinLabelWeight (d := .d3) (L := L) (l := l) v φ).1).mul_const M).mono'
    ((measurable_spinLabelWeight v φ).mul hmeas).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spinLabelWeight_nonneg v φ ω)]
  exact mul_le_mul_of_nonneg_left (hbd ω) (spinLabelWeight_nonneg v φ ω)

/-- Integrability of `spinLabelWeight * localTrace`, `q`, `qbar`, and `excess` on `allMeasure`
for `scalePair (rawPair .d3 L l v φ ω) u hu`. -/
lemma integrable_spinLabelWeight_scalePair_rawPair (v : Sites .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d3 L) :
    let p := fun ω => scalePair (rawPair .d3 L l v φ ω) u hu
    let m := allMeasure (Sites .d3 L) (Sites .d3 L)
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
  intro p m
  have hm := measurable_pair_family_3d (l := l) p Finset.univ
    (fun ω => by simp [p]) v (fun ω => by simp [p])
    (fun a b => by
      have heq : (fun ω => (p ω).Γ a b) =
          fun ω => (u a.1 : ℂ) * rawDensityMatrix .d3 L l v φ ω a b * (u b.1 : ℂ) := by
        funext ω; simp [p, scalePair_Γ_apply, rawPair_Γ]
      rw [heq]
      exact (measurable_const.mul (measurable_rawDensityMatrix v φ a b)).mul measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m :=
    integrable_weighted_bounded v φ hm.1 (Nat.cast_nonneg Y.card) fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le (p ω) Y).1]
      exact (pair_localTrace_nonneg_le (p ω) Y).2
  have hq_M : 0 ≤ 4 * Dim.d3.toReal * R ^ 2 * (Y.card : ℝ) := by
    have := Sec1.dim_toReal_pos Dim.d3; positivity
  have hq_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m :=
    integrable_weighted_bounded v φ hm.2.1 hq_M fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le (p ω) W R Y).1]
      exact (pair_q_nonneg_le (p ω) W R Y).2
  have hqb_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m :=
    integrable_weighted_bounded v φ hm.2.2.1 hq_M fun ω => by
      have h0 : 0 ≤ (p ω).qbar W R Y :=
        (mul_nonneg W.elliptic.le (pair_q_nonneg_le (p ω) W R Y).1).trans
          ((p ω).qbar_bounds W R Y).1
      rw [abs_of_nonneg h0]
      exact ((p ω).qbar_bounds W R Y).2.trans (pair_q_nonneg_le (p ω) W R Y).2
  have hex_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
    have heq : (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) =
        fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y -
          (R ^ 2 * μ) * (spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) +
          (exchangeDensity Dim.d3.toNat * ((Finset.univ ∩ Y).card : ℝ) / R ^ Dim.d3.toNat) *
            spinLabelWeight .d3 L l v φ ω := by
      funext ω; unfold Pair.excess; simp [p]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_spinLabelWeight (d := .d3) (L := L) (l := l) v φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

/-- Integrability of `spinLabelWeight * localTrace`, `q`, `qbar`, and `excess` on `allMeasure`
for `scalePair (truncPair .d3 L l v Ω φ ω) u hu`. -/
lemma integrable_spinLabelWeight_scalePair_truncPair (v : Sites .d3 L) (Ω : Region .d3 L)
    (φ : TJConf (Sites .d3 L) → ℂ)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d3 L) :
    let p := fun ω => scalePair (truncPair .d3 L l v Ω φ ω) u hu
    let m := allMeasure (Sites .d3 L) (Sites .d3 L)
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m ∧
    Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
  intro p m
  have hm := measurable_pair_family_3d (l := l) p Ω
    (fun ω => by simp [p]) v (fun ω => by simp [p])
    (fun a b => by
      have heq : (fun ω => (p ω).Γ a b) =
          fun ω => if a.1 ∈ Ω ∧ b.1 ∈ Ω then
            (u a.1 : ℂ) * rawDensityMatrix .d3 L l v φ ω a b * (u b.1 : ℂ) else 0 := by
        funext ω
        simp only [p, scalePair_Γ_apply, truncPair_Γ_apply]
        split_ifs <;> ring
      rw [heq]
      by_cases hab : a.1 ∈ Ω ∧ b.1 ∈ Ω
      · simp only [hab, and_self, ↓reduceIte]
        exact (measurable_const.mul (measurable_rawDensityMatrix v φ a b)).mul measurable_const
      · simp only [hab, ↓reduceIte]; exact measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) m :=
    integrable_weighted_bounded v φ hm.1 (Nat.cast_nonneg Y.card) fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le (p ω) Y).1]
      exact (pair_localTrace_nonneg_le (p ω) Y).2
  have hq_M : 0 ≤ 4 * Dim.d3.toReal * R ^ 2 * (Y.card : ℝ) := by
    have := Sec1.dim_toReal_pos Dim.d3; positivity
  have hq_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).q W R Y) m :=
    integrable_weighted_bounded v φ hm.2.1 hq_M fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le (p ω) W R Y).1]
      exact (pair_q_nonneg_le (p ω) W R Y).2
  have hqb_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y) m :=
    integrable_weighted_bounded v φ hm.2.2.1 hq_M fun ω => by
      have h0 : 0 ≤ (p ω).qbar W R Y :=
        (mul_nonneg W.elliptic.le (pair_q_nonneg_le (p ω) W R Y).1).trans
          ((p ω).qbar_bounds W R Y).1
      rw [abs_of_nonneg h0]
      exact ((p ω).qbar_bounds W R Y).2.trans (pair_q_nonneg_le (p ω) W R Y).2
  have hex_i : Integrable (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) m := by
    have heq : (fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).excess W R μ Y) =
        fun ω => spinLabelWeight .d3 L l v φ ω * (p ω).qbar W R Y -
          (R ^ 2 * μ) * (spinLabelWeight .d3 L l v φ ω * (p ω).localTrace Y) +
          (exchangeDensity Dim.d3.toNat * ((Ω ∩ Y).card : ℝ) / R ^ Dim.d3.toNat) *
            spinLabelWeight .d3 L l v φ ω := by
      funext ω; unfold Pair.excess; simp [p]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_spinLabelWeight (d := .d3) (L := L) (l := l) v φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

end OneBodyTruncationAndIntegrability

/-! ### Part 4: Trace-norm comparison, weighted diagonal bound, and `ballKernel` trace -/

section TraceNormAndBallKernel

variable {d : Dim} {L l : ℕ} [NeZero L]

/-- Trace-norm difference on a box `B` between `rawPair` and `truncPair` (Section 4.3):
`‖1_B (Γ_σ - Γ) 1_B‖₁ ≤ 2 √(Tr(1_B Γ_σ)) √(Tr(1_{B \ Ω} Γ_σ)) + Tr(1_{B \ Ω} Γ_σ)`. -/
theorem traceNorm_raw_sub_trunc_le (v : Sites d L) (Ω B : Region d L)
    (φ : TJConf (Sites d L) → ℂ) (ω : Sites d L → Label (Sites d L)) :
    let p_raw := rawPair d L l v φ ω
    let p_trunc := truncPair d L l v Ω φ ω
    Holes.matTraceNorm (Pair.block (d := d) B (p_raw.Γ - p_trunc.Γ)) ≤
      2 * Real.sqrt (p_raw.localTrace B) * Real.sqrt (p_raw.localTrace (B \ Ω)) +
        p_raw.localTrace (B \ Ω) := by
  intro p_raw p_trunc
  let γ : Kernel d L := Pair.block (d := d) B p_raw.Γ
  have hγ_eq : γ = Pair.multiplier d L (regionInd B) * p_raw.Γ *
      (Pair.multiplier d L (regionInd B))ᴴ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    rw [Pair.multiplier_entry]
    simp only [γ, Pair.block, Matrix.of_apply, regionInd]
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  have hγ_psd : γ.PosSemidef := by
    rw [hγ_eq]
    exact p_raw.positive.mul_mul_conjTranspose_same _
  let S : Finset (Orb d L) := Finset.univ.filter fun a => a.1 ∈ Ω
  have hbound := Holes.traceNorm_sub_restrict_le γ hγ_psd S
  have hsub_mat : Pair.block (d := d) B (p_raw.Γ - p_trunc.Γ) =
      γ - Matrix.of fun i j => if i ∈ S ∧ j ∈ S then γ i j else 0 := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [γ, S, Pair.block, Matrix.of_apply, Matrix.sub_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, p_trunc, p_raw, truncPair_Γ_apply, rawPair_Γ]
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;>
      by_cases hxΩ : x ∈ Ω <;> by_cases hyΩ : y ∈ Ω <;>
      simp [hxB, hyB, hxΩ, hyΩ]
  have htr_γ : γ.trace.re = p_raw.localTrace B := by
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    unfold Pair.localTrace
    symm
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
      simp [γ, Pair.block, hx]
    · intro x _ hx; exact Finset.sum_eq_zero fun i _ => by simp [γ, Pair.block, hx]
  have htr_out : (∑ a ∈ Sᶜ, (γ a a).re) = p_raw.localTrace (B \ Ω) := by
    have h1 : ∑ a ∈ Sᶜ, (γ a a).re =
        ∑ a : Orb d L, if a ∉ S then (γ a a).re else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp
    rw [h1, Fintype.sum_prod_type]
    unfold Pair.localTrace
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (B \ Ω))]
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hxB, hxΩ⟩ := Finset.mem_sdiff.mp hx
      simp [S, γ, Pair.block, hxB, hxΩ]
    · intro x _ hx
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hxB : x ∈ B
      · have hxΩ : x ∈ Ω := by_contra fun h => hx (Finset.mem_sdiff.mpr ⟨hxB, h⟩)
        simp [S, hxΩ]
      · simp [S, γ, Pair.block, hxB]
  rw [hsub_mat]
  simpa only [htr_γ, htr_out] using hbound

private lemma weighted_diag_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (w : n → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ∑ i : n, w i * (B i i).re ≤ Holes.matTraceNorm B := by
  let U : Matrix n n ℂ := Matrix.diagonal fun i => (w i : ℂ)
  have htr_U : ∑ i : n, w i * (B i i).re = (U * B).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [U, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr_U]
  let hBB := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let V := hBB.eigenvectorUnitary
  let Vm : Matrix n n ℂ := (V : Matrix n n ℂ)
  have hV_mul_r : Vm * Vmᴴ = 1 := Unitary.coe_mul_star_self V
  have hV_mul_l : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  have htr : (U * B).trace = ∑ j : n, (Vmᴴ * U * B * Vm) j j := by
    have h1 : (U * B).trace = (Vmᴴ * U * B * Vm).trace := by
      calc
        (U * B).trace = (U * B * 1).trace := by rw [Matrix.mul_one]
        _ = ((U * B * Vm) * Vmᴴ).trace := by rw [← hV_mul_r]; simp only [Matrix.mul_assoc]
        _ = (Vmᴴ * (U * B * Vm)).trace := Matrix.trace_mul_comm _ _
        _ = (Vmᴴ * U * B * Vm).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    rfl
  rw [htr, Complex.re_sum]
  unfold Holes.matTraceNorm
  refine Finset.sum_le_sum fun j _ => ?_
  let v : n → ℂ := fun i => Vm i j
  let x : n → ℂ := fun i => (w i : ℂ) * v i
  let y : n → ℂ := B *ᵥ v
  have hentry : (Vmᴴ * U * B * Vm) j j = star x ⬝ᵥ y := by
    have h1 : Vmᴴ * U * B * Vm = (Vmᴴ * U) * (B * Vm) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hL : (Vmᴴ * U) j k = star (x k) := by
      simp [x, v, U, Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_comm]
    have hR : (B * Vm) k j = y k := by
      simp [y, v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Pi.star_apply, hL, hR]
  have hcs : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := by
    have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ k : n, ‖x k‖ * ‖y k‖ := by
      calc
        ‖∑ k : n, star (x k) * y k‖ ≤ ∑ k : n, ‖star (x k) * y k‖ := norm_sum_le _ _
        _ = ∑ k : n, ‖x k‖ * ‖y k‖ := Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
    have h2 : (∑ k : n, ‖x k‖ * ‖y k‖) ^ 2 ≤
        (∑ k : n, ‖x k‖ ^ 2) * (∑ k : n, ‖y k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  have hx_le : ∑ k : n, ‖x k‖ ^ 2 ≤ 1 := by
    have hv_norm : ∑ k : n, ‖v k‖ ^ 2 = 1 := by
      have hvv : (star v ⬝ᵥ v).re = ∑ k : n, ‖v k‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← hvv]
      have h1 : star v ⬝ᵥ v = (Vmᴴ * Vm) j j := by
        simp [v, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [h1, hV_mul_l, Matrix.one_apply_eq, Complex.one_re]
    calc
      ∑ k : n, ‖x k‖ ^ 2 = ∑ k : n, |w k| ^ 2 * ‖v k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [x]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k : n, 1 * ‖v k‖ ^ 2 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (hw k)) (sq_nonneg _)
      _ = 1 := by simpa only [one_mul] using hv_norm
  have hy_eq : ∑ k : n, ‖y k‖ ^ 2 = hBB.eigenvalues j := by
    have hyy : (star y ⬝ᵥ y).re = ∑ k : n, ‖y k‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [← hyy]
    have h1 : star y ⬝ᵥ y = (Vmᴴ * (Bᴴ * B) * Vm) j j := by
      have h2 : star y ⬝ᵥ y = star v ⬝ᵥ (Bᴴ * B) *ᵥ v := by
        simp only [y]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [h2, show (Vmᴴ * (Bᴴ * B) * Vm) j j = (Vmᴴ * ((Bᴴ * B) * Vm)) j j by rw [Matrix.mul_assoc],
        Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hdiag : Vmᴴ * (Bᴴ * B) * Vm = Matrix.diagonal (RCLike.ofReal ∘ hBB.eigenvalues) := by
      simpa [Vm, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
        hBB.conjStarAlgAut_star_eigenvectorUnitary
    rw [h1, hdiag, Matrix.diagonal_apply_eq]
    simp
  calc
    ((Vmᴴ * U * B * Vm) j j).re ≤ ‖(Vmᴴ * U * B * Vm) j j‖ := Complex.re_le_norm _
    _ = ‖star x ⬝ᵥ y‖ := by rw [hentry]
    _ ≤ Real.sqrt (∑ k : n, ‖x k‖ ^ 2) * Real.sqrt (∑ k : n, ‖y k‖ ^ 2) := hcs
    _ ≤ 1 * Real.sqrt (hBB.eigenvalues j) := by
      rw [hy_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt hx_le).trans (by rw [Real.sqrt_one])
    _ = Real.sqrt (hBB.eigenvalues j) := one_mul _

/-- Weighted diagonal sum of any complex square matrix is bounded in absolute value by `matTraceNorm`. -/
theorem abs_weighted_diag_le_matTraceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (w : n → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i : n, w i * (B i i).re| ≤ Holes.matTraceNorm B := by
  rw [abs_le]
  refine ⟨?_, weighted_diag_le_matTraceNorm B w hw⟩
  have hneg := weighted_diag_le_matTraceNorm B (fun i => -w i) (fun i => by simp [hw i])
  simp only [neg_mul, Finset.sum_neg_distrib] at hneg
  linarith

/-- On-site spin-summed diagonal of `Pair.ballKernel d L R χ` equals `rhoStarConst d / R^d`
whenever `χ` is a unit spinor. -/
theorem ballKernel_site_diag_re {R : ℝ} (_hR : 0 < R) {χ : Spinor}
    (hχ : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) (x : Sites d L) :
    ∑ i : Fin 2, ((Pair.ballKernel d L R χ) (x, i) (x, i)).re =
      rhoStarConst d / R ^ d.toNat := by
  have hw0 : windowCoord (0 : ZMod L) = 0 := by
    unfold windowCoord
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    simp [hL]
  have harg : (fun a : Fin d.toNat => (windowCoord (x a - x a) : ℝ) / R) = 0 := by
    funext a; simp [hw0]
  have hentry : ∀ i : Fin 2,
      ((Pair.ballKernel d L R χ) (x, i) (x, i)).re =
        ‖χ i‖ ^ 2 * (rhoStarConst d / R ^ d.toNat) := by
    intro i
    unfold Pair.ballKernel
    simp only [Matrix.of_apply, harg, Sec7Palm.fermiKernel_zero_eq_rhoStar]
    have hrp : rankOneProj χ i i = ((‖χ i‖ ^ 2 : ℝ) : ℂ) := by
      simp [rankOneProj, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hrp]
    have hcast : ((‖χ i‖ ^ 2 : ℝ) : ℂ) * (rhoStarConst d : ℂ) / (R : ℂ) ^ d.toNat =
        ((‖χ i‖ ^ 2 * (rhoStarConst d / R ^ d.toNat) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  simp_rw [hentry, ← Finset.sum_mul, hχ, one_mul]

end TraceNormAndBallKernel

/-! ### Part 5: Lemma 4.5 — Empty cells next to `.full` cubes -/

section EmptyCellsLemma

variable {d : Dim} {L q l N_read : ℕ} [NeZero L] [NeZero N_read]

/-- `q`-grid corners at cube distance `≤ r` from `z`. -/
def enlargedCorners (d : Dim) (L q : ℕ) [NeZero L] (r : ℕ) (z : Sites d L) :
    Finset (Sites d L) :=
  (corners d L q).filter fun a => torusMaxDist a z ≤ r * q

/-- Union of `q`-cubes at cube distance `≤ r` from `z` (`r = 1` is `enlarged d L q z`, `r = 2` is `5Q`). -/
def enlargedRegion (d : Dim) (L q : ℕ) [NeZero L] (r : ℕ) (z : Sites d L) : Region d L :=
  (enlargedCorners d L q r z).biUnion (cube q)

lemma enlargedRegion_one_eq (z : Sites d L) :
    enlargedRegion d L q 1 z = enlarged d L q z := by
  simp [enlargedRegion, enlargedCorners, enlarged]

lemma enlargedCorners_card_le (hq : 0 < q) (hL : q ∣ L) (r : ℕ)
    {z : Sites d L} (hz : z ∈ corners d L q) :
    (enlargedCorners d L q r z).card ≤ (2 * r + 1) ^ d.toNat := by
  have hsub : enlargedCorners d L q r z ⊆ neighborhood d q r z := by
    intro a ha
    obtain ⟨ha_c, ha_d⟩ := Finset.mem_filter.mp ha
    obtain ⟨k, hk, rfl⟩ := near_offset hq hL ha_c hz ha_d
    exact Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (hk i), rfl⟩
  exact (Finset.card_le_card hsub).trans (neighborhood_card z)

private lemma cube_card_eq_of_le {k : ℕ} (hkL : k ≤ L) (c : Sites d L) :
    (cube k c).card = k ^ d.toNat := by
  let S : Fin d.toNat → Finset (ZMod L) :=
    fun j => (Finset.range k).image fun r : ℕ => c j + (r : ZMod L)
  have hcube_eq : cube k c = Fintype.piFinset S := by
    ext x
    rw [cube, Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    refine forall_congr' fun j => ?_
    constructor
    · intro hlt
      refine Finset.mem_image.mpr ⟨(x j - c j).val, Finset.mem_range.mpr hlt, ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, hxeq⟩
      have hr_k : r < k := Finset.mem_range.mp hr
      have hr_L : r < L := lt_of_lt_of_le hr_k hkL
      have hsub : x j - c j = (r : ZMod L) := by linear_combination -hxeq
      rw [hsub, ZMod.val_natCast_of_lt hr_L]
      exact hr_k
  rw [hcube_eq, Fintype.card_piFinset]
  have hS_card : ∀ j : Fin d.toNat, (S j).card = k := by
    intro j
    dsimp only [S]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < L := lt_of_lt_of_le (Finset.mem_range.mp hr₁) hkL
      have h2 : r₂ < L := lt_of_lt_of_le (Finset.mem_range.mp hr₂) hkL
      have hc : (r₁ : ZMod L) = (r₂ : ZMod L) := add_left_cancel heq
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  simp [hS_card]

open Classical in
private lemma cells_box_subset_large {R w : ℝ} (hw : 0 < w) (hR : 0 < R)
    (K : Cells d L R w) (c : Sites d L) :
    K.box c ⊆ K.large c := by
  intro x hx
  rw [Cells.large, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  let r : ℕ := (x j - c j).val
  have hr_lt : r < K.k := (Finset.mem_filter.mp hx).2 j
  refine ⟨(r : ℤ), ?_, ?_, ?_⟩
  · simp [r]
  · have h1 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h2 : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hwR : 0 < w * R := mul_pos hw hR
    push_cast
    linarith
  · have hr_le : (r : ℝ) ≤ (K.k : ℝ) - 1 := by
      have : r + 1 ≤ K.k := hr_lt
      have hc : ((r + 1 : ℕ) : ℝ) ≤ (K.k : ℝ) := by exact_mod_cast this
      push_cast at hc
      linarith
    have h2 : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hwR : 0 < w * R := mul_pos hw hR
    push_cast
    linarith

private lemma cells_origins_partition {R w : ℝ} (K : Cells d L R w) (g : Sites d L → ℝ) :
    ∑ x : Sites d L, g x = ∑ c ∈ K.origins, ∑ x ∈ K.box c, g x := by
  have hinj : Function.Injective (fun z : Sites d L => z + K.offset) := add_left_injective K.offset
  unfold Cells.origins Cells.box
  rw [Finset.sum_image (fun z₁ _ z₂ _ h => hinj h)]
  have hfib : ∀ z ∈ corners d L K.k,
      ∑ x ∈ cube K.k (z + K.offset), g x =
        ∑ x : Sites d L, if cornerOf d L K.k (x - K.offset) = z then g x else 0 := by
    intro z hz
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cornerOf_eq_iff K.divides _ hz]
    unfold cube
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun j => ?_
    have hsub : (x - K.offset) j - z j = x j - (z + K.offset) j := by simp; ring
    rw [hsub]
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq (corners d L K.k) (cornerOf d L K.k (x - K.offset)) (fun _ => g x)]
  simp [cornerOf_mem_corners K.k (x - K.offset)]

private lemma cells_origins_pairwiseDisjoint {R w : ℝ} (K : Cells d L R w) :
    (K.origins : Set (Sites d L)).PairwiseDisjoint K.box := by
  intro c₁ hc₁ c₂ hc₂ hne
  change Disjoint (K.box c₁) (K.box c₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hc₁ with ⟨z₁, hz₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨z₂, hz₂, rfl⟩
  have hm₁ : x - K.offset ∈ cube K.k z₁ := by
    unfold Cells.box cube at hx₁; unfold cube
    rw [Finset.mem_filter] at hx₁ ⊢
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have hsub : (x - K.offset) j - z₁ j = x j - (z₁ + K.offset) j := by simp; ring
    rw [hsub]; exact hx₁.2 j
  have hm₂ : x - K.offset ∈ cube K.k z₂ := by
    unfold Cells.box cube at hx₂; unfold cube
    rw [Finset.mem_filter] at hx₂ ⊢
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    have hsub : (x - K.offset) j - z₂ j = x j - (z₂ + K.offset) j := by simp; ring
    rw [hsub]; exact hx₂.2 j
  have he₁ := (cornerOf_eq_iff K.divides (x - K.offset) hz₁).mpr hm₁
  have he₂ := (cornerOf_eq_iff K.divides (x - K.offset) hz₂).mpr hm₂
  exact hne (by rw [← he₁, ← he₂])

private lemma cells_inside_card_le {R w : ℝ} (hw : 0 < w) (hR : 0 < R)
    (K : Cells d L R w) (Y : Region d L) :
    ((K.inside Y).card : ℝ) ≤ (8 / (w * R)) ^ d.toNat * (Y.card : ℝ) := by
  have hkL : K.k ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) K.divides
  have hdisj : (K.inside Y : Set (Sites d L)).PairwiseDisjoint K.box :=
    (cells_origins_pairwiseDisjoint K).subset (Finset.filter_subset _ _)
  have hsub : (K.inside Y).biUnion K.box ⊆ Y := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact (Finset.mem_filter.mp hc).2 hxc
  have hcard_nat : (K.inside Y).card * K.k ^ d.toNat ≤ Y.card := by
    calc
      (K.inside Y).card * K.k ^ d.toNat
        = ∑ c ∈ K.inside Y, (K.box c).card := by
            simp_rw [Cells.box, cube_card_eq_of_le hkL, Finset.sum_const, smul_eq_mul]
      _ = ((K.inside Y).biUnion K.box).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Y.card := Finset.card_le_card hsub
  have hcard_real : ((K.inside Y).card : ℝ) * (K.k : ℝ) ^ d.toNat ≤ (Y.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hk_lo : w * R / 8 ≤ (K.k : ℝ) := K.size.1
  have hwR_pos : 0 < w * R / 8 := by positivity
  have hpow_lo : (w * R / 8) ^ d.toNat ≤ (K.k : ℝ) ^ d.toNat :=
    pow_le_pow_left₀ hwR_pos.le hk_lo d.toNat
  have hmul : ((K.inside Y).card : ℝ) * (w * R / 8) ^ d.toNat ≤ (Y.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow_lo (Nat.cast_nonneg _)).trans hcard_real
  have hden_pos : 0 < (w * R / 8) ^ d.toNat := pow_pos hwR_pos d.toNat
  have hdiv := (le_div_iff₀ hden_pos).mpr hmul
  refine hdiv.trans (le_of_eq ?_)
  rw [div_pow, div_pow]
  field_simp [(mul_pos hw hR).ne']

private lemma box_subset_enlarged_of_chi_ne_zero {R w : ℝ}
    (D : Grid d L q) (hqL : q ≤ L) (K : Cells d L R w) (hkq : 4 * K.k ≤ 3 * q)
    {a : Sites d L} (ha : a ∈ corners d L q) {c x : Sites d L}
    (hx_box : x ∈ K.box c) (hχ : D.χ a x ≠ 0) :
    K.box c ⊆ enlarged d L q a := by
  obtain ⟨y, hy_cube, hxy_dist⟩ := D.support a ha x hχ
  intro x' hx'_box
  have hkL : K.k ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) K.divides
  -- Express `x' = y + u_off` with `|u_off j| ≤ q`
  have hu_coord : ∀ j : Fin d.toNat, ∃ u_j : ℤ,
      |u_j| ≤ (q : ℤ) ∧ x' j = y j + (u_j : ZMod L) := by
    intro j
    -- `x' - x` offset has `|d1| < K.k`
    let r₁ : ℕ := (x' j - c j).val
    let r₀ : ℕ := (x j - c j).val
    have hr₁ : r₁ < K.k := (Finset.mem_filter.mp hx'_box).2 j
    have hr₀ : r₀ < K.k := (Finset.mem_filter.mp hx_box).2 j
    let d₁ : ℤ := (r₁ : ℤ) - (r₀ : ℤ)
    have hd₁_eq : x' j - x j = (d₁ : ZMod L) := by
      dsimp only [d₁, r₁, r₀]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    -- `x - y` shortest offset has `|d2| ≤ q / 4`
    have hcd : Whitney.coordDist (x j) (y j) ≤ torusMaxDist x y :=
      Whitney.coordDist_le_torusMaxDist x y j
    have hcd4 : 4 * Whitney.coordDist (x j) (y j) ≤ q :=
      (Nat.mul_le_mul_left 4 hcd).trans hxy_dist
    let δ_xy : ZMod L := x j - y j
    let d₂ : ℤ := if δ_xy.val ≤ L - δ_xy.val then (δ_xy.val : ℤ) else -((L - δ_xy.val : ℕ) : ℤ)
    have hd₂_abs : |d₂| ≤ (Whitney.coordDist (x j) (y j) : ℤ) := by
      dsimp only [d₂]
      unfold Whitney.coordDist
      by_cases hle : δ_xy.val ≤ L - δ_xy.val
      · have hmin : min (x j - y j).val (L - (x j - y j).val) = δ_xy.val := min_eq_left hle
        rw [ite_eq_left hle, hmin, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hle' : L - δ_xy.val ≤ δ_xy.val := by omega
        have hmin : min (x j - y j).val (L - (x j - y j).val) = L - δ_xy.val := min_eq_right hle'
        rw [ite_eq_right hle, hmin, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hd₂_eq : x j - y j = (d₂ : ZMod L) := by
      dsimp only [d₂]
      split_ifs with hle
      · simp [δ_xy]
      · have hle_L : δ_xy.val ≤ L := (ZMod.val_lt δ_xy).le
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hle_L, ZMod.natCast_self,
          ZMod.natCast_zmod_val]
        dsimp only [δ_xy]; ring
    refine ⟨d₁ + d₂, ?_, ?_⟩
    · have h1 : |d₁| ≤ (K.k : ℤ) - 1 := by
        have := K.pos
        dsimp only [d₁]; rw [abs_le]; constructor <;> omega
      have h2 : 4 * |d₂| ≤ (q : ℤ) := by
        have : (4 : ℤ) * (Whitney.coordDist (x j) (y j) : ℤ) ≤ (q : ℤ) := by exact_mod_cast hcd4
        linarith
      refine (abs_add_le d₁ d₂).trans ?_
      omega
    · rw [Int.cast_add, ← hd₁_eq, ← hd₂_eq]
      ring
  choose u_off hu_bd hu_eq using hu_coord
  exact mem_enlarged_of_offset ha D.positive D.divides hqL hy_cube u_off hu_bd
    (funext fun j => hu_eq j)

/-- **Lemma 4.5 for supported states, pointwise in `(v, ω)`.**
Whenever all `q`-cubes within distance `1` of `z ∈ corners d L q` have leaf label `.full`,
for every outcome `(v, ω)` of positive weight (`0 < spinLabelWeight`), the empty-cell volume
`K.emptyVolume η (truncPair ...) (enlarged d L q z)` is bounded by `C (b + η / w^d) s₁^d` plus the
bad-cell charges `K.badCharge η (truncPair ...) (enlarged d L q a)` over `a` within distance `1`
of `z`, plus the hole trace of `rawPair` outside `Ω` on `enlargedRegion d L q 2 z`. -/
theorem emptyVolume_of_support (D : Grid d L q) (hqL : q ≤ L)
    {J b R w η : ℝ} (hJ : 0 < J) (hb : 0 ≤ b) (hR_eq : R = polaronR d (4 / J))
    (hw : 1 ≤ w) (hη : 0 ≤ η)
    (K : Cells d L R w) (hkq : 4 * K.k ≤ 3 * q)
    {u : Sites d L → Kind} {f : TJConf (Sites d L) → ℂ}
    (hfits : ∀ η_c, f η_c ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η_c))
    {z : Sites d L} (hz : z ∈ corners d L q)
    (hfull : ∀ a ∈ enlargedCorners d L q 1 z, u a = .full)
    (v : Sites d L) (Ω : Region d L)
    {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v f ω) :
    let φ := f
    let p := truncPair d L l v Ω φ ω
    let p_raw := rawPair d L l v φ ω
    let s₁ := (q : ℝ) / R
    K.emptyVolume η p (enlarged d L q z) ≤
      ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (∑ a ∈ enlargedCorners d L q 1 z, K.badCharge η p (enlarged d L q a)) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        p_raw.localTrace (enlargedRegion d L q 2 z \ Ω) := by
  intro φ p p_raw s₁
  have hR : 0 < R := hR_eq ▸ polaronR_pos d (show 0 < 4 / J by positivity)
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hs₁_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hs₁_eq : s₁ = width d J q := by
    dsimp only [s₁, width]; rw [hR_eq]
  let N₁ := enlargedCorners d L q 1 z
  let Y₁ := enlarged d L q z
  let Y₂ := enlargedRegion d L q 2 z
  let W_z : Sites d L → ℝ := fun x => ∑ a ∈ N₁, D.χ a x ^ 2
  have hW_nn : ∀ x, 0 ≤ W_z x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_le1 : ∀ x, W_z x ≤ 1 := fun x => by
    calc
      W_z x ≤ ∑ a ∈ corners d L q, D.χ a x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = 1 := D.partition x
  have hW_on_Y₁ : ∀ x ∈ Y₁, 1 / (2 : ℝ) ^ d.toNat ≤ W_z x := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
    have haN : a ∈ N₁ := by simpa [N₁, enlargedCorners] using ha
    exact (D.onCube a (Finset.mem_filter.mp ha).1 x hxa).trans
      (Finset.single_le_sum (f := fun a' => D.χ a' x ^ 2) (fun _ _ => sq_nonneg _) haN)
  have hbox_supp : ∀ c ∈ K.origins, (∃ x ∈ K.box c, W_z x ≠ 0) →
      ∃ a ∈ N₁, c ∈ K.inside (enlarged d L q a) := by
    intro c hc ⟨x, hxc, hWx⟩
    have hex_a : ∃ a ∈ N₁, D.χ a x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hWx (Finset.sum_eq_zero fun a ha => by simp [hall a ha])
    obtain ⟨a, haN, hχa⟩ := hex_a
    exact ⟨a, haN, Finset.mem_filter.mpr ⟨hc,
      box_subset_enlarged_of_chi_ne_zero D hqL K hkq (Finset.mem_filter.mp haN).1 hxc hχa⟩⟩
  have hins_sub_Y₂ : ∀ a ∈ N₁, K.inside (enlarged d L q a) ⊆ K.inside Y₂ := by
    intro a haN c hc
    obtain ⟨hc_o, hc_sub⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hc_o, hc_sub.trans fun x hx => ?_⟩
    rcases Finset.mem_biUnion.mp hx with ⟨a', ha', hxa'⟩
    obtain ⟨ha'_c, ha'_d⟩ := Finset.mem_filter.mp ha'
    have hd_z : torusMaxDist a' z ≤ 2 * q := by
      have ht := torusMaxDist_triangle a' a z
      have haz := (Finset.mem_filter.mp haN).2
      omega
    exact Finset.mem_biUnion.mpr ⟨a', Finset.mem_filter.mpr ⟨ha'_c, hd_z⟩, hxa'⟩
  have hins_Y₁_sub_Y₂ : K.inside Y₁ ⊆ K.inside Y₂ := by
    have hzN : z ∈ N₁ := Finset.mem_filter.mpr ⟨hz, by simp [torusMaxDist]⟩
    exact hins_sub_Y₂ z hzN
  let ρ : Sites d L → ℝ := fun x => ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re
  let ρ_raw : Sites d L → ℝ := fun x => ∑ i : Fin 2, (p_raw.Γ (x, i) (x, i)).re
  let ρ₀ : ℝ := rhoStarConst d / R ^ d.toNat
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x =>
    Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hρ_raw_nn : ∀ x, 0 ≤ ρ_raw x := fun x =>
    Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (p_raw.positive.diag_nonneg (i := (x, i)))).1
  have hρ_split : ∀ x, ρ_raw x = ρ x + if x ∉ Ω then ρ_raw x else 0 := by
    intro x
    dsimp only [ρ, ρ_raw, p, p_raw]
    by_cases hx : x ∈ Ω
    · simp only [hx, not_true_eq_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [truncPair_Γ_apply, rawPair_Γ, hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      have h0 : ∑ i : Fin 2, ((truncPair d L l v Ω φ ω).Γ (x, i) (x, i)).re = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [truncPair_Γ_apply, hx]
      rw [h0, zero_add]
  -- Upper bound on `∑ x, W_z x * (ρ₀ - ρ x)`
  have hupper : ∑ x : Sites d L, W_z x * (ρ₀ - ρ x) ≤
      3 ^ d.toNat * b * rhoStarConst d * s₁ ^ d.toNat + p_raw.localTrace (Y₂ \ Ω) := by
    have hsplit_sum : ∑ x : Sites d L, W_z x * (ρ₀ - ρ x) =
        (∑ x : Sites d L, W_z x * (ρ₀ - ρ_raw x)) +
          ∑ x : Sites d L, W_z x * (if x ∉ Ω then ρ_raw x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      linear_combination W_z x * hρ_split x
    have hout_le : ∑ x : Sites d L, W_z x * (if x ∉ Ω then ρ_raw x else 0) ≤
        p_raw.localTrace (Y₂ \ Ω) := by
      unfold Pair.localTrace
      rw [← Finset.sum_subset (Finset.subset_univ (Y₂ \ Ω))]
      · refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨_, hxΩ⟩ := Finset.mem_sdiff.mp hx
        simp only [hxΩ, not_false_eq_true, ↓reduceIte]
        exact mul_le_of_le_one_left (hρ_raw_nn x) (hW_le1 x)
      · intro x _ hx
        by_cases hxΩ : x ∈ Ω
        · simp [hxΩ]
        · have hxY₂ : x ∉ Y₂ := fun hy => hx (Finset.mem_sdiff.mpr ⟨hy, hxΩ⟩)
          have hW0 : W_z x = 0 := by
            by_contra hne
            have hc_mem : cornerOf d L K.k (x - K.offset) + K.offset ∈ K.origins :=
              Finset.mem_image.mpr ⟨_, cornerOf_mem_corners K.k _, rfl⟩
            have hx_box : x ∈ K.box (cornerOf d L K.k (x - K.offset) + K.offset) := by
              have hm := mem_cube_cornerOf K.divides (x - K.offset)
              unfold Cells.box cube; unfold cube at hm
              rw [Finset.mem_filter] at hm ⊢
              refine ⟨Finset.mem_univ _, fun j => ?_⟩
              have hsub : x j - (cornerOf d L K.k (x - K.offset) + K.offset) j =
                  (x - K.offset) j - cornerOf d L K.k (x - K.offset) j := by simp; ring
              rw [hsub]; exact hm.2 j
            obtain ⟨a, haN, hc_in⟩ := hbox_supp _ hc_mem ⟨x, hx_box, hne⟩
            exact hxY₂ ((Finset.mem_filter.mp (hins_sub_Y₂ a haN hc_in)).2 hx_box)
          simp [hW0]
    have hraw_le : ∑ x : Sites d L, W_z x * (ρ₀ - ρ_raw x) ≤
        3 ^ d.toNat * b * rhoStarConst d * s₁ ^ d.toNat := by
      have hexp_a : ∑ x : Sites d L, W_z x * (ρ₀ - ρ_raw x) =
          ∑ a ∈ N₁, ((∑ x : Sites d L, D.χ a x ^ 2) * ρ₀ -
            ∑ x : Sites d L, D.χ a x ^ 2 * ρ_raw x) := by
        dsimp only [W_z]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hexp_a]
      have hper_a : ∀ a ∈ N₁,
          (∑ x : Sites d L, D.χ a x ^ 2) * ρ₀ - ∑ x : Sites d L, D.χ a x ^ 2 * ρ_raw x ≤
            b * (rhoStarConst d * s₁ ^ d.toNat) := by
        intro a haN
        have ha_c := (Finset.mem_filter.mp haN).1
        have hmass : (∑ x : Sites d L, D.χ a x ^ 2) * ρ₀ = rhoStarConst d * s₁ ^ d.toNat := by
          rw [D.mass a ha_c]
          dsimp only [ρ₀, s₁]
          rw [div_pow]
          field_simp [hR.ne']
        have hfit := (rawPair_fits_full_of_support D hJ hfits ha_c (hfull a haN) v hW).1
        rw [← hs₁_eq] at hfit
        rw [hmass]
        linarith
      have hsum_N₁ := Finset.sum_le_sum hper_a
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_N₁
      have hN₁_card : (N₁.card : ℝ) ≤ 3 ^ d.toNat := by
        exact_mod_cast enlargedCorners_card_le D.positive D.divides 1 hz
      have hmul_N₁ := mul_le_mul_of_nonneg_right hN₁_card
        (show 0 ≤ b * (rhoStarConst d * s₁ ^ d.toNat) by positivity)
      linarith
    rw [hsplit_sum]
    exact add_le_add hraw_le hout_le
  -- Lower bound on `∑ x, W_z x * (ρ₀ - ρ x)` by partitioning into `c ∈ K.origins`
  let U_ins : Finset (Sites d L) := N₁.biUnion fun a => K.inside (enlarged d L q a)
  have hU_sub_Y₂ : U_ins ⊆ K.inside Y₂ := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨a, haN, hca⟩
    exact hins_sub_Y₂ a haN hca
  have hY₁_sub_U : K.inside Y₁ ⊆ U_ins := by
    intro c hc
    have hzN : z ∈ N₁ := Finset.mem_filter.mpr ⟨hz, by simp [torusMaxDist]⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzN, hc⟩
  have hpart_U : ∑ x : Sites d L, W_z x * (ρ₀ - ρ x) =
      ∑ c ∈ U_ins, ∑ x ∈ K.box c, W_z x * (ρ₀ - ρ x) := by
    rw [cells_origins_partition K]
    symm
    refine Finset.sum_subset (fun c hc => ?_) (fun c hc hcU => ?_)
    · rcases Finset.mem_biUnion.mp hc with ⟨a, _, hca⟩
      exact (Finset.mem_filter.mp hca).1
    · refine Finset.sum_eq_zero fun x hxc => ?_
      have hW0 : W_z x = 0 := by
        by_contra hne
        obtain ⟨a, haN, hca⟩ := hbox_supp c hc ⟨x, hxc, hne⟩
        exact hcU (Finset.mem_biUnion.mpr ⟨a, haN, hca⟩)
      simp [hW0]
  open Classical in
  have hper_cell : ∀ c ∈ U_ins,
      (if c ∈ K.inside Y₁ ∧ p.empty R η (K.large c) then
        (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) else 0) -
      η -
      (if p.bad R η (K.large c) then 1 + p.localTrace (K.large c) else 0) ≤
      ∑ x ∈ K.box c, W_z x * (ρ₀ - ρ x) := by
    intro c hcU
    have hbox_large : K.box c ⊆ K.large c := cells_box_subset_large hw0 hR K c
    by_cases hfull_c : p.full R η (K.large c)
    · have hnot_bad : ¬p.bad R η (K.large c) := fun hb_c => hb_c.1 hfull_c
      -- Note: if `p.empty` ALSO held, `vol` term might be nonzero unless we check `p.empty` FIRST!
      by_cases hemp_c : p.empty R η (K.large c)
      · simp only [hnot_bad, ↓reduceIte, sub_zero]
        have hρ_box : ∑ x ∈ K.box c, W_z x * ρ x ≤ η := by
          calc
            ∑ x ∈ K.box c, W_z x * ρ x ≤ ∑ x ∈ K.box c, ρ x :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hρ_nn x) (hW_le1 x)
            _ ≤ p.localTrace (K.large c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbox_large fun x _ _ => hρ_nn x
            _ ≤ η := hemp_c.2
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        by_cases hc1 : c ∈ K.inside Y₁
        · simp only [hc1, hemp_c, and_self, ↓reduceIte]
          have hlo1 : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) ≤
              ∑ x ∈ K.box c, W_z x * ρ₀ := by
            calc
              (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c)
                = ∑ _x ∈ K.box c, (1 / (2 : ℝ) ^ d.toNat) * ρ₀ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    dsimp only [ρ₀, vol]; ring
              _ ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
                  Finset.sum_le_sum fun x hx =>
                    mul_le_mul_of_nonneg_right (hW_on_Y₁ x ((Finset.mem_filter.mp hc1).2 hx))
                      hρ₀_pos.le
          linarith
        · simp only [hc1, false_and, ↓reduceIte]
          have hlo0 : 0 ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hW_nn x) hρ₀_pos.le
          linarith
      · simp only [hemp_c, and_false, ↓reduceIte, hnot_bad, sub_zero, zero_sub]
        obtain ⟨_, χ, hχ_unit, _, htn⟩ := hfull_c
        let M : Kernel d L := Pair.block (d := d) (K.large c) (p.Γ - Pair.ballKernel d L R χ)
        let w_orb : Orb d L → ℝ := fun α => if α.1 ∈ K.box c then -W_z α.1 else 0
        have hw_abs : ∀ α : Orb d L, |w_orb α| ≤ 1 := fun α => by
          dsimp only [w_orb]
          split_ifs
          · rw [abs_neg, abs_of_nonneg (hW_nn α.1)]; exact hW_le1 α.1
          · simp
        have hdiag_eq : ∑ x ∈ K.box c, W_z x * (ρ₀ - ρ x) =
            ∑ α : Orb d L, w_orb α * (M α α).re := by
          rw [Fintype.sum_prod_type]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (K.box c))]
          · refine Finset.sum_congr rfl fun x hxc => ?_
            have hxL : x ∈ K.large c := hbox_large hxc
            have hM_x : ∀ i : Fin 2,
                (M (x, i) (x, i)).re =
                  (p.Γ (x, i) (x, i)).re - ((Pair.ballKernel d L R χ) (x, i) (x, i)).re := by
              intro i
              simp [M, Pair.block, hxL]
            simp only [w_orb, hxc, ↓reduceIte, hM_x, ← Finset.mul_sum, Finset.sum_sub_distrib,
              ballKernel_site_diag_re hR hχ_unit x]
            dsimp only [ρ₀, ρ]; ring
          · intro x _ hxc; simp [w_orb, hxc]
        have habs := (abs_le.mp (abs_weighted_diag_le_matTraceNorm M w_orb hw_abs)).1
        rw [← hdiag_eq] at habs
        linarith
    · by_cases hemp_c : p.empty R η (K.large c)
      · have hnot_bad : ¬p.bad R η (K.large c) := fun hb_c => hb_c.2 hemp_c
        simp only [hnot_bad, ↓reduceIte, sub_zero]
        have hρ_box : ∑ x ∈ K.box c, W_z x * ρ x ≤ η := by
          calc
            ∑ x ∈ K.box c, W_z x * ρ x ≤ ∑ x ∈ K.box c, ρ x :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hρ_nn x) (hW_le1 x)
            _ ≤ p.localTrace (K.large c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbox_large fun x _ _ => hρ_nn x
            _ ≤ η := hemp_c.2
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        by_cases hc1 : c ∈ K.inside Y₁
        · simp only [hc1, hemp_c, and_self, ↓reduceIte]
          have hlo1 : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) ≤
              ∑ x ∈ K.box c, W_z x * ρ₀ := by
            calc
              (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c)
                = ∑ _x ∈ K.box c, (1 / (2 : ℝ) ^ d.toNat) * ρ₀ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    dsimp only [ρ₀, vol]; ring
              _ ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
                  Finset.sum_le_sum fun x hx =>
                    mul_le_mul_of_nonneg_right (hW_on_Y₁ x ((Finset.mem_filter.mp hc1).2 hx))
                      hρ₀_pos.le
          linarith
        · simp only [hc1, false_and, ↓reduceIte]
          have hlo0 : 0 ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hW_nn x) hρ₀_pos.le
          linarith
      · have hbad_c : p.bad R η (K.large c) := ⟨hfull_c, hemp_c⟩
        simp only [hemp_c, and_false, ↓reduceIte, hbad_c, zero_sub]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hlo0 : 0 ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hW_nn x) hρ₀_pos.le
        have hρ_box : ∑ x ∈ K.box c, W_z x * ρ x ≤ p.localTrace (K.large c) := by
          calc
            ∑ x ∈ K.box c, W_z x * ρ x ≤ ∑ x ∈ K.box c, ρ x :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hρ_nn x) (hW_le1 x)
            _ ≤ p.localTrace (K.large c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbox_large fun x _ _ => hρ_nn x
        linarith
  have hsum_U := Finset.sum_le_sum hper_cell
  rw [← hpart_U] at hsum_U
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_U
  open Classical in
  have hemp_sum_eq :
      (∑ c ∈ U_ins,
        if c ∈ K.inside Y₁ ∧ p.empty R η (K.large c) then
          (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) else 0) =
      (rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.emptyVolume η p Y₁ := by
    unfold Cells.emptyVolume
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_subset hY₁_sub_U]
    · refine Finset.sum_congr rfl fun c hc1 => ?_
      by_cases he : p.empty R η (K.large c) <;> simp [hc1, he]
    · intro c _ hc1; simp [hc1]
  open Classical in
  have hbad_sum_le :
      (∑ c ∈ U_ins, if p.bad R η (K.large c) then 1 + p.localTrace (K.large c) else 0) ≤
      ∑ a ∈ N₁, K.badCharge η p (enlarged d L q a) := by
    let g_bad : Sites d L → ℝ := fun c =>
      if p.bad R η (K.large c) then 1 + p.localTrace (K.large c) else 0
    have hg_nn : ∀ c, 0 ≤ g_bad c := fun c => by
      dsimp only [g_bad]
      split_ifs
      · have := (pair_localTrace_nonneg_le p (K.large c)).1; positivity
      · exact le_rfl
    have hbiU_gen : ∀ S : Finset (Sites d L),
        (∑ c ∈ S.biUnion (fun a => K.inside (enlarged d L q a)), g_bad c) ≤
          ∑ a ∈ S, ∑ c ∈ K.inside (enlarged d L q a), g_bad c := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc
          ∑ c ∈ K.inside (enlarged d L q a) ∪ S.biUnion (fun a' => K.inside (enlarged d L q a')),
              g_bad c
            ≤ (∑ c ∈ K.inside (enlarged d L q a), g_bad c) +
                ∑ c ∈ S.biUnion (fun a' => K.inside (enlarged d L q a')), g_bad c := by
              have hu := Finset.sum_union_inter (s₁ := K.inside (enlarged d L q a))
                (s₂ := S.biUnion (fun a' => K.inside (enlarged d L q a'))) (f := g_bad)
              have hint_nn : 0 ≤ ∑ c ∈ K.inside (enlarged d L q a) ∩
                  S.biUnion (fun a' => K.inside (enlarged d L q a')), g_bad c :=
                Finset.sum_nonneg fun c _ => hg_nn c
              linarith
          _ ≤ (∑ c ∈ K.inside (enlarged d L q a), g_bad c) +
                ∑ a' ∈ S, ∑ c ∈ K.inside (enlarged d L q a'), g_bad c :=
              add_le_add le_rfl ih
    exact hbiU_gen N₁
  have hU_card_le : (U_ins.card : ℝ) * η ≤ (40 / w) ^ d.toNat * η * s₁ ^ d.toNat := by
    have hY₂_card : (Y₂.card : ℝ) ≤ (5 * (q : ℝ)) ^ d.toNat := by
      have hnat : Y₂.card ≤ (5 * q) ^ d.toNat := by
        calc
          Y₂.card ≤ ∑ a ∈ enlargedCorners d L q 2 z, (cube q a).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ enlargedCorners d L q 2 z, q ^ d.toNat :=
              Finset.sum_le_sum fun a _ => by rw [cube_card_eq_of_le hqL]
          _ = (enlargedCorners d L q 2 z).card * q ^ d.toNat := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 5 ^ d.toNat * q ^ d.toNat :=
              Nat.mul_le_mul_right _ (by simpa using enlargedCorners_card_le D.positive D.divides 2 hz)
          _ = (5 * q) ^ d.toNat := (Nat.mul_pow 5 q d.toNat).symm
      exact_mod_cast hnat
    have hU_le : (U_ins.card : ℝ) ≤ (40 / w) ^ d.toNat * s₁ ^ d.toNat := by
      calc
        (U_ins.card : ℝ) ≤ ((K.inside Y₂).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hU_sub_Y₂)
        _ ≤ (8 / (w * R)) ^ d.toNat * (Y₂.card : ℝ) := cells_inside_card_le hw0 hR K Y₂
        _ ≤ (8 / (w * R)) ^ d.toNat * (5 * (q : ℝ)) ^ d.toNat :=
          mul_le_mul_of_nonneg_left hY₂_card (by positivity)
        _ = (40 / w) ^ d.toNat * s₁ ^ d.toNat := by
          dsimp only [s₁]
          rw [← mul_pow]
          field_simp [hw0.ne', hR.ne']
          ring
    have hm := mul_le_mul_of_nonneg_right hU_le hη
    linarith [show (40 / w) ^ d.toNat * s₁ ^ d.toNat * η =
      (40 / w) ^ d.toNat * η * s₁ ^ d.toNat by ring]
  rw [hemp_sum_eq] at hsum_U
  have hcomb : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.emptyVolume η p Y₁ ≤
      3 ^ d.toNat * b * rhoStarConst d * s₁ ^ d.toNat +
        (40 / w) ^ d.toNat * η * s₁ ^ d.toNat +
        (∑ a ∈ N₁, K.badCharge η p (enlarged d L q a)) +
        p_raw.localTrace (Y₂ \ Ω) := by
    linarith
  have hfactor_pos : 0 < (2 : ℝ) ^ d.toNat / rhoStarConst d := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hfactor_pos.le
  have hcancel_lhs : ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
      ((rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.emptyVolume η p Y₁) =
      K.emptyVolume η p Y₁ := by
    field_simp [hρ_pos.ne']
  rw [hcancel_lhs] at hmul
  refine hmul.trans (le_of_eq ?_)
  field_simp [hρ_pos.ne']
  ring

/-- Specialization to the phase measurement. -/
theorem emptyVolume_near_full_pointwise (D : Grid d L q) (hqL : q ≤ L)
    {J b R w η : ℝ} (hJ : 0 < J) (hb : 0 ≤ b) (hR_eq : R = polaronR d (4 / J))
    (hw : 1 ≤ w) (hη : 0 ≤ η)
    (K : Cells d L R w) (hkq : 4 * K.k ≤ 3 * q)
    {u : Sites d L → Kind} {f : Wave d L}
    (hfits : ∀ η_c, f η_c ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η_c))
    {z : Sites d L} (hz : z ∈ corners d L q)
    (hfull : ∀ a ∈ enlargedCorners d L q 1 z, u a = .full)
    (v : Sites d L) (Y_zone Ω : Region d L) (s : Sites d L → ZMod N_read)
    {ω : Sites d L → Label (Sites d L)}
    (hW : 0 < spinLabelWeight d L l v (readWave d L l N_read v Y_zone s f) ω) :
    let φ := readWave d L l N_read v Y_zone s f
    let p := truncPair d L l v Ω φ ω
    let p_raw := rawPair d L l v φ ω
    let s₁ := (q : ℝ) / R
    K.emptyVolume η p (enlarged d L q z) ≤
      ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (∑ a ∈ enlargedCorners d L q 1 z, K.badCharge η p (enlarged d L q a)) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        p_raw.localTrace (enlargedRegion d L q 2 z \ Ω) := by
  exact emptyVolume_of_support D hqL hJ hb hR_eq hw hη K hkq
    (readWave_fits D v Y_zone s hfits) hz hfull v Ω (ω := ω) hW

/-- Weighted form of `emptyVolume_of_support`, valid for every `(v, ω)`
including outcomes of zero weight. -/
theorem weighted_emptyVolume_of_support (D : Grid d L q) (hqL : q ≤ L)
    {J b R w η : ℝ} (hJ : 0 < J) (hb : 0 ≤ b) (hR_eq : R = polaronR d (4 / J))
    (hw : 1 ≤ w) (hη : 0 ≤ η)
    (K : Cells d L R w) (hkq : 4 * K.k ≤ 3 * q)
    {u : Sites d L → Kind} {f : TJConf (Sites d L) → ℂ}
    (hfits : ∀ η_c, f η_c ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η_c))
    {z : Sites d L} (hz : z ∈ corners d L q)
    (hfull : ∀ a ∈ enlargedCorners d L q 1 z, u a = .full)
    (v : Sites d L) (Ω : Region d L)
    (ω : Sites d L → Label (Sites d L)) :
    let φ := f
    let W_ω := spinLabelWeight d L l v φ ω
    let p := truncPair d L l v Ω φ ω
    let p_raw := rawPair d L l v φ ω
    let s₁ := (q : ℝ) / R
    W_ω * K.emptyVolume η p (enlarged d L q z) ≤
      W_ω * (((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
          ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (∑ a ∈ enlargedCorners d L q 1 z, W_ω * K.badCharge η p (enlarged d L q a)) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (W_ω * p_raw.localTrace (enlargedRegion d L q 2 z \ Ω)) := by
  intro φ W_ω p p_raw s₁
  rcases (spinLabelWeight_nonneg (l := l) v φ ω).eq_or_lt with h0 | hpos
  · have hW0 : W_ω = 0 := h0.symm
    simp [hW0]
  · have hp := emptyVolume_of_support D hqL hJ hb hR_eq hw hη K hkq hfits hz hfull
      v Ω hpos
    change K.emptyVolume η p (enlarged d L q z) ≤
      ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (∑ a ∈ enlargedCorners d L q 1 z, K.badCharge η p (enlarged d L q a)) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        p_raw.localTrace (enlargedRegion d L q 2 z \ Ω) at hp
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ W_ω from hpos.le)
    refine hm.trans (le_of_eq ?_)
    have hpull : W_ω * (((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        ∑ a ∈ enlargedCorners d L q 1 z, K.badCharge η p (enlarged d L q a)) =
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
          ∑ a ∈ enlargedCorners d L q 1 z, W_ω * K.badCharge η p (enlarged d L q a) := by
      rw [← mul_assoc, mul_comm W_ω, mul_assoc, Finset.mul_sum]
    rw [mul_add, mul_add, hpull]
    ring

/-- Specialization to the phase measurement. -/
theorem spinLabelWeight_mul_emptyVolume_near_full_le (D : Grid d L q) (hqL : q ≤ L)
    {J b R w η : ℝ} (hJ : 0 < J) (hb : 0 ≤ b) (hR_eq : R = polaronR d (4 / J))
    (hw : 1 ≤ w) (hη : 0 ≤ η)
    (K : Cells d L R w) (hkq : 4 * K.k ≤ 3 * q)
    {u : Sites d L → Kind} {f : Wave d L}
    (hfits : ∀ η_c, f η_c ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η_c))
    {z : Sites d L} (hz : z ∈ corners d L q)
    (hfull : ∀ a ∈ enlargedCorners d L q 1 z, u a = .full)
    (v : Sites d L) (Y_zone Ω : Region d L) (s : Sites d L → ZMod N_read)
    (ω : Sites d L → Label (Sites d L)) :
    let φ := readWave d L l N_read v Y_zone s f
    let W_ω := spinLabelWeight d L l v φ ω
    let p := truncPair d L l v Ω φ ω
    let p_raw := rawPair d L l v φ ω
    let s₁ := (q : ℝ) / R
    W_ω * K.emptyVolume η p (enlarged d L q z) ≤
      W_ω * (((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
          ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (∑ a ∈ enlargedCorners d L q 1 z, W_ω * K.badCharge η p (enlarged d L q a)) +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (W_ω * p_raw.localTrace (enlargedRegion d L q 2 z \ Ω)) := by
  exact weighted_emptyVolume_of_support D hqL hJ hb hR_eq hw hη K hkq
    (readWave_fits D v Y_zone s hfits) hz hfull v Ω ω

end EmptyCellsLemma

/-! ### Part 6: Cube weight `#𝒮 = ∑_{Q ∈ 𝒮} (1 + ⟨u_Q⟩_f)` and hole-occupation bounds -/

section CubeWeight

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Paper's weighted cube count `#𝒮 = ∑_{Q ∈ 𝒮} (‖f‖² + ⟨u_Q⟩_f)` of Section 4.4 (homogeneous in `‖f‖²`). -/
def cubeWeight (D : Grid d L q) (J : ℝ) (f : Wave d L) (S : Finset (Sites d L)) : ℝ :=
  ∑ a ∈ S, (nsq f + ∑ η, D.occ J a (holes η) * ‖f η‖ ^ 2)

lemma cubeWeight_nonneg (D : Grid d L q) {J : ℝ} (hJ : 0 < J) (f : Wave d L)
    (S : Finset (Sites d L)) :
    0 ≤ cubeWeight D J f S := by
  have hρ := Sec1.rhoStarConst_pos d
  have hR := polaronR_pos d (show 0 < 4 / J by positivity)
  have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
  refine Finset.sum_nonneg fun a _ => add_nonneg (nsq_nonneg f) (Finset.sum_nonneg fun η _ => ?_)
  refine mul_nonneg ?_ (sq_nonneg _)
  unfold Grid.occ width
  have hbc : 0 ≤ blockCount (D.χ a) (holes η) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

lemma card_mul_nsq_le_cubeWeight (D : Grid d L q) {J : ℝ} (hJ : 0 < J) (f : Wave d L)
    (S : Finset (Sites d L)) :
    (S.card : ℝ) * nsq f ≤ cubeWeight D J f S := by
  have hρ := Sec1.rhoStarConst_pos d
  have hR := polaronR_pos d (show 0 < 4 / J by positivity)
  have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
  calc
    (S.card : ℝ) * nsq f = ∑ _a ∈ S, nsq f := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, (nsq f + ∑ η, D.occ J a (holes η) * ‖f η‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => le_add_of_nonneg_right (Finset.sum_nonneg fun η _ => ?_)
        refine mul_nonneg ?_ (sq_nonneg _)
        unfold Grid.occ width
        have hbc : 0 ≤ blockCount (D.χ a) (holes η) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity

/-- Unconditional hole-occupation bound on `⋃_{a ∈ S} cube q a` in terms of `cubeWeight D J f S`
for ANY subset `S ⊆ corners d L q` (valid across all leaf kinds, including `.high` and `.unread`). -/
theorem occupation_biUnion_le_cubeWeight (D : Grid d L q) {J : ℝ} (hJ : 0 < J)
    (f : Wave d L) {S : Finset (Sites d L)} (hS : S ⊆ corners d L q) :
    occupation d (S.biUnion (cube q)) f ≤
      (2 : ℝ) ^ d.toNat * rhoStarConst d * width d J q ^ d.toNat * cubeWeight D J f S := by
  have hρ := Sec1.rhoStarConst_pos d
  have hR := polaronR_pos d (show 0 < 4 / J by positivity)
  have hq : (0 : ℝ) < q := by exact_mod_cast D.positive
  let m₀ : ℝ := rhoStarConst d * width d J q ^ d.toNat
  have hm₀ : 0 < m₀ := by dsimp only [m₀, width]; positivity
  have hper_a : ∀ a ∈ S, occupation d (cube q a) f ≤
      (2 : ℝ) ^ d.toNat * m₀ * (∑ η, D.occ J a (holes η) * ‖f η‖ ^ 2) := by
    intro a haS
    have ha_c : a ∈ corners d L q := hS haS
    unfold occupation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    have hcard_le : ((holes η ∩ cube q a).card : ℝ) ≤
        (2 : ℝ) ^ d.toNat * blockCount (D.χ a) (holes η) := by
      have h1 : ((holes η ∩ cube q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat) ≤
          blockCount (D.χ a) (holes η) := by
        calc
          ((holes η ∩ cube q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)
            = ∑ _x ∈ holes η ∩ cube q a, (1 / (2 : ℝ) ^ d.toNat) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ holes η ∩ cube q a, D.χ a x ^ 2 :=
              Finset.sum_le_sum fun x hx => D.onCube a ha_c x (Finset.mem_inter.mp hx).2
          _ ≤ blockCount (D.χ a) (holes η) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ d.toNat by positivity)
      linarith [show (2 : ℝ) ^ d.toNat *
          (((holes η ∩ cube q a).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)) =
        ((holes η ∩ cube q a).card : ℝ) by field_simp]
    have hocc_eq : m₀ * D.occ J a (holes η) = blockCount (D.χ a) (holes η) := by
      unfold Grid.occ
      change m₀ * (blockCount (D.χ a) (holes η) / m₀) = _
      exact mul_div_cancel₀ _ hm₀.ne'
    calc
      ((holes η ∩ cube q a).card : ℝ) * ‖f η‖ ^ 2
        ≤ ((2 : ℝ) ^ d.toNat * blockCount (D.χ a) (holes η)) * ‖f η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      _ = (2 : ℝ) ^ d.toNat * m₀ * (D.occ J a (holes η) * ‖f η‖ ^ 2) := by
          rw [← hocc_eq]; ring
  have hbiU : occupation d (S.biUnion (cube q)) f ≤ ∑ a ∈ S, occupation d (cube q a) f := by
    simp_rw [← sum_siteOccupation_eq _ f]
    have hgen : ∀ T : Finset (Sites d L),
        ∑ x ∈ T.biUnion (cube q), siteOccupation x f ≤
          ∑ a ∈ T, ∑ x ∈ cube q a, siteOccupation x f := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc
          ∑ x ∈ cube q a ∪ T.biUnion (cube q), siteOccupation x f
            ≤ (∑ x ∈ cube q a, siteOccupation x f) +
                ∑ x ∈ T.biUnion (cube q), siteOccupation x f := by
              have hu := Finset.sum_union_inter (s₁ := cube q a)
                (s₂ := T.biUnion (cube q)) (f := fun x => siteOccupation x f)
              have hint : 0 ≤ ∑ x ∈ cube q a ∩ T.biUnion (cube q), siteOccupation x f :=
                Finset.sum_nonneg fun x _ => siteOccupation_nonneg x f
              linarith
          _ ≤ (∑ x ∈ cube q a, siteOccupation x f) +
                ∑ a' ∈ T, ∑ x ∈ cube q a', siteOccupation x f :=
              add_le_add le_rfl ih
    exact hgen S
  calc
    occupation d (S.biUnion (cube q)) f
      ≤ ∑ a ∈ S, occupation d (cube q a) f := hbiU
    _ ≤ ∑ a ∈ S, (2 : ℝ) ^ d.toNat * m₀ * (∑ η, D.occ J a (holes η) * ‖f η‖ ^ 2) :=
        Finset.sum_le_sum hper_a
    _ ≤ ∑ a ∈ S, (2 : ℝ) ^ d.toNat * m₀ * (nsq f + ∑ η, D.occ J a (holes η) * ‖f η‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nsq_nonneg f)) (by positivity)
    _ = (2 : ℝ) ^ d.toNat * rhoStarConst d * width d J q ^ d.toNat * cubeWeight D J f S := by
        rw [← Finset.mul_sum]; dsimp only [m₀, cubeWeight]; ring

lemma weightedOccupation_le_cubeWeight (D : Grid d L q) {J : ℝ} (hJ : 0 < J)
    (φ : Sites d L → ℝ) (hφ : ∀ x, |φ x| ≤ 1)
    {S : Finset (Sites d L)} (hS : S ⊆ corners d L q)
    (hsupp : ∀ x, φ x ≠ 0 → x ∈ S.biUnion (cube q)) (f : Wave d L) :
    weightedOccupation φ f ≤
      (2 : ℝ) ^ d.toNat * rhoStarConst d * width d J q ^ d.toNat * cubeWeight D J f S :=
  (weightedOccupation_le_occupation_of_supp φ hφ _ hsupp f).trans
    (occupation_biUnion_le_cubeWeight D hJ f hS)

end CubeWeight

end Outside
end WeakExchange

