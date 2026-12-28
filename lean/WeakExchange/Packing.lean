-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Critical
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

theorem finite_nonneg (d : Dim) {J : ℝ} (hj : 0 < J) (L h : ℕ)
    (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L) : 0 ≤ finiteEnergy d J L h := by
  let _ : NeZero L := ⟨even_size_ne_zero hL⟩
  obtain ⟨f, _, h1, hv⟩ := tj_minimizer_data d L hL (4 / J) (by positivity) h hh
  rw [finiteEnergy_eq, hv, exchange_of_inverse]
  exact div_nonneg (add_nonneg (Crossover.kin_nonneg _ _ _)
    (mul_nonneg hj.le (exchange_deficit_nonneg _ _ f h1))) (Nat.cast_nonneg _)

theorem energy_nonneg {d : Dim} {J : ℝ} (hj : 0 < J) (ht : HasEnergyLimit d J)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1) : 0 ≤ energy d J δ :=
  ge_of_tendsto (limit_rounded ht hδ) (Eventually.of_forall fun n =>
    finite_nonneg d hj _ _ (side_size n) (rounded_le d hδ n))

/-- An upper bound obtained by packing two types of boxes,
with a correction for a mismatch in the number of holes. -/
def PackingBound (d : Dim) (J C : ℝ) : Prop :=
  ∀ L h k : ℕ, IsEvenTorusSize L → h ≤ torusSites d L → k ≤ torusSites d L →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      IsEvenTorusSize M → ∀ m ≤ torusSites d M,
        finiteEnergy d J M m ≤
          t * finiteEnergy d J L h + (1-t) * finiteEnergy d J L k + C / L +
          C * |holeDensity d M m - (t * holeDensity d L h + (1-t) * holeDensity d L k)| + ε

/-- Values of the single-box upper bounds at the requested density. -/
def trials (d : Dim) (J C x : ℝ) : Set ℝ :=
  {r | ∃ L h, IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
    r = finiteEnergy d J L h + C / L + C * |holeDensity d L h - x|}

lemma trials_nonempty (d : Dim) (J C x : ℝ) : (trials d J C x).Nonempty :=
  ⟨_, side 0, 0, side_size 0, Nat.zero_le _, rfl⟩

variable {d : Dim} {J C x : ℝ}

lemma trials_bounded (hj : 0 < J) (hc : 0 < C) : BddBelow (trials d J C x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨L, h, hL, hh, rfl⟩
  have := finite_nonneg d hj L h hL hh
  positivity

/-- The same infimum works along every sequence, including at the two
density endpoints. The lower bound uses the sequence itself as a trial. -/
lemma tends_to_inf (hj : 0 < J) (hc : 0 < C) (hp : PackingBound d J C)
    (L h : ℕ → ℕ) (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 x)) :
    Tendsto (fun n => finiteEnergy d J (L n) (h n)) atTop (𝓝 (sInf (trials d J C x))) := by
  let E := sInf (trials d J C x)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hL' : Tendsto (fun n => (L n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have he := (hL'.inv_tendsto_atTop.const_mul C).add (((hd.sub_const x).abs).const_mul C)
    simp only [sub_self, abs_zero, mul_zero, add_zero] at he
    filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
    have hlo : E ≤ finiteEnergy d J (L n) (h n) + C / L n +
        C * |holeDensity d (L n) (h n) - x| :=
      csInf_le (trials_bounded hj hc) ⟨L n, h n, (hle n).1, (hle n).2, rfl⟩
    change C * (L n : ℝ)⁻¹ + C * |holeDensity d (L n) (h n) - x| < E - a at hn
    rw [div_eq_mul_inv] at hlo
    linarith only [hn, hlo]
  · intro b hb
    obtain ⟨w, hw, hwb⟩ := exists_lt_of_csInf_lt (trials_nonempty d J C x) hb
    let ε := (b - w)/2
    have he : 0 < ε := half_pos (sub_pos.mpr hwb)
    obtain ⟨M, k, hm, hk, hw'⟩ := hw
    let f := fun z => finiteEnergy d J M k + C / M + C * |z - holeDensity d M k| + ε
    have hf : Continuous f := by unfold f; fun_prop
    have hxfb : f x < b := by
      unfold f ε
      rw [abs_sub_comm]
      linarith
    have hlt := (hf.continuousAt.tendsto.comp hd).eventually (gt_mem_nhds hxfb)
    filter_upwards [hL.eventually (hp M k k hm hk hk 1 ⟨zero_le_one, le_rfl⟩ ε he),
      hlt] with n hn hnear
    have hu : finiteEnergy d J (L n) (h n) ≤ f (holeDensity d (L n) (h n)) := by
      simpa [f] using hn (hle n).1 (h n) (hle n).2
    exact hu.trans_lt hnear

theorem canonical_of_packing (hj : 0 < J) (hc : 0 < C)
    (hp : PackingBound d J C) : HasEnergyLimit d J := by
  intro δ hδ L h hle hL hd
  have he := tends_to_inf hj hc hp side (rounded d δ)
    (fun n => ⟨side_size n, rounded_le d hδ n⟩) side_top (density_rounded d hδ.1)
  have heq : energy d J δ = sInf (trials d J C δ) := he.limUnder_eq
  rw [heq]
  exact tends_to_inf hj hc hp L h hle hL hd

/-- Convexity from mixing two rounded densities on each common finite side.
The large side limit is taken first. -/
theorem convex_of_packing (hj : 0 < J) (hc : 0 < C)
    (hp : PackingBound d J C) : ConvexOn ℝ (Set.Icc 0 1) (energy d J) := by
  have ht := canonical_of_packing hj hc hp
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  let z := u * x + v * y
  have hz : z ∈ Set.Icc (0:ℝ) 1 := (convex_Icc 0 1) hx hy hu hv huv
  have hzE := limit_rounded ht hz
  have hzD := density_rounded d hz.1
  have hside : Tendsto (fun n => (side n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp side_top
  have hright := (((limit_rounded ht hx).const_mul u).add
    ((limit_rounded ht hy).const_mul v)).add (hside.inv_tendsto_atTop.const_mul C)
  have hmix := ((density_rounded d hx.1).const_mul u).add ((density_rounded d hy.1).const_mul v)
  have hpen := (((hmix.const_sub z).abs).const_mul C).add hside.inv_tendsto_atTop
  have hlim := hright.add hpen
  simp only [show z - (u * x + v * y) = 0 by unfold z; ring,
    abs_zero, mul_zero, add_zero] at hlim
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  let mix := u * holeDensity d (side n) (rounded d x n) +
    v * holeDensity d (side n) (rounded d y n)
  let c := u * finiteEnergy d J (side n) (rounded d x n) +
    v * finiteEnergy d J (side n) (rounded d y n) + C / side n
  have heps : 0 < (side n:ℝ)⁻¹ := by have := (side_size n).1; positivity
  have haux := ((hzD.sub_const mix).abs.const_mul C).const_add c
  have haux' := haux.add_const ((side n:ℝ)⁻¹)
  have hh : energy d J z ≤ c + C * |z - mix| + (side n:ℝ)⁻¹ := by
    refine le_of_tendsto_of_tendsto hzE haux' ?_
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu, by linarith⟩
    filter_upwards [side_top.eventually (hp _ _ _ (side_size n)
      (rounded_le d hx n) (rounded_le d hy n) u hu' _ heps)] with l hl
    have hv' : 1 - u = v := by linarith
    simpa only [c, mix, hv'] using hl (side_size l) _ (rounded_le d hz l)
  simp only [c, mix, div_eq_mul_inv, add_assoc] at hh
  simpa only [Pi.inv_apply, add_assoc] using hh

end WeakExchange
