-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointHotCutWave
public import WeakExchange.JointFreeExchange
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.JointHotCut
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open JointState HotCubes
open HubbardTexture (sq2)
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

local instance instDecidableEqSitesExchange {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L] {I J : Region d L}
    {τ R : ℝ} {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {w ς : ℝ} {kc : ℕ} {P' : Finset (Region d L)} {ι' κ' : Type}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] {K H : Type} [Fintype H]
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}
    (G : Gluing R w ς kc s r K H) (S : Region d L) (σ : Fin 2)

/- The free region follows the forced mask. The argument of JointFreeExchange
applies to the attenuated channel because its mass and its vanishing on
the free sites are both preserved. -/
lemma wave_singlets (ω : ReadPair I J τ P P' ι ι') :
    singlets d (G.free ω) (trial G S σ ω) =
      s.mass ω.1 * r.mass ω.2 * freeRegionSinglets (G.free ω) (G.free ω) (G.state ω) := by
  rw [← mass_eq s R S σ ω.1]
  exact jointWaveFixed_singlets_free G.hd ((removed s R S σ).f ω.1) (r.f ω.2)
    (s.contraction (X := layer I J) Finset.inter_subset_left G.hς G.divides ω.1)
    (r.contraction (X := layer I J) Finset.inter_subset_right G.hς G.divides ω.2)
    (keep s R w S ω.1) (r.keep R w ω.2) (G.weight ω) (fun z _ => budget G S ω z)
    (G.positive ω) (G.bounded ω) (G.subset ω) (vanish G S ω) (G.unit ω)
    (fun z hz _ => G.norm ω z hz) (Finset.Subset.refl _)

lemma wave_singlets_le (ω : ReadPair I J τ P P' ι ι') :
    singlets d I (trial G S σ ω) + singlets d J (trial G S σ ω) + singlets d (G.free ω) (trial G S σ ω) ≤
      singlets d Finset.univ (trial G S σ ω) := by
  let U : Fin 3 → Region d L := ![I,J,G.free ω]
  have hdis : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) U := by
    have hI : Disjoint I (G.free ω) := (disjoint_left_layer I J).mono_right (G.subset ω)
    have hJ : Disjoint J (G.free ω) := (disjoint_right_layer I J).mono_right (G.subset ω)
    intro i _ j _ hne
    fin_cases i <;> fin_cases j
    all_goals first | exact (hne rfl).elim | exact G.hd | exact G.hd.symm | exact hI | exact hJ | exact hI.symm | exact hJ.symm
  have h := GluePrice.singlets_superadd_disjoint d _ U hdis
    (fun _ _ => Finset.subset_univ _) (trial G S σ ω)
  rw [Fin.sum_univ_three] at h
  exact h

lemma singlets_resolved {κ₀ : Type} [Fintype κ₀]
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ₀}
    (hΞ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ) (Y : Region d L) :
    Integrable (fun ω => singlets d Y (trial G S σ ω)) (Gluing.productMeasure I J τ P P' ι ι') := by
  unfold singlets
  apply Integrable.div_const
  refine integrable_finsetSum _ fun e _ => ?_
  unfold qf
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_inner_real_of_complex hΞ.2.2.2.2.1 a b).const_mul _

theorem singlet_gain {κ₀ : Type} [Fintype κ₀]
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ₀}
    (hΞ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ)
    (hτ : 0 < τ) (b : ℝ)
    (hfree : ∀ ω, b * (G.free ω).card ≤ freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) :
    singlets d I Ξ + singlets d J Ξ + b * (∫ ω, G.freeCount ω ∂Gluing.productMeasure I J τ P P' ι ι') ≤
      singlets d Finset.univ Ξ := by
  have hi := singlets_resolved G S σ hΞ I
  have hj := singlets_resolved G S σ hΞ J
  have hm := (G.integrable_freeCount hτ).const_mul b
  have hij : Integrable (fun ω => singlets d I (trial G S σ ω) + singlets d J (trial G S σ ω))
      (Gluing.productMeasure I J τ P P' ι ι') := hi.add hj
  simp_rw [hΞ.2.2.1]
  rw [← integral_const_mul,← integral_add hi hj,← integral_add hij hm]
  refine integral_mono (hij.add hm) (singlets_resolved G S σ hΞ _) fun ω => ?_
  apply le_trans _ (wave_singlets_le G S σ ω)
  refine add_le_add le_rfl ?_
  rw [wave_singlets G S σ]
  change b * G.freeCount ω ≤ _
  rw [Gluing.freeCount,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hfree ω) (mul_nonneg (nsqSide_nonneg _) (nsqSide_nonneg _))

/-- Exchange comparison for label-dependent free regions. The free volume
is weighted with the norms of the two measured input slices. -/
theorem exchange_bound {κ₀ : Type} [Fintype κ₀]
    {Ξ : TJConf (Sites d L) → EuclideanSpace ℂ κ₀}
    (hΞ : Resolves (Gluing.productMeasure I J τ P P' ι ι') (trial G S σ) Ξ)
    (hn : nsq Ξ = 1) (hL : 4 ≤ L) (hτ : 0 < τ) (b : ℝ)
    (hfree : ∀ ω, b * (G.free ω).card ≤ freeRegionSinglets (G.free ω) (G.free ω) (G.state ω)) :
    GluePrice.exchangeExcess d R Finset.univ Ξ - GluePrice.exchangeExcess d R I Ξ -
      GluePrice.exchangeExcess d R J Ξ ≤
      (exchangeDensity d.toNat * (layer I J).card -
       b * (∫ ω, G.freeCount ω ∂Gluing.productMeasure I J τ P P' ι ι') +
       exchangeDensity d.toNat / (2 * d.toReal) *
        ((boundary d L I).card + ((boundary d L J).card:ℝ))) / R^d.toNat := by
  have hs := singlet_gain G S σ hΞ hτ b hfree
  have hd := Sec1.dim_toReal_pos d
  have hc (Y : Region d L) :
      exchangeDensity d.toNat / d.toReal * ((bonds d L Y).card / (2 : ℝ)) =
        exchangeDensity d.toNat * (Y.card : ℝ) -
          exchangeDensity d.toNat / (2 * d.toReal) * (boundary d L Y).card := by
    field_simp [hd.ne']
    linarith only [congrArg (exchangeDensity d.toNat * ·) (internal_count d hL Y)]
  have hu : boundary d L (Finset.univ : Region d L) = ∅ := by ext e; simp [boundary]
  have hn' : ((Finset.univ : Region d L).card : ℝ) =
      (I.card : ℝ) + J.card + (layer I J).card := by
    have hh : (I ∪ J).card + ((I ∪ J)ᶜ).card = (Finset.univ : Region d L).card :=
      Finset.card_add_card_compl _
    rw [Finset.card_union_of_disjoint G.hd,show (I ∪ J)ᶜ = layer I J from by ext x; simp [layer]] at hh
    exact_mod_cast hh.symm
  unfold GluePrice.exchangeExcess
  simp only [hn,mul_one,hc,hu,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,hn']
  rw [← sub_div,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_trans zero_le_one G.hR) _)
  linarith only [hs]

end WeakExchange.JointHotCut
