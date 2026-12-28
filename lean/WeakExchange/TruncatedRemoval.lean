-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPairWeights
public import WeakExchange.EdgeRemovalsOneBody
public import WeakExchange.SurfaceGeometryGrid
import Mathlib

/-! # The interior term of the one-body collar uses the Section 14 profile -/

@[expose] public section
noncomputable section
namespace WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface

variable {d : Dim} {L : ℕ} [NeZero L] {R μ : ℝ} {I S : Region d L}

lemma cutoff_same (R : ℝ) (S : Region d L) {x : Sites d L} (hx : x ∈ I) :
    interiorCutoff R S x = chiS d R S I x := by
  have hd : scaledHotDist R S x = scaledDist R S x := by
    by_cases hs : S.Nonempty
    · rw [scaledHotDist,ite_eq_left hs,scaledDist_eq_div hs,Whitney.torusDist_eq_inf' hs,
        siteDist_eq_inf' hs]
    simp only [scaledHotDist,scaledDist,ite_eq_right hs]
  rw [interiorCutoff,interiorAngle,hd,chiS,thetaS,ite_eq_left hx]
  rfl

lemma excess_eq_cutoff (p : Pair d L) (W : Window) (R μ : ℝ) (S I : Region d L) :
    (truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S)).excess W R μ I =
      (p.cutoff (chiS d R S I) (Pair.chiS_mem_Icc d R S I)).excess W R μ I := by
  let r := truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S)
  let t := p.cutoff (chiS d R S I) (Pair.chiS_mem_Icc d R S I)
  have hf (x) (hx : x ∈ I) (a : Fin 2) (k : Orb d L) : r.F (x,a) k = t.F (x,a) k := by
    unfold r t
    rw [truncateKeep_F_apply,Pair.cutoff_F,cutoff_same R S hx]
  have hs (a : Fin d.toNat) :
      r.shifted I R (r.bondForm W) a = t.shifted I R (t.bondForm W) a := by
    funext n
    unfold Pair.shifted
    refine congrArg ((R/(n:ℝ))^2 * ·) (Finset.sum_congr rfl fun x hx => ?_)
    dsimp only
    split
    · next hy =>
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : r.deltaColumn x (x + Pi.single a (n:ZMod L)) k =
          t.deltaColumn x (x + Pi.single a (n:ZMod L)) k := by
        funext j
        rw [Pair.deltaColumn,Pair.deltaColumn,hf _ hx,hf _ hy]
      rw [he]
      rfl
    · rfl
  have hq : r.qbar W R I = t.qbar W R I :=
    Finset.sum_congr rfl fun a _ => congrArg (scaleAvg W.n W.s) (hs a)
  have ht : r.localTrace I = t.localTrace I := by
    unfold r t
    rw [truncateKeep_localTrace,Pair.cutoff_localTrace]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [cutoff_same R S hx]
    rfl
  change r.excess W R μ I = t.excess W R μ I
  rw [Pair.excess,Pair.excess,hq,ht]
  rfl

theorem interior_price (p : Pair d L) (W : Window) {M : ℝ} (hm : R^2*μ ≤ M)
    {q₀ : ℕ} (hS : S ⊆ Iᶜ) (decomp : BoxDecomposition d L q₀ I)
    (hr : 64 * (2:ℝ)^(Pair.oneBodyWhitneyExp d W.α M) * (W.stop:ℝ) ≤ R)
    (hq : (1/2:ℝ)^(Pair.oneBodyWhitneyExp d W.α M)*R ≤ (q₀:ℝ)) :
    (truncateKeep p (interiorCutoff R S) (interiorCutoff_mem_Icc R S)).excess W R μ I ≤
      p.excess W R μ I +
        Pair.oneBodyLostConst d W.α M * (((lostSites d R S I).card:ℝ)/R^d.toNat) +
        (Pair.oneBodyRemConst d W.α M * ((W.stop:ℝ)/R)^2) *
          (p.q W R (Pair.innerStrip d R I) + ((unitCubesMeeting d L R S).card:ℝ)) := by
  rw [excess_eq_cutoff]
  refine p.excess_cutoff_chiS_innerStrip_le W hm ?_ decomp hr hq
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hS hx,by
    rw [Geometry.torusMaxDist_self,Nat.cast_zero]
    have h₀ : 0 ≤ R := (by positivity : (0:ℝ) ≤ 64 * (2:ℝ)^(Pair.oneBodyWhitneyExp d W.α M) *
      (W.stop:ℝ)).trans hr
    positivity⟩

end WeakExchange.TruncatedPair
