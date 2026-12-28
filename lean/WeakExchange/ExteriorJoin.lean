-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorMany
import Mathlib

/-! # Joining the two comparisons and the exterior bound on one surface -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

/-- Sufficient joint constants for the two collar prices. The numerical factors
are chosen before the small parameters. Both comparisons get half the
combined charge constant. -/
structure Fees (B C B' C' a c a' c' C₁ Cw : ℝ) : Prop where
  many : (a+1)*(1+(B+16)) ≤ C₁
  one : a'*(1+B') ≤ C₁
  many_charge : (a+1)*C*3^Dim.d3.toNat + c ≤ Cw/2
  one_charge : a'*C'*3^Dim.d3.toNat + c' ≤ Cw/2

set_option maxHeartbeats 750000 in
theorem join_radius :
    ∃ B C B' C' : ℝ, 0 < B ∧ 0 < C ∧ 0 < B' ∧ 0 < C' ∧
    ∀ {L q l N M r : ℕ} [NeZero L] [NeZero N] (D : Grid .d3 L q)
      {R w J b τ η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cred : ℝ}
      {u : Sites .d3 L → Kind} {g : Wave .d3 L} (K : Cells .d3 L R w) (W : Window)
      (π : Law (Region .d3 L)) (X : Outside.Sample l N (Outside.nonVoidZone .d3 L q u) g),
      4 ≤ L → 0 < J → R = polaronR .d3 (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) →
      0 ≤ b → 0 ≤ η → 2*η ≤ b → δ₁ ≤ b → 0 ≤ a → 0 ≤ c → 0 ≤ a' → 0 ≤ c' → 0 ≤ Cw → 0 ≤ ε →
      Fees B C B' C' a c a' c' C₁ Cw → 10 ≤ r → r+10 ≤ M →
      D.allowed J b M u g → nsq g = 1 →
      X.Cubes (Outside.unifSiteLaw .d3 L) D K τ η →
      let O := outerRegion .d3 L q u r
      let U := hotCore .d3 L q M R C₂ u g r
      let β := beta q l N K τ η u g
      SpinLabelLaw D (fun _ => K) J b η (C₂+1) 1 δ₁ δ₂ M u g β X.ν X.raw (X.cut τ) →
      SurfaceLaw .d3 R w 10 q O π → (∀ I, 0 < π.weight I → I ⊆ thicken .d3 (2*(q:ℝ)) O) →
      π.mean (vol .d3 R) = vol .d3 R O →
      Reduction D W J R m μ C₂ (redVolume Cred) (redBoundary Cred) δ ξ τ M r u g π X →
      Comparison q l N K b η τ a C₂ c (R^2*m) (R^2*R^Dim.d3.toNat*p) ξ u g r π →
      (∀ i, Pair.Replacement W K μ η a' C₂ c' ε ξ q O π.complRegion (kept q U (X.cut τ i))) →
      ∃ z, RadiusCollarInput D W (fun _ => K) J b m p μ η 10 C₁ C₂ Cw
        (redVolume Cred) (redBoundary Cred) δ ε ξ ξ ξ M r u g β X.ν (X.cut τ) π z := by
  obtain ⟨B,C,hB,hC,hmany⟩ := price_from_comparison .d3
  obtain ⟨B',C',hB',hC',hone⟩ := price_from_replacement .d3
  refine ⟨B,C,B',C',hB,hC,hB',hC',?_⟩
  intro L q l N M r _ _ D R w J b τ η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cred u g K W π X
    hL hJ hRJ hR hw h42 hb hη hηb hδb ha hc ha' hc' hcw hε hfees hr hrM hf hu hx O U β
    hσ hs hloc hvol hred hcomp hrep
  have hg := hmany D K π hL hJ hRJ hR hw h42 hb hη hηb ha hc hr hrM hf hu hvol X hx hcomp
  obtain ⟨z,hz,hpr⟩ := hone D K W π hR hw h42 hb hη (by linarith) hδb ha' hc' hε
    hr hrM hf hu hσ hrep
  let S := collarBoundary .d3 q O
  let s := (q:ℝ)/R
  let γ := stateGamma .d3 R C₂ q β g
  let χ := pairedCharge .d3 W (fun _ => K) η C₂ q X.ν (X.cut τ) β g
  have hsp : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hwp := zero_lt_one.trans_le hw
  have hnn := pairedCharge_nonneg (q := q) W hR D.positive (fun _ => K) η C₂
    X.ν (X.cut τ) hσ.beta_nonneg g
  have hf1 := fee_mono S hsp hwp hb hfees.many hfees.many_charge (by positivity)
    (g := fun z => min (γ z) (s^Dim.d3.toNat)) (g' := χ)
    (fun x => le_min (add_nonneg (hσ.beta_nonneg x) (le_max_left _ _)) (by positivity))
    (fun x => cap_le W K X.ν (X.cut τ) β hR hu x)
  have hf2 := fee_mono S hsp hwp hb hfees.one hfees.one_charge (by positivity)
    (g := χ) (g' := χ) hnn (fun _ => le_rfl)
  refine ⟨z,hs,hloc,?_,?_,hz,?_⟩
  · dsimp only
    rw [hu,mul_one]
    refine le_trans ?_ hg
    simp only [collarPayment,χ,γ,β,S,O,s] at hf1 ⊢
    linarith only [hf1]
  · refine ⟨S,hotZone .d3 L q M R C₂ u g r,Finset.Subset.refl _,Finset.Subset.refl _,?_⟩
    unfold Reduction at hred
    simpa only [cost,Dim.toNat,show 3-2=1 from rfl,pow_one,S,O] using hred
  · dsimp only
    rw [hu,mul_one,add_assoc _ _ ((Cw/2/_)*_)]
    exact hpr.trans (add_le_add (add_le_add le_rfl hf2) le_rfl)

end WeakExchange.Exterior
