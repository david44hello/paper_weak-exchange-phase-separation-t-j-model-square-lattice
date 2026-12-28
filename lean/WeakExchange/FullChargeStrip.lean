-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullChargeRows
import Mathlib

/-! # Integrability of the strip and the entire side cost -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ς ζ η μ τ : ℝ}
  {K : Cells d L R w} {I : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {x z : Sites d L} {p : Pair d L} {u : Spinor}

open HubbardCoexistence.Phys MeasureTheory Whitney
open scoped Matrix ComplexConjugate

variable (s : Side I τ P ι κ)

/-- Square integrability of the physical exterior spin amplitudes. -/
lemma weighted_L2 (hτ : 0 < τ) (hς : 0 < ς) (hd : 2^kc ∣ L)
    {φ : ReadSpace I τ P ι → Sites d L → ℝ}
    (hm : ∀ x, Measurable fun ω => φ ω x) (hb : ∀ ω x, φ ω x ∈ Set.Icc (0:ℝ) 1)
    (i : κ) (a : TJConf ↥I) (Y : Finset ↥Iᶜ) (hx : x ∈ Iᶜ) (j : Fin 2) :
    MemLp (fun ω => weightedG Iᶜ (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.2)
      (φ ω) (s.f ω i a) Y x j) 2 (readMeasure I τ P ι) := by
  let t : ↥(layer I I) := ⟨x,Finset.mem_inter.mpr ⟨hx,hx⟩⟩
  have he (ω : ReadSpace I τ P ι) :
      modTexVec (φ ω) (s.T (layer I I) ς kc ω) (s.spin ς kc ω) (s.f ω i a) Y t =
        weightedG Iᶜ (whitneyKernel d L ς kc Iᶜ) (labelSpinor Iᶜ s.cell ω.2)
          (φ ω) (s.f ω i a) Y x :=
    modTexVec_eq_weightedG Finset.inter_subset_left (whitneySpin_spec s.nonempty hς kc s.cell ω.2)
      _ (fun _ _ _ => rfl) _ Y t
  simp_rw [← he]
  exact mod_L2 s hτ hς hd Finset.inter_subset_left hm hb i a Y t j

lemma bond_integrable (hτ : 0 < τ) (hς : 0 < ς) (hd : 2^kc ∣ L)
    {φ : ReadSpace I τ P ι → Sites d L → ℝ}
    (hm : ∀ x, Measurable fun ω => φ ω x) (hb : ∀ ω x, φ ω x ∈ Set.Icc (0:ℝ) 1)
    {e : Sites d L × Sites d L} (he : e ∈ bonds d L Iᶜ) :
    Integrable (fun ω => s.bond ς kc ω (φ ω) e.1 e.2) (readMeasure I τ P ι) := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  unfold Side.bond exteriorPair sq2
  simp only [Pi.sub_apply]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun j _ => ?_
  exact sq_integrable ((weighted_L2 s hτ hς hd hm hb i a Y hy j).sub
    (weighted_L2 s hτ hς hd hm hb i a Y hx j))

lemma boundary_integrable (hτ : 0 < τ) (hς : 0 < ς) (kc : ℕ) :
    Integrable (fun ω => boundarySum (s.f ω) (s.spin ς kc ω)) (readMeasure I τ P ι) := by
  unfold boundarySum
  refine integrable_finsetSum _ fun e he => ?_
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  simp only [dite_eq_left hm,boundaryEdgeCost]
  let x : ↥I := ⟨e.1,hm.1⟩
  let y : ↥Iᶜ := ⟨e.2,hm.2⟩
  refine integrable_finsetSum _ fun a _ => ?_
  by_cases ha : a ⟨e.1,hm.1⟩ = none
  · simp only [ite_eq_left ha]
    refine Integrable.add (integrable_finsetSum _ fun i _ => ?_)
      (integrable_finsetSum _ fun i _ => ?_)
    · refine integrable_finsetSum _ fun Y _ => ?_
      by_cases hY : (⟨e.2,hm.2⟩ : ↥Iᶜ) ∈ Y
      · simp only [ite_eq_left hY]
        exact sq_integrable (read_L2 s hτ i a Y)
      simp only [ite_eq_right hY]
      refine integrable_finsetSum _ fun j _ => ?_
      exact sq_integrable (((ann_L2 s hτ i (Function.update a x (some j)) y Y).const_mul
        ((-1:ℂ)^((holes a).erase x).card)).sub
        (mul_L2 (s.mSpin ς kc e.2 j) (fun ω => spin_entry s hς kc ω _ _)
          ((read_L2 s hτ i a Y).const_mul (jwSign x ((holes a).erase x) : ℂ))))
    · simp only [PiLp.norm_sq_eq_of_L2]
      exact integrable_finsetSum _ fun Y _ => sq_integrable (ann_L2 s hτ i a y Y)
  simp only [ite_eq_right ha]
  exact integrable_zero _ _ _

theorem strip_integrable (hτ : 0 < τ) (hς : 0 < ς) (hd : 2^kc ∣ L) (R ζ : ℝ) :
    Integrable (s.strip R ζ ς kc) (readMeasure I τ P ι) := by
  unfold Side.strip
  refine Integrable.add (integrable_finsetSum _ fun e he => ?_) (boundary_integrable s hτ hς kc)
  exact bond_integrable s hτ hς hd (φ := fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) (Finset.mem_filter.mp he).1

omit [Fintype ι] [DecidableEq ι] in
lemma keep_mem (R w : ℝ) (ω : ReadSpace I τ P ι) (x : Sites d L) :
    s.keep R w ω x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨JointState.keepWeight_nonneg (s.bound ω x).1.1,
    JointState.keepWeight_le_one (s.bound ω x).1.1 (s.bound ω x).1.2⟩

theorem charge_integrable (hτ : 0 < τ) (hς : 0 < ς) (hd : 2^kc ∣ L) (R w : ℝ) :
    Integrable (s.charge R w ς kc) (readMeasure I τ P ι) := by
  unfold Side.charge readCharge exteriorEnergy
  refine Integrable.add (Integrable.div_const (integrable_finsetSum _ fun e he => ?_) _)
    (boundary_integrable s hτ hς kc)
  exact bond_integrable s hτ hς hd (s.mKeep R w) (keep_mem s R w) he

theorem count_integrable (hτ : 0 < τ) (hς : 0 < ς) (hd : 2^kc ∣ L) (R w : ℝ)
    {J J' : Region d L} (he : layer J J' ⊆ Iᶜ) :
    Integrable (Gluing.sideCount s J J' R w ς kc) (readMeasure I τ P ι) := by
  unfold Gluing.sideCount Gluing.channelCount sq2
  refine integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun Y _ =>
    integrable_finsetSum _ fun j _ => ?_
  exact sq_integrable (mod_L2 s hτ hς hd he (s.mKeep R w) (keep_mem s R w) i a Y z j)

/-- The total signed side price is integrable on its own reading space.
This requires no assumptions on the wave used for the opposite side. -/
theorem cost_integrable (K : Cells d L R w) (H : SpinScales d L R w ς ζ η kc)
    (hτ : 0 < τ) (hu : sq2 u = 1) (μ b : ℝ)
    {J J' : Region d L} (he : layer J J' ⊆ Iᶜ) :
    Integrable (s.cost J J' R w ς μ b kc u (s.nonfull K η) (s.mNonfull K η))
      (readMeasure I τ P ι) := by
  let t := s.withCutoffs R w ς kc u (s.nonfull K η) (s.mNonfull K η)
  have hg := charge_integrable t hτ H.hς H.divides R w
  have hm := count_integrable t hτ H.hς H.divides R w he
  have hs := s.extra_integrable R w ς kc u (s.nonfull K η) (s.mNonfull K η)
    hτ (by linarith only [H.hw]) H.hς hu μ b
  exact ((hg.const_mul (R^2)).sub (hm.const_mul μ)).add hs

end WeakExchange.FullCharge
