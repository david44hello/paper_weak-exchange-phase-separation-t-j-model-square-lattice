-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManySum
public import WeakExchange.FullKeepManyJoint
public import WeakExchange.FullKeepManyBoxes
import Mathlib

/-! # The non-full part of the many-body gluing price -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

/-- If an additional nonnegative sea error is retained instead of the
zero used by the measured charge, it costs at most the rate times box volume. -/
theorem collar_delta_le {α : Type*} [Fintype α] {δ : ℝ} (hδ : 0 ≤ δ) (hr : 0 < R)
    (K : Cells d L R w) (l : ℕ) (ζ μ ρ : ℝ) (I : Region d L)
    (G : Matrix (Orb d L) α ℂ) (φ ψ : Sites d L → ℝ) (nt : Sites d L → Fin 3 → ℝ)
    (B : Finset (Region d L)) (z : Sites d L) (hψ : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1) :
    cellCollarExcess K l ζ μ δ ρ I G φ ψ nt B z ≤
      cellCollarExcess K l ζ μ 0 ρ I G φ ψ nt B z + δ * (w/4)^d.toNat := by
  have hv : vol d R (K.box z ∩ Iᶜ) ≤ (w/4)^d.toNat :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_left)) (pow_nonneg hr.le _)).trans (K.vol_box_le hr z)
  have he : cellSeaExcess K δ ρ I ψ nt z ≤ cellSeaExcess K 0 ρ I ψ nt z +
      δ * vol d R (K.box z ∩ Iᶜ) := by
    have hsum : δ * ((K.box z ∩ Iᶜ).card:ℝ) = ∑ _ ∈ K.box z ∩ Iᶜ, δ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    unfold cellSeaExcess vol
    rw [← mul_div_assoc,hsum,← add_div,← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    have hh := mul_le_of_le_one_right hδ (pow_le_one₀ (hψ x).1 (hψ x).2 (n := 2))
    rw [add_mul,add_zero,add_right_comm]
    exact add_le_add le_rfl hh
  unfold cellCollarExcess
  linarith only [he,mul_le_mul_of_nonneg_left hv hδ]

lemma hotPrice_empty (hr : 1 ≤ R) (hw : 1 ≤ w) (K : Cells d L R w) (l q kc : ℕ)
    (ς ζ η μ ρ : ℝ) (u : Spinor) (I : Region d L) (p : Pair d L)
    (n : Sites d L → Fin 3 → ℝ) (P : Finset (Region d L)) (z : Sites d L) :
    let N := origNonFullRegion K η I p
    hotPrice K l q kc ς ζ η μ ρ u I ∅ p n P z =
      cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) (GluePrice.keepWeight R w I N)
        (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
        (antiferroCells R w I N P) z := by
  intro N
  have hn : hotNonFullRegion K q I N ∅ = N := by
    simp [hotNonFullRegion,hotForcedCells,thicken,hotRegion]
  have he : hotKeepWeight K q I N ∅ = GluePrice.keepWeight R w I N := by
    funext x
    have hfar : x ∉ thicken d (15*w*R) (hotRegion q (∅ : Region d L)) := by
      simp [thicken,hotRegion]
    rw [hotKeepWeight,hn,globalChiS_eq_one_of_far_hot hr hw q I ∅ hfar,mul_one]
  have hsea : hotSeaWeightOne K q (blochVec u) I N n ∅ = seaWeightOne R w (blochVec u) I N n := by
    funext x
    rw [hotSeaWeightOne,hn]
  simp only [hotPrice,show origNonFullRegion K η I p = N from rfl,he,hsea,hn]

section Joint
variable {τ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (s : Side I τ P ι κ) {Q : Region d L}

local instance instDecidableEqSitesManySum {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

lemma localCost_eq_empty_hot (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (η : ℝ) (ω : ReadSpace I τ P ι) (z : Sites d L) :
    s.localCost ς ζ μ η (freeRate d l) kc u K ω z = s.mass ω *
      hotPrice K l q kc ς ζ η μ (seaCap d μ) u I ∅ (s.pair ω) (s.dir ς kc ω) P z := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 2 ≤ w := by linarith only [g.hw]
  rw [HotRegular.localCost_eq_mass_mul_cellCollarExcess s l kc hr hw sc.hζ sc.hς hu K ω z,
    normalized_eq,Side.retention,HotRegular.nonfull_eq_origNonFullRegion,
    hotPrice_empty hr (by linarith only [hw])]

/-- The active-box bound needs no exterior-volume lower bound. -/
theorem empty_localCost_le_active (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (ω : ReadSpace I τ P ι) (hz : z ∈ activeBoxes K I)
    (he : (s.pair ω).eEmpty η Iᶜ (K.large z)) (hη : η ≤ tolerance d ς ζ) :
    s.localCost ς ζ μ η (freeRate d l) kc u K ω z ≤ s.mass ω * emptyPrice K I A l z := by
  rw [localCost_eq_empty_hot s g sc hu]
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  exact mul_le_mul_of_nonneg_left (empty_hot_le_active g sc hu (s.dir_unit sc.hς kc ω)
    (seaCap_nonneg d μ) (HotRegular.seaCap_le_sixty_four d sc.close) ∅ hz he hη) hm

/-- Sum the actual measured local costs on any subfamily of non-full cells. -/
theorem nonfull_localCost_sum_le (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hη : η ≤ tolerance d ς ζ) (cover : Covers R w q I Q)
    (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (ω : ReadSpace I τ P ι) {Z : Region d L} (hZ : Z ⊆ origNonFullCells K η I (s.pair ω)) :
    ∑ z ∈ Z, s.localCost ς ζ μ η (freeRate d l) kc u K ω z ≤
      s.mass ω * ∑ t ∈ Q, cubeBudget K q I η ς ζ A (s.pair ω) ∅ t := by
  have hm : 0 ≤ s.mass ω := nsqSide_nonneg _
  simp_rw [localCost_eq_empty_hot s g sc hu, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hot_sum_le g sc hu (s.dir_unit sc.hς kc ω)
    (seaCap_nonneg d μ) (HotRegular.seaCap_le_sixty_four d sc.close) s.nonempty hη cover
    (Finset.empty_subset Q) h6 hsmall hZ) hm

/-- Only the near strip and E-full boxes remain after paying for the
non-full part of the Section 13 comparison. -/
theorem cost_le_strip_full_budget (g : Geometry K I P q l A) (sc : Scales d L R ς ζ μ kc)
    (hu : sq2 u = 1) (hη : η ≤ tolerance d ς ζ) (cover : Covers R w q I Q)
    (h6 : 6*w*R ≤ q) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (J J' : Region d L) (hμ : 0 ≤ μ) (hD : deepSites R w ζ I ⊆ layer J J')
    (he : layer J J' ⊆ Iᶜ) (ω : ReadSpace I τ P ι) :
    s.cost J J' R w ς μ (freeRate d l) kc u (s.nonfull K η) (s.mNonfull K η) ω ≤
      R^2 * s.strip R ζ ς kc ω +
      ((∑ z ∈ (activeBoxes K I).filter (fun z => (s.pair ω).eFull R η Iᶜ (K.large z)),
          s.localCost ς ζ μ η (freeRate d l) kc u K ω z) +
        s.mass ω * ∑ t ∈ Q, cubeBudget K q I η ς ζ A (s.pair ω) ∅ t) := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hz : 4*ζ+1/R ≤ 1 := by
    have ht : 1/R ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) g.hR
    linarith only [ht,sc.narrow]
  refine (s.cost_le K ω hμ hr (by linarith only [g.hw]) hz sc.hς hu kc hD he η
    (freeRate d l)).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_filter_add_sum_filter_not (activeBoxes K I)
    (fun z => (s.pair ω).eFull R η Iᶜ (K.large z))]
  exact add_le_add le_rfl (nonfull_localCost_sum_le s g sc hu hη cover h6 hsmall ω
    (Finset.Subset.refl _))

/-- The non-full part of the one-sided comparison with the exterior
partition and surface cubes used by the snapped construction. -/
theorem exterior_cost (B : ExteriorBoxes l I) (r : Side I τ B.family ι κ)
    (K : Cells d L R w) (hsc : SpinScales d L R w ς ζ η kc)
    (hu : sq2 u = 1) (hμ : 0 ≤ μ) (hm : |μ-kappaConst d| ≤ 1)
    (hζw : ζ*w ≤ 1/100) (hRζ : 2/ζ ≤ R) (hη : η ≤ tolerance d ς ζ)
    (h2q : 2*q < L) (hd : q ∣ L) (h6 : 6*w*R ≤ q)
    (hl : w^2 ≤ (l:ℝ)) (hsmall : (2*(l:ℝ)+6)*w ≤ R)
    (hplanes : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A)
    (O : Region d L) (hloc : ∀ t ∈ corners d L q,
      (cube q t ∩ thicken d (10*w*R) (rim d I ∪ rim d Iᶜ)).Nonempty →
        t ∈ surfaceCubes d q O)
    (J J' : Region d L) (hD : deepSites R w ζ I ⊆ layer J J')
    (he : layer J J' ⊆ Iᶜ) (ω : ReadSpace I τ B.family ι) :
    r.cost J J' R w ς μ (freeRate d l) kc u (r.nonfull K η) (r.mNonfull K η) ω ≤
      R^2 * r.strip R ζ ς kc ω +
      ((∑ z ∈ (activeBoxes K I).filter (fun z => (r.pair ω).eFull R η Iᶜ (K.large z)),
          r.localCost ς ζ μ η (freeRate d l) kc u K ω z) +
        r.mass ω * ∑ t ∈ surfaceCubes d q O, cubeBudget K q I η ς ζ A (r.pair ω) ∅ t) := by
  have sc := scales_of_spin hsc hζw hRζ hm
  have hr : 2 ≤ R := by
    have h := mul_le_mul_of_nonneg_right sc.narrow (zero_le_one.trans hsc.hR)
    linarith only [h,hsc.thick]
  have g := geometry_of_exteriorBoxes K B hr (by linarith only [hsc.hw]) h2q h6 hl hsmall hplanes
  exact cost_le_strip_full_budget r g sc hu hη (covers_surface g hd B.nonempty hloc)
    h6 hsmall J J' hμ hD he ω

end Joint

end WeakExchange.FullKeepMany
