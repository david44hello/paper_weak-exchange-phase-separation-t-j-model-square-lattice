-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullPoint
import Mathlib

/-! # Full-cell estimates with the hot cutoff and signed bulk term -/

@[expose] public section
noncomputable section
namespace WeakExchange.ForcedFull
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes FullKeepMany
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ τ : ℝ}
  {K : Cells d L R w} {I N H : Region d L} {P : Finset (Region d L)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {φ : Sites d L → ℝ}

def forcedFactor (d : Dim) (A : ℝ) :=
  gradFactor d * layerFactor d A + 3 * nonFullSeaExConst d * (1+A)

def outerFactor (d : Dim) (A : ℝ) :=
  pointFactor d * layerFactor d A + regularFactor d

def areaCost (d : Dim) (A : ℝ) := max (forcedFactor d A) (outerFactor d A) + 1

def volumeCost (d : Dim) := pointFactor d + 1

lemma areaCost_nonneg (d : Dim) (ha : 0 ≤ A) : 0 ≤ areaCost d A := by
  have ho : 0 ≤ outerFactor d A :=
    add_nonneg (mul_nonneg (pointFactor_nonneg _) (layerFactor_nonneg _ ha))
      (regularFactor_nonneg _)
  exact add_nonneg (ho.trans (le_max_right _ _)) zero_le_one

lemma volumeCost_nonneg (d : Dim) : 0 ≤ volumeCost d := add_nonneg (pointFactor_nonneg d) zero_le_one

/-- Forced boxes lose all surviving bulk density off the exterior strip,
including the endpoint of each forward bond. -/
lemma forced_zero (hr : 1 ≤ R) (hsub : K.box z ⊆ N) (c : Cutoff R w I N φ)
    (hx : x ∈ K.box z ∩ Iᶜ) (ho : x ∉ layer K I z) (ζ : ℝ) :
    bulkOn R ζ I φ x = 0 := by
  have hr' := zero_lt_one.trans_le hr
  have hd := depth_off hr' hx ho
  have hn := hsub (Finset.mem_inter.mp hx).1
  have hx0 : φ x = 0 := c.zero_near hr' hn (by simp [hr'.le]) (by linarith)
  have hy0 (a : Fin d.toNat) : φ (x + Pi.single a 1) = 0 := by
    have ha := (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans hr
    exact c.zero_near hr' hn ha (by linarith only [hd,(abs_le.mp (depth_step hr' I ha)).2])
  simp [bulkOn,hx0,hy0]

lemma forced_model (g : FullKeepMany.Geometry K I P q l A)
    (hζ : 0 < ζ) (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1)
    (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (hsub : K.box z ⊆ N) (c : Cutoff R w I N φ) :
    targetBulkEnergy d R φ (K.box z ∩ away d (4*ζ*R) I) + spatial K l ρ u I N n P z ≤
      forcedFactor d A * w^(d.toNat-1) := by
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hb := sum_layer_le g (Y := K.box z ∩ Iᶜ) Finset.inter_subset_left (bulkOn R ζ I φ)
    (gradFactor_nonneg d) (le_refl 0) (fun t _ => bulk_le c ζ t)
    (fun _ hx ho => (forced_zero hr hsub c hx ho ζ).le)
  rw [zero_mul,add_zero,← mul_assoc] at hb
  rw [bulk_eq (zero_lt_one.trans_le hr) hζ,forcedFactor,add_mul]
  exact add_le_add hb (spatial_le g hu hn hρ h64 hsub)

lemma point_le (g : FullKeepMany.Geometry K I P q l A) (b : Bonds R w u I N n)
    (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (c : Cutoff R w I N φ) (ζ : ℝ) (he : x ∈ Iᶜ) :
    bulkOn R ζ I φ x + point R w l ρ u I N n P x ≤ pointFactor d :=
  add_le_add (bulk_le c ζ x) (spatial_point_le g b hρ h64 he)

lemma crude_model (g : FullKeepMany.Geometry K I P q l A)
    (hζ : 0 < ζ) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (b : Bonds R w u I N n)
    (c : Cutoff R w I N φ) (z : Sites d L) :
    targetBulkEnergy d R φ (K.box z ∩ away d (4*ζ*R) I) + spatial K l ρ u I N n P z ≤
      pointFactor d * w^d.toNat := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  rw [bulk_eq hr hζ,spatial_eq,← add_div,← Finset.sum_add_distrib]
  have hv := FullCharge.vol_part_le K hr hw (z := z) (Y := K.box z ∩ Iᶜ)
    Finset.inter_subset_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (pointFactor_nonneg d))
  unfold vol
  rw [← mul_div_assoc,mul_comm (pointFactor d),← nsmul_eq_mul,← Finset.sum_const]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx =>
    point_le g b hρ h64 c ζ (Finset.mem_inter.mp hx).2) (by positivity)

lemma unforced_model (g : FullKeepMany.Geometry K I P q l A)
    (hζ : 0 < ζ) (hz : ζ ≤ 1/200) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hd : Disjoint (K.box z) N) (b : Bonds R w u I N n) (al : Aligned K I z u n) :
    targetBulkEnergy d R (keepWeight R w I N) (K.box z ∩ away d (4*ζ*R) I) +
      spatial K l ρ u I N n P z ≤ outerFactor d A * w^(d.toNat-1) := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 1 ≤ w := by linarith only [g.hw]
  have hw0 := zero_lt_one.trans_le hw
  have hc := ordinary_cutoff hr (by linarith only [g.hw] : 2 ≤ w) I N
  rw [bulk_eq hr hζ,spatial_eq,← add_div,← Finset.sum_add_distrib]
  refine (sum_layer_le g (Y := K.box z ∩ Iᶜ) Finset.inter_subset_left _
    (pointFactor_nonneg d) (div_nonneg (regularFactor_nonneg d) (sq_nonneg w))
    (fun _ hx => point_le g b hρ h64 hc ζ (Finset.mem_inter.mp hx).2)
    (fun _ hx ho => interior_le g hz hd b hρ h64 al hx ho)).trans ?_
  rw [outerFactor,add_mul,mul_assoc]
  refine add_le_add le_rfl ?_
  have he : w^d.toNat = w^(d.toNat-2) * w^2 := by
    rw [← pow_add,Nat.sub_add_cancel (by cases d <;> decide : 2 ≤ d.toNat)]
  rw [he,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (regularFactor_nonneg d)

/-- Reattach the measured full-cell error to either signed model estimate. -/
lemma collar_le (hb : HoleBound d L R w ς ζ η μ kc)
    (hf : p.eFull R η Iᶜ (K.large z)) (c : Cutoff R w I N φ) {B : ℝ}
    (hm : targetBulkEnergy d R φ (K.box z ∩ away d (4*ζ*R) I) +
      spatial K l ρ u I N n P z ≤ B) :
    cellCollarExcess K l ζ μ 0 ρ I (factor ς kc I p) φ
      (seaWeightOne R w (blochVec u) I N n) (turnedDirOne R w u I n)
      (antiferroCells R w I N P) z ≤ B + w^(d.toNat-2) := by
  rw [cellCollarExcess,add_assoc]
  refine (add_le_add (hb K I N p z hf φ c) le_rfl).trans ?_
  rw [add_right_comm]
  exact add_le_add hm le_rfl

theorem hot_volume_le (g : FullKeepMany.Geometry K I P q l A)
    (hb : HoleBound d L R w ς ζ η μ kc) (hζ : 0 < ζ)
    (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64) (hf : p.eFull R η Iᶜ (K.large z))
    (b : Bonds R w u I (hotNonFullRegion K q I (origNonFullRegion K η I p) H) n) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ volumeCost d * w^d.toNat := by
  have hw : 1 ≤ w := by linarith only [g.hw]
  have c := hot_cutoff (by linarith only [g.hR] : 0 < R)
    (by linarith only [g.hw] : 2 ≤ w) K q I (origNonFullRegion K η I p) H
  refine (collar_le hb hf c (crude_model g hζ hρ h64 b c z)).trans ?_
  rw [volumeCost,add_mul,one_mul]
  exact add_le_add le_rfl (pow_le_pow_right₀ hw (Nat.sub_le _ _))

theorem forced_le (g : FullKeepMany.Geometry K I P q l A)
    (hb : HoleBound d L R w ς ζ η μ kc) (hζ : 0 < ζ)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hf : p.eFull R η Iᶜ (K.large z)) (hz : z ∈ hotForcedCells K q I H) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ areaCost d A * w^(d.toNat-1) := by
  have hw : 1 ≤ w := by linarith only [g.hw]
  have c := hot_cutoff (by linarith only [g.hR] : 0 < R)
    (by linarith only [g.hw] : 2 ≤ w) K q I (origNonFullRegion K η I p) H
  have hsub : K.box z ⊆ hotNonFullRegion K q I (origNonFullRegion K η I p) H :=
    fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hz,hx⟩)
  refine (collar_le hb hf c (forced_model g hζ hu hn hρ h64 hsub c)).trans ?_
  rw [areaCost,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans hw) _)) (pow_le_pow_right₀ hw (by omega))

/-- This also covers original full boxes touching an original bad box. -/
theorem hot_aligned_le (g : FullKeepMany.Geometry K I P q l A)
    (hb : HoleBound d L R w ς ζ η μ kc) (hζ : 0 < ζ) (hz : ζ ≤ 1/200)
    (hu : sq2 u = 1) (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hf : p.eFull R η Iᶜ (K.large z)) (ha : z ∈ activeCells K I)
    (b : Bonds R w u I (hotNonFullRegion K q I (origNonFullRegion K η I p) H) n)
    (al : Aligned K I z u n) :
    hotPrice K l q kc ς ζ η μ ρ u I H p n P z ≤ areaCost d A * w^(d.toNat-1) := by
  by_cases h : z ∈ hotForcedCells K q I H
  · exact forced_le g hb hζ hu hn hρ h64 hf h
  have hr : 1 ≤ R := by linarith only [g.hR]
  have hw : 2 ≤ w := by linarith only [g.hw]
  let M := origNonFullRegion K η I p
  have h10 : ¬ (K.box z ∩ thicken d (10*w*R) (hotRegion q H)).Nonempty :=
    fun h' => h (Finset.mem_filter.mpr ⟨ha,h'⟩)
  have he := HotRegular.hotCollarExcess_eq_of_disjoint_hot10w hr hw K l q ζ μ 0 ρ
    (blochVec u) I M n (turnedDirOne R w u I n) (factor ς kc I p) H P h10
  have c := ordinary_cutoff (zero_lt_one.trans_le hr) hw I (hotNonFullRegion K q I M H)
  have hm := unforced_model g hζ hz hρ h64 (unforced_disjoint ha hf h) b al
  refine le_trans (le_of_eq he) ((collar_le hb hf c hm).trans ?_)
  rw [areaCost,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (by linarith : 0 ≤ w) _)) (pow_le_pow_right₀ (by linarith) (by omega))

end WeakExchange.ForcedFull
