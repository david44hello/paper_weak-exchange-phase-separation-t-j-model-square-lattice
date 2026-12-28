-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullBase
import Mathlib

/-! # The exterior strip and the faces of an unforced full box -/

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

/-- Sites where one cannot use the interior cancellation. -/
def layer (K : Cells d L R w) (I : Region d L) (z : Sites d L) :=
  ((K.box z).filter fun x =>
    x ∉ I ∧ 0 ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ 4) ∪ cellFaceShell K 3 z

def layerFactor (d : Dim) (A : ℝ) :=
  2 * (d.toNat:ℝ) * 3^d.toNat * A * 6 + 2 * (d.toNat:ℝ) * 4

lemma layerFactor_nonneg (d : Dim) (ha : 0 ≤ A) : 0 ≤ layerFactor d A := by
  unfold layerFactor
  positivity

lemma layer_vol (g : FullKeepMany.Geometry K I P q l A) (z : Sites d L) :
    vol d R (layer K I z) ≤ layerFactor d A * w^(d.toNat-1) := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  have ha := g.A_nonneg
  have hq : 4*R ≤ (q:ℝ) := by
    nlinarith only [g.hwq,hr,mul_le_mul_of_nonneg_right g.hw hr.le]
  have hk : K.k ≤ q := Nat.cast_le.mp (K.size.2.trans
    (le_trans (by nlinarith only [hr,mul_pos hw hr] : w*R/4 ≤ (4*w+3)*R) g.hwq))
  let B := (K.box z).filter fun x =>
    x ∉ I ∧ 0 ≤ rescaledDist R I x ∧ rescaledDist R I x ≤ 4
  have hb : vol d R B ≤ 2 * (d.toNat:ℝ) * 3^d.toNat * A * 6 * w^(d.toNat-1) := by
    refine (vol_rescaledShell_cube_le (by have := g.h2q; omega) g.h2q K.pos hk hr
      (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 4) hq g.planes_le z).trans ?_
    have hk' : (K.k:ℝ)/R ≤ w := (div_le_iff₀ hr).mpr (by linarith [K.size.2])
    have ht : 4-0+2/R ≤ 6 := by
      linarith only [(div_le_one hr).mpr g.hR]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
      (pow_le_pow_left₀ (by positivity) hk' _) (by positivity) (by positivity)
  have hf : vol d R (cellFaceShell K 3 z) ≤ 2 * (d.toNat:ℝ) * 4 * w^(d.toNat-1) := by
    refine (vol_cell_faceShell_le hr hw.le (by norm_num : (0:ℝ) ≤ 3) K g.h2k z).trans ?_
    have ht : 3+1/R ≤ 4 := by
      linarith only [(div_le_one hr).mpr (by linarith only [g.hR] : 1 ≤ R)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
      (pow_le_pow_left₀ (by positivity) (by linarith : w/4 ≤ w) _) (by positivity) (by positivity)
  have hc : ((layer K I z).card:ℝ) ≤ (B.card:ℝ) + (cellFaceShell K 3 z).card := by
    exact_mod_cast Finset.card_union_le B (cellFaceShell K 3 z)
  unfold layerFactor
  rw [add_mul]
  refine le_trans (div_le_div_of_nonneg_right hc (pow_nonneg hr.le d.toNat)) ?_
  rw [add_div]
  exact add_le_add hb hf

lemma depth_off (hr : 0 < R) (hx : x ∈ K.box z ∩ Iᶜ) (ho : x ∉ layer K I z) :
    4 < rescaledDist R I x := by
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hx
  exact lt_of_not_ge fun h => ho (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨hk,Finset.mem_compl.mp he,rescaledDist_nonneg hr I x,h⟩))

lemma away_of_depth (hr : 0 < R) (hz : ζ ≤ 1/200) (hx : 4 < rescaledDist R I x) :
    x ∈ away d (4*ζ*R) I := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v hv => ?_⟩
  refine le_trans ?_ (Nat.cast_le.mpr (distSet_le_of_mem x hv))
  exact (le_div_iff₀ hr).mp (by linarith only [hz,hx] : 4*ζ ≤ rescaledDist R I x)

lemma g_off (hR : 1 ≤ R) (hd : Disjoint (K.box z) N)
    (hx : x ∈ K.box z) (ho : x ∉ layer K I z) (hy : torusMaxDist x y ≤ 1) :
    gWeight R N y = 1 := by
  have ha : x ∈ away d (3*R) (K.box z)ᶜ := by
    by_contra hn
    exact ho (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hn⟩))
  refine gWeight_eq_one_of_far (zero_lt_one.trans_le hR) fun v hv => ?_
  have hvc : v ∈ (K.box z)ᶜ := Finset.mem_compl.mpr fun hk =>
    Finset.disjoint_left.mp hd hk hv
  have ht : (torusMaxDist x v : ℝ) ≤ (torusMaxDist x y : ℝ) + torusMaxDist y v := by
    exact_mod_cast GluePrice.torusMaxDist_triangle x y v
  linarith only [ht,(Finset.mem_filter.mp ha).2 v hvc,hR,
    (Nat.cast_le_one.mpr hy : (torusMaxDist x y:ℝ) ≤ 1)]

lemma unforced_disjoint (hz : z ∈ activeCells K I)
    (hf : p.eFull R η Iᶜ (K.large z)) (hu : z ∉ hotForcedCells K q I H) :
    Disjoint (K.box z) (hotNonFullRegion K q I (origNonFullRegion K η I p) H) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hsame (b : Sites d L) (hb : b ∈ activeCells K I) (hx' : x ∈ K.box b) : z = b := by
    by_contra h
    exact Finset.disjoint_left.mp (GluePrice.cells_box_pairwiseDisjoint K
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hb).1 h) hx hx'
  rcases Finset.mem_union.mp hy with h|h
  · obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp hb
    obtain rfl := hsame b ha hx'
    exact hn hf
  · obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp h
    exact hu ((hsame b (Finset.mem_filter.mp hb).1 hx').symm ▸ hb)

/-- A pointwise volume bound everywhere and a better bound off the layer. -/
lemma sum_layer_le (g : FullKeepMany.Geometry K I P q l A)
    {Y : Region d L} (hy : Y ⊆ K.box z) (f : Sites d L → ℝ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hvol : ∀ x ∈ Y, f x ≤ b)
    (hreg : ∀ x ∈ Y, x ∉ layer K I z → f x ≤ c) :
    (∑ x ∈ Y, f x) / R^d.toNat ≤
      b * (layerFactor d A * w^(d.toNat-1)) + c * w^d.toNat := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  let B := layer K I z
  rw [← Finset.sum_inter_add_sum_sdiff Y B,add_div]
  apply add_le_add
  · have h : vol d R (Y ∩ B) ≤ vol d R B :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        Finset.inter_subset_right)) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (layer_vol g z)) hb)
    unfold vol
    rw [← mul_div_assoc,mul_comm b,← nsmul_eq_mul,← Finset.sum_const]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx =>
      hvol x (Finset.mem_inter.mp hx).1) (by positivity)
  · have h := FullCharge.vol_part_le K hr hw (Y := Y \ B) (Finset.sdiff_subset.trans hy)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
    unfold vol
    rw [← mul_div_assoc,mul_comm c,← nsmul_eq_mul,← Finset.sum_const]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx =>
      hreg x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2) (by positivity)

end WeakExchange.ForcedFull
