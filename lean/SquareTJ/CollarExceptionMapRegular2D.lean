-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExceptionMapGeometry
public import SquareTJ.CollarRegularCell2D
import Mathlib

/-! # One reference direction for all sea spins on regular full cells -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.ExceptionMap
open WeakExchange WeakExchange.TruncatedPair WeakExchange.ExceptionMap
open HubbardCoexistence HubbardFerro HubbardSurface HotCubes GluePrice TruncatedPair JointState
open scoped BigOperators Classical

variable {L q kc : ℕ} [NeZero L] {R w η ς ζ : ℝ}
  {I H N : Region .d2 L} {p : Pair .d2 L} {z x : Sites .d2 L}

/-- Select the witness of the whole-pair fullness test before choosing
the surface or the sea spin. Use a fixed unit vector on non-full boxes. -/
def reference (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L)
    (z : Sites .d2 L) : Fin 3 → ℝ :=
  if h : p.full R η (K.large z) then blochVec h.2.choose else ![1,0,0]

lemma reference_unit (K : Cells .d2 L R w) (η : ℝ) (p : Pair .d2 L) (z : Sites .d2 L) :
    vecNorm (reference K η p z) = 1 := by
  unfold reference
  split
  · rename_i h
    exact euclidNorm3_blochVec_unit h.2.choose_spec.1
  · norm_num [vecNorm,vecNormSq,Fin.sum_univ_three]

lemma reference_spin (K : Cells .d2 L R w) (hR : 0 ≤ R) (I : Region .d2 L)
    (hf : p.full R η (K.large z)) :
    (∑ y ∈ K.large z ∩ Iᶜ, ∑ j : Fin 3,
      (blochVec (p.χ y) j - reference K η p z j)^2) / R^Dim.d2.toNat ≤ η := by
  simp only [reference,hf,↓reduceDIte]
  refine le_trans ?_ hf.2.choose_spec.2.1
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hR _)
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma farBox_depth (K : Cells .d2 L R w) (hR : 0 < R) (hζ : 0 < ζ)
    (hi : I.Nonempty) (hx : x ∈ farBox K I ζ z) :
    3*ζ ≤ rescaledDist R I x := by
  obtain ⟨y,hy,he⟩ := exists_mem_distSet_eq x hi
  have ha := (Finset.mem_inter.mp (farBox_away K I ζ z hx)).2
  have h := (Finset.mem_filter.mp ha).2 y hy
  rw [he] at h
  exact (show 3*ζ ≤ (7/2)*ζ by linarith).trans ((le_div_iff₀ hR).mpr h)

/-- The same reference works on the whole far box for every fallback spinor. -/
theorem near_reference (K : Cells .d2 L R w) (hs : SpinScales .d2 L R w ς ζ η kc)
    (hi : I.Nonempty) (hf : p.full R η (K.large z)) (u : Spinor)
    (hx : x ∈ farBox K I ζ z) :
    vecNorm (collarTexDir I (kernel ς kc I) p u x - reference K η p z) ≤ 3/w^3 := by
  have hr := zero_lt_one.trans_le hs.hR
  have hw := hs.hw
  have hxx : (torusMaxDist x x : ℝ) / R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    linarith
  have haway := near_box (K := K) (z := z) hr (by linarith) (Finset.mem_inter.mp hx).1 hxx
  exact PatchSlow.near_collarTexDir hs u (reference_unit K η p z)
    (reference_spin K hr.le I hf) haway (farBox_depth K hr hs.hζ hi hx)

private lemma two_div_le_of_near {u v s : Fin 3 → ℝ} (hw : 24 ≤ w)
    (hne : 3/w < vecNorm (v + s)) (hu : vecNorm (u - v) ≤ 3/w^3) :
    2/w ≤ vecNorm (u + s) := by
  have hw' : 0 < w := by linarith
  have hsmall : 3/w^3 ≤ 1/w := by
    field_simp
    nlinarith
  have h := (abs_le.mp (abs_vecNorm_sub_le (u + s) (v + s))).1
  rw [add_sub_add_right_eq_sub] at h
  linarith only [h,hne,hu,hsmall,show 3/w = 1/w + 2/w by ring]

/-- Outside the exceptional direction cap the antipodal cutoff is one,
including when the box touches the modified non-full region. -/
theorem gpWeight_one_of_full (K : Cells .d2 L R w) (hs : SpinScales .d2 L R w ς ζ η kc)
    (hi : I.Nonempty) (hf : p.full R η (K.large z)) (i : SpinGrid.Index w)
    (hne : 3/w < vecNorm (reference K η p z + SpinGrid.dir w i))
    (hx : x ∈ farBox K I ζ z) :
    gpWeight w (blochVec (SpinGrid.spin w i))
      (collarTexDir I (kernel ς kc I) p (SpinGrid.spin w i)) x = 1 := by
  have hw : 0 < w := by linarith [hs.hw]
  rw [SpinGrid.spin_dir hw i]
  apply gpWeight_eq_one_of_ge
  rw [mul_comm,← div_le_iff₀ hw]
  exact two_div_le_of_near hs.hw hne (near_reference K hs hi hf (SpinGrid.spin w i) hx)

/-- This is the regular-bond hypothesis of the regular cell estimate. -/
theorem regularBond_of_not_touches (K : Cells .d2 L R w)
    (hs : SpinScales .d2 L R w ς ζ η kc) (hi : I.Nonempty)
    (hf : p.full R η (K.large z)) (i : SpinGrid.Index w)
    (hne : 3/w < vecNorm (reference K η p z + SpinGrid.dir w i))
    (hn : ¬ Touches K N z) :
    ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d2.toNat,
      Side.regularBond R w N (blochVec (SpinGrid.spin w i))
        (collarTexDir I (kernel ς kc I) p (SpinGrid.spin w i)) x (x + Pi.single a 1) := by
  intro x hx a
  obtain ⟨hxg,hyg⟩ := gWeight_pair_of_not_touches K (zero_lt_one.trans_le hs.hR) hn
    (Finset.mem_inter.mp hx).1 (torusMaxDist_add_single_le_one x a)
  exact ⟨hxg,hyg,gpWeight_one_of_full K hs hi hf i hne hx⟩

/-- Uniform in the sea spin, with the actual modified non-full region
of the spatial price. The first conclusion does not require separation
from this region. -/
theorem exists_reference_regularBond (K : Cells .d2 L R w)
    (hs : SpinScales .d2 L R w ς ζ η kc) (hi : I.Nonempty)
    (q : ℕ) (H : Region .d2 L) (p : Pair .d2 L) :
    ∃ v : Sites .d2 L → Fin 3 → ℝ, ∀ i : SpinGrid.Index w, ∀ z ∈ activeBoxes K I,
      p.full R η (K.large z) → 3/w < vecNorm (v z + SpinGrid.dir w i) →
      (∀ x ∈ farBox K I ζ z,
        gpWeight w (blochVec (SpinGrid.spin w i))
          (collarTexDir I (kernel ς kc I) p (SpinGrid.spin w i)) x = 1) ∧
      (¬ Touches K (collarRegion K η q I H p) z →
        ∀ x ∈ farBox K I ζ z, ∀ a : Fin Dim.d2.toNat,
          Side.regularBond R w (collarRegion K η q I H p) (blochVec (SpinGrid.spin w i))
            (collarTexDir I (kernel ς kc I) p (SpinGrid.spin w i)) x (x + Pi.single a 1)) := by
  refine ⟨reference K η p,fun i z _ hf hne => ?_⟩
  exact ⟨fun _ hx => gpWeight_one_of_full K hs hi hf i hne hx,
    fun hn => regularBond_of_not_touches K hs hi hf i hne hn⟩

/-- Every active cell owned by a hot cube is counted by the hot layer,
and the entire small box lies in the hot region on the aligned grid. -/
theorem nearHot_and_subset_of_hot_corner {d : Dim} {I H : Region d L} {z : Sites d L}
    (K : Cells d L R w) (hk : K.k ∣ q) (ho : K.offset = 0) (hd : q ∣ L)
    (hz : z ∈ activeBoxes K I) (hh : Whitney.cornerOf q z ∈ H) :
    z ∈ nearHotCells K q I H ∧ K.box z ⊆ hotRegion q H := by
  have hz' : z ∈ K.origins := (Finset.mem_filter.mp hz).1
  have hz0 : z ∈ corners d L K.k := by simpa [Cells.origins,ho] using hz'
  have hbox : K.box z ⊆ hotRegion q H := fun x hx =>
    Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q z,hh,
      Whitney.cube_sub_cube_cornerOf K.pos hk hd hz0 hx⟩
  obtain ⟨_,x,hx,_⟩ := Finset.mem_filter.mp hz
  refine ⟨Finset.mem_filter.mpr ⟨hz,x,Finset.mem_inter.mpr ⟨hx,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hbox hx,?_⟩⟩⟩,hbox⟩
  rw [torusMaxDist_self',Nat.cast_zero]
  linarith [K.size.2,Nat.cast_nonneg (α := ℝ) K.k]

end SquareTJ.Collar2D.ExceptionMap
