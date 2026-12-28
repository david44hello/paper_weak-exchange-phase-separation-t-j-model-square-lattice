-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.RemovalGrid
public import WeakExchange.RemovalSector
import Mathlib

/-! # The Section 14 removal bound on the actual snapped interior -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry


open JointState

lemma floor_quarter_large {q : ℕ} {R : ℝ} (hR : 1 ≤ R) (hq : 8*R ≤ q) :
    R ≤ ((q/4:ℕ):ℝ) := by
  have he : q ≤ 4*(q/4) + 3 := by omega
  have ht := Nat.cast_le (α := ℝ) |>.mpr he
  push_cast at ht
  linarith

/-- Lemma 14.1 on the first snapped surface. The set of sites S can
be arbitrary. The same wave keeps the mixture property. -/
theorem lemma_14_1_snapped (d : Dim) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
      ∀ {q m l : ℕ}, 8*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → ValidCellParams L m l →
      ∀ (D : Region d L), D ⊆ corners d L q →
      ∀ (v : Sites d L) (ω : PartSample d.toNat L m l) (S : Region d L)
        (σ : Fin 2) {κ : Type} [Fintype κ] (f : TJConf (Sites d L) → EuclideanSpace ℂ κ),
      nsq f = 1 → SectorMixture f →
      let I := snappedSurface m l (D.biUnion (cube q)) v ω
      let g := removeHolesEuclidean (stdSign (Sites d L)) σ (thetaS d R S I) f
      nsq g = 1 ∧ SectorMixture g ∧
      SuppOn (fun η => Disjoint (holes η) (I.filter fun x => scaledDist R S x ≤ 3)) g ∧
      surfaceEnergy d R μ I g ≤ surfaceEnergy d R μ I f +
        manyBodyLostConst d M * vol d R (lostSites d R S I) +
          ε * ((unitCubesMeeting d L R S).card:ℝ) := by
  obtain ⟨R₀,h₀,h⟩ := removeHoles_chiS_spec d M hε
  refine ⟨R₀,h₀,?_⟩
  intro L _ R μ hR hμ q m l hq hl hd hp D hD v ω S σ κ _ f hn hf I g
  have hr := h₀.trans hR
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  obtain ⟨b⟩ := snapped_box_decomposition hp (cornerPlaneGrid_hasMinGap hq' hd)
    (by omega : q ≤ 2*q) hl (cornerPlaneGrid_isBoxUnion d hq' hd hD) v ω
  have hh : (1/2:ℝ) ^ (manyBodyWhitneyExp d M) * R ≤ ((q/4:ℕ):ℝ) :=
    le_trans (mul_le_of_le_one_left (by linarith : 0 ≤ R)
      (pow_le_one₀ (by norm_num) (by norm_num))) (floor_quarter_large hr hq)
  obtain ⟨_,hs,_,_,he,_⟩ := h hR hμ S I b hh σ f
  obtain ⟨hgn,_,_,_,hge,_⟩ := removeHolesEuclidean_observables_eq d R μ I σ (thetaS d R S I) f
  refine ⟨hgn.trans hn,hf.remove _ _ _,?_,?_⟩
  · exact (suppOn_comp_linearIsometry (flattenRemovedEuclidean (Sites d L) κ) _ _).mpr hs
  · rw [hn,mul_one,← hge] at he
    rwa [add_assoc]

end WeakExchange
