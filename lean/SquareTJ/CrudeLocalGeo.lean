-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeLocalDefs
public import SquareTJ.Crude55Cut
import Mathlib

/-!
# Locality of the bonds, the distances and the kernels (`SquareTJ.CrudeLocalGeo`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeLocal

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55 SquareTJ.SurfaceTexture
open HubbardCoexistence HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

lemma AgreeNear.symm {r : ℝ} {Y I I' : Region .d2 L} (h : AgreeNear r Y I I') :
    AgreeNear r Y I' I := fun y hy z hz => (h y hy z hz).symm

section General
variable {d : Dim}

/-- Agreement in a ball. -/
def BallAgree (r : ℝ) (x : Sites d L) (I I' : Region d L) : Prop :=
  ∀ z : Sites d L, (torusMaxDist z x : ℝ) ≤ r → (z ∈ I ↔ z ∈ I')

lemma BallAgree.symm {r : ℝ} {x : Sites d L} {I I' : Region d L} (h : BallAgree r x I I') :
    BallAgree r x I' I := fun z hz => (h z hz).symm

lemma BallAgree.compl {r : ℝ} {x : Sites d L} {I I' : Region d L} (h : BallAgree r x I I') :
    BallAgree r x Iᶜ I'ᶜ := fun z hz => by
  rw [Finset.mem_compl, Finset.mem_compl, h z hz]

lemma dist_le_of_agree {r : ℝ} {x : Sites d L} {I I' : Region d L} (h : BallAgree r x I I')
    (hI : I.Nonempty) (hr : (Whitney.torusDist I x : ℝ) ≤ r) :
    I'.Nonempty ∧ Whitney.torusDist I' x ≤ Whitney.torusDist I x := by
  obtain ⟨z, hz, hd⟩ := Whitney.exists_mem_torusDist hI x
  have hz' : z ∈ I' := (h z (by rw [Whitney.torusMaxDist_comm, ← hd]; exact hr)).mp hz
  exact ⟨⟨z, hz'⟩, by rw [hd]; exact Whitney.torusDist_le_of_mem hz'⟩

lemma dist_eq_of_agree {r : ℝ} {x : Sites d L} {I I' : Region d L} (h : BallAgree r x I I')
    (hI : I.Nonempty) (hr : (Whitney.torusDist I x : ℝ) ≤ r) :
    I'.Nonempty ∧ Whitney.torusDist I' x = Whitney.torusDist I x := by
  obtain ⟨h1, h2⟩ := dist_le_of_agree h hI hr
  have h3 := dist_le_of_agree h.symm h1 (le_trans (by exact_mod_cast h2) hr)
  exact ⟨h1, le_antisymm h2 h3.2⟩

/-- Two sites of one dyadic cube. -/
lemma dist_in_cube {k : ℕ} (hL : 2 ^ k ∣ L) {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)}
    (hW : W ∈ Whitney.dyadicGrid d L k u) {x y : Sites d L} (hx : x ∈ W) (hy : y ∈ W) :
    torusMaxDist x y < 2 ^ k := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hW
  exact Whitney.torusMaxDist_lt_of_mem_cube (by positivity)
    (Nat.le_of_dvd (NeZero.pos L) hL) hx hy

/-- The admissible cubes at a site depend on the exterior only near the site. -/
lemma admissible_local {ς : ℝ} (hς : 0 < ς) {kc : ℕ} (hL : 2 ^ kc ∣ L) {E E' : Region d L}
    {x : Sites d L} {r : ℝ} (hr : ((2 ^ kc : ℕ) : ℝ) / ς + ((2 ^ kc : ℕ) : ℝ) ≤ r)
    (h : BallAgree r x E E') {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)} (hx : x ∈ W)
    (hW : W ∈ Whitney.admissibleCubes d L ς kc E u) :
    W ∈ Whitney.admissibleCubes d L ς kc E' u := by
  rw [Whitney.mem_admissibleCubes_iff] at hW ⊢
  obtain ⟨k, hk, hg, hsub, had⟩ := hW
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ kc := Nat.pow_le_pow_right (by norm_num) hk
  have hpow' : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := by exact_mod_cast hpow
  have hLk : 2 ^ k ∣ L := (Nat.pow_dvd_pow 2 hk).trans hL
  have h0 : 0 ≤ ((2 ^ kc : ℕ) : ℝ) / ς := by positivity
  have hd : ∀ w ∈ W, (torusMaxDist w x : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := fun w hw => by
    have h1 := (dist_in_cube hLk hg hw hx).le.trans hpow
    exact_mod_cast h1
  refine ⟨k, hk, hg, fun w hw => (h w (by linarith [hd w hw])).mp (hsub hw), ?_⟩
  rcases had with h1 | h1
  · exact Or.inl h1
  · refine Or.inr fun w hw z hz => ?_
    by_cases hzr : (torusMaxDist z x : ℝ) ≤ r
    · exact h1 w hw z ((h.compl z hzr).mpr hz)
    · have h2 : (torusMaxDist z x : ℝ) ≤ torusMaxDist z w + torusMaxDist w x := by
        exact_mod_cast Whitney.torusMaxDist_triangle z w x
      have h3 := hd w hw
      have h4 : ((2 ^ kc : ℕ) : ℝ) / ς ≤ (torusMaxDist w z : ℝ) := by
        rw [Whitney.torusMaxDist_comm w z]
        linarith [not_le.mp hzr]
      calc ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ kc : ℕ) : ℝ) := hpow'
        _ = ς * (((2 ^ kc : ℕ) : ℝ) / ς) := by field_simp
        _ ≤ ς * (torusMaxDist w z : ℝ) := mul_le_mul_of_nonneg_left h4 hς.le

lemma whitneyCubes_local {ς : ℝ} (hς : 0 < ς) {kc : ℕ} (hL : 2 ^ kc ∣ L) {E E' : Region d L}
    {x : Sites d L} {r : ℝ} (hr : ((2 ^ kc : ℕ) : ℝ) / ς + ((2 ^ kc : ℕ) : ℝ) ≤ r)
    (h : BallAgree r x E E') {u : Fin d.toNat → ℤ} {W : Finset (Sites d L)} (hx : x ∈ W)
    (hW : W ∈ Whitney.whitneyCubes d L ς kc E u) :
    W ∈ Whitney.whitneyCubes d L ς kc E' u := by
  have h1 := admissible_local hς hL hr h hx (Whitney.whitneyCubes_mem_admissible hW)
  have h2 : ∀ W' ∈ Whitney.admissibleCubes d L ς kc E' u, W ⊆ W' → W = W' :=
    fun W' hW' hsub => Whitney.whitneyCubes_maximal hW
      (admissible_local hς hL hr h.symm (hsub hx) hW') hsub
  unfold Whitney.whitneyCubes
  generalize Whitney.admissibleCubes d L ς kc E' u = A at h1 h2
  exact Finset.mem_filter.mpr ⟨h1, h2⟩

/-- The Whitney kernel at a site depends on the exterior only near the site. -/
lemma kernel_local {ς : ℝ} (hς : 0 < ς) {kc : ℕ} (hL : 2 ^ kc ∣ L) {E E' : Region d L}
    {x : Sites d L} {r : ℝ} (hr : ((2 ^ kc : ℕ) : ℝ) / ς + ((2 ^ kc : ℕ) : ℝ) ≤ r)
    (h : BallAgree r x E E') (z : Sites d L) :
    Whitney.whitneyKernel d L ς kc E x z = Whitney.whitneyKernel d L ς kc E' x z := by
  have hu : ∀ u : Fin d.toNat → ℤ, Whitney.projKernel d L ς kc E u x z =
      Whitney.projKernel d L ς kc E' u x z := by
    intro u
    have h1 : ∀ W ∈ Whitney.whitneyCubes d L ς kc E u, x ∈ W →
        W ∈ Whitney.whitneyCubes d L ς kc E' u := fun W hW hx =>
      whitneyCubes_local hς hL hr h hx hW
    have h2 : ∀ W ∈ Whitney.whitneyCubes d L ς kc E' u, x ∈ W →
        W ∈ Whitney.whitneyCubes d L ς kc E u := fun W hW hx =>
      whitneyCubes_local hς hL hr h.symm hx hW
    unfold Whitney.projKernel
    generalize Whitney.whitneyCubes d L ς kc E u = A at h1 h2
    generalize Whitney.whitneyCubes d L ς kc E' u = B at h1 h2
    refine Finset.sum_congr_of_eq_on_inter (fun W hW hW' => ?_) (fun W hW hW' => ?_)
      fun _ _ _ => rfl
    · exact ite_eq_right fun hx => hW' (h1 W hW hx.1)
    · exact ite_eq_right fun hx => hW' (h2 W hW hx.1)
  unfold Whitney.whitneyKernel
  rw [Finset.sum_congr rfl fun u _ => hu u]

lemma kernel_support {ς : ℝ} {kc : ℕ} (hL : 2 ^ kc ∣ L) {E : Region d L} {x z : Sites d L}
    (h : Whitney.whitneyKernel d L ς kc E x z ≠ 0) : torusMaxDist z x ≤ 2 ^ kc := by
  unfold Whitney.whitneyKernel Whitney.projKernel at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨W, hW, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hxz : x ∈ W ∧ z ∈ W := by
    by_contra hcon
    exact hne (ite_eq_right hcon)
  obtain ⟨k, hk, hg, _⟩ := Whitney.whitneyCubes_mem_dyadicGrid hW
  exact (dist_in_cube ((Nat.pow_dvd_pow 2 hk).trans hL) hg hxz.2 hxz.1).le.trans
    (Nat.pow_le_pow_right (by norm_num) hk)

end General

/-- The window weights at a site depend on the exterior only near the site. -/
lemma weight_local {E E' : Region .d2 L} {b b' : Sites .d2 L → ℝ} {x : Sites .d2 L}
    (hb : b x = b' x) (h0 : 0 < b x) (h : BallAgree (b x) x E E') (z : Sites .d2 L) :
    wideWeight E b x z = wideWeight E' b' x z := by
  have hraw : ∀ w : Sites .d2 L, ¬ (torusMaxDist w x : ℝ) ≤ b x →
      radialProfile ((torusMaxDist w x : ℝ) / b x) = 0 := fun w hw =>
    radialProfile_eq_zero ((one_le_div h0).mpr (not_le.mp hw).le)
  have hsum : ∑ w ∈ E, radialProfile ((torusMaxDist w x : ℝ) / b x) =
      ∑ w ∈ E', radialProfile ((torusMaxDist w x : ℝ) / b x) := by
    have h1 : ∀ F : Region .d2 L, ∑ w ∈ F, radialProfile ((torusMaxDist w x : ℝ) / b x) =
        ∑ w : Sites .d2 L, if w ∈ F then radialProfile ((torusMaxDist w x : ℝ) / b x) else 0 :=
      fun F => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, h1]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : (torusMaxDist w x : ℝ) ≤ b x
    · simp only [h w hw]
    · rw [hraw w hw, ite_self, ite_self]
  unfold wideWeight
  dsimp only
  rw [← hb, hsum]
  by_cases hz : (torusMaxDist z x : ℝ) ≤ b x
  · simp only [h z hz]
  · rw [hraw z hz, zero_div, ite_self, ite_self]

lemma weight_support {E : Region .d2 L} {b : Sites .d2 L → ℝ} {x z : Sites .d2 L}
    (h0 : 0 < b x) (h : wideWeight E b x z ≠ 0) : (torusMaxDist z x : ℝ) ≤ b x := by
  by_contra hcon
  refine h ?_
  unfold wideWeight
  dsimp only
  split_ifs
  · rw [radialProfile_eq_zero ((one_le_div h0).mpr (not_le.mp hcon).le), zero_div]
  · rfl

/-! ### Bonds and layers -/

lemma layer_local {r m : ℝ} {Y I I' : Region .d2 L} (h : AgreeNear r Y I I') (hm : m ≤ r) :
    Crude.crudeLayer .d2 I Y m = Crude.crudeLayer .d2 I' Y m := by
  have h1 : ∀ J J' : Region .d2 L, AgreeNear r Y J J' →
      Crude.crudeLayer .d2 J Y m ⊆ Crude.crudeLayer .d2 J' Y m := by
    intro J J' hJ x hx
    obtain ⟨hxY, hlo, hhi⟩ := Crude.mem_crudeLayer_iff.mp hx
    have hne := (Crude.one_le_torusDist_iff.mp hlo).1
    have h2 := (dist_eq_of_agree (hJ x hxY) hne (hhi.trans hm)).2
    exact Crude.mem_crudeLayer_iff.mpr ⟨hxY, by rw [h2]; exact hlo, by rw [h2]; exact hhi⟩
  exact Finset.Subset.antisymm (h1 _ _ h) (h1 _ _ h.symm)

lemma nearBonds_local {r m : ℝ} {Y I I' : Region .d2 L} (h : AgreeNear r Y I I') (hm : m ≤ r)
    (hr : 1 ≤ r) :
    Crude.nearSurfaceBonds .d2 L I Y m = Crude.nearSurfaceBonds .d2 L I' Y m := by
  unfold Crude.nearSurfaceBonds
  rw [layer_local h hm]
  ext e
  simp only [Finset.mem_filter, bonds, Finset.mem_product]
  have h1 : e.1 ∈ Crude.crudeLayer .d2 I' Y m → (torusGraph Dim.d2.toNat L).Adj e.1 e.2 →
      ((e.1 ∈ Iᶜ ↔ e.1 ∈ I'ᶜ) ∧ (e.2 ∈ Iᶜ ↔ e.2 ∈ I'ᶜ)) := by
    intro h2 hadj
    have hY := (Crude.mem_crudeLayer_iff.mp h2).1
    refine ⟨BallAgree.compl (h e.1 hY) e.1 ?_, BallAgree.compl (h e.1 hY) e.2 ?_⟩
    · rw [torusMaxDist_self_eq]
      push_cast
      linarith
    · rw [Whitney.torusMaxDist_of_adj hadj.symm]
      push_cast
      linarith
  constructor
  · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    obtain ⟨h7, h8⟩ := h1 h6 h5
    exact ⟨⟨⟨h7.mp h3, h8.mp h4⟩, h5⟩, h6⟩
  · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    obtain ⟨h7, h8⟩ := h1 h6 h5
    exact ⟨⟨⟨h7.mpr h3, h8.mpr h4⟩, h5⟩, h6⟩

lemma boundary_local {r : ℝ} {Y I I' : Region .d2 L} (h : AgreeNear r Y I I') (hr : 1 ≤ r) :
    Crude.boundaryBondsIn .d2 L I Y = Crude.boundaryBondsIn .d2 L I' Y := by
  unfold Crude.boundaryBondsIn WeakExchange.boundary
  ext e
  simp only [Finset.mem_filter, Finset.mem_product]
  have h1 : e.2 ∈ Y → (torusGraph Dim.d2.toNat L).Adj e.1 e.2 →
      ((e.1 ∈ I ↔ e.1 ∈ I') ∧ (e.2 ∈ Iᶜ ↔ e.2 ∈ I'ᶜ)) := by
    intro hY hadj
    refine ⟨h e.2 hY e.1 ?_, BallAgree.compl (h e.2 hY) e.2 ?_⟩
    · rw [Whitney.torusMaxDist_of_adj hadj]
      push_cast
      linarith
    · rw [torusMaxDist_self_eq]
      push_cast
      linarith
  constructor
  · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    obtain ⟨h7, h8⟩ := h1 h6 h5
    exact ⟨⟨⟨h7.mp h3, h8.mp h4⟩, h5⟩, h6⟩
  · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
    obtain ⟨h7, h8⟩ := h1 h6 h5
    exact ⟨⟨⟨h7.mpr h3, h8.mpr h4⟩, h5⟩, h6⟩

lemma ball_of_near {r s : ℝ} {Y I I' : Region .d2 L} (h : AgreeNear r Y I I') {y x : Sites .d2 L}
    (hy : y ∈ Y) (hx : (torusMaxDist x y : ℝ) ≤ s) {t : ℝ} (ht : t + s ≤ r) :
    BallAgree t x I I' := by
  intro z hz
  refine h y hy z ?_
  have h1 : (torusMaxDist z y : ℝ) ≤ torusMaxDist z x + torusMaxDist x y := by
    exact_mod_cast Whitney.torusMaxDist_triangle z x y
  linarith

end SquareTJ.CrudeLocal
