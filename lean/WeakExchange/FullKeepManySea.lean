-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.HotRegular
public import WeakExchange.Types
import Mathlib

/-! # Sea and exchange charges on non-full many-body cells -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l : ℕ} [NeZero L] {R w A ρ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x z : Sites d L}

/-- Partition, scale and surface assumptions used for the non-full boxes. -/
structure Geometry (K : Cells d L R w) (I : Region d L) (P : Finset (Region d L))
    (q l : ℕ) (A : ℝ) : Prop where
  hR : 2 ≤ R
  hw : 4 ≤ w
  hl : 1 ≤ l
  h2q : 2*q < L
  hwq : (4*w+3)*R ≤ q
  hlR : (2*(l:ℝ)+4)/R ≤ 1
  hl_ex : (4*d.toReal/(l:ℝ)) * (w/4)^d.toNat ≤ w^(d.toNat-2)
  planes_le : ∀ t : Sites d L, ∀ j : Fin d.toNat, ((planes d I (cube q t) j).card:ℝ) ≤ A
  cover : ∀ x ∈ Iᶜ, ∃ D ∈ P, x ∈ D
  diam : ∀ D ∈ P, ∀ a ∈ D, ∀ b ∈ D, torusMaxDist a b ≤ 2*l+2

lemma Geometry.h2k (g : Geometry K I P q l A) : 2*K.k ≤ L := by
  have hr : 0 < R := by linarith only [g.hR]
  have h : (K.k:ℝ) ≤ q := K.size.2.trans <| le_trans
    (by nlinarith only [hr,g.hw] : w*R/4 ≤ (4*w+3)*R) g.hwq
  have hk := Nat.cast_le.mp h
  exact (Nat.mul_le_mul_left 2 hk).trans g.h2q.le

lemma Geometry.A_nonneg (g : Geometry K I P q l A) : 0 ≤ A :=
  (Nat.cast_nonneg _).trans (g.planes_le 0 ⟨0, by cases d <;> decide⟩)

def spatial (K : Cells d L R w) (l : ℕ) (ρ : ℝ) (u : Spinor) (I N : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (P : Finset (Region d L)) (z : Sites d L) :=
  cellSeaExcess K 0 ρ I (seaWeightOne R w (blochVec u) I N n)
    (turnedDirOne R w u I n) z + cellExchangeExcess K l I (antiferroCells R w I N P) z

def point (R w : ℝ) (l : ℕ) (ρ : ℝ) (u : Spinor) (I N : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (P : Finset (Region d L)) (x : Sites d L) :=
  -exchangeDensity d.toNat * (seaWeightOne R w (blochVec u) I N n x)^2 +
    ρ * (∑ a : Fin d.toNat, sideBond R w u I N n x (x + Pi.single a 1)) +
    (if x ∈ (antiferroCells R w I N P).biUnion id then 4*d.toReal/(l:ℝ)
      else exchangeDensity d.toNat)

lemma spatial_eq (K : Cells d L R w) (l : ℕ) (ρ : ℝ) (u : Spinor) (I N : Region d L)
    (n : Sites d L → Fin 3 → ℝ) (P : Finset (Region d L)) (z : Sites d L) :
    spatial K l ρ u I N n P z =
      (∑ x ∈ K.box z ∩ Iᶜ, point R w l ρ u I N n P x) / R^d.toNat := by
  let E := K.box z ∩ Iᶜ
  let T := (antiferroCells R w I N P).biUnion id
  have hex : cellExchangeExcess K l I (antiferroCells R w I N P) z =
      (∑ x ∈ E, if x ∈ T then 4*d.toReal/(l:ℝ) else exchangeDensity d.toNat) / R^d.toNat := by
    change exchangeDensity d.toNat * vol d R (E \ T) +
      (4*d.toReal/(l:ℝ)) * vol d R (E ∩ T) = _
    rw [← Finset.sum_inter_add_sum_sdiff E T]
    have hh : (∑ x ∈ E \ T, if x ∈ T then 4*d.toReal/(l:ℝ) else exchangeDensity d.toNat) =
        ∑ _ ∈ E \ T, exchangeDensity d.toNat :=
      Finset.sum_congr rfl fun _ hx => ite_eq_right (Finset.mem_sdiff.mp hx).2
    have hj : (∑ x ∈ E ∩ T, if x ∈ T then 4*d.toReal/(l:ℝ) else exchangeDensity d.toNat) =
        ∑ _ ∈ E ∩ T, 4*d.toReal/(l:ℝ) :=
      Finset.sum_congr rfl fun _ hx => ite_eq_left (Finset.mem_inter.mp hx).2
    rw [hh,hj,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    unfold vol
    ring
  unfold spatial point
  rw [hex, Finset.sum_add_distrib (s := K.box z ∩ Iᶜ), add_div]
  unfold cellSeaExcess
  simp only [add_zero]
  rfl

/-- The sea at zero gradient coefficient is cancelled by the exchange
term. On a selected antiferromagnetic cell the sea weight vanishes. -/
lemma point_zero_nonneg (hr : 0 < R) (l : ℕ) (u : Spinor)
    (I N : Region d L) (n : Sites d L → Fin 3 → ℝ) (P : Finset (Region d L))
    (x : Sites d L) : 0 ≤ point R w l 0 u I N n P x := by
  unfold point
  rw [zero_mul,add_zero]
  split
  · next h =>
    obtain ⟨D,hD,hx⟩ := Finset.mem_biUnion.mp h
    have ht : x ∈ thicken d 2 D := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x, hx, by simp [torusMaxDist_self']⟩
    obtain ⟨hxN,hxI⟩ := Finset.mem_inter.mp ((Finset.mem_filter.mp hD).2.2 ht)
    have hdist := (Finset.mem_filter.mp hxI).2.2
    rw [seaWeightOne,ite_eq_left (by linarith only [hdist]),gWeight_eq_zero_of_mem hr hxN]
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add]
    have := Sec1.dim_toReal_pos d
    positivity
  · have hh := seaWeightOne_mem_Icc R w (blochVec u) I N n x
    have h := mul_le_of_le_one_right (Sec1.exchangeDensity_pos d).le
      (pow_le_one₀ hh.1 hh.2 (n := 2))
    linarith only [h]

/-- Complete the exterior cover by interior singletons. None of these
singletons can be selected by the antiferromagnetic cutoff. -/
lemma complete_cover (g : Geometry K I P q l A) (N : Region d L) :
    ∃ P' : Finset (Region d L), (∀ x : Sites d L, ∃ D ∈ P', x ∈ D) ∧
      (∀ D ∈ P', ∀ a ∈ D, ∀ b ∈ D, torusMaxDist a b ≤ 2*l+2) ∧
      antiferroCells R w I N P' = antiferroCells R w I N P := by
  refine ⟨P ∪ I.image (fun x => ({x} : Region d L)),?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ I
    · exact ⟨{x},Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx),Finset.mem_singleton_self _⟩
    obtain ⟨D,hD,hxD⟩ := g.cover x (Finset.mem_compl.mpr hx)
    exact ⟨D,Finset.mem_union_left _ hD,hxD⟩
  · intro D hD a ha b hb
    rcases Finset.mem_union.mp hD with h|h
    · exact g.diam D h a ha b hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb,torusMaxDist_self']
    exact Nat.zero_le _
  · ext D
    simp only [antiferroCells,Finset.mem_filter,Finset.mem_union]
    refine ⟨fun ⟨h,hsel⟩ => ⟨?_,hsel⟩,fun ⟨h,hsel⟩ => ⟨Or.inl h,hsel⟩⟩
    refine h.resolve_right fun h' => ?_
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h'
    exact Finset.mem_compl.mp (hsel.1 (Finset.mem_singleton_self t)) ht

/-- Extend the cap of the non-full box estimate from 27 to 64, as required
by the actual many-body sea coefficient. -/
theorem spatial_le (g : Geometry K I P q l A) (hu : sq2 u = 1)
    (hn : ∀ t, vecNormSq (n t) = 1) (hρ : 0 ≤ ρ) (h64 : ρ ≤ 64)
    (hsub : K.box z ⊆ N) :
    spatial K l ρ u I N n P z ≤ 3 * nonFullSeaExConst d * (1+A) * w^(d.toNat-1) := by
  have hr : 0 < R := by linarith only [g.hR]
  have hw : 0 < w := by linarith only [g.hw]
  obtain ⟨P',hcover,hdiam,hsel⟩ := complete_cover g N
  have hb' : spatial K l (ρ/3) u I N n P' z ≤ nonFullSeaExConst d * (1+A) * w^(d.toNat-1) :=
    nonFullBox_sea_add_exchange_le g.hl (by have := g.h2q; omega) g.h2q g.hR g.hw g.hlR
      g.hl_ex le_rfl zero_le_one (by rw [zero_mul]; positivity)
      (by positivity) (by linarith only [h64]) g.hwq K g.h2k hu g.planes_le hn hcover hdiam hsub
  have hb : spatial K l (ρ/3) u I N n P z ≤ nonFullSeaExConst d * (1+A) * w^(d.toNat-1) := by
    unfold spatial at hb' ⊢
    rwa [hsel] at hb'
  suffices spatial K l ρ u I N n P z ≤ 3 * spatial K l (ρ/3) u I N n P z by
    linarith only [this,hb]
  rw [spatial_eq,spatial_eq,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have h := point_zero_nonneg (w := w) hr l u I N n P x
  unfold point at h ⊢
  linarith only [h]

end WeakExchange.FullKeepMany
