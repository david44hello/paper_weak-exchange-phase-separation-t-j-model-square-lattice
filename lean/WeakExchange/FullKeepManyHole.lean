-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FullKeepManyShell
import Mathlib

/-! # The kept holes on E-bad and E-empty boxes -/

@[expose] public section
noncomputable section
namespace WeakExchange.FullKeepMany
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

variable {d : Dim} {L q l kc : ℕ} [NeZero L] {R w A ρ ζ ς η μ : ℝ}
  {K : Cells d L R w} {I N : Region d L} {P : Finset (Region d L)}
  {n : Sites d L → Fin 3 → ℝ} {u : Spinor} {x y z : Sites d L} {p : Pair d L}

variable {φ : Sites d L → ℝ}

/-- The scalar inequalities shared by ordinary and hot removal. -/
structure Cutoff (R w : ℝ) (I N : Region d L) (φ : Sites d L → ℝ) : Prop where
  range : ∀ t, φ t ∈ Set.Icc (0:ℝ) 1
  dominated : ∀ t, φ t ≤ keepWeight R w I N t
  step : ∀ a : Fin d.toNat, ∀ t, |R * (φ (t + Pi.single a 1) - φ t)| ≤ hotKeepLipConst

theorem ordinary_cutoff (hr : 0 < R) (hw : 2 ≤ w) (I N : Region d L) :
    Cutoff R w I N (keepWeight R w I N) := by
  refine ⟨keepWeight_mem_Icc R w I N,fun _ => le_rfl,?_⟩
  intro a t
  rw [abs_mul,abs_of_pos hr,abs_sub_comm]
  exact (keepWeight_lipschitz_global hr hw I N (torusMaxDist_add_single_le_one t a)).trans
    (le_add_of_nonneg_right (by positivity))

theorem hot_cutoff (hr : 0 < R) (hw : 2 ≤ w) (K : Cells d L R w) (q : ℕ)
    (I N H : Region d L) :
    Cutoff R w I (hotNonFullRegion K q I N H) (hotKeepWeight K q I N H) := by
  refine ⟨hotKeepWeight_mem_Icc K q I N H,hotKeepWeight_le_keepWeight K q I N H,?_⟩
  intro a t
  rw [abs_mul,abs_of_pos hr,abs_sub_comm]
  exact hotKeepWeight_lipschitz_global hr hw K q I N H (torusMaxDist_add_single_le_one t a)

def factor (ς : ℝ) (kc : ℕ) (I : Region d L) (p : Pair d L) : Kernel d L :=
  let m := Whitney.whitneyS d L ς kc Iᶜ (fun t => blochVec (p.χ t))
  smoothedFactor d ς kc Iᶜ (fun t => textureMatrix textureCutoff (m t)) p.F

/-- The same assumptions on μ and the Whitney grid as in the joint price. -/
structure Scales (d : Dim) (L : ℕ) (R ς ζ μ : ℝ) (kc : ℕ) : Prop where
  hς : 0 < ς
  small : ς ≤ 1
  hζ : 0 < ζ
  narrow : ζ ≤ 1/200
  large : 2/ζ ≤ R
  close : |μ - kappaConst d| ≤ 1
  divides : 2^kc ∣ L
  lower : ς*ζ*R/2 ≤ ((2^kc : ℕ):ℝ)
  upper : ((2^kc : ℕ):ℝ) ≤ ς*ζ*R

omit [NeZero L] in
theorem scales_of_spin (h : SpinScales d L R w ς ζ η kc) (hw : ζ*w ≤ 1/100)
    (hR : 2/ζ ≤ R) (hm : |μ-kappaConst d| ≤ 1) : Scales d L R ς ζ μ kc :=
  ⟨h.hς,h.small.le,h.hζ,by linarith only [hw,mul_le_mul_of_nonneg_left h.hw h.hζ.le],
    hR,hm,h.divides,h.lower,h.upper⟩

theorem hole_le (s : Scales d L R ς ζ μ kc) (hw : 2 ≤ w) (c : Cutoff R w I N φ)
    (K : Cells d L R w) (z : Sites d L) (p : Pair d L) :
    cellHoleExcess K ζ μ I (factor ς kc I p) φ z ≤
      hotSimpleConst d ς ζ 16 * p.localTrace (K.large z ∩ Iᶜ) := by
  have hμ : |μ| ≤ 26 := by
    have h := abs_sub_abs_le_abs_sub μ (kappaConst d)
    rw [abs_of_pos (Sec1.kappaConst_pos d)] at h
    linarith only [s.close,h,kappaConst_le_twenty_five d]
  exact nearHotCell_simple_hole_le (Lϑ := 16) s.divides hw s.hς s.small s.hζ s.narrow s.large
    hμ (by norm_num) textureCutoff_mem_Icc (fun _ hu => textureCutoff_eq_zero hu)
    abs_textureCutoff_sub_le s.lower s.upper K I p z c.range c.step

lemma Cutoff.zero_near (c : Cutoff R w I N φ) (hr : 0 < R) (hx : x ∈ N)
    (hxy : (torusMaxDist x y : ℝ) ≤ R) (hy : 2 ≤ rescaledDist R I y) :
    φ y = 0 := by
  refine le_antisymm ((c.dominated y).trans ?_) (c.range y).1
  have hgy := gWeight_eq_zero_of_near hr hx (x := y) (by rwa [torusMaxDist_comm'])
  rw [GluePrice.keepWeight,hgy,jWeight_of_two_le hy,max_self,mul_zero]

/-- Away from the two shells the surviving holes vanish even at the far
end of each forward edge. This is independent of the matrix factor. -/
theorem hole_off_shell {α : Type*} [Fintype α] (hR : 1 ≤ R) (hζ : 0 < ζ)
    (hsub : K.box z ⊆ N) (hs : ¬ MeetsShell K I z) (c : Cutoff R w I N φ)
    (G : Matrix (Orb d L) α ℂ) (μ : ℝ) : cellHoleExcess K ζ μ I G φ z = 0 := by
  have hr := zero_lt_one.trans_le hR
  have hz (x : Sites d L) (hx : x ∈ K.box z ∩ away d (4*ζ*R) I) :
      φ x = 0 ∧ ∀ a : Fin d.toNat, φ (x + Pi.single a 1) = 0 := by
    obtain ⟨hk,ha⟩ := Finset.mem_inter.mp hx
    have he : x ∉ I := fun h => by
      have hh := (Finset.mem_filter.mp ha).2 x h
      rw [torusMaxDist_self', Nat.cast_zero] at hh
      exact (not_lt_of_ge hh) (by positivity)
    have hx3 := (split_depth hs hk he).1
    refine ⟨c.zero_near hr (hsub hk) (by simp [torusMaxDist_self',hr.le])
      (by linarith only [hx3]), fun a => ?_⟩
    have hxy := (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans hR
    exact c.zero_near hr (hsub hk) hxy (by
      linarith only [hx3,(abs_le.mp (depth_step hr I hxy)).2])
  have hg : smoothedGradEnergy d R (K.box z ∩ away d (4*ζ*R) I)
      (scalarSiteDiag d L φ * G) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun t ht => ?_)
    simp [scalarSiteDiag_mul_apply,(hz t ht).1,(hz t ht).2 a]
  have hm : smoothedMass d (K.box z ∩ away d (4*ζ*R) I) (scalarSiteDiag d L φ * G) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    simp [scalarSiteDiag_mul_apply,(hz t ht).1]
  simp only [cellHoleExcess,hg,hm,mul_zero,sub_zero]

end WeakExchange.FullKeepMany
