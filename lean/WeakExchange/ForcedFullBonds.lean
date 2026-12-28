-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ForcedFullLayer
import Mathlib

/-! # Sea bonds under enlargement of the non-full region -/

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

omit [NeZero L] in
/-- Enlarging the non-full region can only shrink the support of g. -/
lemma g_support {M : Region d L} (hr : 0 < R) (hsub : M ⊆ N)
    (hne : gWeight R N x ≠ 0) : gWeight R M x ≠ 0 := by
  by_cases hm : M.Nonempty
  · obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_inf' hm (fun t => torusMaxDist x t)
    have hd : R < (torusMaxDist x v:ℝ) :=
      lt_of_not_ge fun h => hne (gWeight_eq_zero_of_near hr (hsub hv) h)
    have ht : 0 < (torusMaxDist x v:ℝ)/R - 1 := sub_pos.mpr ((one_lt_div hr).mpr hd)
    rw [gWeight,dite_eq_left hm,he,ramp01]
    exact ne_of_gt (lt_min zero_lt_one (lt_max_of_lt_right ht))
  simp [gWeight,hm]

def Bonds (R w : ℝ) (u : Spinor) (I N : Region d L)
    (n : Sites d L → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Iᶜ, ∀ a : Fin d.toNat,
    let y := x + Pi.single a 1
    sideBond R w u I N n x y ≤ edgeCap d ∧
      (Side.regularBond R w N (blochVec u) n x y →
        sideBond R w u I N n x y ≤ edgeCap d / w^2)

theorem bonds_of_subset (s : Side I τ P ι κ) (S : SpinScales d L R w ς ζ η kc)
    (hz : ζ ≤ 1/200) (K : Cells d L R w) (ω : ReadSpace I τ P ι)
    (hsub : s.nonfull K η ω ⊆ N) (hu : sq2 u = 1) :
    Bonds R w u I N (s.dir ς kc ω) := by
  have hr := zero_lt_one.trans_le S.hR
  have hw : 0 < w := by linarith only [S.hw]
  have hζ : 3*ζ + 1/R ≤ w := by
    linarith only [hz,S.hw,(div_le_one hr).mpr S.hR]
  intro x hx a y
  by_cases ht : rescaledDist R I x ≤ 5*w
  · have hf : FieldControl R w I N (s.dir ς kc ω) x a := by
      intro hdepth hg
      exact s.dir_step S K ω hζ (Finset.mem_filter.mpr ⟨hx,ht⟩) a hdepth
        (hg.imp (g_support hr hsub) (g_support hr hsub))
    exact Side.bond_cap_field S.hR S.hw hf hu (s.dir_unit S.hς kc ω)
  have hy : (torusMaxDist x y : ℝ) ≤ R :=
    (Nat.cast_le_one.mpr (torusMaxDist_add_single_le_one x a)).trans S.hR
  have hx' : Far R w I x := by unfold Far; linarith only [ht,S.hw]
  have hy' : Far R w I y := by
    unfold Far
    linarith only [ht,S.hw,(abs_le.mp (depth_step hr I hy)).2]
  rw [hx'.side_zero hy' hw hu (s.dir_unit S.hς kc ω) N]
  exact ⟨(edgeCap_pos d).le,fun _ => div_nonneg (edgeCap_pos d).le (sq_nonneg _)⟩

/-- The spin condition alone. A full cell may touch a non-full neighbor. -/
def Aligned (K : Cells d L R w) (I : Region d L) (z : Sites d L)
    (u : Spinor) (n : Sites d L → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ K.box z ∩ Iᶜ, 4 < rescaledDist R I x → gpWeight w (blochVec u) n x = 1

/-- The reference direction comes from the original measured pair, before forcing.
In particular the cap is the same for every choice of hot cubes. -/
theorem aligned_off_cap (s : Side I τ P ι κ) (S : SpinScales d L R w ς ζ η kc)
    (hz : ζ ≤ 1/200) (K : Cells d L R w) (ω : ReadSpace I τ P ι)
    (hf : (s.pair ω).eFull R η Iᶜ (K.large z)) :
    ∃ v : Fin 3 → ℝ, ∀ i : SpinGrid.Index w, 3/w < vecNorm (v + SpinGrid.dir w i) →
      Aligned K I z (SpinGrid.spin w i) (s.dir ς kc ω) := by
  obtain ⟨v,hv,hspin⟩ := s.full_spin hf
  have hw := S.hw
  have hw0 : 0 < w := by linarith
  have hr := zero_lt_one.trans_le S.hR
  refine ⟨v,fun i hi x hx hd => gpWeight_eq_one_of_ge ?_⟩
  have hxx : (torusMaxDist x x : ℝ)/R ≤ w/16 := by
    rw [torusMaxDist_self',Nat.cast_zero,zero_div]
    positivity
  have hn : vecNorm (s.dir ς kc ω x - v) ≤ 3/w^3 :=
    s.near_direction S hv hspin (near_box hr (by linarith) (Finset.mem_inter.mp hx).1 hxx)
      (by linarith only [hd,hz])
  have hs : 3/w^3 ≤ 1/w := by
    field_simp
    nlinarith
  have hh := (abs_le.mp (abs_vecNorm_sub_le (s.dir ς kc ω x + SpinGrid.dir w i)
    (v + SpinGrid.dir w i))).1
  rw [add_sub_add_right_eq_sub] at hh
  rw [SpinGrid.spin_dir hw0 i,mul_comm,← div_le_iff₀ hw0]
  linarith only [hh,hi,hn,hs,show 3/w = 1/w + 2/w by ring]

end WeakExchange.ForcedFull
