-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointTurn
import Mathlib

/-! # The two measured collars with the common direction and free-spin state -/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (sum_insert_flip)
open HubbardDoping.Body (amp)
open HubbardDoping.Spin (ip Cfg)
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory Whitney Reading
local instance instDecidableEqSitesJBands {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

variable {d : Dim} {L : ℕ} [NeZero L]
variable {R w ς τ : ℝ} {kc : ℕ} {I J W : Region d L}
    {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

/-- Geometric parameters, pole spinor and the non-full region on each
exterior. The cutoffs, turns and free cells are computed below. -/
structure CollarData (R w ς : ℝ) (kc : ℕ) (s : Side I τ P ι κ) (r : Side J τ P' ι' κ') where
  hR : 1 ≤ R
  hw : 1 ≤ w
  hς : 0 < ς
  small : ς < 1
  divides : 2^kc ∣ L
  gap : Wide R (2*w) I J
  u : Spinor
  hu : sq2 u = 1
  N : ReadSpace I τ P ι → Region d L
  N' : ReadSpace J τ P' ι' → Region d L
  hN : ∀ z, MeasurableSet {ω | z ∈ N ω}
  hN' : ∀ z, MeasurableSet {ω | z ∈ N' ω}

variable {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

namespace CollarData
variable (C : CollarData R w ς kc s r)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

abbrev left := s.withCutoffs R w ς kc C.u C.N C.hN
abbrev right := r.withCutoffs R w ς kc C.u C.N' C.hN'

def region (ω : ReadPair I J τ P P' ι ι') :=
  freeBand R w I (C.N ω.1) P ∪ freeBand R w J (C.N' ω.2) P'

lemma mRegion (z : Sites d L) : MeasurableSet {ω | z ∈ C.region ω} := by
  simp only [region,Finset.mem_union]
  exact (measurable_fst (freeBand_meas C.hN R w I P z)).union
    (measurable_snd (freeBand_meas C.hN' R w J P' z))

def joined (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) : Spinor :=
  if depth R I x ≤ 4*w+2 then s.turned R w ς kc C.u ω.1 x else r.turned R w ς kc C.u ω.2 x

lemma joined_unit (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) :
    sq2 (C.joined ω x) = 1 := by
  unfold joined
  split
  · exact s.turned_unit R w C.hς kc C.hu ω.1 x
  · exact r.turned_unit R w C.hς kc C.hu ω.2 x

lemma mJoined (x : Sites d L) : Measurable fun ω => C.joined ω x := by
  by_cases h : depth R I x ≤ 4*w+2
  · simp only [joined,ite_eq_left h]
    exact (s.mTurned R w ς kc C.u x).comp measurable_fst
  · simp only [joined,ite_eq_right h]
    exact (r.mTurned R w ς kc C.u x).comp measurable_snd

def profile : SeaProfile R w ς kc C.left C.right Unit where
  hR := C.hR
  hw := C.hw
  hς := C.hς
  small := C.small
  divides := C.divides
  wide := fun z => by linarith [C.gap z,C.hw]
  spin := C.joined
  norm := fun ω x _ => C.joined_unit ω x
  first := by
    intro ω x _ hx
    rw [joined,ite_eq_left (by linarith [C.hw]),Side.turned,ite_eq_left hx.le]
    rfl
  second := by
    intro ω x _ hx
    rw [joined,ite_eq_right (by linarith [C.gap x,C.hw]),Side.turned,ite_eq_left hx.le]
    rfl
  mSpin := fun x i => (measurable_pi_apply i).comp (C.mJoined x)
  free := C.region
  subset := by
    intro ω x hx
    rcases Finset.mem_union.mp hx with hi|hj
    · exact (freeBand_away s.nonempty C.gap C.hw C.hR hi).1
    · exact mem_layer.mpr (mem_layer.mp (freeBand_away r.nonempty C.gap.symm C.hw C.hR hj).1).symm
  away := by
    intro ω z hz
    rcases Finset.mem_union.mp hz with hi|hj
    · exact .inl (freeBand_away s.nonempty C.gap C.hw C.hR hi).2
    · exact .inr (freeBand_away r.nonempty C.gap.symm C.hw C.hR hj).2
  mFree := C.mRegion
  state := fun ω => freeSpin (C.region ω)
  unit := fun _ => freeSpin_unit _
  mState := freeSpin_meas C.mRegion

lemma free_lower {l : ℕ} (hl : 1 ≤ l) (hL : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (ω : ReadPair I J τ P P' ι ι') :
    freeRate d l * (C.profile.free ω).card ≤
      freeRegionSinglets (C.profile.free ω) (C.profile.free ω) (C.profile.state ω) :=
  freeBands_lower hl hL s.nonempty r.nonempty C.gap hb hb' s.disjoint r.disjoint (C.N ω.1) (C.N' ω.2)

lemma direction_eq (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) :
    C.profile.direction ω x =
      GluePrice.turnedDirTwo R w C.u I (s.dir ς kc ω.1) J (r.dir ς kc ω.2) x := by
  change blochVec (C.joined ω x) = _
  unfold joined GluePrice.turnedDirTwo
  rw [depth_eq s.nonempty]
  split
  · exact s.turned_dir R (by linarith [C.hw]) C.hς kc C.hu ω.1 x
  · exact r.turned_dir R (by linarith [C.hw]) C.hς kc C.hu ω.2 x

lemma mask_eq (ω : ReadPair I J τ P P' ι ι') (x : Sites d L) :
    C.profile.mask ω x = GluePrice.seaWeightTwo R w (blochVec C.u)
      I (C.N ω.1) (s.dir ς kc ω.1) J (C.N' ω.2) (r.dir ς kc ω.2) x :=
  seaWeightTwo_eq s.nonempty r.nonempty R w _ _ _ _ _ x

end CollarData
end WeakExchange.JointState
