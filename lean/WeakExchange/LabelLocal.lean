-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LabelOccupancy
public import WeakExchange.CrudeSigma
import Mathlib

/-! # Local truncation cost, including at cubes bordering void regions -/

@[expose] public section
noncomputable section
namespace WeakExchange.Outside
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators Matrix ComplexOrder

variable {d : Dim} {L q l N M : ℕ} [NeZero L] [NeZero N]

/-- Every conditional hole lies in a read cell. This weighted identity includes zero labels. -/
lemma trace_on_read (D : Grid d L q)
    {J b : ℝ} {u : Sites d L → Kind} {f : Wave d L} (hf : D.allowed J b M u f)
    (hl : 1 ≤ l) (h2 : 2 * l ≤ q) (v : Sites d L)
    (s : Sites d L → ZMod N) (ω : Sites d L → Label (Sites d L)) (A Ω : Region d L) :
    let Z := nonVoidZone d L q u
    let B := A.filter fun x => isReadCell d L l v Z (cellIdx l v x)
    let φ := readWave d L l N v Z s f
    spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace (A \ Ω) =
      spinLabelWeight d L l v φ ω * (rawPair d L l v φ ω).localTrace (B \ Ω) := by
  intro Z B φ
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  let P (X : Region d L) := ∀ x ∈ X, isReadCell d L l v Z (cellIdx l v x)
  have hs (ξ) (hξ : φ ξ ≠ 0) : P (holes ξ) :=
    fun _ hx => fullCell_hole_isReadCell D (readWave_fits D v Z s hf.1 ξ hξ) hl h2 hqL v hx
  have ht (Y : Region d L) : spinLabelWeight d L l v φ ω *
      (rawPair d L l v φ ω).localTrace Y =
      ∑ X : Region d L, (∑ x ∈ X, if x ∈ Y then (1 : ℝ) else 0) *
        ‖labelAmp d L l v φ ω X‖ ^ 2 := by
    rw [← spinLabelWeight_mul_rawPair_trace v φ ω (fun x => if x ∈ Y then 1 else 0)]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Pair.localTrace]
  rw [ht,ht]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hX : P X
  · apply congrArg (fun z : ℝ => z * ‖labelAmp d L l v φ ω X‖ ^ 2)
    exact Finset.sum_congr rfl fun x hx => by simp [B,hX x hx]
  · have h0 : labelAmp d L l v φ ω X = 0 :=
      labelAmp_eq_zero_of_holes (P := P) (fun ξ hn => by_contra fun h => hn (hs ξ h)) v ω hX
    simp [h0]

lemma thicken_subset_five (D : Grid d L q) {a : Sites d L} (ha : a ∈ corners d L q)
    {r : ℝ} (hr : r ≤ q) :
    thicken d r (enlarged d L q a) ⊆ Absorb.fiveCube d L q a := by
  intro x hx
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨z,hz,hyz⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hc,hza⟩ := Finset.mem_filter.mp hz
  have hb := siteCorner_mem_corners D.positive x
  have hxb := mem_cube_siteCorner D.positive x
  have hbz := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1)
    D.positive D.divides hb hc hxb hyz (by rw [one_mul]; exact_mod_cast hxy.trans hr)
  refine Finset.mem_biUnion.mpr ⟨_, (Absorb.mem_neighborhood_iff D.positive D.divides ha hb).mpr ?_,hxb⟩
  have := Whitney.torusMaxDist_triangle (siteCorner q x) z a
  omega

def lossRegion (d : Dim) (L q : ℕ) [NeZero L] (R w : ℝ) (a : Sites d L) :=
  thicken d (21 * w * R) (enlarged d L q a)

def traceLoss (d : Dim) (L l N : ℕ) [NeZero L] [NeZero N] (τ : ℝ) (Z : Region d L)
    (f : Wave d L) (A : Region d L) (v : Sites d L) (s : Sites d L → ZMod N)
    (ω : Sites d L → Label (Sites d L)) : ℝ :=
  (rawPair d L l v (readWave d L l N v Z s f) ω).localTrace
    (A \ lowExchangeRegion d L l N τ v Z s)

/-- One local trace bound controls both the occupation loss and the charge comparison.
No condition is imposed on the leaf kinds of adjacent cubes. -/
theorem mean_traceLoss (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L q l N M : ℕ} [NeZero L] [NeZero N] (D : Grid d L q)
      {R w τ J b : ℝ} {u : Sites d L → Kind} {f : Wave d L},
      D.allowed J b M u f → 2 ≤ N → 1 ≤ l → 2 * l ≤ q → 20 * (2 * l + 2) ≤ L →
      0 < τ → 0 < R → 21 * w * R + (loopLen d.toNat (2*l) : ℝ) ≤ q →
      ∀ (π : Law (Sites d L)) (a : Sites d L), a ∈ corners d L q →
      let Z := nonVoidZone d L q u
      labelMean d L l N π Z f (traceLoss d L l N τ Z f (lossRegion d L q R w a)) ≤
        C / τ * ((l : ℝ) / R) ^ 2 * Absorb.cubeKinetic d R q f a +
        13 / (τ * (N : ℝ)) * occupation d (Absorb.fiveCube d L q a) f := by
  obtain ⟨C,hC,hlocal⟩ := local_outside_lowExchange_le d
  refine ⟨C,hC,?_⟩
  intro L q l N M _ _ D R w τ J b u f hf hN hl h2 hL hτ hR hscale π a ha Z
  let r := (loopLen d.toNat (2*l) : ℝ)
  let A := lossRegion d L q R w a
  have hfive : thicken d r A ⊆ Absorb.fiveCube d L q a :=
    (Crude.thicken_thicken_subset _).trans
      (thicken_subset_five D ha (by rw [add_comm]; exact hscale))
  have hA : A ⊆ Absorb.fiveCube d L q a :=
    (Crude.self_subset_thicken (Nat.cast_nonneg _) _).trans hfive
  unfold labelMean traceLoss
  refine le_trans (b := π.mean fun _ => C / τ * ((l : ℝ) / R) ^ 2 *
      Absorb.cubeKinetic d R q f a + 13 / (τ * (N : ℝ)) *
        occupation d (Absorb.fiveCube d L q a) f) ?_ (π.mean_const _).le
  refine π.mean_le fun v _ => ?_
  let B := A.filter fun x => isReadCell d L l v Z (cellIdx l v x)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hread (x) (hx : x ∈ B) := (Finset.mem_filter.mp hx).2
  have ho := hlocal L l N hN hl hL hτ hR (le_refl r) v Z B hread f
  refine le_trans ?_ (ho.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Crude.kinetic_mono ((Crude.thicken_mono le_rfl hBA).trans hfive) f)
        (sq_nonneg R)) (by positivity))
    (mul_le_mul_of_nonneg_left (Crude.occupation_mono (hBA.trans hA) f) (by positivity))))
  apply le_of_eq
  exact Finset.sum_congr rfl fun s _ =>
    integral_congr_ae (Eventually.of_forall fun ω => trace_on_read D hf hl h2 v s ω A _)

end WeakExchange.Outside
