-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.LabelBounds
import Mathlib

/-! # One ensemble for all cube estimates and any extra finite observations -/

@[expose] public section
noncomputable section
namespace WeakExchange.Outside
open Filter MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators Matrix ComplexOrder

variable {d : Dim} {L q l N M : ℕ} [NeZero L] [NeZero N]

abbrev Observable (d : Dim) (L N : ℕ) :=
  Sites d L → (Sites d L → ZMod N) → (Sites d L → Label (Sites d L)) → ℝ

def SummableLabel (l : ℕ) (Z : Region d L) (f : Wave d L) (F : Observable d L N) : Prop :=
  ∀ v s, Integrable (fun ω => spinLabelWeight d L l v (readWave d L l N v Z s f) ω * F v s ω)
    (allMeasure (Sites d L) (Sites d L))

structure Sample (l N : ℕ) [NeZero N] (Z : Region d L) (f : Wave d L) where
  n : ℕ
  ν : Law (Fin n)
  v : Fin n → Sites d L
  s : Fin n → Sites d L → ZMod N
  ω : Fin n → Sites d L → Label (Sites d L)
  positive : ∀ i, 0 < spinLabelWeight d L l (v i) (readWave d L l N (v i) Z (s i) f) (ω i)

variable {Z : Region d L} {f : Wave d L} {R w : ℝ}
namespace Sample
variable (X : Sample l N Z f)
def raw (i : Fin X.n) :=
  rawPair d L l (X.v i) (readWave d L l N (X.v i) Z (X.s i) f) (X.ω i)
def cut (τ : ℝ) (i : Fin X.n) :=
  truncPair d L l (X.v i) (lowExchangeRegion d L l N τ (X.v i) Z (X.s i))
    (readWave d L l N (X.v i) Z (X.s i) f) (X.ω i)
def avg (F : Observable d L N) := X.ν.mean fun i => F (X.v i) (X.s i) (X.ω i)
def Exact (π : Law (Sites d L)) (F : Observable d L N) : Prop :=
  X.avg F = labelMean d L l N π Z f F
end Sample

def betaObs (l N : ℕ) [NeZero N] (K : Cells d L R w) (τ η : ℝ) (Z : Region d L)
    (f : Wave d L) (Y : Region d L) : Observable d L N := fun v s ω =>
  untruncBadCharge K (2*η) (lowExchangeRegion d L l N τ v Z s)
    (rawPair d L l v (readWave d L l N v Z s f) ω) Y

def vEmptyObs (l N : ℕ) [NeZero N] (K : Cells d L R w) (τ η : ℝ) (Z : Region d L)
    (f : Wave d L) (Y : Region d L) : Observable d L N := fun v s ω =>
  untruncEmptyVolume K (2*η) (lowExchangeRegion d L l N τ v Z s)
    (rawPair d L l v (readWave d L l N v Z s f) ω) Y

/-- Use threshold twice as large on the untruncated kernel as on the truncated one. -/
def cubeObs (l N : ℕ) [NeZero N] (D : Grid d L q) (K : Cells d L R w) (τ η : ℝ)
    (Z : Region d L) (f : Wave d L) (a : Sites d L) : Fin 6 → Observable d L N :=
  ![fun v s ω => Absorb.cubeOcc (rawPair d L l v (readWave d L l N v Z s f) ω) D R a,
    traceLoss d L l N τ Z f (lossRegion d L q R w a),
    betaObs l N K τ η Z f (enlarged d L q a),
    fun v s ω => K.badCharge η (truncPair d L l v (lowExchangeRegion d L l N τ v Z s)
      (readWave d L l N v Z s f) ω) (enlarged d L q a),
    vEmptyObs l N K τ η Z f (enlarged d L q a),
    fun v s ω => K.emptyVolume η (truncPair d L l v (lowExchangeRegion d L l N τ v Z s)
      (readWave d L l N v Z s f) ω) (enlarged d L q a)]

theorem summable_cubeObs (l N : ℕ) [NeZero N] (D : Grid d L q)
    (K : Cells d L R w) (hR : 0 < R) (τ η : ℝ) (Z : Region d L) (f : Wave d L)
    (a : Sites d L) (j : Fin 6) :
    SummableLabel l Z f (cubeObs l N D K τ η Z f a j) := by
  intro v s
  let φ := readWave d L l N v Z s f
  let Ω := lowExchangeRegion d L l N τ v Z s
  let Y := enlarged d L q a
  fin_cases j
  · have hi := (integrable_raw_trace (l := l) v φ (fun x => D.χ a x ^ 2)).div_const
      (rhoStarConst d * ((q : ℝ) / R) ^ d.toNat)
    simp only [mul_div_assoc] at hi
    exact hi
  · exact integrable_raw_localTrace (l := l) v φ (lossRegion d L q R w a \ Ω)
  · exact integrable_spinLabelWeight_untruncBadCharge (l := l) K (2*η) v Ω Y φ
  · exact integrable_spinLabelWeight_badCharge (l := l) K η v Ω Y φ
  · exact integrable_spinLabelWeight_untruncEmptyVolume (l := l) hR K (2*η) v Ω Y φ
  · exact integrable_spinLabelWeight_emptyVolume (l := l) hR K η v Ω Y φ

def Sample.Cubes (X : Sample l N Z f) (π : Law (Sites d L)) (D : Grid d L q)
    (K : Cells d L R w) (τ η : ℝ) : Prop :=
  ∀ a j, X.Exact π (cubeObs l N D K τ η Z f a j)

theorem sample_with_cubes (hN : 2 ≤ N) (hf : nsq f = 1)
    (D : Grid d L q) (K : Cells d L R w) (hR : 0 < R) (τ η : ℝ)
    (π : Law (Sites d L)) (Z : Region d L)
    {ι : Type} [Fintype ι] (F : ι → Observable d L N) (hi : ∀ j, SummableLabel l Z f (F j)) :
    ∃ X : Sample l N Z f, X.Cubes π D K τ η ∧ ∀ j, X.Exact π (F j) := by
  let G : ι ⊕ (Sites d L × Fin 6) → Observable d L N :=
    Sum.elim F fun t => cubeObs l N D K τ η Z f t.1 t.2
  have hG : ∀ j, SummableLabel l Z f (G j) := by
    rintro (i | ⟨a,j⟩)
    · exact hi i
    · exact summable_cubeObs l N D K hR τ η Z f a j
  obtain ⟨n,ν,v,s,ω,hp,he⟩ := finite_label_law (l := l) hN π Z hf G hG
  exact ⟨⟨n,ν,v,s,ω,hp⟩,fun a j => he (.inr (a,j)),fun i => he (.inl i)⟩

end WeakExchange.Outside
