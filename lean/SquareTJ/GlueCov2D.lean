-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GlueRef2D
public import WeakExchange.FullCellsTrace
public import WeakExchange.OutsideLabels
import Mathlib

/-!
# Translation Covariance and Corner-Sum Identities for 2D Gluing (`SquareTJ.GlueCov2D`)

Proves exact torus-translation covariance of the `[J] §8.1` `PartDraw` spin-label law,
`partRawDensityMatrix`, `partRawPair`, `partNoReadRegion`, and `D_pos_phys`, yielding the three
exact corner-sum identities for `nuEmpty2D`, `nuBad2D`, and `nuD2D`:
1. `nuEmpty2D_mul_vol_eq`:
   `nuEmpty2D p l q K τ η Φ * vol .d2 R univ = 𝔼_a [partSingleMean2D p l (T_a Φ) (untruncEmptyVolume ... univ)]`.
2. `nuBad2D_mul_vol_eq`:
   `nuBad2D p l q K τ η Φ * vol .d2 R univ = 𝔼_a [partSingleMean2D p l (T_a Φ) (untruncBadCharge ... univ)]`.
3. `nuD2D_mul_vol_eq`:
   `nuD2D p₁ l₁ q W R Φ * vol .d2 R univ = 𝔼_a [∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R (T_a Φ) Q]`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.GlueCov2D

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.GlueRef2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

/-! ### Part 1: Equivariance of `cellVec` under an arbitrary site bijection `e : V ≃ V` -/

section CellVecEquiv

variable {V : Type*} [Fintype V] [DecidableEq V]

private def cfgMapEquiv (e : V ≃ V) : Cfg V ≃ Cfg V where
  toFun σ := σ ∘ e
  invFun σ := σ ∘ e.symm
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp

private lemma siteOp_equiv (e : V ≃ V) (z : V) (m : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Cfg V) :
    siteOp (e z) m σ τ = siteOp z m (σ ∘ e) (τ ∘ e) := by
  have hcond : (∀ w, w ≠ e z → σ w = τ w) ↔ (∀ w, w ≠ z → (σ ∘ e) w = (τ ∘ e) w) := by
    constructor
    · intro h w hw; exact h (e w) (fun heq => hw (e.injective heq))
    · intro h w hw
      have hne : e.symm w ≠ z := fun heq => hw (by rw [← heq, e.apply_symm_apply])
      simpa using h (e.symm w) hne
  change (if ∀ w, w ≠ e z → σ w = τ w then m (σ (e z)) (τ (e z)) else 0) =
    (if ∀ w, w ≠ z → (σ ∘ e) w = (τ ∘ e) w then m ((σ ∘ e) z) ((τ ∘ e) z) else 0)
  by_cases h : ∀ w, w ≠ z → (σ ∘ e) w = (τ ∘ e) w
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h]

private lemma spinA_equiv_image (e : V ≃ V) (A : Finset V) (a : Fin 3) (σ τ : Cfg V) :
    spinA (A.image e) a σ τ = spinA A a (σ ∘ e) (τ ∘ e) := by
  simp only [spinA, Matrix.sum_apply]
  rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
  exact Finset.sum_congr rfl fun z _ => siteOp_equiv e z _ σ τ

private lemma totSq_equiv_image (e : V ≃ V) (A : Finset V) (σ τ : Cfg V) :
    totSq (A.image e) σ τ = totSq A (σ ∘ e) (τ ∘ e) := by
  simp only [totSq, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [spinA_equiv_image e A a]
  exact (cfgMapEquiv e).sum_comp fun ρ => spinA A a (σ ∘ e) ρ * spinA A a ρ (τ ∘ e)

private def equivOpHom (e : V ≃ V) : Op V →⋆ₐ[ℝ] Op V where
  toFun M := fun σ τ => M (σ ∘ e) (τ ∘ e)
  map_one' := by
    funext σ τ
    simp only [Matrix.one_apply]
    by_cases h : σ = τ
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right fun h' : σ ∘ e = τ ∘ e => h ((cfgMapEquiv e).injective h')]
  map_mul' M N := by
    funext σ τ
    simp only [Matrix.mul_apply]
    exact ((cfgMapEquiv e).sum_comp fun ρ => M (σ ∘ e) ρ * N ρ (τ ∘ e)).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    funext σ τ
    simp only [Matrix.algebraMap_matrix_apply]
    by_cases h : σ = τ
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right fun h' : σ ∘ e = τ ∘ e => h ((cfgMapEquiv e).injective h')]
  map_star' _ := rfl

private lemma specProj_equiv (e : V ≃ V) (M : Op V) (hM : IsSelfAdjoint M) (lam : ℝ) :
    specProj (fun σ τ => M (σ ∘ e) (τ ∘ e)) lam =
      fun σ τ => specProj M lam (σ ∘ e) (τ ∘ e) := by
  have hM' : IsSelfAdjoint (equivOpHom e M) := hM.map (equivOpHom e)
  have hc : Continuous (equivOpHom (V := V) e) :=
    continuous_matrix fun σ τ => continuous_id.matrix_elem (σ ∘ e) (τ ∘ e)
  exact (StarAlgHom.map_cfc (equivOpHom e) (fun t : ℝ => if t = lam then (1 : ℝ) else 0) M
    (Matrix.finite_real_spectrum.continuousOn _) hc hM hM').symm

private lemma spinProj_equiv_image (e : V ≃ V) (A : Finset V) (k : ℕ) (σ τ : Cfg V) :
    spinProj (A.image e) k σ τ = spinProj A k (σ ∘ e) (τ ∘ e) := by
  have hM : totSq (A.image e) = fun σ τ => totSq A (σ ∘ e) (τ ∘ e) := by
    funext σ τ; exact totSq_equiv_image e A σ τ
  unfold spinProj
  rw [hM]
  exact congrFun (congrFun (specProj_equiv e (totSq A) (totSq_isSelfAdjoint A)
    ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1))) σ) τ

omit [Fintype V] in
private lemma prodVec_equiv_image (e : V ≃ V) (A : Finset V) (χ : Fin 2 → ℂ)
    (B : Finset V) (τ : Cfg V) :
    prodVec (A.image e) χ (B.image e) τ = prodVec A χ B (τ ∘ e) := by
  unfold prodVec
  rw [Finset.prod_image (fun x _ y _ h => e.injective h)]
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold flipVec
  have hmem : e y ∈ B.image e ↔ y ∈ B := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => (e.injective hwe) ▸ hw, fun hy => ⟨y, hy, rfl⟩⟩
  by_cases hy : y ∈ B
  · rw [ite_eq_left (hmem.mpr hy), ite_eq_left hy]; rfl
  · rw [ite_eq_right (mt hmem.mp hy), ite_eq_right hy]; rfl

lemma cellVec_equiv_image (e : V ≃ V) (A : Finset V) (p : Label V) (σ : Cfg V) :
    cellVec (A.image e) (p.1, p.2.image e) σ = cellVec A p (σ ∘ e) := by
  have hsub : p.2.image e ⊆ A.image e ↔ p.2 ⊆ A := by
    constructor
    · intro h z hz
      rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem e hz)) with ⟨w, hw, hwe⟩
      exact (e.injective hwe) ▸ hw
    · exact Finset.image_subset_image
  have hcardA : (A.image e).card = A.card := Finset.card_image_of_injective A e.injective
  have hcardB : (p.2.image e).card = p.2.card := Finset.card_image_of_injective p.2 e.injective
  simp only [cellVec, hsub, hcardA, hcardB]
  by_cases h : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
  · simp only [ite_eq_left h, Pi.smul_apply, smul_eq_mul]
    congr 1
    change (∑ τ : Cfg V, spinProj (A.image e) (A.card - 2 * p.2.card) σ τ *
        prodVec (A.image e) (dirVec p.1) (p.2.image e) τ) =
      ∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) (σ ∘ e) τ *
        prodVec A (dirVec p.1) p.2 τ
    calc _ = ∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) (σ ∘ e) (τ ∘ e) *
            prodVec A (dirVec p.1) p.2 (τ ∘ e) :=
          Finset.sum_congr rfl fun τ _ => by
            rw [spinProj_equiv_image e, prodVec_equiv_image e]
      _ = _ := (cfgMapEquiv e).sum_comp fun τ =>
            spinProj A (A.card - 2 * p.2.card) (σ ∘ e) τ * prodVec A (dirVec p.1) p.2 τ
  · simp only [ite_eq_right h, Pi.zero_apply]

end CellVecEquiv

/-! ### Part 2: Sign invariance and torus-translation covariance of `PartDraw` observables -/

section SignAndTranslateCovariance

variable {L : ℕ} [NeZero L]

def shiftFinset (a : Sites .d2 L) : Finset (Sites .d2 L) ≃ Finset (Sites .d2 L) where
  toFun S := S.image (· + a)
  invFun S := S.image (· - a)
  left_inv S := by
    ext x
    simp only [Finset.mem_image]
    exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [add_sub_cancel_right] using hz,
      fun hx => ⟨x + a, ⟨x, hx, rfl⟩, add_sub_cancel_right x a⟩⟩
  right_inv S := by
    ext x
    simp only [Finset.mem_image]
    exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [sub_add_cancel] using hz,
      fun hx => ⟨x - a, ⟨x, hx, rfl⟩, sub_add_cancel x a⟩⟩

def shiftFinsetMeas (a : Sites .d2 L) :
    Finset (Sites .d2 L) ≃ᵐ Finset (Sites .d2 L) where
  toEquiv := shiftFinset a
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

/-- Measurable equivalence version of `shiftLabel`. -/
def shiftLabelMeas {p : ℕ} (a : Sites .d2 L) :
    (CellIndex .d2 p → Label (Sites .d2 L)) ≃ᵐ (CellIndex .d2 p → Label (Sites .d2 L)) :=
  MeasurableEquiv.piCongrRight fun _ =>
    (MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas a)

/-- Shift every cell's flip set by `+ a` while preserving its Bloch direction. -/
def shiftLabel {p : ℕ} (a : Sites .d2 L) :
    (CellIndex .d2 p → Label (Sites .d2 L)) ≃ (CellIndex .d2 p → Label (Sites .d2 L)) :=
  (shiftLabelMeas a).toEquiv

lemma measurePreserving_shiftLabel {p : ℕ} (a : Sites .d2 L) :
    MeasurePreserving (shiftLabelMeas (L := L) (p := p) a)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  have hcount : MeasurePreserving (shiftFinsetMeas (L := L) a)
      (Measure.count : Measure (Finset (Sites .d2 L)))
      (Measure.count : Measure (Finset (Sites .d2 L))) := by
    refine ⟨(shiftFinsetMeas a).measurable, ?_⟩
    ext S hS
    have hfin : S.Finite := Set.toFinite S
    have hfin' : ((shiftFinsetMeas (L := L) a) ⁻¹' S).Finite := Set.toFinite _
    rw [Measure.map_apply (shiftFinsetMeas a).measurable hS,
      Measure.count_apply_finite _ hfin, Measure.count_apply_finite _ hfin']
    congr 1
    refine Finset.card_bij (fun x _ => shiftFinset a x) ?_ ?_ ?_
    · intro x hx; exact hfin.mem_toFinset.mpr (hfin'.mem_toFinset.mp hx)
    · intro x _ y _ h; exact (shiftFinset a).injective h
    · intro y hy
      exact ⟨(shiftFinset a).symm y,
        hfin'.mem_toFinset.mpr (by simpa [shiftFinsetMeas] using hfin.mem_toFinset.mp hy),
        (shiftFinset a).apply_symm_apply y⟩
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas (L := L) a))
      (labelMeasure (Sites .d2 L)) (labelMeasure (Sites .d2 L)) :=
    (MeasurePreserving.id dirMeasure).prod hcount
  have : IsFiniteMeasure (labelMeasure (Sites .d2 L)) := by
    unfold labelMeasure; infer_instance
  refine ⟨(shiftLabelMeas a).measurable, ?_⟩
  unfold allMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (shiftLabelMeas a).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (shiftLabelMeas (L := L) (p := p) a) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun J => ((MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas a)) ⁻¹' s J := by
    ext ω; simp only [shiftLabelMeas, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]; rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun J _ => ?_
  rw [← Measure.map_apply ((MeasurableEquiv.refl _).prodCongr (shiftFinsetMeas a)).measurable (hs J),
    h1.map_eq]

lemma partCellOf_shiftPartDraw {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (a : Sites .d2 L) (P : PartDraw .d2 L p l) (x : Sites .d2 L) :
    partCellOf (shiftPartDraw a P) (x + a) = partCellOf P x := by
  rw [partCellOf_eq_iff hp h2l, partCell_shiftPartDraw]
  exact Finset.mem_image_of_mem _ (mem_partCell_partCellOf hp h2l P x)

lemma partLabelAmp_smul {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (s : ℝ)
    (Φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) (X : Finset (Sites .d2 L)) :
    partLabelAmp P (waveToComplex (fun η => s * Φ η)) ω X =
      (s : ℂ) * partLabelAmp P (waveToComplex Φ) ω X := by
  unfold partLabelAmp ampl holeVec waveToComplex
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ x ∈ X, σ x = 0
  · rw [ite_eq_left h, ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

lemma partSpinLabelWeight_smul {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) {s : ℝ}
    (hs : s * s = 1) (Φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partSpinLabelWeight P (waveToComplex (fun η => s * Φ η)) ω =
      partSpinLabelWeight P (waveToComplex Φ) ω := by
  unfold partSpinLabelWeight
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [partLabelAmp_smul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    show s ^ 2 = 1 by rw [sq]; exact hs, one_mul]

lemma partRawDensityMatrix_smul {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) {s : ℝ}
    (hs : s * s = 1) (Φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partRawDensityMatrix P (waveToComplex (fun η => s * Φ η)) ω =
      partRawDensityMatrix P (waveToComplex Φ) ω := by
  ext a b
  simp only [partRawDensityMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hnorm : ∀ x : Sites .d2 L,
      partNormOneHoleAmp P (waveToComplex (fun η => s * Φ η)) ω Y x =
        (s : ℂ) * partNormOneHoleAmp P (waveToComplex Φ) ω Y x := by
    intro x
    unfold partNormOneHoleAmp
    rw [partSpinLabelWeight_smul P hs]
    split_ifs
    · simp
    · unfold HubbardDoping.Body.amp
      split_ifs
      · simp
      · rw [partLabelAmp_smul]; ring
  rw [hnorm a.1, hnorm b.1]
  have hsC : (s : ℂ) * star (s : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hs, Complex.ofReal_one]
  calc (partLabelSpinor P ω a.1 a.2 * ((s : ℂ) * partNormOneHoleAmp P (waveToComplex Φ) ω Y a.1)) *
        star (partLabelSpinor P ω b.1 b.2 * ((s : ℂ) * partNormOneHoleAmp P (waveToComplex Φ) ω Y b.1))
      = ((s : ℂ) * star (s : ℂ)) *
        ((partLabelSpinor P ω a.1 a.2 * partNormOneHoleAmp P (waveToComplex Φ) ω Y a.1) *
          star (partLabelSpinor P ω b.1 b.2 * partNormOneHoleAmp P (waveToComplex Φ) ω Y b.1)) := by
            simp only [star_mul']; ring
    _ = _ := by rw [hsC, one_mul]

private lemma posSemidefFactor_eq_of_eq {M₁ M₂ : Kernel .d2 L}
    (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) (heq : M₁ = M₂) :
    posSemidefFactor h₁ = posSemidefFactor h₂ := by
  subst heq; rfl

private lemma pair_mk_eq {Ω : Region .d2 L} {χ : Sites .d2 L → Spinor}
    {u : ∀ x, ∑ i, ‖χ x i‖ ^ 2 = 1} {F₁ F₂ : Kernel .d2 L}
    {c₁ : (spinProjection Ω χ - F₁ * F₁ᴴ).PosSemidef}
    {c₂ : (spinProjection Ω χ - F₂ * F₂ᴴ).PosSemidef}
    (hF : F₁ = F₂) :
    (⟨Ω, χ, u, F₁, c₁⟩ : Pair .d2 L) = ⟨Ω, χ, u, F₂, c₂⟩ := by
  subst hF; rfl

lemma partRawPair_smul {p l : ℕ} [NeZero p] (P : PartDraw .d2 L p l) {s : ℝ}
    (hs : s * s = 1) (Φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partRawPair P (waveToComplex (fun η => s * Φ η)) ω =
      partRawPair P (waveToComplex Φ) ω :=
  pair_mk_eq (posSemidefFactor_eq_of_eq _ _ (partRawDensityMatrix_smul P hs Φ ω))

lemma weightedKinetic_smul {R : ℝ} {s : ℝ} (hs : s * s = 1) (χ : Sites .d2 L → ℝ) (Φ : Wave .d2 L) :
    Absorb.weightedKinetic .d2 R χ (fun η => s * Φ η) = Absorb.weightedKinetic .d2 R χ Φ := by
  unfold Absorb.weightedKinetic Absorb.weightedOrdCost
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η _ => ?_
  have hs2 : ‖s‖ ^ 2 = 1 := by rw [Real.norm_eq_abs, sq_abs, sq]; exact hs
  split_ifs
  · rw [norm_mul, mul_pow, hs2, one_mul]
  · have hfac : χ e.2 • (s * Φ (swapAt e.1 e.2 η)) -
        (χ e.1 * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η) • (s * Φ η) =
        s * (χ e.2 • Φ (swapAt e.1 e.2 η) -
          (χ e.1 * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η) • Φ η) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hfac, norm_mul, mul_pow, hs2, one_mul]
  · rfl

lemma D_pos_phys_smul {p₁ l₁ q : ℕ} [NeZero p₁] (W : Window) (R : ℝ) {s : ℝ} (hs : s * s = 1)
    (Φ : Wave .d2 L) (Q : Sites .d2 L) :
    D_pos_phys p₁ l₁ q W R (fun η => s * Φ η) Q = D_pos_phys p₁ l₁ q W R Φ Q := by
  have hQ : D_Q_phys p₁ l₁ q W R (fun η => s * Φ η) Q = D_Q_phys p₁ l₁ q W R Φ Q := by
    unfold D_Q_phys D_chi
    rw [weightedKinetic_smul hs]
    refine congrArg (fun x : ℝ => Absorb.weightedKinetic .d2 R (chiHatQ q Q) Φ - x) ?_
    unfold partSingleMean2D Law.mean
    refine Finset.sum_congr rfl fun P _ => congrArg _ <|
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        dsimp only; rw [partSpinLabelWeight_smul P hs, partRawPair_smul P hs])
  unfold D_pos_phys
  exact congrArg (max 0) hQ

/-- Exact covariance of `partLabelAmp` under `translateWave a` + `shiftPartDraw a` + `shiftLabel a`. -/
lemma partLabelAmp_translateWave {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (a : Sites .d2 L) (P : PartDraw .d2 L p l) (Φ : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (X : Finset (Sites .d2 L)) :
    partLabelAmp P (waveToComplex (translateWave a Φ)) ω X =
      (translateGauge a X : ℂ) *
        partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω) (X.image (· + a)) := by
  let e : Sites .d2 L ≃ Sites .d2 L := Equiv.addRight a
  unfold partLabelAmp ampl
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (cfgMapEquiv e.symm) _ _ fun σ => ?_
  have hcellSites : ∀ J : CellIndex .d2 p,
      HubbardDoping.Body.cellSites (partCellOf (shiftPartDraw a P)) (X.image (· + a)) J =
        (HubbardDoping.Body.cellSites (partCellOf P) X J).image e := by
    intro J
    ext z
    simp only [HubbardDoping.Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hJ, hzX⟩
      refine ⟨z - a, ⟨?_, ?_⟩, sub_add_cancel z a⟩
      · have h1 := partCellOf_shiftPartDraw hp h2l a P (z - a)
        rw [sub_add_cancel] at h1
        rwa [← h1]
      · intro hmem
        exact hzX ⟨z - a, hmem, sub_add_cancel z a⟩
    · rintro ⟨w, ⟨hJ, hwX⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change partCellOf (shiftPartDraw a P) (w + a) = J
        rw [partCellOf_shiftPartDraw hp h2l a P w, hJ]
      · intro hmem
        rcases hmem with ⟨u, hu, hua⟩
        exact hwX ((add_right_cancel hua) ▸ hu)
  have hprod : (∏ J : CellIndex .d2 p,
      cellVec (HubbardDoping.Body.cellSites (partCellOf (shiftPartDraw a P)) (X.image (· + a)) J)
        (shiftLabel a ω J) (cfgMapEquiv e.symm σ)) =
      ∏ J : CellIndex .d2 p, cellVec (HubbardDoping.Body.cellSites (partCellOf P) X J) (ω J) σ := by
    refine Finset.prod_congr rfl fun J _ => ?_
    rw [hcellSites J]
    have hlab : shiftLabel a ω J = ((ω J).1, (ω J).2.image e) := rfl
    rw [hlab]
    have h1 := cellVec_equiv_image e (HubbardDoping.Body.cellSites (partCellOf P) X J) (ω J) (cfgMapEquiv e.symm σ)
    have hcomp : (cfgMapEquiv e.symm σ) ∘ e = σ := by funext x; simp [cfgMapEquiv, e]
    rw [hcomp] at h1
    exact h1
  have hprod_lhs : (starRingEnd ℂ) (∏ i : CellIndex .d2 p,
      cellVec (HubbardDoping.Body.cellSites (partCellOf P) X i) (ω i) σ) *
      holeVec (waveToComplex (translateWave a Φ)) X σ =
    (translateGauge a X : ℂ) *
      ((starRingEnd ℂ) (∏ i : CellIndex .d2 p,
        cellVec (HubbardDoping.Body.cellSites (partCellOf P) X i) (ω i) σ) *
        holeVec (waveToComplex Φ) (X.image (· + a)) (cfgMapEquiv e.symm σ)) := by
    have hcond : (∀ x ∈ X, σ x = 0) ↔ (∀ x ∈ X.image (· + a), (cfgMapEquiv e.symm σ) x = 0) := by
      constructor
      · intro h z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        simpa [cfgMapEquiv, e] using h w hw
      · intro h w hw
        have := h (w + a) (Finset.mem_image_of_mem _ hw)
        simpa [cfgMapEquiv, e] using this
    unfold holeVec waveToComplex translateWave
    by_cases h : ∀ x ∈ X, σ x = 0
    · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
      have hholes : holes (fun y => if y ∈ X then none else some (σ y)) = X := by
        ext z; simp [holes]
      have hconf : translateConf a (fun y => if y ∈ X then none else some (σ y)) =
          fun y => if y ∈ X.image (· + a) then none else some ((cfgMapEquiv e.symm σ) y) := by
        funext y
        unfold translateConf
        dsimp only
        have hmem : y - a ∈ X ↔ y ∈ X.image (· + a) := by
          simp only [Finset.mem_image]
          exact ⟨fun hy => ⟨y - a, hy, sub_add_cancel y a⟩,
            fun ⟨w, hw, hwy⟩ => by rwa [← hwy, add_sub_cancel_right]⟩
        by_cases hy : y - a ∈ X
        · rw [ite_eq_left hy, ite_eq_left (hmem.mp hy)]
        · rw [ite_eq_right hy, ite_eq_right (mt hmem.mpr hy)]
          simp [cfgMapEquiv, e, sub_eq_add_neg]
      rw [hholes, hconf]
      push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h)]
      simp
  have hprod_conj : (starRingEnd ℂ) (∏ i : CellIndex .d2 p,
      cellVec (HubbardDoping.Body.cellSites (partCellOf P) X i) (ω i) σ) =
      (starRingEnd ℂ) (∏ i : CellIndex .d2 p,
        cellVec (HubbardDoping.Body.cellSites (partCellOf (shiftPartDraw a P)) (X.image (· + a)) i)
          (shiftLabel a ω i) (cfgMapEquiv e.symm σ)) := by
    refine congrArg (starRingEnd ℂ) ?_
    convert hprod.symm using 2
  refine Eq.trans ?_ (congrArg ((translateGauge a X : ℂ) * ·)
    (congrArg (· * holeVec (waveToComplex Φ) (X.image (· + a)) (cfgMapEquiv e.symm σ)) hprod_conj))
  convert hprod_lhs using 2
  · exact congrArg (starRingEnd ℂ) (by convert rfl)
  · rfl

lemma partSpinLabelWeight_translateWave {p l : ℕ} [NeZero p] (hp : CellParams L p l)
    (h2l : 2 * l ≤ L) (a : Sites .d2 L) (P : PartDraw .d2 L p l) (Φ : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω =
      partSpinLabelWeight (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω) := by
  unfold partSpinLabelWeight
  refine Fintype.sum_equiv (shiftFinset a) _ _ fun X => ?_
  rw [partLabelAmp_translateWave hp h2l a P Φ ω X, norm_mul, Complex.norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs, show translateGauge a X ^ 2 = 1 by rw [sq]; exact translateGauge_sq a X,
    one_mul]
  rfl

lemma partLabelSpinor_translateWave {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L)
    (a : Sites .d2 L) (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (x : Sites .d2 L) :
    partLabelSpinor P ω x = partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (x + a) := by
  funext i
  unfold partLabelSpinor
  rw [partCellOf_shiftPartDraw hp h2l a P x]
  rfl

lemma partRawDensityMatrix_translateWave {p l : ℕ} [NeZero p] (hp : CellParams L p l)
    (h2l : 2 * l ≤ L) (a : Sites .d2 L) (P : PartDraw .d2 L p l) (Φ : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (x y : Sites .d2 L) (i j : Fin 2) :
    partRawDensityMatrix P (waveToComplex (translateWave a Φ)) ω (x, i) (y, j) =
      partRawDensityMatrix (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
        (x + a, i) (y + a, j) := by
  simp only [partRawDensityMatrix, Matrix.of_apply]
  refine Fintype.sum_equiv (shiftFinset a) _ _ fun Y => ?_
  have hamp : ∀ u : Sites .d2 L,
      amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex (translateWave a Φ)) ω) Y u =
        (translateGauge a Y : ℂ) *
          amp (stdSign (Sites .d2 L)).sgn
            (partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω))
            (Y.image (· + a)) (u + a) := by
    intro u
    unfold HubbardDoping.Body.amp
    have hmem : u ∈ Y ↔ u + a ∈ Y.image (· + a) := by
      simp only [Finset.mem_image]
      exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨w, hw, hwa⟩ => (add_right_cancel hwa) ▸ hw⟩
    by_cases hu : u ∈ Y
    · rw [ite_eq_left hu, ite_eq_left (hmem.mp hu), mul_zero]
    · rw [ite_eq_right hu, ite_eq_right (mt hmem.mpr hu)]
      rw [partLabelAmp_translateWave hp h2l a P Φ ω (insert u Y), Finset.image_insert]
      have hins : translateGauge a (insert u Y) =
          translateGauge a Y *
            ∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule a).sgn k u :=
        JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule a) hu
      rw [hins, Finset.prod_image (fun v₁ _ v₂ _ h => add_right_cancel h)]
      have hprod : (∏ k ∈ Y, ((stdSign (Sites .d2 L)).sgn k u : ℂ)) *
          ((∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule a).sgn k u : ℝ) : ℂ) =
          ∏ k ∈ Y, ((stdSign (Sites .d2 L)).sgn (k + a) (u + a) : ℂ) := by
        push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hsq : ((stdSign (Sites .d2 L)).sgn k u : ℂ) * ((stdSign (Sites .d2 L)).sgn k u : ℂ) = 1 := by
          exact_mod_cast (stdSign (Sites .d2 L)).sq_one k u
        change ((stdSign (Sites .d2 L)).sgn k u : ℂ) *
            (((stdSign (Sites .d2 L)).sgn k u : ℂ) * ((stdSign (Sites .d2 L)).sgn (k + a) (u + a) : ℂ)) =
          ((stdSign (Sites .d2 L)).sgn (k + a) (u + a) : ℂ)
        rw [← mul_assoc, hsq, one_mul]
      calc ((∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k u : ℝ) : ℂ) *
            (((translateGauge a Y *
                ∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule a).sgn k u : ℝ) : ℂ) *
              partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
                (insert (u + a) (Y.image (· + a))))
          = (translateGauge a Y : ℂ) *
            (((∏ k ∈ Y, ((stdSign (Sites .d2 L)).sgn k u : ℂ)) *
              ((∏ k ∈ Y, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule a).sgn k u : ℝ) : ℂ)) *
              partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
                (insert (u + a) (Y.image (· + a)))) := by push_cast; ring
        _ = (translateGauge a Y : ℂ) *
            ((∏ k ∈ Y, ((stdSign (Sites .d2 L)).sgn (k + a) (u + a) : ℂ)) *
              partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
                (insert (u + a) (Y.image (· + a)))) := by rw [hprod]
        _ = _ := by push_cast; rfl
  have hnorm : ∀ u : Sites .d2 L,
      partNormOneHoleAmp P (waveToComplex (translateWave a Φ)) ω Y u =
        (translateGauge a Y : ℂ) *
          partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
            (Y.image (· + a)) (u + a) := by
    intro u
    unfold partNormOneHoleAmp
    rw [partSpinLabelWeight_translateWave hp h2l a P Φ ω]
    split_ifs
    · simp
    · calc ((1 / Real.sqrt (partSpinLabelWeight (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)) : ℝ) : ℂ) *
            amp (stdSign (Sites .d2 L)).sgn (partLabelAmp P (waveToComplex (translateWave a Φ)) ω) Y u
          = ((1 / Real.sqrt (partSpinLabelWeight (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)) : ℝ) : ℂ) *
            ((translateGauge a Y : ℂ) *
              amp (stdSign (Sites .d2 L)).sgn
                (partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω))
                (Y.image (· + a)) (u + a)) := by
              refine congrArg (_ * ·) ?_; convert hamp u
        _ = (translateGauge a Y : ℂ) *
            (((1 / Real.sqrt (partSpinLabelWeight (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)) : ℝ) : ℂ) *
              amp (stdSign (Sites .d2 L)).sgn
                (partLabelAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω))
                (Y.image (· + a)) (u + a)) := by rw [mul_left_comm]
        _ = _ := by
              refine congrArg _ (congrArg _ ?_); convert rfl
  rw [partLabelSpinor_translateWave hp h2l a P ω x, partLabelSpinor_translateWave hp h2l a P ω y,
    hnorm x, hnorm y]
  have hgC : (translateGauge a Y : ℂ) * star (translateGauge a Y : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, translateGauge_sq, Complex.ofReal_one]
  change _ =
    (partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (x + a) i *
      partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω) (Y.image (· + a)) (x + a)) *
    star (partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (y + a) j *
      partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω) (Y.image (· + a)) (y + a))
  calc (partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (x + a) i *
          ((translateGauge a Y : ℂ) *
            partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
              (Y.image (· + a)) (x + a))) *
        star (partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (y + a) j *
          ((translateGauge a Y : ℂ) *
            partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
              (Y.image (· + a)) (y + a)))
      = ((translateGauge a Y : ℂ) * star (translateGauge a Y : ℂ)) *
        ((partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (x + a) i *
            partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
              (Y.image (· + a)) (x + a)) *
          star (partLabelSpinor (shiftPartDraw a P) (shiftLabel a ω) (y + a) j *
            partNormOneHoleAmp (shiftPartDraw a P) (waveToComplex Φ) (shiftLabel a ω)
              (Y.image (· + a)) (y + a))) := by simp only [star_mul']; ring
    _ = _ := by rw [hgC, one_mul]

lemma partNoReadRegion_univ_translateWave {p l : ℕ} (τ : ℝ) (a : Sites .d2 L)
    (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    (partNoReadRegion τ P Finset.univ ω).image (· + a) =
      partNoReadRegion τ (shiftPartDraw a P) Finset.univ (shiftLabel a ω) := by
  have hcell_eq : ∀ J : CellIndex .d2 p,
      ((shiftLabel a ω J).2 ∩ partCell (shiftPartDraw a P) J).card =
        ((ω J).2 ∩ partCell P J).card ∧
      (partCell (shiftPartDraw a P) J).card = (partCell P J).card := fun J => by
    rw [partCell_shiftPartDraw]
    have hinter : ((shiftLabel a ω J).2 ∩ (partCell P J).image (· + a)) =
        ((ω J).2 ∩ partCell P J).image (· + a) := by
      have hlab2 : (shiftLabel a ω J).2 = (ω J).2.image (· + a) := rfl
      rw [hlab2]
      ext x
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, h12⟩⟩
        exact ⟨w₁, ⟨hw₁, (add_right_cancel h12) ▸ hw₂⟩, rfl⟩
      · rintro ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
        exact ⟨⟨w, hw₁, rfl⟩, ⟨w, hw₂, rfl⟩⟩
    exact ⟨by rw [hinter, Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)],
      Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)⟩
  ext x
  simp only [partNoReadRegion, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.subset_univ]
  constructor
  · rintro ⟨y, ⟨J, hyJ⟩, rfl⟩
    refine ⟨J, ?_⟩
    split_ifs at hyJ with h2
    · split_ifs with h1
      · rw [partCell_shiftPartDraw]; exact Finset.mem_image_of_mem _ hyJ
      · exfalso
        apply h1
        have h2' : (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) := by
          convert h2
        have hc1 : (((shiftLabel a ω J).2 ∩ partCell (shiftPartDraw a P) J).card : ℝ) =
            (((ω J).2 ∩ partCell P J).card : ℝ) := by
          exact_mod_cast (hcell_eq J).1
        have hc2 : ((partCell (shiftPartDraw a P) J).card : ℝ) = ((partCell P J).card : ℝ) := by
          exact_mod_cast (hcell_eq J).2
        have hle : (((shiftLabel a ω J).2 ∩ partCell (shiftPartDraw a P) J).card : ℝ) ≤
            τ * ((partCell (shiftPartDraw a P) J).card : ℝ) := by
          rw [hc1, hc2]; exact h2'
        convert hle
    · simp at hyJ
  · rintro ⟨J, hxJ⟩
    split_ifs at hxJ with h1
    · rw [partCell_shiftPartDraw] at hxJ
      rcases Finset.mem_image.mp hxJ with ⟨y, hy, rfl⟩
      have h1' : (((shiftLabel a ω J).2 ∩ partCell (shiftPartDraw a P) J).card : ℝ) ≤
          τ * ((partCell (shiftPartDraw a P) J).card : ℝ) := by
        convert h1
      have hc1 : (((shiftLabel a ω J).2 ∩ partCell (shiftPartDraw a P) J).card : ℝ) =
          (((ω J).2 ∩ partCell P J).card : ℝ) := by
        exact_mod_cast (hcell_eq J).1
      have hc2 : ((partCell (shiftPartDraw a P) J).card : ℝ) = ((partCell P J).card : ℝ) := by
        exact_mod_cast (hcell_eq J).2
      have h2 : (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) := by
        rw [hc1, hc2] at h1'; exact h1'
      refine ⟨y, ⟨J, ?_⟩, rfl⟩
      split_ifs with h3
      · exact hy
      · exfalso; apply h3; convert h2
    · simp at hxJ

/-! ### Part 3: Translation invariance of `untruncEmptyVolume`, `untruncBadCharge`, and `D_pos_phys` -/

private lemma matTraceNorm_shift_eq (a : Sites .d2 L) (A B : Kernel .d2 L)
    (hAB : ∀ x y i j, A (x, i) (y, j) = B (x + a, i) (y + a, j)) :
    Holes.matTraceNorm A = Holes.matTraceNorm B := by
  let U : Kernel .d2 L := Matrix.of fun p q => if p.1 + a = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0
  have hU_mul : ∀ w : Orb .d2 L → ℂ, ∀ p : Orb .d2 L, (U *ᵥ w) p = w (p.1 + a, p.2) := by
    intro w ⟨x, i⟩
    simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (x + a, i)]
    · simp
    · intro ⟨y, j⟩ _ hne
      have : ¬(x + a = y ∧ i = j) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUh_mul : ∀ w : Orb .d2 L → ℂ, ∀ p : Orb .d2 L, (Uᴴ *ᵥ w) p = w (p.1 - a, p.2) := by
    intro w ⟨x, i⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (x - a, i)]
    · simp
    · intro ⟨y, j⟩ _ hne
      have : ¬(y + a = x ∧ j = i) := fun ⟨h1, h2⟩ => hne (Prod.ext (by rw [← h1, add_sub_cancel_right]) h2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  let eO : Orb .d2 L ≃ Orb .d2 L := Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 2))
  have hU_op : OpBound U 1 := ⟨zero_le_one, fun w => by
    simp only [one_pow, one_mul]
    have heq : ∑ k : Orb .d2 L, ‖(U *ᵥ w) k‖ ^ 2 = ∑ k : Orb .d2 L, ‖w (eO k)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [hU_mul]; rfl
    rw [heq, eO.sum_comp fun k => ‖w k‖ ^ 2]⟩
  have hUh_op : OpBound Uᴴ 1 := ⟨zero_le_one, fun w => by
    simp only [one_pow, one_mul]
    have heq : ∑ k : Orb .d2 L, ‖(Uᴴ *ᵥ w) k‖ ^ 2 = ∑ k : Orb .d2 L, ‖w (eO.symm k)‖ ^ 2 :=
      Finset.sum_congr rfl fun ⟨x, i⟩ _ => by rw [hUh_mul]; simp [eO, Equiv.addRight, sub_eq_add_neg]
    rw [heq, eO.symm.sum_comp fun k => ‖w k‖ ^ 2]⟩
  have hA_eq : A = U * B * Uᴴ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (y + a, j)]
    · rw [Finset.sum_eq_single (x + a, i)]
      · simp [hAB x y i j]
      · intro ⟨u, k⟩ _ hne
        have : ¬(x + a = u ∧ i = k) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨v, m⟩ _ hne
      have : ¬(y + a = v ∧ j = m) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_eq : B = Uᴴ * A * U := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (y - a, j)]
    · rw [Finset.sum_eq_single (x - a, i)]
      · simp [hAB (x - a) (y - a) i j]
      · intro ⟨u, k⟩ _ hne
        have : ¬(u + a = x ∧ k = i) := fun ⟨h1, h2⟩ => hne (Prod.ext (by rw [← h1, add_sub_cancel_right]) h2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨v, m⟩ _ hne
      have : ¬(v + a = y ∧ m = j) := fun ⟨h1, h2⟩ => hne (Prod.ext (by rw [← h1, add_sub_cancel_right]) h2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : Holes.matTraceNorm A ≤ Holes.matTraceNorm B := by
    rw [hA_eq]; simpa using matTraceNorm_mul_mul_le hU_op hUh_op B
  have h2 : Holes.matTraceNorm B ≤ Holes.matTraceNorm A := by
    rw [hB_eq]; simpa using matTraceNorm_mul_mul_le hUh_op hU_op A
  exact le_antisymm h1 h2

lemma untruncPredicates_shift_iff {R η : ℝ} (a : Sites .d2 L)
    (Ω Ω' B : Region .d2 L) (p p' : Pair .d2 L)
    (hΩ : Ω.image (· + a) = Ω')
    (hχ : ∀ x, p.χ x = p'.χ (x + a))
    (hΓ : ∀ x y i j, p.Γ (x, i) (y, j) = p'.Γ (x + a, i) (y + a, j)) :
    (Outside.untruncFull R η Ω p B ↔ Outside.untruncFull R η Ω' p' (B.image (· + a))) ∧
    (Outside.untruncEmpty R η Ω p B ↔ Outside.untruncEmpty R η Ω' p' (B.image (· + a))) ∧
    (Outside.untruncBad R η Ω p B ↔ Outside.untruncBad R η Ω' p' (B.image (· + a))) ∧
    p.localTrace B = p'.localTrace (B.image (· + a)) := by
  have hinj : Function.Injective (fun x : Sites .d2 L => x + a) := fun _ _ h => add_right_cancel h
  have hsdiff : (B.image (· + a) \ Ω') = (B \ Ω).image (· + a) := by
    rw [← hΩ]; ext z; simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hn ((add_right_cancel hyx) ▸ hy)⟩
  have hinter : (B.image (· + a) ∩ Ω') = (B ∩ Ω).image (· + a) := by
    rw [← hΩ]; ext z; simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      exact ⟨x, ⟨hx, (add_right_cancel hyx) ▸ hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
  have htr : p.localTrace B = p'.localTrace (B.image (· + a)) := by
    unfold Pair.localTrace
    rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by rw [hΓ x x i i]
  have hfull : Outside.untruncFull R η Ω p B ↔ Outside.untruncFull R η Ω' p' (B.image (· + a)) := by
    unfold Outside.untruncFull
    rw [hsdiff, Finset.card_image_of_injective _ hinj]
    refine and_congr_right fun _ => exists_congr fun χ => and_congr_right fun _ => ?_
    have hbloch : (∑ x ∈ B.image (· + a), ∑ j : Fin 3, (blochVec (p'.χ x) j - blochVec χ j) ^ 2) =
        ∑ x ∈ B, ∑ j : Fin 3, (blochVec (p.χ x) j - blochVec χ j) ^ 2 := by
      rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      exact Finset.sum_congr rfl fun x _ => by rw [hχ x]
    have htn : Holes.matTraceNorm (Pair.block (d := .d2) B (p.Γ - Pair.ballKernel .d2 L R χ)) =
        Holes.matTraceNorm (Pair.block (d := .d2) (B.image (· + a)) (p'.Γ - Pair.ballKernel .d2 L R χ)) := by
      refine matTraceNorm_shift_eq a _ _ fun x y i j => ?_
      simp only [Pair.block, Matrix.of_apply, Matrix.sub_apply]
      have hmx : x ∈ B ↔ x + a ∈ B.image (· + a) := by
        simp only [Finset.mem_image]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨w, hw, hwa⟩ => (add_right_cancel hwa) ▸ hw⟩
      have hmy : y ∈ B ↔ y + a ∈ B.image (· + a) := by
        simp only [Finset.mem_image]
        exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨w, hw, hwa⟩ => (add_right_cancel hwa) ▸ hw⟩
      have hball : Pair.ballKernel .d2 L R χ (x, i) (y, j) =
          Pair.ballKernel .d2 L R χ (x + a, i) (y + a, j) := by
        simp only [Pair.ballKernel, Matrix.of_apply]
        refine congrArg (· / ((R : ℂ) ^ Dim.d2.toNat))
          (congrArg (rankOneProj χ i j * ·) (congrArg (fermiKernel .d2 (kappaConst .d2)) ?_))
        funext k; simp [Pi.add_apply]
      by_cases hxy : x ∈ B ∧ y ∈ B
      · rw [ite_eq_left hxy, ite_eq_left ⟨hmx.mp hxy.1, hmy.mp hxy.2⟩, hΓ x y i j, hball]
      · rw [ite_eq_right hxy, ite_eq_right fun h => hxy ⟨hmx.mpr h.1, hmy.mpr h.2⟩]
    rw [hbloch, htn]
  have hemp : Outside.untruncEmpty R η Ω p B ↔ Outside.untruncEmpty R η Ω' p' (B.image (· + a)) := by
    unfold Outside.untruncEmpty
    rw [hinter, Finset.card_image_of_injective _ hinj, htr]
  exact ⟨hfull, hemp, by unfold Outside.untruncBad; rw [hfull, hemp], htr⟩

lemma cube_image_add (q : ℕ) (z a : Sites .d2 L) :
    (cube q z).image (· + a) = cube q (z + a) := by
  ext x
  simp only [cube, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩ j
    have := hw j
    simpa [Pi.add_apply] using this
  · intro hx
    refine ⟨x - a, fun j => ?_, sub_add_cancel x a⟩
    have := hx j
    convert this using 2
    simp only [Pi.sub_apply, Pi.add_apply]; ring

lemma cells_large_image_add {R w : ℝ} (K : Cells .d2 L R w) (z a : Sites .d2 L) :
    (K.large z).image (· + a) = K.large (z + a) := by
  ext x
  simp only [Cells.large, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩ j
    obtain ⟨m, hm1, hm2, hm3⟩ := hu j
    refine ⟨m, ?_, hm2, hm3⟩
    rw [hm1]; simp only [Pi.add_apply]; ring
  · intro hx
    refine ⟨x - a, fun j => ?_, sub_add_cancel x a⟩
    obtain ⟨m, hm1, hm2, hm3⟩ := hx j
    refine ⟨m, ?_, hm2, hm3⟩
    rw [hm1]; simp only [Pi.sub_apply, Pi.add_apply]; ring

lemma mem_corners_add_of_dvd {k q : ℕ} (hkq : k ∣ q) (hL : q ∣ L)
    {z Q : Sites .d2 L} (hz : z ∈ corners .d2 L k) (hQ : Q ∈ corners .d2 L q) :
    z + Q ∈ corners .d2 L k := by
  have hQ' : Q ∈ corners .d2 L k := by
    simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    intro j; exact dvd_trans hkq (hQ j)
  simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at hz hQ' ⊢
  intro j
  have hkL : k ∣ L := dvd_trans hkq hL
  obtain ⟨a, ha⟩ := hz j
  obtain ⟨b, hb⟩ := hQ' j
  have hval : ((z + Q) j).val = (z j).val + (Q j).val - L * (((z j).val + (Q j).val) / L) := by
    change (z j + Q j).val = _
    rw [ZMod.val_add, Nat.mod_def]
  have h1 : k ∣ (z j).val + (Q j).val := ⟨a + b, by linarith⟩
  have h2 : k ∣ L * (((z j).val + (Q j).val) / L) := dvd_mul_of_dvd_left hkL _
  rw [hval]
  exact Nat.dvd_sub h1 h2

lemma partSingleMean2D_untrunc_shift_corner {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (τ η : ℝ) (Φ : Wave .d2 L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    partSingleMean2D p l (translateWave Q Φ) (fun P ω =>
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex (translateWave Q Φ)) ω) (cube q 0)) =
      partSingleMean2D p l Φ (fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex Φ) ω) (cube q Q)) ∧
    partSingleMean2D p l (translateWave Q Φ) (fun P ω =>
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex (translateWave Q Φ)) ω) (cube q 0)) =
      partSingleMean2D p l Φ (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex Φ) ω) (cube q Q)) := by
  have hinside_shift : K.inside (cube q Q) = (K.inside (cube q 0)).image (· + Q) := by
    ext z
    simp only [Cells.inside, Cells.origins, hk0, add_zero, Finset.image_id',
      Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hz, hsub⟩
      have hnegQ : -Q ∈ corners .d2 L q := by
        simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
        intro j
        by_cases h0 : Q j = 0
        · simp [h0]
        · have hne : (Q j).val ≠ 0 := fun hv => h0 (by rw [← ZMod.natCast_zmod_val (Q j), hv]; simp)
          have hval : ((-Q) j).val = L - (Q j).val := by
            change (-Q j).val = _
            rw [ZMod.neg_val, ite_eq_right h0]
          rw [hval]
          exact Nat.dvd_sub hL (hQ j)
      refine ⟨z - Q, ⟨?_, ?_⟩, sub_add_cancel z Q⟩
      · simpa [sub_eq_add_neg] using mem_corners_add_of_dvd hkq hL hz hnegQ
      · intro x hx
        have hx' : x + Q ∈ K.box z := by
          have : x + Q ∈ (K.box (z - Q)).image (· + Q) := Finset.mem_image_of_mem _ hx
          rwa [Cells.box, cube_image_add, sub_add_cancel] at this
        have hxq : x + Q ∈ cube q Q := hsub hx'
        have : x + Q ∈ (cube q 0).image (· + Q) := by rwa [cube_image_add, zero_add]
        rcases Finset.mem_image.mp this with ⟨u, hu, huq⟩
        exact (add_right_cancel huq) ▸ hu
    · rintro ⟨u, ⟨hu, hsub⟩, rfl⟩
      refine ⟨mem_corners_add_of_dvd hkq hL hu hQ, ?_⟩
      intro x hx
      have hx' : x ∈ (K.box u).image (· + Q) := by rwa [Cells.box, cube_image_add]
      rcases Finset.mem_image.mp hx' with ⟨v, hv, rfl⟩
      have : v + Q ∈ (cube q 0).image (· + Q) := Finset.mem_image_of_mem _ (hsub hv)
      rwa [cube_image_add, zero_add] at this
  have hpt : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave Q Φ)) ω) (cube q 0) =
        Outside.untruncEmptyVolume K (2 * η)
          (partNoReadRegion τ (shiftPartDraw Q P) Finset.univ (shiftLabel Q ω))
          (partRawPair (shiftPartDraw Q P) (waveToComplex Φ) (shiftLabel Q ω)) (cube q Q) ∧
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave Q Φ)) ω) (cube q 0) =
        Outside.untruncBadCharge K (2 * η)
          (partNoReadRegion τ (shiftPartDraw Q P) Finset.univ (shiftLabel Q ω))
          (partRawPair (shiftPartDraw Q P) (waveToComplex Φ) (shiftLabel Q ω)) (cube q Q) := by
    intro P ω
    let P' := shiftPartDraw Q P
    let ω' := shiftLabel Q ω
    have hΩ := partNoReadRegion_univ_translateWave τ Q P ω
    have hχ : ∀ x, (partRawPair P (waveToComplex (translateWave Q Φ)) ω).χ x =
        (partRawPair P' (waveToComplex Φ) ω').χ (x + Q) :=
      fun x => partLabelSpinor_translateWave hp h2l Q P ω x
    have hΓ : ∀ x y i j, (partRawPair P (waveToComplex (translateWave Q Φ)) ω).Γ (x, i) (y, j) =
        (partRawPair P' (waveToComplex Φ) ω').Γ (x + Q, i) (y + Q, j) := fun x y i j => by
      simp only [partRawPair_Γ]
      exact partRawDensityMatrix_translateWave hp h2l Q P Φ ω x y i j
    open Classical in
    constructor
    · unfold Outside.untruncEmptyVolume
      rw [hinside_shift, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hp_sh := untruncPredicates_shift_iff (R := R) (η := 2 * η) Q
        (partNoReadRegion τ P Finset.univ ω) (partNoReadRegion τ P' Finset.univ ω')
        (K.large z) (partRawPair P (waveToComplex (translateWave Q Φ)) ω)
        (partRawPair P' (waveToComplex Φ) ω') hΩ hχ hΓ
      rw [cells_large_image_add] at hp_sh
      have hvol : vol .d2 R (K.box z) = vol .d2 R (K.box (z + Q)) := by
        unfold vol Cells.box
        rw [← cube_image_add, Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)]
      rw [hvol]
      by_cases he : Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave Q Φ)) ω) (K.large z)
      · rw [ite_eq_left he, ite_eq_left (hp_sh.2.1.mp he)]
      · rw [ite_eq_right he, ite_eq_right (mt hp_sh.2.1.mpr he)]
    · unfold Outside.untruncBadCharge
      rw [hinside_shift, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hp_sh := untruncPredicates_shift_iff (R := R) (η := 2 * η) Q
        (partNoReadRegion τ P Finset.univ ω) (partNoReadRegion τ P' Finset.univ ω')
        (K.large z) (partRawPair P (waveToComplex (translateWave Q Φ)) ω)
        (partRawPair P' (waveToComplex Φ) ω') hΩ hχ hΓ
      rw [cells_large_image_add] at hp_sh
      rw [hp_sh.2.2.2]
      by_cases hb : Outside.untruncBad R (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave Q Φ)) ω) (K.large z)
      · rw [ite_eq_left hb, ite_eq_left (hp_sh.2.2.1.mp hb)]
      · rw [ite_eq_right hb, ite_eq_right (mt hp_sh.2.2.1.mpr hb)]
  have hstep : ∀ (G₁ G₂ : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ),
      (∀ P ω, G₁ P ω = G₂ (shiftPartDraw Q P) (shiftLabel Q ω)) →
      partSingleMean2D p l (translateWave Q Φ) G₁ = partSingleMean2D p l Φ G₂ := by
    intro G₁ G₂ hG
    unfold partSingleMean2D Law.mean
    refine Fintype.sum_equiv (shiftPartDraw Q) _ _ fun P => ?_
    have hw : (uniformLaw (PartDraw .d2 L p l)).weight P =
        (uniformLaw (PartDraw .d2 L p l)).weight (shiftPartDraw Q P) := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    have hint : ∀ ω, partSpinLabelWeight P (waveToComplex (translateWave Q Φ)) ω * G₁ P ω =
        (fun ω' => partSpinLabelWeight (shiftPartDraw Q P) (waveToComplex Φ) ω' *
          G₂ (shiftPartDraw Q P) ω') (shiftLabel Q ω) := fun ω => by
      rw [partSpinLabelWeight_translateWave hp h2l Q P Φ ω, hG P ω]
    simp_rw [hint]
    exact (measurePreserving_shiftLabel Q).integral_comp'
      (f := shiftLabelMeas Q)
      (g := fun ω' => partSpinLabelWeight (shiftPartDraw Q P) (waveToComplex Φ) ω' *
        G₂ (shiftPartDraw Q P) ω')
  exact ⟨hstep _ _ (fun P ω => (hpt P ω).1), hstep _ _ (fun P ω => (hpt P ω).2)⟩

lemma chiHatQ_translate {q : ℕ} (hL : q ∣ L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    (x : Sites .d2 L) :
    chiHatQ q 0 x = chiHatQ q Q (x + Q) := by
  have htd_shift : ∀ u v : Sites .d2 L, torusMaxDist (u + Q) (v + Q) = torusMaxDist u v := fun u v => by
    unfold torusMaxDist
    refine Finset.sup_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  have hnegQ : -Q ∈ corners .d2 L q := by
    simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    intro j
    by_cases h0' : Q j = 0
    · simp [h0']
    · have hval : ((-Q) j).val = L - (Q j).val := by
        change (-Q j).val = _; rw [ZMod.neg_val, ite_eq_right h0']
      rw [hval]; exact Nat.dvd_sub hL (hQ j)
  have hen : (enlarged .d2 L q 0).image (· + Q) = enlarged .d2 L q Q := by
    ext z
    simp only [enlarged, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨c, ⟨hc, hcd⟩, hwc⟩, rfl⟩
      refine ⟨c + Q, ⟨mem_corners_add_of_dvd dvd_rfl hL hc hQ, ?_⟩, ?_⟩
      · have h1 := htd_shift c 0; rw [zero_add] at h1; rw [h1]; exact hcd
      · rw [← cube_image_add]; exact Finset.mem_image_of_mem _ hwc
    · rintro ⟨c, ⟨hc, hcd⟩, hzc⟩
      refine ⟨z - Q, ⟨c - Q, ⟨by simpa [sub_eq_add_neg] using mem_corners_add_of_dvd dvd_rfl hL hc hnegQ, ?_⟩, ?_⟩,
        sub_add_cancel z Q⟩
      · have h1 : torusMaxDist (c - Q) 0 = torusMaxDist c Q := by
          have := htd_shift (c - Q) 0; simpa [sub_add_cancel, zero_add] using this.symm
        rwa [h1]
      · have h1 : z ∈ (cube q (c - Q)).image (· + Q) := by rwa [cube_image_add, sub_add_cancel]
        rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
        simpa [add_sub_cancel_right] using hu
  have hdist : Whitney.torusDist (enlarged .d2 L q 0) x =
      Whitney.torusDist (enlarged .d2 L q Q) (x + Q) := by
    rw [← hen]
    unfold Whitney.torusDist
    by_cases hne : (enlarged .d2 L q 0).Nonempty
    · have hne' : ((enlarged .d2 L q 0).image (· + Q)).Nonempty := hne.image _
      rw [dite_eq_left hne, dite_eq_left hne', Finset.inf'_image]
      apply le_antisymm
      · exact Finset.le_inf' _ _ fun y hy => by
          change Finset.inf' (enlarged .d2 L q 0) hne (torusMaxDist x) ≤ torusMaxDist (x + Q) (y + Q)
          rw [htd_shift]; exact Finset.inf'_le (f := torusMaxDist x) hy
      · exact Finset.le_inf' _ _ fun y hy => by
          have h := Finset.inf'_le (f := torusMaxDist (x + Q) ∘ (· + Q)) hy
          change _ ≤ torusMaxDist (x + Q) (y + Q) at h
          rwa [htd_shift] at h
    · have hne' : ¬ ((enlarged .d2 L q 0).image (· + Q)).Nonempty := fun h => hne h.of_image
      rw [dite_eq_right hne, dite_eq_right hne']
  unfold chiHatQ chiHatAngle chiHatParam
  rw [hdist]

private lemma bondForm_sum_shift_eq (W : Window) (a : Sites .d2 L)
    (q1 q2 : Pair .d2 L)
    (hqχ : ∀ z, q1.χ z = q2.χ (z + a))
    (hqΓ : ∀ z w i j, q1.Γ (z, i) (w, j) = q2.Γ (z + a, i) (w + a, j))
    (x y x' y' : Sites .d2 L) (hx' : x' = x + a) (hy' : y' = y + a) :
    ∑ k, q1.bondForm W x y (q1.deltaColumn x y k) =
      ∑ k, q2.bondForm W x' y' (q2.deltaColumn x' y' k) := by
  subst hx'; subst hy'
  have hline : ∀ z, q1.line z = q2.line (z + a) := fun z => by
    unfold Pair.line; simp only [ite_true, hqχ z]
  unfold Pair.bondForm
  rw [hline x, hline y]
  split_ifs
  · rw [Outside.sum_sq2_deltaColumn q1, Outside.sum_sq2_deltaColumn q2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hqΓ y y i i, hqΓ y x i i, hqΓ x y i i, hqΓ x x i i]
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Outside.sum_sq2_deltaColumn q1, Outside.sum_sq2_deltaColumn q2,
      Outside.sum_sq2_mulVec_deltaColumn q1, Outside.sum_sq2_mulVec_deltaColumn q2,
      Outside.sum_sq2_mulVec_deltaColumn q1, Outside.sum_sq2_mulVec_deltaColumn q2]
    have h1 : (∑ i : Fin 2, ((q1.Γ (y, i) (y, i)).re - (q1.Γ (y, i) (x, i)).re -
        (q1.Γ (x, i) (y, i)).re + (q1.Γ (x, i) (x, i)).re)) =
        ∑ i : Fin 2, ((q2.Γ (y + a, i) (y + a, i)).re - (q2.Γ (y + a, i) (x + a, i)).re -
        (q2.Γ (x + a, i) (y + a, i)).re + (q2.Γ (x + a, i) (x + a, i)).re) :=
      Finset.sum_congr rfl fun i _ => by rw [hqΓ y y i i, hqΓ y x i i, hqΓ x y i i, hqΓ x x i i]
    have h2 : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
        (∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, M i j₁ * star (M i j₂) *
          (q1.Γ (y, j₁) (y, j₂) - q1.Γ (y, j₁) (x, j₂) - q1.Γ (x, j₁) (y, j₂) + q1.Γ (x, j₁) (x, j₂))).re) =
        ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, M i j₁ * star (M i j₂) *
          (q2.Γ (y + a, j₁) (y + a, j₂) - q2.Γ (y + a, j₁) (x + a, j₂) -
           q2.Γ (x + a, j₁) (y + a, j₂) + q2.Γ (x + a, j₁) (x + a, j₂))).re := fun M =>
      Finset.sum_congr rfl fun i _ => congrArg Complex.re <|
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
          rw [hqΓ y y j₁ j₂, hqΓ y x j₁ j₂, hqΓ x y j₁ j₂, hqΓ x x j₁ j₂]
    rw [h1, h2 (q2.line (x + a)), h2 (q2.line (y + a))]

private lemma qbar_pair_shift_eq (W : Window) (R : ℝ) (a : Sites .d2 L)
    (q1 q2 : Pair .d2 L)
    (hqχ : ∀ x, q1.χ x = q2.χ (x + a))
    (hqΓ : ∀ x y i j, q1.Γ (x, i) (y, j) = q2.Γ (x + a, i) (y + a, j)) :
    q1.qbar W R Finset.univ = q2.qbar W R Finset.univ := by
  unfold Pair.qbar
  refine Finset.sum_congr rfl fun dir _ => ?_
  refine congrArg (HubbardFerro.scaleAvg W.n W.s) (funext fun t => ?_)
  unfold Pair.shifted
  refine congrArg (((R / (t : ℝ)) ^ 2) * ·) ?_
  refine Finset.sum_bij (fun x _ => x + a) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun y _ => ⟨y - a, Finset.mem_univ _, sub_add_cancel y a⟩) fun x _ => ?_
  simp only [Finset.mem_univ, ↓reduceIte]
  exact bondForm_sum_shift_eq W a q1 q2 hqχ hqΓ x _ (x + a) _ rfl
    (by funext k; simp only [Pi.add_apply]; ring)

lemma qbar_scalePair_shift_eq (W : Window) (R : ℝ) (a : Sites .d2 L)
    (p p' : Pair .d2 L) (u u' : Sites .d2 L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ x, u' x ∈ Set.Icc (0 : ℝ) 1)
    (hu_eq : ∀ x, u x = u' (x + a))
    (hχ : ∀ x, p.χ x = p'.χ (x + a))
    (hΓ : ∀ x y i j, p.Γ (x, i) (y, j) = p'.Γ (x + a, i) (y + a, j)) :
    (Absorb.scalePair p u hu).qbar W R Finset.univ =
      (Absorb.scalePair p' u' hu').qbar W R Finset.univ :=
  qbar_pair_shift_eq W R a (Absorb.scalePair p u hu) (Absorb.scalePair p' u' hu')
    hχ (fun x y i j => by
      change (Outside.scalePair p u hu).Γ (x, i) (y, j) = (Outside.scalePair p' u' hu').Γ (x + a, i) (y + a, j)
      rw [Outside.scalePair_Γ_apply, Outside.scalePair_Γ_apply, hu_eq x, hu_eq y, hΓ x y i j])

lemma weightedKinetic_translateWave_shift (R : ℝ) (a : Sites .d2 L)
    (u u' : Sites .d2 L → ℝ) (hu_eq : ∀ x, u x = u' (x + a)) (Φ : Wave .d2 L) :
    Absorb.weightedKinetic .d2 R u (translateWave a Φ) = Absorb.weightedKinetic .d2 R u' Φ := by
  unfold Absorb.weightedKinetic
  congr 1
  have hcancel : ∀ u v : Sites .d2 L, u + a = v + a → u = v := fun u v h => by
    simpa [add_sub_cancel_right] using congrArg (· - a) h
  have hadj_iff : ∀ x y : Sites .d2 L,
      (torusGraph 2 L).Adj (x + a) (y + a) ↔ (torusGraph 2 L).Adj x y := fun x y => by
    simp only [torusGraph]
    constructor
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inl ?_⟩
        exact hcancel _ _ (hj.trans (by abel))
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inr ?_⟩
        exact hcancel _ _ (hj.trans (by abel))
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (hcancel _ _ h), j, Or.inl ?_⟩
        rw [hj]; abel
      · refine ⟨fun h => hne (hcancel _ _ h), j, Or.inr ?_⟩
        rw [hj]; abel
  have hmap : bonds .d2 L (Finset.univ : Region .d2 L) =
      (bonds .d2 L (Finset.univ : Region .d2 L)).image (fun e => (e.1 + a, e.2 + a)) := by
    ext ⟨u₁, v₁⟩
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hadj
      have hadj2 : (torusGraph 2 L).Adj u₁ v₁ := hadj
      refine ⟨(u₁ - a, v₁ - a), (hadj_iff (u₁ - a) (v₁ - a)).mp (by simpa [sub_add_cancel] using hadj2),
        Prod.ext (sub_add_cancel u₁ a) (sub_add_cancel v₁ a)⟩
    · rintro ⟨⟨x, y⟩, hadj, hEq⟩
      cases hEq; exact (hadj_iff x y).mpr hadj
  conv_rhs => rw [hmap]
  rw [Finset.sum_image (fun e₁ _ e₂ _ h =>
    Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  let eqC : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  unfold Absorb.weightedOrdCost
  refine Fintype.sum_equiv eqC _ _ fun η => ?_
  have he : eqC η = translateConf a η := rfl
  rw [he, hu_eq e.1, hu_eq e.2]
  have hx_iff : η e.1 = none ↔ translateConf a η (e.1 + a) = none := by simp [translateConf]
  have hy_iff : η e.2 = none ↔ translateConf a η (e.2 + a) = none := by simp [translateConf]
  by_cases hx : η e.1 = none
  · rw [ite_eq_left hx, ite_eq_left (hx_iff.mp hx)]
    by_cases hy : η e.2 = none
    · rw [ite_eq_left hy, ite_eq_left (hy_iff.mp hy)]
      unfold translateWave
      rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
        show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
    · rw [ite_eq_right hy, ite_eq_right (mt hy_iff.mpr hy)]
      congr 2
      let g₁ := translateGauge a (holes (swapAt e.1 e.2 η))
      let g₀ := translateGauge a (holes η)
      have hg₁ : g₁ * g₁ = 1 := translateGauge_sq a _
      have hsign : holeSign (shiftSignRule a) e.1 e.2 η =
          g₁ * g₀ * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η :=
        JointState.pairGauge_holeSign (stdSign (Sites .d2 L)) (shiftSignRule a) hx hy
      have hfac : u' (e.2 + a) • translateWave a Φ (swapAt e.1 e.2 η) -
            (u' (e.1 + a) * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η) • translateWave a Φ η =
          g₁ * (u' (e.2 + a) • Φ (swapAt (e.1 + a) (e.2 + a) (translateConf a η)) -
            (u' (e.1 + a) * holeSign (stdSign (Sites .d2 L)) (e.1 + a) (e.2 + a) (translateConf a η)) •
              Φ (translateConf a η)) := by
        unfold translateWave
        have hts : Φ (translateConf a (swapAt e.1 e.2 η)) =
            Φ (swapAt (e.1 + a) (e.2 + a) (translateConf a η)) := by
          congr 1; exact translateConf_swapAt a e.1 e.2 η
        have hhs : holeSign (stdSign (Sites .d2 L)) (e.1 + a) (e.2 + a) (translateConf a η) =
            holeSign (shiftSignRule a) e.1 e.2 η := holeSign_translateConf a e.1 e.2 η
        rw [hts, hhs, hsign]
        simp only [smul_eq_mul]
        change u' (e.2 + a) * (g₁ * Φ (swapAt (e.1 + a) (e.2 + a) (translateConf a η))) -
            (u' (e.1 + a) * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η) * (g₀ * Φ (translateConf a η)) =
          g₁ * (u' (e.2 + a) * Φ (swapAt (e.1 + a) (e.2 + a) (translateConf a η)) -
            (u' (e.1 + a) * (g₁ * g₀ * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η)) * Φ (translateConf a η))
        linear_combination
          (u' (e.1 + a) * g₀ * holeSign (stdSign (Sites .d2 L)) e.1 e.2 η * Φ (translateConf a η)) * hg₁
      have hg₁_abs : ‖g₁‖ = 1 := by
        rw [Real.norm_eq_abs]
        have hsq : |g₁| ^ 2 = 1 := by rw [sq_abs, sq]; exact hg₁
        nlinarith [abs_nonneg g₁]
      rw [hfac, norm_mul, hg₁_abs, one_mul]
  · rw [ite_eq_right hx, ite_eq_right (mt hx_iff.mpr hx)]

lemma D_pos_phys_translateWave {p₁ l₁ q : ℕ} [NeZero p₁]
    (hp₁ : CellParams L p₁ l₁) (h2l₁ : 2 * l₁ ≤ L) (hL : q ∣ L)
    (W : Window) (R : ℝ) (Φ : Wave .d2 L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    D_pos_phys p₁ l₁ q W R (translateWave Q Φ) 0 = D_pos_phys p₁ l₁ q W R Φ Q := by
  have hDQ : D_Q_phys p₁ l₁ q W R (translateWave Q Φ) 0 = D_Q_phys p₁ l₁ q W R Φ Q := by
    unfold D_Q_phys D_chi
    rw [weightedKinetic_translateWave_shift R Q (chiHatQ q 0) (chiHatQ q Q)
      (fun x => chiHatQ_translate hL hQ x) Φ]
    refine congrArg (fun x : ℝ => Absorb.weightedKinetic .d2 R (chiHatQ q Q) Φ - x) ?_
    unfold partSingleMean2D Law.mean
    refine Fintype.sum_equiv (shiftPartDraw Q) _ _ fun P => ?_
    have hw : (uniformLaw (PartDraw .d2 L p₁ l₁)).weight P =
        (uniformLaw (PartDraw .d2 L p₁ l₁)).weight (shiftPartDraw Q P) := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    have hint : ∀ ω, partSpinLabelWeight P (waveToComplex (translateWave Q Φ)) ω *
        (Absorb.scalePair (partRawPair P (waveToComplex (translateWave Q Φ)) ω)
          (chiHatQ q 0) (chiHatQ_mem_Icc q 0)).qbar W R Finset.univ =
        (fun ω' => partSpinLabelWeight (shiftPartDraw Q P) (waveToComplex Φ) ω' *
          (Absorb.scalePair (partRawPair (shiftPartDraw Q P) (waveToComplex Φ) ω')
            (chiHatQ q Q) (chiHatQ_mem_Icc q Q)).qbar W R Finset.univ) (shiftLabelMeas Q ω) := fun ω => by
      rw [partSpinLabelWeight_translateWave hp₁ h2l₁ Q P Φ ω]
      refine congrArg (_ * ·) ?_
      exact qbar_scalePair_shift_eq W R Q _ _ _ _ _ _
        (fun x => chiHatQ_translate hL hQ x)
        (fun x => partLabelSpinor_translateWave hp₁ h2l₁ Q P ω x)
        (fun x y i j => by simp only [partRawPair_Γ]; exact partRawDensityMatrix_translateWave hp₁ h2l₁ Q P Φ ω x y i j)
    simp_rw [hint]
    exact (measurePreserving_shiftLabel Q).integral_comp'
      (f := shiftLabelMeas Q)
      (g := fun ω' => partSpinLabelWeight (shiftPartDraw Q P) (waveToComplex Φ) ω' *
        (Absorb.scalePair (partRawPair (shiftPartDraw Q P) (waveToComplex Φ) ω')
          (chiHatQ q Q) (chiHatQ_mem_Icc q Q)).qbar W R Finset.univ)
  unfold D_pos_phys
  exact congrArg (max 0) hDQ

/-! ### Part 4: Exact corner-sum identities for `nuEmpty2D`, `nuBad2D`, `nuD2D` -/

lemma card_corners_mul_s1_sq {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : 0 < q) (hL : q ∣ L) :
    ((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2 = vol .d2 R (Finset.univ : Region .d2 L) := by
  have hcov : (corners .d2 L q).biUnion (cube q) = Finset.univ := Absorb.biUnion_corners_cube hq
  have hdisj : ((corners .d2 L q) : Set (Sites .d2 L)).PairwiseDisjoint (cube q) := by
    intro a ha b hb hne
    change Disjoint (cube q a) (cube q b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have h1 := Whitney.eq_cornerOf_of_mem_cube hL ha hxa
    have h2 := Whitney.eq_cornerOf_of_mem_cube hL hb hxb
    exact hne (h1.trans h2.symm)
  have hcard_cube : ∀ a ∈ corners .d2 L q, (cube q a).card = q ^ 2 := fun a _ =>
    cube_card q (Nat.le_of_dvd (NeZero.pos L) hL) a
  have htot : (corners .d2 L q).card * q ^ 2 = (Finset.univ : Region .d2 L).card := by
    rw [← hcov, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl hcard_cube, Finset.sum_const, smul_eq_mul]
  change ((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2 =
    ((Finset.univ : Region .d2 L).card : ℝ) / R ^ 2
  rw [← htot]
  push_cast
  field_simp [hR.ne']

private lemma dvd_val_sub_of_dvd {k : ℕ} (hkL : k ∣ L) {a b : ZMod L}
    (ha : k ∣ a.val) (hb : k ∣ b.val) : k ∣ (a - b).val := by
  have hsub : (a - b).val = (a.val + (L - b.val)) % L := by
    rw [sub_eq_add_neg, ZMod.val_add]
    by_cases h0 : b = 0
    · subst h0; simp
    · rw [ZMod.neg_val, ite_eq_right h0]
  rw [hsub, Nat.mod_def]
  have h1 : k ∣ a.val + (L - b.val) := dvd_add ha (Nat.dvd_sub hkL hb)
  have h2 : k ∣ L * ((a.val + (L - b.val)) / L) := dvd_mul_of_dvd_left hkL _
  exact Nat.dvd_sub h1 h2

lemma sum_corners_untruncEmptyVolume {R w : ℝ} {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (η : ℝ) (Ω : Region .d2 L) (p : Pair .d2 L) :
    ∑ Q ∈ corners .d2 L q, Outside.untruncEmptyVolume K η Ω p (cube q Q) =
      Outside.untruncEmptyVolume K η Ω p Finset.univ := by
  open Classical in
  have hpart : ∀ z ∈ K.origins, ∃! Q ∈ corners .d2 L q, z ∈ K.inside (cube q Q) := by
    intro z hz
    have hz_cor : z ∈ corners .d2 L K.k := by simpa [Cells.origins, hk0] using hz
    let Q := Whitney.cornerOf q z
    have hQ : Q ∈ corners .d2 L q := Whitney.cornerOf_mem_corners z
    have hz_box_sub : K.box z ⊆ cube q Q := by
      intro x hx
      have hzk := Whitney.mem_cube_cornerOf hq z
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx hzk ⊢
      intro j
      have h1 : K.k ∣ (z j - Q j).val := by
        have hz_d := (Finset.mem_filter.mp hz_cor).2 j
        have hQ_d := dvd_trans hkq ((Finset.mem_filter.mp hQ).2 j)
        exact dvd_val_sub_of_dvd (dvd_trans hkq hL) hz_d hQ_d
      have hlt1 : (z j - Q j).val < q := hzk j
      have hlt2 : (x j - z j).val < K.k := hx j
      obtain ⟨m, hm⟩ := h1
      obtain ⟨t, ht⟩ := hkq
      have hm_lt : m < t := by nlinarith [K.pos]
      have hsum_lt : (z j - Q j).val + (x j - z j).val < q := by nlinarith [K.pos]
      have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
      have hval : (x j - Q j).val = (z j - Q j).val + (x j - z j).val := by
        have heq : x j - Q j = (z j - Q j) + (x j - z j) := by ring
        rw [heq, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨Q, ⟨hQ, Finset.mem_filter.mpr ⟨hz, hz_box_sub⟩⟩, ?_⟩
    rintro Q' ⟨hQ', hmem'⟩
    have hz_in_box : z ∈ K.box z := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; simpa using K.pos
    have hz_in_Q' : z ∈ cube q Q' := (Finset.mem_filter.mp hmem').2 hz_in_box
    exact (Whitney.eq_cornerOf_of_mem_cube hL hQ' hz_in_Q')
  have hdisj : ((corners .d2 L q) : Set (Sites .d2 L)).PairwiseDisjoint (fun Q => K.inside (cube q Q)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint (K.inside (cube q Q₁)) (K.inside (cube q Q₂))
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hz0 : z ∈ K.origins := (Finset.mem_filter.mp hz₁).1
    obtain ⟨_, _, huniq⟩ := hpart z hz0
    exact hne ((huniq Q₁ ⟨hQ₁, hz₁⟩).trans (huniq Q₂ ⟨hQ₂, hz₂⟩).symm)
  have hcov : (corners .d2 L q).biUnion (fun Q => K.inside (cube q Q)) = K.inside Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, Cells.inside, Finset.mem_filter, Finset.subset_univ, and_true]
    constructor
    · rintro ⟨_, _, hz, _⟩; exact hz
    · intro hz
      obtain ⟨Q, ⟨hQ, hmem⟩, _⟩ := hpart z hz
      exact ⟨Q, hQ, Finset.mem_filter.mp hmem⟩
  unfold Outside.untruncEmptyVolume
  rw [← Finset.sum_biUnion hdisj, hcov]

lemma sum_corners_untruncBadCharge {R w : ℝ} {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (η : ℝ) (Ω : Region .d2 L) (p : Pair .d2 L) :
    ∑ Q ∈ corners .d2 L q, Outside.untruncBadCharge K η Ω p (cube q Q) =
      Outside.untruncBadCharge K η Ω p Finset.univ := by
  open Classical in
  have hpart : ∀ z ∈ K.origins, ∃! Q ∈ corners .d2 L q, z ∈ K.inside (cube q Q) := by
    intro z hz
    have hz_cor : z ∈ corners .d2 L K.k := by simpa [Cells.origins, hk0] using hz
    let Q := Whitney.cornerOf q z
    have hQ : Q ∈ corners .d2 L q := Whitney.cornerOf_mem_corners z
    have hz_box_sub : K.box z ⊆ cube q Q := by
      intro x hx
      have hzk := Whitney.mem_cube_cornerOf hq z
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx hzk ⊢
      intro j
      have h1 : K.k ∣ (z j - Q j).val := by
        have hz_d := (Finset.mem_filter.mp hz_cor).2 j
        have hQ_d := dvd_trans hkq ((Finset.mem_filter.mp hQ).2 j)
        exact dvd_val_sub_of_dvd (dvd_trans hkq hL) hz_d hQ_d
      have hlt1 : (z j - Q j).val < q := hzk j
      have hlt2 : (x j - z j).val < K.k := hx j
      obtain ⟨m, hm⟩ := h1
      obtain ⟨t, ht⟩ := hkq
      have hm_lt : m < t := by nlinarith [K.pos]
      have hsum_lt : (z j - Q j).val + (x j - z j).val < q := by nlinarith [K.pos]
      have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
      have hval : (x j - Q j).val = (z j - Q j).val + (x j - z j).val := by
        have heq : x j - Q j = (z j - Q j) + (x j - z j) := by ring
        rw [heq, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨Q, ⟨hQ, Finset.mem_filter.mpr ⟨hz, hz_box_sub⟩⟩, ?_⟩
    rintro Q' ⟨hQ', hmem'⟩
    have hz_in_box : z ∈ K.box z := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; simpa using K.pos
    have hz_in_Q' : z ∈ cube q Q' := (Finset.mem_filter.mp hmem').2 hz_in_box
    exact (Whitney.eq_cornerOf_of_mem_cube hL hQ' hz_in_Q')
  have hdisj : ((corners .d2 L q) : Set (Sites .d2 L)).PairwiseDisjoint (fun Q => K.inside (cube q Q)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint (K.inside (cube q Q₁)) (K.inside (cube q Q₂))
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hz0 : z ∈ K.origins := (Finset.mem_filter.mp hz₁).1
    obtain ⟨_, _, huniq⟩ := hpart z hz0
    exact hne ((huniq Q₁ ⟨hQ₁, hz₁⟩).trans (huniq Q₂ ⟨hQ₂, hz₂⟩).symm)
  have hcov : (corners .d2 L q).biUnion (fun Q => K.inside (cube q Q)) = K.inside Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, Cells.inside, Finset.mem_filter, Finset.subset_univ, and_true]
    constructor
    · rintro ⟨_, _, hz, _⟩; exact hz
    · intro hz
      obtain ⟨Q, ⟨hQ, hmem⟩, _⟩ := hpart z hz
      exact ⟨Q, hQ, Finset.mem_filter.mp hmem⟩
  unfold Outside.untruncBadCharge
  rw [← Finset.sum_biUnion hdisj, hcov]

/-- Exact global identity for `nuEmpty2D`:
`nuEmpty2D p l q K τ η Φ * vol(univ) = 𝔼_a [partSingleMean2D p l (T_a Φ) (untruncEmptyVolume ... univ)]`. -/
theorem nuEmpty2D_mul_vol_eq {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (τ η : ℝ) (Φ : Wave .d2 L) :
    nuEmpty2D p l q K τ η Φ * vol .d2 R (Finset.univ : Region .d2 L) =
      (Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ) := by
  have hs1 : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  rw [← card_corners_mul_s1_sq hR hq hL]
  unfold nuEmpty2D
  have hlhs : ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2) *
      (((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2) =
      ∑ Q ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean fun a =>
          partSingleMean2D p l (translateWave a Φ) (fun P ω =>
            Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
              (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Law.mean
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hs1.ne']
  rw [hlhs]
  have hQ_eq : ∀ Q ∈ corners .d2 L q,
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0))) =
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q))) := by
    intro Q hQ
    unfold Law.mean
    refine (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
      (Outside.unifSiteLaw .d2 L).weight a *
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)))).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Outside.unifSiteLaw .d2 L).weight (a + Q) *
        partSingleMean2D p l (translateWave (a + Q) Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave (a + Q) Φ)) ω) (cube q 0)) = _
    have hw : (Outside.unifSiteLaw .d2 L).weight (a + Q) = (Outside.unifSiteLaw .d2 L).weight a := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    obtain ⟨s, hs, htw⟩ := translateWave_add_eq_smul a Q Φ
    rw [htw]
    have hsm : partSingleMean2D p l (fun η => s * translateWave Q (translateWave a Φ) η) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (fun η => s * translateWave Q (translateWave a Φ) η)) ω) (cube q 0)) =
        partSingleMean2D p l (translateWave Q (translateWave a Φ)) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave Q (translateWave a Φ))) ω) (cube q 0)) := by
      unfold partSingleMean2D Law.mean
      refine Finset.sum_congr rfl fun P _ => congrArg _ <|
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only; rw [partSpinLabelWeight_smul P hs, partRawPair_smul P hs])
    rw [hsm]
    exact (partSingleMean2D_untrunc_shift_corner hp h2l hL K hkq hk0 τ η (translateWave a Φ) hQ).1
  rw [Finset.sum_congr rfl hQ_eq]
  unfold Law.mean partSingleMean2D
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  unfold Law.mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  have hint : ∀ Q ∈ corners .d2 L q, Integrable (fun ω =>
      partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω *
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun Q _ => by
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω *
        Outside.untruncEmptyVolume K (2 * η) Ω₀
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q)) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P (waveToComplex (translateWave a Φ))
      (measurable_part_badCharge_and_empty K η P Ω₀ (cube q Q) (waveToComplex (translateWave a Φ))).2.2.1
      (M := vol .d2 R (Finset.univ : Region .d2 L)) fun ω => ?_
    classical
    rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
      split_ifs
      · unfold vol; positivity
      · exact le_rfl)]
    unfold Outside.untruncEmptyVolume
    have hle : ∑ z ∈ K.inside (cube q Q),
        (if Outside.untruncEmpty R (2 * η) Ω₀ (partRawPair P (waveToComplex (translateWave a Φ)) ω) (K.large z)
         then vol .d2 R (K.box z) else 0) ≤
        ∑ z ∈ K.origins, vol .d2 R (K.box z) := by
      refine (Finset.sum_le_sum fun z _ => by
        split_ifs
        · exact le_rfl
        · unfold vol; positivity).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by unfold vol; positivity)
    refine hle.trans (le_of_eq ?_)
    have hdisj : (K.origins : Set (Sites .d2 L)).PairwiseDisjoint K.box := by
      intro c₁ hc₁ c₂ hc₂ hne
      change Disjoint (K.box c₁) (K.box c₂)
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases Finset.mem_image.mp hc₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨z₂, hz₂, rfl⟩
      have h1 : x - K.offset ∈ cube K.k z₁ := by
        simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ ⊢
        intro j; convert hx₁ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
      have h2 : x - K.offset ∈ cube K.k z₂ := by
        simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂ ⊢
        intro j; convert hx₂ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
      exact hne (by rw [(Whitney.eq_cornerOf_of_mem_cube K.divides hz₁ h1).trans
        (Whitney.eq_cornerOf_of_mem_cube K.divides hz₂ h2).symm])
    unfold vol
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdisj, GluePrice.cells_origins_biUnion_box]
  change (∑ Q ∈ corners .d2 L q, ∫ ω, partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω *
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = _
  rw [← MeasureTheory.integral_finsetSum _ hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← Finset.mul_sum, sum_corners_untruncEmptyVolume hq hL K hkq hk0]

/-- Every `Pair .d2 L` has local trace bounded by the region cardinality. -/
lemma localTrace_le_card_2d (p : Pair .d2 L) (B : Region .d2 L) :
    p.localTrace B ≤ (B.card : ℝ) := by
  unfold Pair.localTrace
  calc ∑ x ∈ B, ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re
      ≤ ∑ x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        have hle : ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re ≤
            ∑ i : Fin 2, (spinProjection p.Ω p.χ (x, i) (x, i)).re :=
          Finset.sum_le_sum fun i _ => by
            have h := (Complex.nonneg_iff.mp (p.cap.diag_nonneg (i := (x, i)))).1
            simp only [Matrix.sub_apply, Complex.sub_re] at h
            change 0 ≤ (spinProjection p.Ω p.χ (x, i) (x, i)).re - (p.Γ (x, i) (x, i)).re at h
            linarith
        refine hle.trans ?_
        simp only [spinProjection, Matrix.of_apply, rankOneProj]
        split_ifs
        · have hu := p.unit x
          have hre : ∀ i : Fin 2, (p.χ x i * star (p.χ x i)).re = ‖p.χ x i‖ ^ 2 := fun i => by
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          simp_rw [hre]; exact hu.le
        · simp
    _ = (B.card : ℝ) := by simp

/-- Exact global identity for `nuBad2D`:
`nuBad2D p l q K τ η Φ * vol(univ) = 𝔼_a [partSingleMean2D p l (T_a Φ) (untruncBadCharge ... univ)]`. -/
theorem nuBad2D_mul_vol_eq {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (τ η : ℝ) (Φ : Wave .d2 L) :
    nuBad2D p l q K τ η Φ * vol .d2 R (Finset.univ : Region .d2 L) =
      (Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) Finset.univ) := by
  have hs1 : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  rw [← card_corners_mul_s1_sq hR hq hL]
  unfold nuBad2D
  have hlhs : ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2) *
      (((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2) =
      ∑ Q ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean fun a =>
          partSingleMean2D p l (translateWave a Φ) (fun P ω =>
            Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
              (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Law.mean
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hs1.ne']
  rw [hlhs]
  have hQ_eq : ∀ Q ∈ corners .d2 L q,
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0))) =
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q))) := by
    intro Q hQ
    unfold Law.mean
    refine (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
      (Outside.unifSiteLaw .d2 L).weight a *
        partSingleMean2D p l (translateWave a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q 0)))).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Outside.unifSiteLaw .d2 L).weight (a + Q) *
        partSingleMean2D p l (translateWave (a + Q) Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave (a + Q) Φ)) ω) (cube q 0)) = _
    have hw : (Outside.unifSiteLaw .d2 L).weight (a + Q) = (Outside.unifSiteLaw .d2 L).weight a := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    obtain ⟨s, hs, htw⟩ := translateWave_add_eq_smul a Q Φ
    rw [htw]
    have hsm : partSingleMean2D p l (fun η => s * translateWave Q (translateWave a Φ) η) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (fun η => s * translateWave Q (translateWave a Φ) η)) ω) (cube q 0)) =
        partSingleMean2D p l (translateWave Q (translateWave a Φ)) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (waveToComplex (translateWave Q (translateWave a Φ))) ω) (cube q 0)) := by
      unfold partSingleMean2D Law.mean
      refine Finset.sum_congr rfl fun P _ => congrArg _ <|
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only; rw [partSpinLabelWeight_smul P hs, partRawPair_smul P hs])
    rw [hsm]
    exact (partSingleMean2D_untrunc_shift_corner hp h2l hL K hkq hk0 τ η (translateWave a Φ) hQ).2
  rw [Finset.sum_congr rfl hQ_eq]
  unfold Law.mean partSingleMean2D
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  unfold Law.mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  have hint : ∀ Q ∈ corners .d2 L q, Integrable (fun ω =>
      partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω *
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun Q _ => by
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω *
        Outside.untruncBadCharge K (2 * η) Ω₀
          (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q)) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P (waveToComplex (translateWave a Φ))
      (measurable_part_badCharge_and_empty K η P Ω₀ (cube q Q) (waveToComplex (translateWave a Φ))).1
      (M := (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ))) fun ω => ?_
    classical
    rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
      · exact le_rfl)]
    unfold Outside.untruncBadCharge
    have hle : ∑ z ∈ K.inside (cube q Q),
        (if Outside.untruncBad R (2 * η) Ω₀ (partRawPair P (waveToComplex (translateWave a Φ)) ω) (K.large z)
         then 1 + (partRawPair P (waveToComplex (translateWave a Φ)) ω).localTrace (K.large z) else 0) ≤
        ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      split_ifs
      · have htr_le : (partRawPair P (waveToComplex (translateWave a Φ)) ω).localTrace (K.large z) ≤
            (torusSites .d2 L : ℝ) := by
          have h1 := localTrace_le_card_2d (partRawPair P (waveToComplex (translateWave a Φ)) ω) (K.large z)
          have h2 : (K.large z).card ≤ torusSites .d2 L := by
            simpa [Finset.card_univ, card_site, torusSites] using Finset.card_le_card (Finset.subset_univ (K.large z))
          exact h1.trans (Nat.cast_le.mpr h2)
        linarith
      · positivity
    have hconst : ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) =
        (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hle, hconst]
  change (∑ Q ∈ corners .d2 L q, ∫ ω, partSpinLabelWeight P (waveToComplex (translateWave a Φ)) ω *
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (waveToComplex (translateWave a Φ)) ω) (cube q Q)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = _
  rw [← MeasureTheory.integral_finsetSum _ hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← Finset.mul_sum, sum_corners_untruncBadCharge hq hL K hkq hk0]

/-- Exact global identity for `nuD2D`:
`nuD2D p₁ l₁ q W R Φ * vol(univ) = 𝔼_a [∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R (T_a Φ) Q]`. -/
theorem nuD2D_mul_vol_eq {p₁ l₁ q : ℕ} [NeZero p₁] {R : ℝ}
    (hR : 0 < R) (hq : 0 < q) (hp₁ : CellParams L p₁ l₁) (h2l₁ : 2 * l₁ ≤ L) (hL : q ∣ L)
    (W : Window) (Φ : Wave .d2 L) :
    nuD2D p₁ l₁ q W R Φ * vol .d2 R (Finset.univ : Region .d2 L) =
      (Outside.unifSiteLaw .d2 L).mean fun a =>
        ∑ Q ∈ corners .d2 L q, D_pos_phys p₁ l₁ q W R (translateWave a Φ) Q := by
  have hs1 : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  rw [← card_corners_mul_s1_sq hR hq hL]
  unfold nuD2D
  have hlhs : ((Outside.unifSiteLaw .d2 L).mean fun a =>
        D_pos_phys p₁ l₁ q W R (translateWave a Φ) 0 / ((q : ℝ) / R) ^ 2) *
      (((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2) =
      ∑ Q ∈ corners .d2 L q,
        (Outside.unifSiteLaw .d2 L).mean fun a =>
          D_pos_phys p₁ l₁ q W R (translateWave a Φ) 0 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Law.mean
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hs1.ne']
  rw [hlhs]
  have hQ_eq : ∀ Q ∈ corners .d2 L q,
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        D_pos_phys p₁ l₁ q W R (translateWave a Φ) 0) =
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        D_pos_phys p₁ l₁ q W R (translateWave a Φ) Q) := by
    intro Q hQ
    unfold Law.mean
    refine (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
      (Outside.unifSiteLaw .d2 L).weight a *
        D_pos_phys p₁ l₁ q W R (translateWave a Φ) 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Outside.unifSiteLaw .d2 L).weight (a + Q) *
        D_pos_phys p₁ l₁ q W R (translateWave (a + Q) Φ) 0 = _
    have hw : (Outside.unifSiteLaw .d2 L).weight (a + Q) = (Outside.unifSiteLaw .d2 L).weight a := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    obtain ⟨s, hs, htw⟩ := translateWave_add_eq_smul a Q Φ
    rw [htw, D_pos_phys_smul W R hs]
    exact D_pos_phys_translateWave hp₁ h2l₁ hL W R (translateWave a Φ) hQ
  rw [Finset.sum_congr rfl hQ_eq]
  unfold Law.mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

end SignAndTranslateCovariance

end SquareTJ.GlueCov2D
