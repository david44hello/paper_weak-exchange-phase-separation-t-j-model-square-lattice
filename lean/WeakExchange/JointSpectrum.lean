-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointSelection

/-! # A measurable eigensystem for a variable positive contraction

Select both a frame and occupations simultaneously. Recording the Gram
matrix as a second output lets us work on a product of compact disks and
intervals, including at eigenvalue collisions.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.JointState
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SpectralBox (ι : Type*) :=
  (ι → ι → ↥(Metric.closedBall (0 : ℂ) 1)) × (ι → Set.Icc (0 : ℝ) 1)

def frame (k : SpectralBox ι) : Matrix ι ι ℂ := Matrix.of fun i j => (k.1 i j).val

def spectrumMap (k : SpectralBox ι) : (ι → ι → ℂ) × (ι → ι → ℂ) :=
  ((fun i j => ∑ m, frame k i m * ((k.2 m).val : ℂ) * conj (frame k j m)),
   fun i j => ((frame k)ᴴ * frame k) i j)

omit [DecidableEq ι] in
lemma spectrumMap_cont : Continuous (spectrumMap (ι := ι)) := by
  unfold spectrumMap
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frame, Matrix.of_apply]
  fun_prop

lemma spectrumMap_hits {γ₀ : Matrix ι ι ℂ}
    (h₀ : γ₀.PosSemidef) (h₁ : (1 - γ₀).PosSemidef) :
    ∃ k : SpectralBox ι, spectrumMap k =
      ((fun i j => γ₀ i j), fun i j => (1 : Matrix ι ι ℂ) i j) := by
  let U : Matrix ι ι ℂ := (h₀.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let lam : ι → ℝ := h₀.1.eigenvalues
  have hlam_nn : ∀ m : ι, 0 ≤ lam m := h₀.eigenvalues_nonneg
  have hlam_le : ∀ m : ι, lam m ≤ 1 := by
    intro m
    let v : ι → ℂ := ⇑(h₀.1.eigenvectorBasis m)
    have hγv : γ₀ *ᵥ v = (lam m : ℂ) • v := by
      simpa [v, lam, RCLike.ofReal_eq_complex_ofReal] using h₀.1.mulVec_eigenvectorBasis m
    have hv_unit : star v ⬝ᵥ v = 1 := by
      have hnorm := h₀.1.eigenvectorBasis.orthonormal.1 m
      have h2 : ⟪h₀.1.eigenvectorBasis m, h₀.1.eigenvectorBasis m⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow]
      rw [PiLp.inner_apply] at h2
      calc star v ⬝ᵥ v
          = ∑ x : ι, v x * conj (v x) := by
            simp [dotProduct, Pi.star_apply, mul_comm]
        _ = 1 := h2
    have h1v : (1 - γ₀) *ᵥ v = ((1 - lam m : ℝ) : ℂ) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hγv]
      funext r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    have hnn := h₁.re_dotProduct_nonneg v
    rw [h1v, dotProduct_smul, smul_eq_mul, hv_unit, mul_one,
      RCLike.re_eq_complex_re, Complex.ofReal_re] at hnn
    linarith
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self h₀.1.eigenvectorUnitary
  have hu (i j : ι) : U i j ∈ Metric.closedBall (0 : ℂ) 1 := by
    have he := congrArg Complex.re (congrFun (congrFun hUHU j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq,
      Complex.one_re] at he
    have hi : ‖U i j‖^2 ≤ 1 := (Finset.single_le_sum (f := fun a => ‖U a j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans he.le
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith
  let k : SpectralBox ι := (fun i j => ⟨U i j, hu i j⟩,fun i => ⟨lam i,hlam_nn i,hlam_le i⟩)
  refine ⟨k,Prod.ext ?_ ?_⟩
  · funext i j
    change (∑ m : ι, U i m * (lam m : ℂ) * conj (U j m)) = γ₀ i j
    have hspec := congrFun (congrFun h₀.1.spectral_theorem i) j
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Matrix.diagonal, mul_assoc] using hspec.symm
  · exact hUHU

abbrev SeaInput (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {a : ι → ι → ℂ // (Matrix.of a).PosSemidef ∧ (1 - Matrix.of a).PosSemidef}

theorem measurable_spectrum_exists :
    ∃ s : SeaInput ι → SpectralBox ι, Measurable s ∧
      ∀ a, spectrumMap (s a) = (a.val, fun i j => (1 : Matrix ι ι ℂ) i j) := by
  have : Nonempty ↥(Metric.closedBall (0 : ℂ) 1) :=
    ⟨⟨0,Metric.mem_closedBall_self zero_le_one⟩⟩
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  apply measurable_compact_lift spectrumMap spectrumMap_cont _
    (measurable_subtype_coe.prodMk measurable_const)
  exact fun a => spectrumMap_hits a.property.1 a.property.2

def seaSpectrum : SeaInput ι → SpectralBox ι :=
  measurable_spectrum_exists.choose

theorem seaSpectrum_measurable : Measurable (seaSpectrum (ι := ι)) :=
  measurable_spectrum_exists.choose_spec.1

theorem seaSpectrum_spec (a : SeaInput ι) :
    (frame (seaSpectrum a))ᴴ * frame (seaSpectrum a) = 1 ∧
    ∀ i j, (∑ m, frame (seaSpectrum a) i m * ((seaSpectrum a).2 m).val *
      conj (frame (seaSpectrum a) j m)) = a.val i j := by
  have h := (measurable_spectrum_exists (ι := ι)).choose_spec.2 a
  exact ⟨congrArg Prod.snd h, fun i j => congrFun (congrFun (congrArg Prod.fst h) i) j⟩

end WeakExchange.JointState
