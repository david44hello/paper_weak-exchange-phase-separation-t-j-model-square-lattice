-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Interior
public import WeakExchange.Collar
public import WeakExchange.Surface
public import WeakExchange.SingleSpin
public import WeakExchange.Ellipticity
public import WeakExchange.OneBody
public import WeakExchange.Torus
public import WeakExchange.Truncate
public import WeakExchange.Whitney
import Mathlib

/-!
# Matrix positive-contraction calculus and column-combination identities

Develops the finite-dimensional matrix algebra for Section 15.3 on `(ℤ / Lℤ)^d`:
* site-diagonal block operators `siteBlock`, orthogonal projection complements
  `1 - spinProjection Ω χ ≥ 0`, and `1 - p.Γ ≥ 0`,
* spinor-preserving truncation `Pair.truncateKeep`, keeping `Ω` and `χ` unchanged
  everywhere (including sites where the scalar cutoff vanishes) so that
  `Pair.preserves` holds throughout `I`,
* exact `2 × 2` difference-Gram representation `diffGram` and `gramBondCost`
  showing that `bondForm`, `q`, `qbar`, and `localTrace` depend on a rectangular
  factor `F` only through `F * Fᴴ` and are additive under `Γ = Γ₁ + Γ₂`,
* independent-column combination `combineFactorsPair` and `combineWithSeaPair`
  producing a genuine `Pair d L` via `posSemidefFactor` whenever the joint
  positive-contraction Loewner cap holds.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
namespace TruncatedPair

open HubbardCoexistence HubbardFerro HubbardSurface
open HubbardTexture (sq2 IsProj)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

section SiteBlock

variable {d : Dim} {L : ℕ}

/-- Site-diagonal `2 × 2` block matrix on `Orb d L = Sites d L × Fin 2`. -/
def siteBlock (B : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) : Kernel d L :=
  Matrix.of fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

lemma siteBlock_apply (B : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) (p q : Orb d L) :
    siteBlock B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := rfl

lemma siteBlock_zero : siteBlock (d := d) (L := L) (fun _ => 0) = 0 := by
  ext p q
  simp [siteBlock]

lemma siteBlock_one : siteBlock (d := d) (L := L) (fun _ => 1) = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases hij : i = j <;> simp [siteBlock, Matrix.one_apply, hij]
  · simp [siteBlock, Matrix.one_apply, hxy]

lemma siteBlock_add (B₁ B₂ : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteBlock B₁ + siteBlock B₂ = siteBlock (fun x => B₁ x + B₂ x) := by
  ext p q
  simp only [siteBlock, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma siteBlock_sub (B₁ B₂ : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteBlock B₁ - siteBlock B₂ = siteBlock (fun x => B₁ x - B₂ x) := by
  ext p q
  simp only [siteBlock, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma siteBlock_conjTranspose (B : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteBlock B)ᴴ = siteBlock (fun x => (B x)ᴴ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hxy : x = y
  · subst hxy
    simp [siteBlock, Matrix.conjTranspose_apply]
  · simp [siteBlock, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

lemma siteBlock_mul [NeZero L] (B₁ B₂ : Sites d L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteBlock B₁ * siteBlock B₂ = siteBlock (fun x => B₁ x * B₂ x) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [siteBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      simp [Ne.symm hzx]
    · intro hmem
      exact (hmem (Finset.mem_univ x)).elim
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hxz : x = z
    · subst hxz
      simp [hxy]
    · simp [hxz]

lemma spinProjection_eq_siteBlock (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor) :
    spinProjection (d := d) Ω χ =
      siteBlock (fun x => if x ∈ Ω then rankOneProj (χ x) else 0) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ Ω <;> simp [spinProjection, siteBlock, hx]
  · simp [spinProjection, siteBlock, hxy]

lemma multiplier_eq_siteBlock (u : Sites d L → ℝ) :
    Pair.multiplier d L u =
      siteBlock (fun x => ((u x : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases hij : i = j <;> simp [Pair.multiplier, siteBlock, hij]
  · simp [Pair.multiplier, siteBlock, hxy]

lemma rankOneProj_conjTranspose_eq (χ : Spinor) :
    (rankOneProj χ)ᴴ = rankOneProj χ := by
  ext i j
  simp [rankOneProj, Matrix.conjTranspose_apply, mul_comm]

lemma rankOneProj_mul_self_eq {χ : Spinor} (hχ : sq2 χ = 1) :
    rankOneProj χ * rankOneProj χ = rankOneProj χ := by
  have hn : ∑ a : Fin 3, (blochVec χ a) ^ 2 = 1 := by
    rw [blochVec_norm_sq, hχ, one_pow]
  rw [rankOneProj_eq_blochProj hχ]
  exact blochProj_mul_self hn

/-- `1 - spinProjection Ω χ` is an orthogonal projection, hence positive semidefinite. -/
theorem one_sub_spinProjection_posSemidef [NeZero L]
    (Ω : Finset (Sites d L)) {χ : Sites d L → Spinor}
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    ((1 : Kernel d L) - spinProjection (d := d) Ω χ).PosSemidef := by
  let Q : Kernel d L := (1 : Kernel d L) - spinProjection (d := d) Ω χ
  have hQ_eq : Q = siteBlock (fun x => 1 - if x ∈ Ω then rankOneProj (χ x) else 0) := by
    dsimp only [Q]
    rw [ ← siteBlock_one, spinProjection_eq_siteBlock, siteBlock_sub]
  have hQQ : Q * Qᴴ = Q := by
    rw [hQ_eq, siteBlock_conjTranspose, siteBlock_mul]
    congr 1
    funext x
    by_cases hx : x ∈ Ω
    · simp only [hx, ↓reduceIte, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        rankOneProj_conjTranspose_eq]
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, rankOneProj_mul_self_eq (hχ x)]
      abel
    · simp [hx]
  change Q.PosSemidef
  rw [← hQQ]
  exact Matrix.posSemidef_self_mul_conjTranspose Q

/-- Every `p : Pair d L` satisfies `p.Γ ≤ 1` in the Loewner order. -/
theorem one_sub_gamma_posSemidef [NeZero L] (p : Pair d L) :
    ((1 : Kernel d L) - p.Γ).PosSemidef := by
  have h := (one_sub_spinProjection_posSemidef p.Ω p.unit).add p.cap
  have heq : ((1 : Kernel d L) - spinProjection (d := d) p.Ω p.χ) +
      (spinProjection (d := d) p.Ω p.χ - p.F * p.Fᴴ) = (1 : Kernel d L) - p.Γ := by
    unfold Pair.Γ
    abel
  rwa [heq] at h

/-- Decomposition of `spinProjection` across a region `I` and its complement. -/
lemma spinProjection_split_region [NeZero L] (Ω : Finset (Sites d L))
    (χ : Sites d L → Spinor) (I : Region d L) :
    spinProjection (d := d) Ω χ =
      spinProjection (d := d) (Ω ∩ I) χ + spinProjection (d := d) (Ω \ I) χ := by
  rw [spinProjection_eq_siteBlock, spinProjection_eq_siteBlock, spinProjection_eq_siteBlock,
    siteBlock_add]
  congr 1
  funext x
  by_cases hxΩ : x ∈ Ω <;> by_cases hxI : x ∈ I <;>
    simp [Finset.mem_inter, Finset.mem_sdiff, hxΩ, hxI]

/-- Decomposition of a combined interior/exterior `spinProjection` when `Ω_E ⊆ Iᶜ`
and the combined spinor agrees with `χ_I` on `I` and `χ_E` on `Iᶜ`. -/
lemma spinProjection_union_compl [NeZero L] {Ω_I Ω_E : Finset (Sites d L)}
    {I : Region d L} (hE : Ω_E ⊆ Iᶜ)
    (χ_I χ_E : Sites d L → Spinor) :
    spinProjection (d := d) ((Ω_I ∩ I) ∪ Ω_E) (fun x => if x ∈ I then χ_I x else χ_E x) =
      spinProjection (d := d) (Ω_I ∩ I) χ_I + spinProjection (d := d) Ω_E χ_E := by
  rw [spinProjection_eq_siteBlock, spinProjection_eq_siteBlock, spinProjection_eq_siteBlock,
    siteBlock_add]
  congr 1
  funext x
  by_cases hxI : x ∈ I
  · have hxE : x ∉ Ω_E := fun h => (Finset.mem_compl.mp (hE h)) hxI
    by_cases hxΩ : x ∈ Ω_I <;> simp [Finset.mem_union, Finset.mem_inter, hxI, hxE, hxΩ]
  · simp [Finset.mem_union, Finset.mem_inter, hxI]

end SiteBlock

/-! ## Spinor-preserving scalar truncation (`truncateKeep`) -/

section TruncateKeep

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Complementary scalar cutoff `√(1 - u(x)²)` defined without zeroing out `u(x) = 0`,
so `u(x)² + compCut(u)(x)² = 1` holds everywhere. -/
def compCut (u : Sites d L → ℝ) (x : Sites d L) : ℝ :=
  Real.sqrt (1 - (u x) ^ 2)

omit [NeZero L] in
lemma sq_add_compCut_sq {u : Sites d L → ℝ} (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (x : Sites d L) :
    (u x) ^ 2 + (compCut u x) ^ 2 = 1 := by
  have h0 : 0 ≤ 1 - (u x) ^ 2 := by nlinarith [(hu x).1, (hu x).2]
  unfold compCut
  rw [Real.sq_sqrt h0]
  ring

lemma spinProjection_cut_keep_identity (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    let D := Pair.multiplier d L u
    let E := Pair.multiplier d L (compCut u)
    spinProjection (d := d) Ω χ =
      D * spinProjection (d := d) Ω χ * Dᴴ +
        E * spinProjection (d := d) Ω χ * Eᴴ := by
  dsimp only
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.add_apply, Pair.multiplier_entry, Pair.multiplier_entry]
  by_cases hxy : x = y
  · subst hxy
    have hsqC : ((u x : ℂ) ^ 2 + (compCut u x : ℂ) ^ 2) = 1 := by
      exact_mod_cast sq_add_compCut_sq hu x
    by_cases hx : x ∈ Ω
    · simp only [spinProjection, hx, and_self, Matrix.of_apply, ↓reduceIte]
      linear_combination -(rankOneProj (χ x) i j) * hsqC
    · simp [spinProjection, hx]
  · simp [spinProjection, hxy]

/-- Scalar cutoff of `p : Pair d L` that preserves `p.Ω` and `p.χ` everywhere
(even where `u x = 0`), as required by `Pair.preserves` inside `I`. -/
def truncateKeep (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : Pair d L where
  Ω := p.Ω
  χ := p.χ
  unit := p.unit
  F := Pair.multiplier d L u * p.F
  cap := by
    rw [spinProjection_cut_keep_identity p.Ω p.χ u hu]
    let D := Pair.multiplier d L u
    let E := Pair.multiplier d L (compCut u)
    have h := (p.cap.mul_mul_conjTranspose_same D).add
      (p.proj_positive.mul_mul_conjTranspose_same E)
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_eq_add_sub] at h
    rw [Matrix.conjTranspose_mul]
    simpa only [D, E, Matrix.mul_assoc] using h

@[simp]
lemma truncateKeep_Ω (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    (truncateKeep p u hu).Ω = p.Ω := rfl

@[simp]
lemma truncateKeep_χ (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    (truncateKeep p u hu).χ = p.χ := rfl

@[simp]
lemma truncateKeep_F (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    (truncateKeep p u hu).F = Pair.multiplier d L u * p.F := rfl

lemma truncateKeep_F_apply (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Sites d L) (i : Fin 2) (k : Orb d L) :
    (truncateKeep p u hu).F (x, i) k = (u x : ℂ) * p.F (x, i) k := by
  simp [truncateKeep, Pair.multiplier, Matrix.diagonal_mul]

lemma truncateKeep_Γ (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (i j : Orb d L) :
    (truncateKeep p u hu).Γ i j = (u i.1 : ℂ) * p.Γ i j * (u j.1 : ℂ) := by
  rw [← Pair.multiplier_entry (d := d) u p.Γ i j]
  simp only [Pair.Γ, truncateKeep, Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp]
lemma truncateKeep_siteP (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Sites d L) :
    (truncateKeep p u hu).siteP x = p.siteP x := rfl

@[simp]
lemma truncateKeep_line (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (x : Sites d L) :
    (truncateKeep p u hu).line x = p.line x := rfl

@[simp]
lemma truncateKeep_bondForm (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (W : Window) (x y : Sites d L) (v : Spinor) :
    (truncateKeep p u hu).bondForm W x y v = p.bondForm W x y v := rfl

lemma truncateKeep_localTrace (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (Y : Finset (Sites d L)) :
    (truncateKeep p u hu).localTrace Y =
      ∑ x ∈ Y, (u x) ^ 2 * ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re := by
  unfold Pair.localTrace
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [truncateKeep_Γ]
  have hmul : (u x : ℂ) * p.Γ (x, i) (x, i) * (u x : ℂ) =
      (((u x) ^ 2 : ℝ) : ℂ) * p.Γ (x, i) (x, i) := by
    push_cast
    ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma truncateKeep_preserves {R : ℝ} (p : Pair d L) (u : Sites d L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) {I : Region d L}
    (haway : ∀ x ∈ I, x ∈ away d (4 * R) Iᶜ → u x = 1) :
    Pair.preserves R p (truncateKeep p u hu) I := by
  refine ⟨fun x _ => ⟨Iff.rfl, rfl⟩, u, hu, haway, fun x _ y _ i j => ?_⟩
  exact truncateKeep_Γ p u hu (x, i) (y, j)

end TruncateKeep

/-! ## Difference-Gram representation of `bondForm`, `q`, `qbar`, and `localTrace` -/

section GramIdentities

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Two-site `2 × 2` difference-Gram block `Γ(y, y) + Γ(x, x) - Γ(y, x) - Γ(x, y)`. -/
def diffGram (Γ : Kernel d L) (x y : Sites d L) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => Γ (y, i) (y, j) + Γ (x, i) (x, j) - Γ (y, i) (x, j) - Γ (x, i) (y, j)

omit [NeZero L] in
lemma diffGram_add (Γ₁ Γ₂ : Kernel d L) (x y : Sites d L) :
    diffGram (Γ₁ + Γ₂) x y = diffGram Γ₁ x y + diffGram Γ₂ x y := by
  ext i j
  simp only [diffGram, Matrix.add_apply, Matrix.of_apply]
  ring

/-- Column difference spinor `F(y, ·)_m - F(x, ·)_m` for a rectangular factor `F`. -/
def factorDelta {κ : Type*} (F : Matrix (Orb d L) κ ℂ) (x y : Sites d L) (m : κ) : Spinor :=
  fun j => F (y, j) m - F (x, j) m

/-- Site-summed squared norm `∑_{x ∈ Y} ∑_m ‖F(x, ·)_m‖²` of a rectangular factor `F`. -/
def factorTrace {κ : Type*} [Fintype κ] (F : Matrix (Orb d L) κ ℂ)
    (Y : Finset (Sites d L)) : ℝ :=
  ∑ x ∈ Y, ∑ m : κ, sq2 (fun i : Fin 2 => F (x, i) m)

/-- Density-matrix trace `∑_{x ∈ Y} ∑_i Re Γ((x, i), (x, i))` of an arbitrary kernel `Γ`. -/
def kernelTrace (Γ : Kernel d L) (Y : Finset (Sites d L)) : ℝ :=
  ∑ x ∈ Y, ∑ i : Fin 2, (Γ (x, i) (x, i)).re

omit [NeZero L] in
lemma kernelTrace_add (Γ₁ Γ₂ : Kernel d L) (Y : Finset (Sites d L)) :
    kernelTrace (Γ₁ + Γ₂) Y = kernelTrace Γ₁ Y + kernelTrace Γ₂ Y := by
  unfold kernelTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => rfl

omit [NeZero L] in
lemma factorTrace_eq_kernelTrace {κ : Type*} [Fintype κ]
    (F : Matrix (Orb d L) κ ℂ) (Y : Finset (Sites d L)) :
    factorTrace F Y = kernelTrace (F * Fᴴ) Y := by
  unfold factorTrace kernelTrace sq2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_apply, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]

lemma localTrace_eq_kernelTrace (p : Pair d L) (Y : Finset (Sites d L)) :
    p.localTrace Y = kernelTrace p.Γ Y := rfl

omit [NeZero L] in
/-- Exact Gram invariance for any `2 × 2` matrix `M` acting on the column differences of `F`. -/
theorem sum_sq2_mulVec_factorDelta {κ : Type*} [Fintype κ]
    (F : Matrix (Orb d L) κ ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Sites d L) :
    (∑ m : κ, sq2 (M *ᵥ factorDelta F x y m)) =
      ∑ a : Fin 2, ((M * diffGram (F * Fᴴ) x y * Mᴴ) a a).re := by
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := by
    intro z
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold sq2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [hnorm_re]
  rw [← Complex.re_sum]
  congr 1
  have hcol_gram : ∀ b c : Fin 2,
      (∑ m : κ, (F (y, b) m - F (x, b) m) * conj (F (y, c) m - F (x, c) m)) =
        diffGram (F * Fᴴ) x y b c := by
    intro b c
    simp only [diffGram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, map_sub]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  calc (∑ m : κ, (M *ᵥ factorDelta F x y m) a * conj ((M *ᵥ factorDelta F x y m) a))
      = ∑ m : κ, ∑ b : Fin 2, ∑ c : Fin 2,
          M a b * ((F (y, b) m - F (x, b) m) * conj (F (y, c) m - F (x, c) m)) * conj (M a c) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Matrix.mulVec, dotProduct, factorDelta, map_sum, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ b : Fin 2, ∑ c : Fin 2,
          M a b * (∑ m : κ, (F (y, b) m - F (x, b) m) * conj (F (y, c) m - F (x, c) m)) *
            conj (M a c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = (M * diffGram (F * Fᴴ) x y * Mᴴ) a a := by
        simp_rw [hcol_gram]
        rw [Finset.sum_comm]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]

/-- Density-matrix representation of the two-site `bondForm` cost with spin lines of `r`. -/
def gramBondCost (r : Pair d L) (W : Window) (Γ : Kernel d L) (x y : Sites d L) : ℝ :=
  if d = .d2 ∧ W.δ ^ 2 < HubbardPlane.projDist (r.line x) (r.line y)
  then ∑ a : Fin 2, (diffGram Γ x y a a).re
  else W.α * (∑ a : Fin 2, (diffGram Γ x y a a).re) + (1 - W.α) / 2 *
    ((∑ a : Fin 2, ((r.line x * diffGram Γ x y * (r.line x)ᴴ) a a).re) +
      (∑ a : Fin 2, ((r.line y * diffGram Γ x y * (r.line y)ᴴ) a a).re))

lemma gramBondCost_add (r : Pair d L) (W : Window) (Γ₁ Γ₂ : Kernel d L) (x y : Sites d L) :
    gramBondCost r W (Γ₁ + Γ₂) x y =
      gramBondCost r W Γ₁ x y + gramBondCost r W Γ₂ x y := by
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (∑ a : Fin 2, ((M * diffGram (Γ₁ + Γ₂) x y * Mᴴ) a a).re) =
        (∑ a : Fin 2, ((M * diffGram Γ₁ x y * Mᴴ) a a).re) +
          (∑ a : Fin 2, ((M * diffGram Γ₂ x y * Mᴴ) a a).re) := by
    intro M
    rw [diffGram_add, Matrix.mul_add, Matrix.add_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => rfl
  have h1 := htr 1
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h1
  unfold gramBondCost
  split
  · exact h1
  · rw [h1, htr (r.line x), htr (r.line y)]
    ring

/-- The column-summed `bondForm` of any rectangular factor `F` equals `gramBondCost` of `F * Fᴴ`. -/
theorem sum_bondForm_factorDelta_eq {κ : Type*} [Fintype κ]
    (r : Pair d L) (W : Window) (F : Matrix (Orb d L) κ ℂ) (x y : Sites d L) :
    (∑ m : κ, r.bondForm W x y (factorDelta F x y m)) =
      gramBondCost r W (F * Fᴴ) x y := by
  have h1 := sum_sq2_mulVec_factorDelta F (1 : Matrix (Fin 2) (Fin 2) ℂ) x y
  simp only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h1
  have hx := sum_sq2_mulVec_factorDelta F (r.line x) x y
  have hy := sum_sq2_mulVec_factorDelta F (r.line y) x y
  unfold Pair.bondForm gramBondCost
  split
  · exact h1
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [h1, hx, hy]

/-- Shifted difference form of a rectangular factor `F` with spin form `B`. -/
def factorShifted {κ : Type*} [Fintype κ] (F : Matrix (Orb d L) κ ℂ)
    (Y : Finset (Sites d L)) (R : ℝ)
    (B : Sites d L → Sites d L → Spinor → ℝ) (a : Fin d.toNat) (t : ℕ) : ℝ :=
  (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
    let y := x + Pi.single a (t : ZMod L)
    if y ∈ Y then ∑ m : κ, B x y (factorDelta F x y m) else 0

/-- Unrestricted multiscale energy `q` of a rectangular factor `F` on `Y`. -/
def factorQ {κ : Type*} [Fintype κ] (W : Window) (R : ℝ)
    (F : Matrix (Orb d L) κ ℂ) (Y : Finset (Sites d L)) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s (factorShifted F Y R (fun _ _ => sq2) a)

/-- Spin-projected multiscale energy `qbar` of a rectangular factor `F` on `Y` using `r`'s lines. -/
def factorQbar {κ : Type*} [Fintype κ] (W : Window) (R : ℝ) (r : Pair d L)
    (F : Matrix (Orb d L) κ ℂ) (Y : Finset (Sites d L)) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s (factorShifted F Y R (r.bondForm W) a)

/-- Unrestricted multiscale energy `q` defined directly from a density matrix `Γ`. -/
def kernelQ (W : Window) (R : ℝ) (Γ : Kernel d L) (Y : Finset (Sites d L)) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ Y then ∑ i : Fin 2, (diffGram Γ x y i i).re else 0

/-- Spin-projected multiscale energy `qbar` defined directly from a density matrix `Γ`. -/
def kernelQbar (W : Window) (R : ℝ) (r : Pair d L) (Γ : Kernel d L)
    (Y : Finset (Sites d L)) : ℝ :=
  ∑ a : Fin d.toNat, scaleAvg W.n W.s fun t =>
    (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
      let y := x + Pi.single a (t : ZMod L)
      if y ∈ Y then gramBondCost r W Γ x y else 0

omit [NeZero L] in
lemma scaleAvg_add (n₀ s₀ : ℕ) (φ₁ φ₂ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun t => φ₁ t + φ₂ t) = scaleAvg n₀ s₀ φ₁ + scaleAvg n₀ s₀ φ₂ := by
  unfold scaleAvg
  simp only [Finset.sum_add_distrib, mul_add]

omit [NeZero L] in
lemma scaleAvg_const_mul (n₀ s₀ : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun t => c * φ t) = c * scaleAvg n₀ s₀ φ := by
  unfold scaleAvg
  simp_rw [← Finset.mul_sum, mul_left_comm _ c]
  rw [← Finset.mul_sum, mul_left_comm _ c]

omit [NeZero L] in
lemma scaleAvg_mono_all (n₀ s₀ : ℕ) {φ₁ φ₂ : ℕ → ℝ} (hle : ∀ t, φ₁ t ≤ φ₂ t) :
    scaleAvg n₀ s₀ φ₁ ≤ scaleAvg n₀ s₀ φ₂ := by
  unfold scaleAvg
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => hle t) (by positivity))
    (by positivity)

omit [NeZero L] in
lemma factorQ_eq_kernelQ {κ : Type*} [Fintype κ] (W : Window) (R : ℝ)
    (F : Matrix (Orb d L) κ ℂ) (Y : Finset (Sites d L)) :
    factorQ W R F Y = kernelQ W R (F * Fᴴ) Y := by
  unfold factorQ kernelQ
  refine Finset.sum_congr rfl fun a _ => congrArg (scaleAvg W.n W.s) (funext fun t => ?_)
  unfold factorShifted
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
  · simp only [hy, ↓reduceIte]
    have h := sum_sq2_mulVec_factorDelta F (1 : Matrix (Fin 2) (Fin 2) ℂ) x
      (x + Pi.single a (t : ZMod L))
    simpa only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      using h
  · simp only [hy, ↓reduceIte]

lemma factorQbar_eq_kernelQbar {κ : Type*} [Fintype κ] (W : Window) (R : ℝ)
    (r : Pair d L) (F : Matrix (Orb d L) κ ℂ) (Y : Finset (Sites d L)) :
    factorQbar W R r F Y = kernelQbar W R r (F * Fᴴ) Y := by
  unfold factorQbar kernelQbar
  refine Finset.sum_congr rfl fun a _ => congrArg (scaleAvg W.n W.s) (funext fun t => ?_)
  unfold factorShifted
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  set y := x + Pi.single a (t : ZMod L)
  by_cases hy : y ∈ Y
  · exact (ite_eq_left hy).trans
      ((sum_bondForm_factorDelta_eq r W F x y).trans (ite_eq_left hy).symm)
  · exact (ite_eq_right hy).trans (ite_eq_right hy).symm

omit [NeZero L] in
lemma kernelQ_add (W : Window) (R : ℝ) (Γ₁ Γ₂ : Kernel d L) (Y : Finset (Sites d L)) :
    kernelQ W R (Γ₁ + Γ₂) Y = kernelQ W R Γ₁ Y + kernelQ W R Γ₂ Y := by
  unfold kernelQ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← scaleAvg_add]
  refine congrArg (scaleAvg W.n W.s) (funext fun t => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
  · simp only [hy, ↓reduceIte, diffGram_add, ← Finset.sum_add_distrib]
    rfl
  · simp only [hy, ↓reduceIte, add_zero]

lemma kernelQbar_add (W : Window) (R : ℝ) (r : Pair d L) (Γ₁ Γ₂ : Kernel d L)
    (Y : Finset (Sites d L)) :
    kernelQbar W R r (Γ₁ + Γ₂) Y = kernelQbar W R r Γ₁ Y + kernelQbar W R r Γ₂ Y := by
  unfold kernelQbar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← scaleAvg_add]
  refine congrArg (scaleAvg W.n W.s) (funext fun t => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  set y := x + Pi.single a (t : ZMod L)
  by_cases hy : y ∈ Y
  · exact (ite_eq_left hy).trans
      ((gramBondCost_add r W Γ₁ Γ₂ x y).trans
        (congrArg₂ (· + ·) (ite_eq_left hy).symm (ite_eq_left hy).symm))
  · exact (ite_eq_right hy).trans
      ((zero_add (0 : ℝ)).symm.trans
        (congrArg₂ (· + ·) (ite_eq_right hy).symm (ite_eq_right hy).symm))

lemma pair_q_eq_kernelQ (r : Pair d L) (W : Window) (R : ℝ) (Y : Finset (Sites d L)) :
    r.q W R Y = kernelQ W R r.Γ Y :=
  factorQ_eq_kernelQ W R r.F Y

lemma pair_qbar_eq_kernelQbar (r : Pair d L) (W : Window) (R : ℝ) (Y : Finset (Sites d L)) :
    r.qbar W R Y = kernelQbar W R r r.Γ Y :=
  factorQbar_eq_kernelQbar W R r r.F Y

lemma factorQbar_le_factorQ {κ : Type*} [Fintype κ] (W : Window) (R : ℝ)
    (r : Pair d L) (F : Matrix (Orb d L) κ ℂ) (Y : Finset (Sites d L)) :
    factorQbar W R r F Y ≤ factorQ W R F Y := by
  unfold factorQbar factorQ scaleAvg factorShifted
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by positivity)) (by positivity)
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only
  set y := x + Pi.single a (t : ZMod L)
  by_cases hy : y ∈ Y
  · exact (ite_eq_left hy).le.trans
      ((Finset.sum_le_sum fun m _ => (r.bond_bounds W _ _ _).2).trans (ite_eq_left hy).symm.le)
  · exact (ite_eq_right hy).le.trans (ite_eq_right hy).symm.le

lemma kernelQbar_le_kernelQ {Γ : Kernel d L} (hΓ : Γ.PosSemidef)
    (W : Window) (R : ℝ) (r : Pair d L) (Y : Finset (Sites d L)) :
    kernelQbar W R r Γ Y ≤ kernelQ W R Γ Y := by
  let F := posSemidefFactor hΓ
  have hF : F * Fᴴ = Γ := posSemidefFactor_mul_conjTranspose hΓ
  rw [← hF, ← factorQbar_eq_kernelQbar, ← factorQ_eq_kernelQ]
  exact factorQbar_le_factorQ W R r F Y

/-! ## Combining independent columns via positive-contraction estimates -/

/-- Construct a `Pair d L` from any positive semidefinite density matrix `Γ`
satisfying the Loewner cap `spinProjection Ω χ - Γ ≥ 0`. -/
def pairOfDensity (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {Γ : Kernel d L} (hΓ : Γ.PosSemidef)
    (hcap : (spinProjection (d := d) Ω χ - Γ).PosSemidef) : Pair d L where
  Ω := Ω
  χ := χ
  unit := hχ
  F := posSemidefFactor hΓ
  cap := by
    rw [posSemidefFactor_mul_conjTranspose hΓ]
    exact hcap

@[simp]
lemma pairOfDensity_Ω (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {Γ : Kernel d L} (hΓ : Γ.PosSemidef)
    (hcap : (spinProjection (d := d) Ω χ - Γ).PosSemidef) :
    (pairOfDensity Ω χ hχ hΓ hcap).Ω = Ω := rfl

@[simp]
lemma pairOfDensity_χ (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {Γ : Kernel d L} (hΓ : Γ.PosSemidef)
    (hcap : (spinProjection (d := d) Ω χ - Γ).PosSemidef) :
    (pairOfDensity Ω χ hχ hΓ hcap).χ = χ := rfl

@[simp]
lemma pairOfDensity_Γ (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    {Γ : Kernel d L} (hΓ : Γ.PosSemidef)
    (hcap : (spinProjection (d := d) Ω χ - Γ).PosSemidef) :
    (pairOfDensity Ω χ hχ hΓ hcap).Γ = Γ :=
  posSemidefFactor_mul_conjTranspose hΓ

/-- Combine two independent rectangular column factors `F₁` and `F₂` under a joint
positive-contraction Loewner cap `F₁ F₁ᴴ + F₂ F₂ᴴ ≤ spinProjection Ω χ`, yielding
exact additivity of `Γ`, `localTrace`, `q`, and `qbar`. -/
def combineFactorsPair {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (F₁ : Matrix (Orb d L) κ₁ ℂ) (F₂ : Matrix (Orb d L) κ₂ ℂ)
    (hcap : (spinProjection (d := d) Ω χ - (F₁ * F₁ᴴ + F₂ * F₂ᴴ)).PosSemidef) :
    Pair d L :=
  pairOfDensity Ω χ hχ
    ((Matrix.posSemidef_self_mul_conjTranspose F₁).add
      (Matrix.posSemidef_self_mul_conjTranspose F₂))
    hcap

theorem combineFactorsPair_Γ {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (F₁ : Matrix (Orb d L) κ₁ ℂ) (F₂ : Matrix (Orb d L) κ₂ ℂ)
    (hcap : (spinProjection (d := d) Ω χ - (F₁ * F₁ᴴ + F₂ * F₂ᴴ)).PosSemidef) :
    (combineFactorsPair Ω χ hχ F₁ F₂ hcap).Γ = F₁ * F₁ᴴ + F₂ * F₂ᴴ :=
  pairOfDensity_Γ _ _ _ _ _

theorem combineFactorsPair_localTrace {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (F₁ : Matrix (Orb d L) κ₁ ℂ) (F₂ : Matrix (Orb d L) κ₂ ℂ)
    (hcap : (spinProjection (d := d) Ω χ - (F₁ * F₁ᴴ + F₂ * F₂ᴴ)).PosSemidef)
    (Y : Finset (Sites d L)) :
    (combineFactorsPair Ω χ hχ F₁ F₂ hcap).localTrace Y =
      factorTrace F₁ Y + factorTrace F₂ Y := by
  rw [localTrace_eq_kernelTrace, combineFactorsPair_Γ, kernelTrace_add,
    ← factorTrace_eq_kernelTrace, ← factorTrace_eq_kernelTrace]

theorem combineFactorsPair_q {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (F₁ : Matrix (Orb d L) κ₁ ℂ) (F₂ : Matrix (Orb d L) κ₂ ℂ)
    (hcap : (spinProjection (d := d) Ω χ - (F₁ * F₁ᴴ + F₂ * F₂ᴴ)).PosSemidef)
    (W : Window) (R : ℝ) (Y : Finset (Sites d L)) :
    (combineFactorsPair Ω χ hχ F₁ F₂ hcap).q W R Y =
      factorQ W R F₁ Y + factorQ W R F₂ Y := by
  rw [pair_q_eq_kernelQ, combineFactorsPair_Γ, kernelQ_add,
    ← factorQ_eq_kernelQ, ← factorQ_eq_kernelQ]

theorem combineFactorsPair_qbar {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (Ω : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1)
    (F₁ : Matrix (Orb d L) κ₁ ℂ) (F₂ : Matrix (Orb d L) κ₂ ℂ)
    (hcap : (spinProjection (d := d) Ω χ - (F₁ * F₁ᴴ + F₂ * F₂ᴴ)).PosSemidef)
    (W : Window) (R : ℝ) (Y : Finset (Sites d L)) :
    let r := combineFactorsPair Ω χ hχ F₁ F₂ hcap
    r.qbar W R Y = factorQbar W R r F₁ Y + factorQbar W R r F₂ Y := by
  intro r
  rw [pair_qbar_eq_kernelQbar, combineFactorsPair_Γ, kernelQbar_add,
    ← factorQbar_eq_kernelQbar, ← factorQbar_eq_kernelQbar]

end GramIdentities

end TruncatedPair
end WeakExchange
