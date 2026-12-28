-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Local
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.BallTrial.Region
import Mathlib

/-!
# Sharp arbitrary-region exchange bounds on the lattice and torus

Proves the sharp arbitrary-region exchange estimate for finite subsets `S ⊂ ℤ^d` by excising
translates and cyclic coordinate permutations of `S` from large even tori, and deduces both
the general and nonwrapping forms of Lemma 2.1 on `(ℤ / Lℤ)^d` for arbitrary real or purified
waves using `singlets d Y f`.
-/

@[expose] public section

noncomputable section

namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardSurface
open scoped BigOperators InnerProductSpace

/-! ### Part 1: Vacancy filling and region restriction for real or purified waves -/

section PurifiedWaves

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Filling vacancies with up spins, stratified by the old vacancy set, does not decrease the
exchange quadratic form of any real or purified wave. -/
lemma exchange_fill_purified (G : SimpleGraph V) [DecidableRel G.Adj] (f : TJConf V → H) :
    qf (exchangeMat G) f ≤
      ∑ X : Finset V, qf (exchangeMat G) (fun η => if FilledUp X η then f (vacate X η) else 0) := by
  simp_rw [Crossover.qf_exchangeMat]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hG : G.Adj x y
  swap
  · simp [hG]
  simp only [hG, ite_true, Crossover.sngl]
  have hfib : ∑ η : TJConf V,
        (if η x ≠ none ∧ η y ≠ none then ‖f (swapAt x y η) - f η‖ ^ 2 / 4 else 0) =
      ∑ X : Finset V, ∑ ζ : TJConf V, if holes ζ = X then
        (if ζ x ≠ none ∧ ζ y ≠ none then ‖f (swapAt x y ζ) - f ζ‖ ^ 2 / 4 else 0) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp
  rw [hfib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← sum_filledUp X fun ζ =>
    if ζ x ≠ none ∧ ζ y ≠ none then ‖f (swapAt x y ζ) - f ζ‖ ^ 2 / 4 else 0]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hη : FilledUp X η
  swap
  · simp only [hη, ite_false]; split_ifs <;> positivity
  have hocc : η x ≠ none ∧ η y ≠ none := ⟨hη.1 x, hη.1 y⟩
  simp only [hη, ite_true, hocc, ne_eq, not_false_eq_true, and_self]
  by_cases hx : x ∈ X
  · simp only [vacate, hx, ite_true, not_true_eq_false, false_and, ite_false]; positivity
  by_cases hy : y ∈ X
  · simp only [vacate, hy, ite_true, not_true_eq_false, and_false, ite_false]; positivity
  have hsw : FilledUp X (swapAt x y η) := by
    refine ⟨fun z => hη.1 _, fun z hz => ?_⟩
    have h1 : z ≠ x := fun h => hx (h ▸ hz)
    have h2 : z ≠ y := fun h => hy (h ▸ hz)
    simp [swapAt, Equiv.swap_apply_of_ne_of_ne h1 h2, hη.2 z hz]
  have hcomm : vacate X (swapAt x y η) = swapAt x y (vacate X η) := by
    funext z
    by_cases h1 : z = x
    · subst h1; simp [vacate, swapAt, hx, hy]
    by_cases h2 : z = y
    · subst h2; simp [vacate, swapAt, hx, hy]
    simp [vacate, swapAt, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [hsw, ite_true, hcomm]
  split_ifs
  · exact le_rfl
  · positivity

/-- The exchange form of any real or purified wave, vacancies allowed, is at most `exMax G * nsq f`. -/
theorem qf_exchangeMat_le_exMax (G : SimpleGraph V) [DecidableRel G.Adj] (f : TJConf V → H) :
    qf (exchangeMat G) f ≤ exMax G * nsq f := by
  have hfill := exchange_fill_purified G f
  have hX : ∀ X : Finset V,
      qf (exchangeMat G) (fun η => if FilledUp X η then f (vacate X η) else 0) ≤
        exMax G * nsq (fun η => if FilledUp X η then f (vacate X η) else 0) := by
    intro X
    refine Crossover.qf_exchange_le G fun η hη => ?_
    have : ¬FilledUp X η := fun hf => hη (by simp [holes, hf.1])
    simp [this]
  have hn : ∑ X : Finset V, nsq (fun η => if FilledUp X η then f (vacate X η) else 0) = nsq f := by
    unfold nsq
    have hslice : ∀ X : Finset V,
        ∑ η, ‖(if FilledUp X η then f (vacate X η) else 0)‖ ^ 2 =
          ∑ ζ, if holes ζ = X then ‖f ζ‖ ^ 2 else 0 := by
      intro X
      rw [← sum_filledUp X fun ζ => ‖f ζ‖ ^ 2]
      refine Finset.sum_congr rfl fun η _ => ?_
      split_ifs <;> simp
    simp_rw [hslice]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp
  have hle := hfill.trans (Finset.sum_le_sum fun X _ => hX X)
  rwa [← Finset.mul_sum, hn] at hle

/-- Exchange bonds inside a region for any real or purified wave, treating the complement as a
register. -/
theorem region_exchange_le_purified (p : V → Prop) [DecidablePred p] [Fintype {x // p x}]
    (G : SimpleGraph {x // p x}) [DecidableRel G.Adj] (f : TJConf V → H) :
    (1 / 2) * ∑ u : {x // p x}, ∑ v : {x // p x},
        (if G.Adj u v then Crossover.sngl u.1 v.1 f else 0) ≤ exMax G * nsq f := by
  let e := Equiv.piEquivPiSubtypeProd p fun _ => Option (Fin 2)
  have hin : ∀ (ζ : TJConf {x // p x}) (ρ : TJConf {x // ¬p x}) (u : {x // p x}),
      e.symm (ζ, ρ) u.1 = ζ u := fun ζ ρ u =>
    congrFun (congrArg Prod.fst (e.apply_symm_apply (ζ, ρ))) u
  have hout : ∀ (ζ : TJConf {x // p x}) (ρ : TJConf {x // ¬p x}) (u : {x // ¬p x}),
      e.symm (ζ, ρ) u.1 = ρ u := fun ζ ρ u =>
    congrFun (congrArg Prod.snd (e.apply_symm_apply (ζ, ρ))) u
  have hsw : ∀ (ζ : TJConf {x // p x}) (ρ : TJConf {x // ¬p x}) (u v : {x // p x}),
      swapAt u.1 v.1 (e.symm (ζ, ρ)) = e.symm (swapAt u v ζ, ρ) := by
    intro ζ ρ u v
    funext z
    by_cases hz : p z
    · have hsub : Equiv.swap u.1 v.1 z = (Equiv.swap u v ⟨z, hz⟩).1 :=
        Subtype.val_injective.swap_apply u v ⟨z, hz⟩
      rw [hin _ ρ ⟨z, hz⟩]
      unfold swapAt
      rw [Function.comp_apply, Function.comp_apply, hsub, hin]
    · rw [hout _ ρ ⟨z, hz⟩]
      unfold swapAt
      rw [Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne
          (fun h => hz (by rw [h]; exact u.2))
          (fun h => hz (by rw [h]; exact v.2))]
      exact hout ζ ρ ⟨z, hz⟩
  have hsn : ∀ u v : {x // p x}, Crossover.sngl u.1 v.1 f =
      ∑ ρ : TJConf {x // ¬p x}, Crossover.sngl u v (fun ζ => f (e.symm (ζ, ρ))) := by
    intro u v
    unfold Crossover.sngl
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hin, hsw]
  have hn : nsq f = ∑ ρ : TJConf {x // ¬p x}, nsq (fun ζ => f (e.symm (ζ, ρ))) := by
    unfold nsq
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hq : (1 / 2) * ∑ u : {x // p x}, ∑ v : {x // p x},
        (if G.Adj u v then Crossover.sngl u.1 v.1 f else 0) =
      ∑ ρ : TJConf {x // ¬p x}, qf (exchangeMat G) (fun ζ => f (e.symm (ζ, ρ))) := by
    simp_rw [Crossover.qf_exchangeMat, ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · exact hsn u v
    · simp
  rw [hq, hn, Finset.mul_sum]
  exact Finset.sum_le_sum fun ρ _ => qf_exchangeMat_le_exMax G _

end PurifiedWaves

/-- On any torus region `Y`, `singlets d Y f` is bounded by the undoped spin maximum of the
induced subgraph on `Y` times `nsq f`, for any real or purified wave `f`. -/
theorem singlets_le_exMax (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    singlets d Y f ≤ exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) * nsq f := by
  have heq : singlets d Y f =
      (1 / 2) * ∑ u : ↥Y, ∑ v : ↥Y,
        if (subGraph (torusGraph d.toNat L) (· ∈ Y)).Adj u v then
          Crossover.sngl u.1 v.1 f
        else 0 := by
    unfold singlets bonds
    rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← one_div]
    congr 1
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Crossover.qf_singletMat]
    rw [← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_coe_sort Y]
    rfl
  rw [heq]
  exact region_exchange_le_purified (· ∈ Y) (subGraph (torusGraph d.toNat L) (· ∈ Y)) f

/-- Unit-norm form of `singlets_le_exMax`. -/
theorem singlets_le_exMax_of_unit (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset (Sites d L)) {f : TJConf (Sites d L) → H} (hf : nsq f = 1) :
    singlets d Y f ≤ exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) := by
  simpa [hf] using singlets_le_exMax d Y f

/-! ### Part 2: Sharp infinite-lattice spin maximum on finite regions `S ⊂ ℤ^d` -/

section LatticeRegion

private def dirBoundaryPos {d : ℕ} (S : Finset (Fin d → ℤ)) (j : Fin d) : ℕ :=
  (S.filter fun u => u + Pi.single j 1 ∉ S).card

private def dirBoundaryNeg {d : ℕ} (S : Finset (Fin d → ℤ)) (j : Fin d) : ℕ :=
  (S.filter fun u => u - Pi.single j 1 ∉ S).card

private lemma dirBoundaryNeg_eq_pos {d : ℕ} (S : Finset (Fin d → ℤ)) (j : Fin d) :
    dirBoundaryNeg S j = dirBoundaryPos S j := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun u => u + Pi.single j 1 ∈ S)
  have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun v => v - Pi.single j 1 ∈ S)
  have himg : (S.filter fun u => u + Pi.single j 1 ∈ S).image (· + Pi.single j 1) =
      S.filter fun v => v - Pi.single j 1 ∈ S := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨_, hu1⟩, rfl⟩
      exact ⟨hu1, by rwa [add_sub_cancel_right]⟩
    · rintro ⟨hv, hv1⟩
      exact ⟨v - Pi.single j 1, ⟨hv1, by rwa [sub_add_cancel]⟩, sub_add_cancel _ _⟩
  have hcard : (S.filter fun u => u + Pi.single j 1 ∈ S).card =
      (S.filter fun v => v - Pi.single j 1 ∈ S).card := by
    rw [← himg, Finset.card_image_of_injective _ (add_left_injective _)]
  unfold dirBoundaryPos dirBoundaryNeg
  omega

private lemma two_mul_sum_dirBoundaryPos {d : ℕ} (S : Finset (Fin d → ℤ)) :
    2 * ∑ j : Fin d, dirBoundaryPos S j = latBoundary S := by
  unfold latBoundary
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
  change 2 * dirBoundaryPos S j = dirBoundaryPos S j + dirBoundaryNeg S j
  rw [dirBoundaryNeg_eq_pos]
  ring

/-- Every finite subset `S ⊂ ℤ^d` lies inside a symmetric lattice cube `latBox c (fun _ => m)`
with `1 ≤ m` and constant corner coordinates. -/
private lemma exists_symm_latBox {d : ℕ} (S : Finset (Fin d → ℤ)) :
    ∃ (B : ℤ) (m : ℕ), 1 ≤ m ∧ S ⊆ latBox (fun _ => B) (fun _ => m) := by
  let M : ℕ := S.sup fun x => Finset.univ.sup fun j : Fin d => (x j).natAbs
  refine ⟨-(M : ℤ), 2 * M + 1, by omega, fun x hx => ?_⟩
  rw [ExDensity.mem_latBox]
  intro j
  have hle : (x j).natAbs ≤ M :=
    (Finset.le_sup (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun y : Fin d → ℤ => Finset.univ.sup fun k : Fin d => (y k).natAbs) hx)
  have habs : |x j| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  rw [abs_le] at habs
  omega

/-- Cyclic shift of the coordinates of `ℤ^d` by `k : Fin d`. -/
private def rotCoord {d : ℕ} [NeZero d] (k : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun u i := u (i + k)
  invFun v i := v (i - k)
  left_inv u := by funext i; simp
  right_inv v := by funext i; simp

private def rotSet {d : ℕ} [NeZero d] (k : Fin d) (S : Finset (Fin d → ℤ)) :
    Finset (Fin d → ℤ) :=
  S.image (rotCoord k)

private lemma rotCoord_add {d : ℕ} [NeZero d] (k : Fin d) (u v : Fin d → ℤ) :
    rotCoord k (u + v) = rotCoord k u + rotCoord k v := rfl

private lemma rotCoord_single {d : ℕ} [NeZero d] (k j : Fin d) :
    rotCoord k (Pi.single (j + k) 1) = Pi.single j 1 := by
  funext i
  change (Pi.single (j + k) (1 : ℤ) : Fin d → ℤ) (i + k) =
    (Pi.single j (1 : ℤ) : Fin d → ℤ) i
  by_cases h : i = j
  · subst h; simp
  · have hk : i + k ≠ j + k := fun he => h (add_right_cancel he)
    simp [h, hk]

private lemma rotSet_card {d : ℕ} [NeZero d] (k : Fin d) (S : Finset (Fin d → ℤ)) :
    (rotSet k S).card = S.card :=
  Finset.card_image_of_injective _ (rotCoord k).injective

private lemma rotSet_subset_symm_latBox {d : ℕ} [NeZero d] (k : Fin d) {B : ℤ} {m : ℕ}
    {S : Finset (Fin d → ℤ)} (hS : S ⊆ latBox (fun _ => B) (fun _ => m)) :
    rotSet k S ⊆ latBox (fun _ => B) (fun _ => m) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have hx' := ExDensity.mem_latBox.mp (hS hx)
  rw [ExDensity.mem_latBox]
  intro j
  exact hx' (j + k)

private lemma mem_rotSet_iff {d : ℕ} [NeZero d] (k : Fin d) (S : Finset (Fin d → ℤ))
    (u : Fin d → ℤ) :
    rotCoord k u ∈ rotSet k S ↔ u ∈ S := by
  unfold rotSet
  simp [(rotCoord k).injective.eq_iff]

private lemma dirBoundaryPos_rotSet {d : ℕ} [NeZero d] (k : Fin d)
    (S : Finset (Fin d → ℤ)) (j : Fin d) :
    dirBoundaryPos (rotSet k S) j = dirBoundaryPos S (j + k) := by
  unfold dirBoundaryPos
  have himg : (S.filter fun u => u + Pi.single (j + k) 1 ∉ S).image (rotCoord k) =
      (rotSet k S).filter fun v => v + Pi.single j 1 ∉ rotSet k S := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hu1⟩, rfl⟩
      refine ⟨Finset.mem_image_of_mem _ hu, ?_⟩
      rw [← rotCoord_single k j, ← rotCoord_add, mem_rotSet_iff]
      exact hu1
    · rintro ⟨hv, hv1⟩
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      refine ⟨u, ⟨hu, ?_⟩, rfl⟩
      rwa [← rotCoord_single k j, ← rotCoord_add, mem_rotSet_iff] at hv1
  rw [← himg, Finset.card_image_of_injective _ (rotCoord k).injective]

private lemma exMax_rotSet {d : ℕ} [NeZero d] (k : Fin d) (S : Finset (Fin d → ℤ)) :
    exMax (regionGraph (rotSet k S)) = exMax (regionGraph S) := by
  let e : {x // x ∈ S} ≃ {y // y ∈ rotSet k S} :=
    { toFun := fun x => ⟨rotCoord k x.1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨(rotCoord k).symm y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, he⟩
        rwa [← he, Equiv.symm_apply_apply]⟩
      left_inv := fun x => Subtype.ext ((rotCoord k).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((rotCoord k).apply_symm_apply y.1) }
  symm
  refine ExDensity.exMax_congr e fun x y => ?_
  change (∃ j : Fin d, y.1 = x.1 + Pi.single j 1 ∨ x.1 = y.1 + Pi.single j 1) ↔
    ∃ j : Fin d, rotCoord k y.1 = rotCoord k x.1 + Pi.single j 1 ∨
      rotCoord k x.1 = rotCoord k y.1 + Pi.single j 1
  constructor
  · rintro ⟨j, h | h⟩
    · refine ⟨j - k, Or.inl ?_⟩
      have hj : j - k + k = j := sub_add_cancel j k
      rw [← rotCoord_single k (j - k), hj, ← rotCoord_add, h]
    · refine ⟨j - k, Or.inr ?_⟩
      have hj : j - k + k = j := sub_add_cancel j k
      rw [← rotCoord_single k (j - k), hj, ← rotCoord_add, h]
  · rintro ⟨j, h | h⟩
    · refine ⟨j + k, Or.inl ((rotCoord k).injective ?_)⟩
      rwa [rotCoord_add, rotCoord_single]
    · refine ⟨j + k, Or.inr ((rotCoord k).injective ?_)⟩
      rwa [rotCoord_add, rotCoord_single]

/-- Translated image of a finite lattice set `T ⊂ ℤ^d` on the torus `Site d L`. -/
private def torusShift {d : ℕ} (L : ℕ) (z : Site d L) (T : Finset (Fin d → ℤ)) :
    Finset (Site d L) :=
  T.image fun u => z + BallTrial.toTorus L u

private lemma exMax_torusShift {d L m : ℕ} [NeZero L] {B : ℤ} {T : Finset (Fin d → ℤ)}
    (hmL : m + 2 ≤ L) (hT : T ⊆ latBox (fun _ => B) (fun _ => m)) (z : Site d L) :
    exMax (subGraph (torusGraph d L) (· ∈ torusShift L z T)) = exMax (regionGraph T) := by
  let zZ : Fin d → ℤ := fun i => ((z i).val : ℤ)
  let Tz : Finset (Fin d → ℤ) := T.image (· + zZ)
  have htoTorus_zZ : BallTrial.toTorus L zZ = z := by
    funext i
    change (((z i).val : ℤ) : ZMod L) = z i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have himg : Tz.image (BallTrial.toTorus L) = torusShift L z T := by
    ext w
    simp only [Tz, torusShift, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [BallTrial.toTorus_add, htoTorus_zZ, add_comm]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + zZ, ⟨u, hu, rfl⟩, by rw [BallTrial.toTorus_add, htoTorus_zZ, add_comm]⟩
  have hTz_sub : Tz ⊆ latBox (fun i => B + zZ i) (fun _ => m) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have hu' := ExDensity.mem_latBox.mp (hT hu)
    rw [ExDensity.mem_latBox]
    intro i
    have hi := hu' i
    dsimp only [Pi.add_apply]
    omega
  have hex1 : exMax (subGraph (torusGraph d L) (BallTrial.InRegion L Tz)) =
      exMax (regionGraph Tz) :=
    BallTrial.exMax_region hmL hTz_sub
  have hex0 : exMax (subGraph (torusGraph d L) (· ∈ torusShift L z T)) =
      exMax (subGraph (torusGraph d L) (BallTrial.InRegion L Tz)) := by
    refine ExDensity.exMax_congr
      { toFun := fun x => ⟨x.1, by
          have hx : x.1 ∈ torusShift L z T := x.2
          change x.1 ∈ Tz.image _
          rwa [himg]⟩
        invFun := fun x => ⟨x.1, by
          have hx : x.1 ∈ Tz.image _ := x.2
          rwa [himg] at hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      fun _ _ => Iff.rfl
  have hex2 : exMax (regionGraph T) = exMax (regionGraph Tz) := by
    let e : {x // x ∈ T} ≃ {y // y ∈ Tz} :=
      { toFun := fun x => ⟨x.1 + zZ, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun y => ⟨y.1 - zZ, by
          rcases Finset.mem_image.mp y.2 with ⟨x, hx, he⟩
          rwa [← he, add_sub_cancel_right]⟩
        left_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 zZ)
        right_inv := fun y => Subtype.ext (sub_add_cancel y.1 zZ) }
    refine ExDensity.exMax_congr e fun x y => ?_
    change (∃ j : Fin d, y.1 = x.1 + Pi.single j 1 ∨ x.1 = y.1 + Pi.single j 1) ↔
      ∃ j : Fin d, y.1 + zZ = (x.1 + zZ) + Pi.single j 1 ∨ x.1 + zZ = (y.1 + zZ) + Pi.single j 1
    refine exists_congr fun j => ?_
    rw [add_right_comm x.1 zZ, add_right_comm y.1 zZ, add_left_inj, add_left_inj]
  rw [hex0, hex1, ← hex2]

private lemma toTorus_inj_of_pad {d L m : ℕ} {B : ℤ} (hmL : m + 2 ≤ L)
    {u v : Fin d → ℤ}
    (hu : u ∈ latBox (fun _ => B - 1) (fun _ => m + 2))
    (hv : v ∈ latBox (fun _ => B - 1) (fun _ => m + 2))
    (he : BallTrial.toTorus L u = BallTrial.toTorus L v) : u = v := by
  refine BallTrial.toTorus_injOn_near (L := L) (fun i => ?_) he
  have hui := ExDensity.mem_latBox.mp hu i
  have hvi := ExDensity.mem_latBox.mp hv i
  rw [abs_lt]
  omega

private lemma mem_pad_of_mem {d m : ℕ} {B : ℤ} {T : Finset (Fin d → ℤ)}
    (hT : T ⊆ latBox (fun _ => B) (fun _ => m)) {u : Fin d → ℤ} (hu : u ∈ T) :
    u ∈ latBox (fun _ => B - 1) (fun _ => m + 2) := by
  have hu' := ExDensity.mem_latBox.mp (hT hu)
  rw [ExDensity.mem_latBox]
  intro i
  have hi := hu' i
  omega

private lemma add_single_mem_pad {d m : ℕ} {B : ℤ} {T : Finset (Fin d → ℤ)}
    (hT : T ⊆ latBox (fun _ => B) (fun _ => m)) {u : Fin d → ℤ} (hu : u ∈ T) (j : Fin d) :
    u + Pi.single j 1 ∈ latBox (fun _ => B - 1) (fun _ => m + 2) ∧
      u - Pi.single j 1 ∈ latBox (fun _ => B - 1) (fun _ => m + 2) := by
  have hu' := ExDensity.mem_latBox.mp (hT hu)
  constructor <;> rw [ExDensity.mem_latBox] <;> intro i
  · have hi := hu' i
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij]; omega
  · have hi := hu' i
    by_cases hij : i = j
    · subst hij; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hij]; omega

/-- Number of torus translations `z` for which `x ∈ torusShift L z T`. -/
private lemma card_shifts_mem {d L m : ℕ} [NeZero L] {B : ℤ} {T : Finset (Fin d → ℤ)}
    (hmL : m + 2 ≤ L) (hT : T ⊆ latBox (fun _ => B) (fun _ => m)) (x : Site d L) :
    (Finset.univ.filter fun z : Site d L => x ∈ torusShift L z T).card = T.card := by
  have himg : (Finset.univ.filter fun z : Site d L => x ∈ torusShift L z T) =
      T.image (fun u => x - BallTrial.toTorus L u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusShift, Finset.mem_image]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    constructor
    · intro h; rw [← h, add_sub_cancel_right]
    · intro h; rw [← h, sub_add_cancel]
  rw [himg]
  refine Finset.card_image_of_injOn fun u hu v hv h => ?_
  have he : BallTrial.toTorus L u = BallTrial.toTorus L v := by
    have := congrArg (fun w => x - w) h
    simpa using this
  exact toTorus_inj_of_pad hmL (mem_pad_of_mem hT hu) (mem_pad_of_mem hT hv) he

/-- Number of torus translations `z` for which `x ∉ torusShift L z T ∧ y ∈ torusShift L z T`
when `x = y + e_j`. -/
private lemma card_shifts_step_pos {d L m : ℕ} [NeZero L] {B : ℤ} {T : Finset (Fin d → ℤ)}
    (hmL : m + 2 ≤ L) (hT : T ⊆ latBox (fun _ => B) (fun _ => m))
    {x y : Site d L} {j : Fin d} (hxy : x = y + Pi.single j 1) :
    (Finset.univ.filter fun z : Site d L =>
      x ∉ torusShift L z T ∧ y ∈ torusShift L z T).card = dirBoundaryPos T j := by
  have himg : (Finset.univ.filter fun z : Site d L =>
        x ∉ torusShift L z T ∧ y ∈ torusShift L z T) =
      (T.filter fun u => u + Pi.single j 1 ∉ T).image (fun u => y - BallTrial.toTorus L u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hx, hy⟩
      rcases Finset.mem_image.mp hy with ⟨u, hu, hyz⟩
      refine ⟨u, ⟨hu, fun hu1 => hx ?_⟩, by rw [← hyz, add_sub_cancel_right]⟩
      rw [hxy, ← hyz, ← BallTrial.toTorus_single (L := L) j, add_assoc, ← BallTrial.toTorus_add]
      exact Finset.mem_image_of_mem _ hu1
    · rintro ⟨u, ⟨hu, hu1⟩, rfl⟩
      have hy_mem : y ∈ torusShift L (y - BallTrial.toTorus L u) T :=
        Finset.mem_image.mpr ⟨u, hu, sub_add_cancel _ _⟩
      refine ⟨fun hx_mem => hu1 ?_, hy_mem⟩
      rcases Finset.mem_image.mp hx_mem with ⟨v, hv, hvz⟩
      have he : BallTrial.toTorus L (u + Pi.single j 1) = BallTrial.toTorus L v := by
        have h1 : y - BallTrial.toTorus L u + BallTrial.toTorus L (u + Pi.single j 1) =
            y - BallTrial.toTorus L u + BallTrial.toTorus L v := by
          rw [hvz, hxy, BallTrial.toTorus_add, BallTrial.toTorus_single, ← add_assoc,
            sub_add_cancel]
        exact add_left_cancel h1
      have huv := toTorus_inj_of_pad hmL (add_single_mem_pad hT hu j).1 (mem_pad_of_mem hT hv) he
      rwa [huv]
  rw [himg]
  unfold dirBoundaryPos
  refine Finset.card_image_of_injOn fun u hu v hv h => ?_
  have huT := (Finset.mem_filter.mp hu).1
  have hvT := (Finset.mem_filter.mp hv).1
  have he : BallTrial.toTorus L u = BallTrial.toTorus L v := by
    have := congrArg (fun w => y - w) h
    simpa using this
  exact toTorus_inj_of_pad hmL (mem_pad_of_mem hT huT) (mem_pad_of_mem hT hvT) he

/-- Number of torus translations `z` for which `x ∉ torusShift L z T ∧ y ∈ torusShift L z T`
when `y = x + e_j`. -/
private lemma card_shifts_step_neg {d L m : ℕ} [NeZero L] {B : ℤ} {T : Finset (Fin d → ℤ)}
    (hmL : m + 2 ≤ L) (hT : T ⊆ latBox (fun _ => B) (fun _ => m))
    {x y : Site d L} {j : Fin d} (hyx : y = x + Pi.single j 1) :
    (Finset.univ.filter fun z : Site d L =>
      x ∉ torusShift L z T ∧ y ∈ torusShift L z T).card = dirBoundaryPos T j := by
  rw [← dirBoundaryNeg_eq_pos]
  have himg : (Finset.univ.filter fun z : Site d L =>
        x ∉ torusShift L z T ∧ y ∈ torusShift L z T) =
      (T.filter fun u => u - Pi.single j 1 ∉ T).image (fun u => y - BallTrial.toTorus L u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hx, hy⟩
      rcases Finset.mem_image.mp hy with ⟨u, hu, hyz⟩
      refine ⟨u, ⟨hu, fun hu1 => hx ?_⟩, by rw [← hyz, add_sub_cancel_right]⟩
      have hx_eq : z + BallTrial.toTorus L (u - Pi.single j 1) = x := by
        apply add_right_cancel (b := (Pi.single j 1 : Site d L))
        rw [← BallTrial.toTorus_single (L := L) j, add_assoc, ← BallTrial.toTorus_add,
          sub_add_cancel, hyz, hyx, BallTrial.toTorus_single]
      exact Finset.mem_image.mpr ⟨u - Pi.single j 1, hu1, hx_eq⟩
    · rintro ⟨u, ⟨hu, hu1⟩, rfl⟩
      have hy_mem : y ∈ torusShift L (y - BallTrial.toTorus L u) T :=
        Finset.mem_image.mpr ⟨u, hu, sub_add_cancel _ _⟩
      refine ⟨fun hx_mem => hu1 ?_, hy_mem⟩
      rcases Finset.mem_image.mp hx_mem with ⟨v, hv, hvz⟩
      have he : BallTrial.toTorus L (u - Pi.single j 1) = BallTrial.toTorus L v := by
        apply add_right_cancel (b := BallTrial.toTorus L (Pi.single j 1))
        rw [← BallTrial.toTorus_add, sub_add_cancel]
        have h1 : y - BallTrial.toTorus L u +
              (BallTrial.toTorus L v + BallTrial.toTorus L (Pi.single j 1)) =
            y - BallTrial.toTorus L u + BallTrial.toTorus L u := by
          rw [← add_assoc, hvz, BallTrial.toTorus_single, ← hyx, sub_add_cancel]
        exact (add_left_cancel h1).symm
      have huv := toTorus_inj_of_pad hmL (add_single_mem_pad hT hu j).2 (mem_pad_of_mem hT hv) he
      rwa [huv]
  rw [himg]
  unfold dirBoundaryNeg
  refine Finset.card_image_of_injOn fun u hu v hv h => ?_
  have huT := (Finset.mem_filter.mp hu).1
  have hvT := (Finset.mem_filter.mp hv).1
  have he : BallTrial.toTorus L u = BallTrial.toTorus L v := by
    have := congrArg (fun w => y - w) h
    simpa using this
  exact toTorus_inj_of_pad hmL (mem_pad_of_mem hT huT) (mem_pad_of_mem hT hvT) he

/-- For any finite subset `U` of a torus and optimal undoped vector `ψ` of `torusGraph d L`,
the spin maximum on `U` is bounded by the `ψ`-singlet sum over ordered bonds meeting `U`. -/
private lemma exMax_subGraph_le_meeting_bonds {d L : ℕ} [NeZero L]
    (U : Finset (Site d L)) {ψ : TJConf (Site d L) → ℝ}
    (hψ_norm : nsq ψ = 1) (hψ_ex : qf (exchangeMat (torusGraph d L)) ψ = exMax (torusGraph d L)) :
    exMax (subGraph (torusGraph d L) (· ∈ U)) ≤
      (1 / 2) * ∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y ∧ (x ∈ U ∨ y ∈ U) then Crossover.sngl x y ψ else 0 := by
  let p : Site d L → Prop := fun x => x ∈ U ∧ True
  have hp_eq : exMax (subGraph (torusGraph d L) (· ∈ U)) =
      exMax (subGraph (torusGraph d L) p) :=
    ExDensity.exMax_congr
      { toFun := fun x => ⟨x.1, x.2, trivial⟩
        invFun := fun x => ⟨x.1, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      fun _ _ => Iff.rfl
  have hsplit := ExDensity.exMax_sub_add_le (torusGraph d L) p
  have hout := region_exchange_le_purified (fun x : Site d L => ¬p x)
    (subGraph (torusGraph d L) fun x => ¬p x) ψ
  rw [hψ_norm, mul_one] at hout
  have hout_eq :
      (∑ u : {x : Site d L // ¬p x}, ∑ v : {x : Site d L // ¬p x},
        if (subGraph (torusGraph d L) fun x => ¬p x).Adj u v then
          Crossover.sngl u.1 v.1 ψ
        else 0) =
      ∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y ∧ x ∉ U ∧ y ∉ U then Crossover.sngl x y ψ else 0 := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun x hx => Finset.sum_eq_zero fun y _ => ite_eq_right fun h =>
        hx ⟨⟨x, fun hp => h.2.1 hp.1⟩, rfl⟩)
      fun u => ?_
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun y hy => ite_eq_right fun h => hy ⟨⟨y, fun hp => h.2.2 hp.1⟩, rfl⟩) fun v => ?_
    exact if_congr
      ⟨fun h => ⟨h, fun hx => u.2 ⟨hx, trivial⟩, fun hy => v.2 ⟨hy, trivial⟩⟩, fun h => h.1⟩
      rfl rfl
  rw [hout_eq] at hout
  have htot : exMax (torusGraph d L) =
      (1 / 2) * ∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y then Crossover.sngl x y ψ else 0 := by
    rw [← hψ_ex, Crossover.qf_exchangeMat]
  have hsum_split :
      (∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y then Crossover.sngl x y ψ else 0) =
      (∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y ∧ (x ∈ U ∨ y ∈ U) then Crossover.sngl x y ψ else 0) +
      (∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y ∧ x ∉ U ∧ y ∉ U then Crossover.sngl x y ψ else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : (torusGraph d L).Adj x y <;> by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [ha, hx, hy]
  rw [hsum_split, mul_add] at htot
  rw [hp_eq]
  linarith

/-- Finite-torus comparison for `exMax (regionGraph S)` obtained by averaging over all translations
and cyclic coordinate permutations on `torusGraph d L`. -/
private lemma exMax_regionGraph_le_torus {d L m : ℕ} [NeZero L] (hd : 1 ≤ d) {B : ℤ}
    {S : Finset (Fin d → ℤ)} (hmL : m + 2 ≤ L)
    (hS : S ⊆ latBox (fun _ => B) (fun _ => m)) :
    exMax (regionGraph S) ≤
      (exMax (torusGraph d L) / (L : ℝ) ^ d) *
        ((S.card : ℝ) + (latBoundary S : ℝ) / (2 * (d : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ψ, _, hψ_norm, hψ_ex⟩ := ExDensity.exists_exMax (torusGraph d L)
  have hstep : ∀ (k : Fin d) (z : Site d L),
      exMax (regionGraph S) ≤
        (1 / 2) * ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y ∧
              (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
            Crossover.sngl x y ψ
          else 0 := by
    intro k z
    have hsub := rotSet_subset_symm_latBox k hS
    have hex : exMax (regionGraph S) =
        exMax (subGraph (torusGraph d L) (· ∈ torusShift L z (rotSet k S))) := by
      rw [exMax_torusShift hmL hsub z, exMax_rotSet]
    rw [hex]
    exact exMax_subGraph_le_meeting_bonds (torusShift L z (rotSet k S)) hψ_norm hψ_ex
  have hsum :
      ∑ _k : Fin d, ∑ _z : Site d L, exMax (regionGraph S) ≤
        ∑ k : Fin d, ∑ z : Site d L,
          (1 / 2) * ∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).Adj x y ∧
                (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
              Crossover.sngl x y ψ
            else 0 :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun z _ => hstep k z
  have hlhs :
      (∑ _k : Fin d, ∑ _z : Site d L, exMax (regionGraph S)) =
        (d : ℝ) * (L : ℝ) ^ d * exMax (regionGraph S) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_site, nsmul_eq_mul,
      Nat.cast_pow]
    ring
  have hcount : ∀ (x y : Site d L), (torusGraph d L).Adj x y →
      (∑ k : Fin d, ∑ z : Site d L,
        if x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S) then (1 : ℝ) else 0) =
      (d : ℝ) * (S.card : ℝ) + (latBoundary S : ℝ) / 2 := by
    intro x y hxy
    have hper_k : ∀ k : Fin d,
        (∑ z : Site d L,
          if x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S) then (1 : ℝ) else 0) =
        (S.card : ℝ) +
          ((Finset.univ.filter fun z : Site d L =>
            x ∉ torusShift L z (rotSet k S) ∧ y ∈ torusShift L z (rotSet k S)).card : ℝ) := by
      intro k
      have hsub := rotSet_subset_symm_latBox k hS
      have hsplit : ∀ z : Site d L,
          (if x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S) then (1 : ℝ) else 0) =
          (if x ∈ torusShift L z (rotSet k S) then 1 else 0) +
            (if x ∉ torusShift L z (rotSet k S) ∧ y ∈ torusShift L z (rotSet k S) then 1 else 0) := by
        intro z
        by_cases hx : x ∈ torusShift L z (rotSet k S) <;>
          by_cases hy : y ∈ torusShift L z (rotSet k S) <;> simp [hx, hy]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole]
      rw [card_shifts_mem hmL hsub x, rotSet_card]
    simp_rw [hper_k, Finset.sum_add_distrib]
    have hfirst : (∑ _k : Fin d, (S.card : ℝ)) = (d : ℝ) * (S.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hfirst]
    congr 1
    rcases hxy with ⟨_, j, hj | hj⟩
    · have hdir : ∀ k : Fin d,
          ((Finset.univ.filter fun z : Site d L =>
            x ∉ torusShift L z (rotSet k S) ∧ y ∈ torusShift L z (rotSet k S)).card : ℝ) =
          (dirBoundaryPos S (j + k) : ℝ) := fun k => by
        rw [card_shifts_step_neg hmL (rotSet_subset_symm_latBox k hS) hj, dirBoundaryPos_rotSet]
      simp_rw [hdir]
      have hcyc : (∑ k : Fin d, (dirBoundaryPos S (j + k) : ℝ)) =
          ∑ i : Fin d, (dirBoundaryPos S i : ℝ) :=
        Equiv.sum_comp (Equiv.addLeft j) fun i => (dirBoundaryPos S i : ℝ)
      rw [hcyc]
      have hbd : (2 : ℝ) * ∑ i : Fin d, (dirBoundaryPos S i : ℝ) = (latBoundary S : ℝ) := by
        exact_mod_cast two_mul_sum_dirBoundaryPos S
      linarith
    · have hdir : ∀ k : Fin d,
          ((Finset.univ.filter fun z : Site d L =>
            x ∉ torusShift L z (rotSet k S) ∧ y ∈ torusShift L z (rotSet k S)).card : ℝ) =
          (dirBoundaryPos S (j + k) : ℝ) := fun k => by
        rw [card_shifts_step_pos hmL (rotSet_subset_symm_latBox k hS) hj, dirBoundaryPos_rotSet]
      simp_rw [hdir]
      have hcyc : (∑ k : Fin d, (dirBoundaryPos S (j + k) : ℝ)) =
          ∑ i : Fin d, (dirBoundaryPos S i : ℝ) :=
        Equiv.sum_comp (Equiv.addLeft j) fun i => (dirBoundaryPos S i : ℝ)
      rw [hcyc]
      have hbd : (2 : ℝ) * ∑ i : Fin d, (dirBoundaryPos S i : ℝ) = (latBoundary S : ℝ) := by
        exact_mod_cast two_mul_sum_dirBoundaryPos S
      linarith
  have hrhs :
      (∑ k : Fin d, ∑ z : Site d L,
        (1 / 2) * ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y ∧
              (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
            Crossover.sngl x y ψ
          else 0) =
      ((d : ℝ) * (S.card : ℝ) + (latBoundary S : ℝ) / 2) * exMax (torusGraph d L) := by
    simp_rw [← Finset.mul_sum]
    have hswap :
        (∑ k : Fin d, ∑ z : Site d L, ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y ∧
              (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
            Crossover.sngl x y ψ
          else 0) =
        ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then
            (∑ k : Fin d, ∑ z : Site d L,
              if x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S) then
                (1 : ℝ)
              else 0) * Crossover.sngl x y ψ
          else 0 := by
      calc _ = ∑ k : Fin d, ∑ x : Site d L, ∑ z : Site d L, ∑ y : Site d L,
            if (torusGraph d L).Adj x y ∧
                (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
              Crossover.sngl x y ψ
            else 0 := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ x : Site d L, ∑ k : Fin d, ∑ y : Site d L, ∑ z : Site d L,
            if (torusGraph d L).Adj x y ∧
                (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
              Crossover.sngl x y ψ
            else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ x : Site d L, ∑ y : Site d L, ∑ k : Fin d, ∑ z : Site d L,
            if (torusGraph d L).Adj x y ∧
                (x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S)) then
              Crossover.sngl x y ψ
            else 0 := Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              by_cases hxy : (torusGraph d L).Adj x y
              · simp only [hxy, true_and, ite_true, Finset.sum_mul, ite_mul, one_mul, zero_mul]
              · simp [hxy]
    rw [hswap]
    have hcongr :
        (∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then
            (∑ k : Fin d, ∑ z : Site d L,
              if x ∈ torusShift L z (rotSet k S) ∨ y ∈ torusShift L z (rotSet k S) then
                (1 : ℝ)
              else 0) * Crossover.sngl x y ψ
          else 0) =
        ((d : ℝ) * (S.card : ℝ) + (latBoundary S : ℝ) / 2) *
          ∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).Adj x y then Crossover.sngl x y ψ else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : (torusGraph d L).Adj x y
      · rw [ite_eq_left hxy, ite_eq_left hxy, hcount x y hxy]
      · simp [hxy]
    rw [hcongr, ← hψ_ex, Crossover.qf_exchangeMat]
    ring
  rw [hlhs, hrhs] at hsum
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ d :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))) d
  have hdL_pos : (0 : ℝ) < (d : ℝ) * (L : ℝ) ^ d := mul_pos hd_pos hL_pos
  rw [← mul_le_mul_iff_right₀ hdL_pos]
  calc (d : ℝ) * (L : ℝ) ^ d * exMax (regionGraph S)
      ≤ ((d : ℝ) * (S.card : ℝ) + (latBoundary S : ℝ) / 2) * exMax (torusGraph d L) := hsum
    _ = (d : ℝ) * (L : ℝ) ^ d *
          ((exMax (torusGraph d L) / (L : ℝ) ^ d) *
            ((S.card : ℝ) + (latBoundary S : ℝ) / (2 * (d : ℝ)))) := by
        field_simp

/-- **Sharp infinite-lattice spin maximum bound (exact boundary coefficient):**
For every dimension `d` and finite set `S ⊂ ℤ^d`,
`exMax (regionGraph S) ≤ a |S| + (a / (2 d)) |∂S|` where `a = exchangeDensity d`. -/
theorem exMax_regionGraph_le_exact (d : ℕ) (S : Finset (Fin d → ℤ)) :
    exMax (regionGraph S) ≤
      exchangeDensity d * (S.card : ℝ) +
        exchangeDensity d / (2 * (d : ℝ)) * (latBoundary S : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := ExDensity.regMax_le_card S
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero, add_zero] at h0 ⊢
    have ha : 0 ≤ exchangeDensity 0 := by
      rw [exchangeDensity_eq]
      exact ExDensity.boxDensity_nonneg
    exact h0.trans (mul_nonneg ha (Nat.cast_nonneg _))
  · obtain ⟨B, m, _, hS⟩ := exists_symm_latBox S
    have hlim : Tendsto
        (fun n : ℕ =>
          (exMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d) *
            ((S.card : ℝ) + (latBoundary S : ℝ) / (2 * (d : ℝ))))
        atTop
        (𝓝 (exchangeDensity d * ((S.card : ℝ) + (latBoundary S : ℝ) / (2 * (d : ℝ))))) := by
      rw [exchangeDensity_eq]
      exact (ExDensity.torus_density_tendsto d).mul_const _
    have hle : exMax (regionGraph S) ≤
        exchangeDensity d * ((S.card : ℝ) + (latBoundary S : ℝ) / (2 * (d : ℝ))) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      exact exMax_regionGraph_le_torus hd (by omega : m + 2 ≤ 2 * n + 4) hS
    refine hle.trans_eq ?_
    ring

lemma exchangeDensity_div_two_mul_le_one (d : ℕ) :
    exchangeDensity d / (2 * (d : ℝ)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · rw [exchangeDensity_eq]
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [div_le_one hd_pos]
    exact ExDensity.boxDensity_le

/-- **Sharp infinite-lattice spin maximum bound (explicit constant `1` on the boundary):**
`exMax (regionGraph S) ≤ exchangeDensity d * S.card + latBoundary S`. -/
theorem exMax_regionGraph_le (d : ℕ) (S : Finset (Fin d → ℤ)) :
    exMax (regionGraph S) ≤ exchangeDensity d * (S.card : ℝ) + (latBoundary S : ℝ) := by
  refine (exMax_regionGraph_le_exact d S).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (exchangeDensity_div_two_mul_le_one d)
    (Nat.cast_nonneg (latBoundary S))
  linarith

/-- **Sharp infinite-lattice spin maximum bound (existential constant form):**
`exMax (regionGraph S) ≤ exchangeDensity d * S.card + C * latBoundary S`. -/
theorem exchange_region_sharp (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (Fin d → ℤ),
      exMax (regionGraph S) ≤ exchangeDensity d * (S.card : ℝ) + C * (latBoundary S : ℝ) :=
  ⟨1, one_pos, fun S => by simpa only [one_mul] using exMax_regionGraph_le d S⟩

end LatticeRegion

/-! ### Part 3: Lemma 2.1 on the torus `(ℤ / Lℤ)^d` (nonwrapping and general forms) -/

section TorusRegion

private lemma dim_toNat_cast (d : Dim) : (d.toNat : ℝ) = d.toReal := by
  cases d <;> rfl

private lemma exchangeDensity_nonneg (d : ℕ) : 0 ≤ exchangeDensity d := by
  rw [exchangeDensity_eq]
  exact ExDensity.boxDensity_nonneg

private lemma boundary_card_eq_sum (d : Dim) {L : ℕ} [NeZero L] (Y : Finset (Sites d L)) :
    (boundary d L Y).card =
      ∑ y ∈ Y, (Yᶜ.filter fun y' => (torusGraph d.toNat L).Adj y y').card := by
  unfold boundary
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm

/-! #### Nonwrapping torus regions (no `L^{d - 1}` error) -/

private def liftAt {D L : ℕ} (z y : Site D L) : Fin D → ℤ :=
  fun j => ((y j - z j).val : ℤ)

private lemma liftAt_inj {D L : ℕ} [NeZero L] (z : Site D L) :
    Function.Injective (liftAt z) := by
  intro y₁ y₂ h
  funext j
  have hj : ((y₁ j - z j).val : ℤ) = ((y₂ j - z j).val : ℤ) := congrFun h j
  exact sub_left_injective (ZMod.val_injective L (Int.ofNat.inj hj))

private lemma toTorus_liftAt {D L : ℕ} [NeZero L] (z y : Site D L) :
    z + BallTrial.toTorus L (liftAt z y) = y := by
  funext j
  change z j + (((y j - z j).val : ℤ) : ZMod L) = y j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]

private lemma zmod_one_ne_zero {L : ℕ} (hL3 : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have : NeZero L := ⟨by omega⟩
  have h1 : ((1 : ℕ) : ZMod L).val = (0 : ZMod L).val := by simpa using congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : 1 < L), ZMod.val_zero] at h1
  omega

private lemma zmod_two_ne_zero {L : ℕ} (hL3 : 3 ≤ L) : (2 : ZMod L) ≠ 0 := by
  intro h
  have : NeZero L := ⟨by omega⟩
  have h2 : ((2 : ℕ) : ZMod L).val = (0 : ZMod L).val := by simpa using congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : 2 < L), ZMod.val_zero] at h2
  omega

private lemma liftAt_step {D L : ℕ} [NeZero L] {z y₁ y₂ : Site D L}
    (h1 : ∀ i, (y₁ i - z i).val ≤ L - 2) (h2 : ∀ i, (y₂ i - z i).val ≤ L - 2)
    (hL3 : 3 ≤ L) (j : Fin D) :
    y₂ = y₁ + Pi.single j 1 ↔ liftAt z y₂ = liftAt z y₁ + Pi.single j 1 := by
  constructor
  · intro h
    refine BallTrial.toTorus_injOn_near (L := L) (fun i => ?_) ?_
    · have a1 := h1 i
      have a2 := h2 i
      dsimp only [liftAt, Pi.add_apply]
      by_cases hij : i = j
      · subst hij; simp only [Pi.single_eq_same]; rw [abs_lt]; omega
      · simp only [Pi.single_eq_of_ne hij]; rw [abs_lt]; omega
    · apply add_left_cancel (a := z)
      rw [toTorus_liftAt, BallTrial.toTorus_add, BallTrial.toTorus_single, ← add_assoc,
        toTorus_liftAt, h]
  · intro h
    calc y₂ = z + BallTrial.toTorus L (liftAt z y₂) := (toTorus_liftAt z y₂).symm
      _ = y₁ + Pi.single j 1 := by
          rw [h, BallTrial.toTorus_add, BallTrial.toTorus_single, ← add_assoc, toTorus_liftAt]

/-- Spin maximum bound without `L^{d - 1}` error for any torus region `Y` omitting at least one
hyperplane in every coordinate direction. -/
theorem exMax_subGraph_torus_le_of_omits_hyperplanes (d : Dim) {L : ℕ} [NeZero L]
    {Y : Finset (Sites d L)} (hY : ∀ j : Fin d.toNat, ∃ w : ZMod L, ∀ y ∈ Y, y j ≠ w) :
    exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) := by
  classical
  by_cases hL3 : 3 ≤ L
  · choose w hw using hY
    let z : Sites d L := fun j => w j + 1
    have hval_le : ∀ y ∈ Y, ∀ j : Fin d.toNat, (y j - z j).val ≤ L - 2 := by
      intro y hy j
      have hlt : (y j - z j).val < L := ZMod.val_lt _
      have hne : (y j - z j).val ≠ L - 1 := by
        intro heq
        have hcast : (((y j - z j).val : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) :=
          congrArg Nat.cast heq
        rw [ZMod.natCast_zmod_val] at hcast
        have hadd : (y j - z j) + 1 = ((L - 1 : ℕ) : ZMod L) + 1 :=
          congrArg (· + 1) hcast
        have hL1 : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
          have h1 : ((L - 1 + 1 : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) + 1 := by
            push_cast; rfl
          rw [← h1, Nat.sub_add_cancel (by omega : 1 ≤ L), ZMod.natCast_self]
        rw [hL1] at hadd
        have hyw : y j = w j := by
          dsimp only [z] at hadd
          linear_combination hadd
        exact hw j y hy hyw
      omega
    let S : Finset (Fin d.toNat → ℤ) := Y.image (liftAt z)
    have hcard : S.card = Y.card := Finset.card_image_of_injective Y (liftAt_inj z)
    let e_SY : {x // x ∈ S} ≃ {y : Sites d L // y ∈ Y} :=
      { toFun := fun x => ⟨z + BallTrial.toTorus L x.1, by
          rcases Finset.mem_image.mp x.2 with ⟨y, hy, he⟩
          rwa [← he, toTorus_liftAt]⟩
        invFun := fun y => ⟨liftAt z y.1, Finset.mem_image_of_mem _ y.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          dsimp only
          rcases Finset.mem_image.mp x.2 with ⟨y, _, he⟩
          rw [← he, toTorus_liftAt]
        right_inv := fun y => Subtype.ext (toTorus_liftAt z y.1) }
    have hex : exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) = exMax (regionGraph S) := by
      symm
      refine ExDensity.exMax_congr e_SY fun u v => ?_
      rcases Finset.mem_image.mp u.2 with ⟨y₁, hy₁, hu_eq⟩
      rcases Finset.mem_image.mp v.2 with ⟨y₂, hy₂, hv_eq⟩
      have he1 : (e_SY u).1 = y₁ := by change z + BallTrial.toTorus L u.1 = y₁; rw [← hu_eq, toTorus_liftAt]
      have he2 : (e_SY v).1 = y₂ := by change z + BallTrial.toTorus L v.1 = y₂; rw [← hv_eq, toTorus_liftAt]
      change (∃ j : Fin d.toNat, v.1 = u.1 + Pi.single j 1 ∨ u.1 = v.1 + Pi.single j 1) ↔
        (torusGraph d.toNat L).Adj (e_SY u).1 (e_SY v).1
      rw [he1, he2, ← hu_eq, ← hv_eq]
      constructor
      · rintro ⟨j, h | h⟩
        · have hy : y₂ = y₁ + Pi.single j 1 :=
            (liftAt_step (hval_le y₁ hy₁) (hval_le y₂ hy₂) hL3 j).mpr h
          refine ⟨fun he => (latGraph d.toNat).loopless.irrefl (liftAt z y₁)
            ⟨j, Or.inl (he ▸ h)⟩, j, Or.inl hy⟩
        · have hy : y₁ = y₂ + Pi.single j 1 :=
            (liftAt_step (hval_le y₂ hy₂) (hval_le y₁ hy₁) hL3 j).mpr h
          refine ⟨fun he => (latGraph d.toNat).loopless.irrefl (liftAt z y₁)
            ⟨j, Or.inr (he ▸ h)⟩, j, Or.inr hy⟩
      · rintro ⟨_, j, h | h⟩
        · exact ⟨j, Or.inl ((liftAt_step (hval_le y₁ hy₁) (hval_le y₂ hy₂) hL3 j).mp h)⟩
        · exact ⟨j, Or.inr ((liftAt_step (hval_le y₂ hy₂) (hval_le y₁ hy₁) hL3 j).mp h)⟩
    have hbdry : latBoundary S ≤ (boundary d L Y).card := by
      rw [boundary_card_eq_sum]
      unfold latBoundary
      rw [show S = Y.image (liftAt z) from rfl,
        Finset.sum_image fun y₁ _ y₂ _ h => liftAt_inj z h]
      refine Finset.sum_le_sum fun y hy => ?_
      let nbr : Fin d.toNat ⊕ Fin d.toNat → Sites d L :=
        Sum.elim (fun j => y + Pi.single j 1) (fun j => y - Pi.single j 1)
      let D : Finset (Fin d.toNat ⊕ Fin d.toNat) :=
        Finset.univ.filter fun s =>
          Sum.elim (fun j => liftAt z y + Pi.single j 1 ∉ S)
            (fun j => liftAt z y - Pi.single j 1 ∉ S) s
      have hD_card :
          (∑ j : Fin d.toNat,
            ((if liftAt z y + Pi.single j 1 ∉ S then 1 else 0) +
              if liftAt z y - Pi.single j 1 ∉ S then 1 else 0)) = D.card := by
        dsimp only [D]
        rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        by_cases h1 : liftAt z y + Pi.single j 1 ∈ S <;>
          by_cases h2 : liftAt z y - Pi.single j 1 ∈ S <;> simp [h1, h2]
      rw [hD_card]
      refine Finset.card_le_card_of_injOn nbr (fun s hs => ?_) (fun s₁ _ s₂ _ h => ?_)
      · rw [Finset.mem_coe] at hs ⊢
        have hs' := (Finset.mem_filter.mp hs).2
        rw [Finset.mem_filter]
        rcases s with j | j
        · refine ⟨Finset.mem_compl.mpr fun hy' => hs' ?_, ?_⟩
          · have hstep := (liftAt_step (hval_le y hy) (hval_le _ hy') hL3 j).mp rfl
            rw [← hstep]
            exact Finset.mem_image_of_mem _ hy'
          · refine ⟨fun he => zmod_one_ne_zero hL3 ?_, j, Or.inl rfl⟩
            have hj := congrFun he j
            simp only [nbr, Sum.elim_inl, Pi.add_apply, Pi.single_eq_same] at hj
            linear_combination -hj
        · refine ⟨Finset.mem_compl.mpr fun hy' => hs' ?_, ?_⟩
          · dsimp only [nbr, Sum.elim_inr] at hy'
            have hy_eq : y = (y - Pi.single j 1) + Pi.single j 1 := (sub_add_cancel _ _).symm
            have hstep := (liftAt_step (hval_le _ hy') (hval_le y hy) hL3 j).mp hy_eq
            have hsub : liftAt z y - Pi.single j 1 = liftAt z (y - Pi.single j 1) := by
              rw [hstep, add_sub_cancel_right]
            rw [hsub]
            exact Finset.mem_image_of_mem _ hy'
          · refine ⟨fun he => zmod_one_ne_zero hL3 ?_, j, Or.inr (sub_add_cancel _ _).symm⟩
            have hj := congrFun he j
            simp only [nbr, Sum.elim_inr, Pi.sub_apply, Pi.single_eq_same] at hj
            linear_combination hj
      · rcases s₁ with j₁ | j₁ <;> rcases s₂ with j₂ | j₂
        · congr 1
          by_contra hne
          have hj := congrFun h j₁
          simp only [nbr, Sum.elim_inl, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hne, add_zero] at hj
          exact zmod_one_ne_zero hL3 (by linear_combination hj)
        · exfalso
          by_cases hjj : j₁ = j₂
          · subst hjj
            have hj := congrFun h j₁
            simp only [nbr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
              Pi.single_eq_same] at hj
            exact zmod_two_ne_zero hL3 (by linear_combination hj)
          · have hj := congrFun h j₁
            simp only [nbr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hjj, sub_zero] at hj
            exact zmod_one_ne_zero hL3 (by linear_combination hj)
        · exfalso
          by_cases hjj : j₁ = j₂
          · subst hjj
            have hj := congrFun h j₁
            simp only [nbr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
              Pi.single_eq_same] at hj
            exact zmod_two_ne_zero hL3 (by linear_combination -hj)
          · have hj := congrFun h j₁
            simp only [nbr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hjj, add_zero] at hj
            exact zmod_one_ne_zero hL3 (by linear_combination -hj)
        · congr 1
          by_contra hne
          have hj := congrFun h j₁
          simp only [nbr, Sum.elim_inr, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hne, sub_zero] at hj
          exact zmod_one_ne_zero hL3 (by linear_combination -hj)
    rw [hex]
    refine (exMax_regionGraph_le_exact d.toNat S).trans ?_
    rw [hcard, dim_toNat_cast]
    have hcoeff : 0 ≤ exchangeDensity d.toNat / (2 * d.toReal) :=
      div_nonneg (exchangeDensity_nonneg _)
        (mul_nonneg (by norm_num) (Sec1.dim_toReal_pos d).le)
    have hbdry_real : (latBoundary S : ℝ) ≤ ((boundary d L Y).card : ℝ) := by exact_mod_cast hbdry
    linarith [mul_le_mul_of_nonneg_left hbdry_real hcoeff]
  · -- For `L ≤ 2`, omitting one value per coordinate leaves at most one site in `Y`, hence no bonds.
    have hsubsing : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂
      funext j
      obtain ⟨w, hw⟩ := hY j
      have hv1 : (y₁ j).val < L := ZMod.val_lt _
      have hv2 : (y₂ j).val < L := ZMod.val_lt _
      have hvw : w.val < L := ZMod.val_lt _
      have hn1 : (y₁ j).val ≠ w.val := fun he => hw y₁ hy₁ (ZMod.val_injective L he)
      have hn2 : (y₂ j).val ≠ w.val := fun he => hw y₂ hy₂ (ZMod.val_injective L he)
      exact ZMod.val_injective L (by omega)
    have hzero : exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) = 0 := by
      obtain ⟨ψ, -, -, hψ⟩ := ExDensity.exists_exMax (subGraph (torusGraph d.toNat L) (· ∈ Y))
      rw [← hψ, ExDensity.qf_exchangeMat]
      have hnoadj : ∀ u v : {x : Sites d L // x ∈ Y},
          ¬(subGraph (torusGraph d.toNat L) (· ∈ Y)).Adj u v := by
        intro u v huv
        exact huv.1 (hsubsing u.1 u.2 v.1 v.2)
      simp [hnoadj]
    rw [hzero]
    have ha := exchangeDensity_nonneg d.toNat
    have hd := (Sec1.dim_toReal_pos d).le
    positivity

private lemma omits_hyperplanes_of_subset_cube {d : Dim} {L q : ℕ} [NeZero L]
    {z : Sites d L} {Y : Finset (Sites d L)} (hq : q < L) (hY : Y ⊆ cube q z) :
    ∀ j : Fin d.toNat, ∃ w : ZMod L, ∀ y ∈ Y, y j ≠ w := by
  intro j
  refine ⟨z j + ((L - 1 : ℕ) : ZMod L), fun y hy he => ?_⟩
  have hyc := (Finset.mem_filter.mp (hY hy)).2 j
  have hsub : y j - z j = ((L - 1 : ℕ) : ZMod L) := by linear_combination he
  rw [hsub, ZMod.val_natCast_of_lt (by omega : L - 1 < L)] at hyc
  omega

private lemma omits_hyperplanes_of_subset_latBox {d : Dim} {L : ℕ} [NeZero L]
    {c : Fin d.toNat → ℤ} {ℓ : Fin d.toNat → ℕ} {Y : Finset (Sites d L)}
    (hℓ : ∀ j, ℓ j < L) (hY : Y ⊆ (latBox c ℓ).image (toTorus L)) :
    ∀ j : Fin d.toNat, ∃ w : ZMod L, ∀ y ∈ Y, y j ≠ w := by
  intro j
  refine ⟨((c j - 1 : ℤ) : ZMod L), fun y hy he => ?_⟩
  rcases Finset.mem_image.mp (hY hy) with ⟨x, hx, rfl⟩
  have hxj := ExDensity.mem_latBox.mp hx j
  change ((x j : ℤ) : ZMod L) = ((c j - 1 : ℤ) : ZMod L) at he
  have hcast : ((x j - (c j - 1) : ℤ) : ZMod L) = 0 := by
    rw [Int.cast_sub, he, sub_self]
  have hdvd : (L : ℤ) ∣ (x j - (c j - 1)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hlt := hℓ j
  have habs : |x j - (c j - 1)| < (L : ℤ) := by
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- Spin maximum bound without `L^{d - 1}` error for any torus region `Y ⊆ cube q z` with `q < L`. -/
theorem exMax_subGraph_torus_le_of_subset_cube (d : Dim) {L q : ℕ} [NeZero L]
    {z : Sites d L} {Y : Finset (Sites d L)} (hq : q < L) (hY : Y ⊆ cube q z) :
    exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) :=
  exMax_subGraph_torus_le_of_omits_hyperplanes d (omits_hyperplanes_of_subset_cube hq hY)

/-- **Nonwrapping Lemma 2.1 (arbitrary norm, `Y ⊆ cube q z` with `q < L`):**
Sharp singlet bound without `L^{d - 1}` error for any real or purified wave `f`. -/
theorem singlets_le_of_subset_cube_nsq (d : Dim) {L q : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : Sites d L} {Y : Finset (Sites d L)} (hq : q < L) (hY : Y ⊆ cube q z)
    (f : TJConf (Sites d L) → H) :
    singlets d Y f ≤
      (exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ)) * nsq f :=
  (singlets_le_exMax d Y f).trans
    (mul_le_mul_of_nonneg_right (exMax_subGraph_torus_le_of_subset_cube d hq hY) (nsq_nonneg f))

/-- **Nonwrapping Lemma 2.1 (unit norm, `Y ⊆ cube q z` with `q < L`, exact coefficient):**
Sharp singlet bound without `L^{d - 1}` error for any unit-norm real or purified wave `f`. -/
theorem singlets_le_of_subset_cube (d : Dim) {L q : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : Sites d L} {Y : Finset (Sites d L)} (hq : q < L) (hY : Y ⊆ cube q z)
    {f : TJConf (Sites d L) → H} (hf : nsq f = 1) :
    singlets d Y f ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) := by
  simpa [hf] using singlets_le_of_subset_cube_nsq d hq hY f

/-- **Nonwrapping Lemma 2.1 (arbitrary norm, `Y` omitting one hyperplane per coordinate):** -/
theorem singlets_le_of_omits_hyperplanes_nsq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : Finset (Sites d L)} (hY : ∀ j : Fin d.toNat, ∃ w : ZMod L, ∀ y ∈ Y, y j ≠ w)
    (f : TJConf (Sites d L) → H) :
    singlets d Y f ≤
      (exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ)) * nsq f :=
  (singlets_le_exMax d Y f).trans
    (mul_le_mul_of_nonneg_right (exMax_subGraph_torus_le_of_omits_hyperplanes d hY) (nsq_nonneg f))

/-- **Nonwrapping Lemma 2.1 (unit norm, `Y` omitting one hyperplane per coordinate):** -/
theorem singlets_le_of_omits_hyperplanes (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : Finset (Sites d L)} (hY : ∀ j : Fin d.toNat, ∃ w : ZMod L, ∀ y ∈ Y, y j ≠ w)
    {f : TJConf (Sites d L) → H} (hf : nsq f = 1) :
    singlets d Y f ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) := by
  simpa [hf] using singlets_le_of_omits_hyperplanes_nsq d hY f

/-- **Nonwrapping Lemma 2.1 (arbitrary norm, `Y ⊆ (latBox c ℓ).image (toTorus L)` with `ℓ j < L`):** -/
theorem singlets_le_of_subset_latBox_nsq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : Fin d.toNat → ℤ} {ℓ : Fin d.toNat → ℕ} {Y : Finset (Sites d L)}
    (hℓ : ∀ j, ℓ j < L) (hY : Y ⊆ (latBox c ℓ).image (toTorus L))
    (f : TJConf (Sites d L) → H) :
    singlets d Y f ≤
      (exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ)) * nsq f :=
  singlets_le_of_omits_hyperplanes_nsq d (omits_hyperplanes_of_subset_latBox hℓ hY) f

/-- **Nonwrapping Lemma 2.1 (unit norm, `Y ⊆ (latBox c ℓ).image (toTorus L)` with `ℓ j < L`):** -/
theorem singlets_le_of_subset_latBox (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : Fin d.toNat → ℤ} {ℓ : Fin d.toNat → ℕ} {Y : Finset (Sites d L)}
    (hℓ : ∀ j, ℓ j < L) (hY : Y ⊆ (latBox c ℓ).image (toTorus L))
    {f : TJConf (Sites d L) → H} (hf : nsq f = 1) :
    singlets d Y f ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) :=
  singlets_le_of_omits_hyperplanes d (omits_hyperplanes_of_subset_latBox hℓ hY) hf

/-- **Nonwrapping Lemma 2.1 (unit norm, `Y ⊆ Q.sites.image (toTorus L)` for `Q : Box d.toNat`):** -/
theorem singlets_le_of_subset_box (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Box d.toNat} {Y : Finset (Sites d L)}
    (hQ : ∀ j, Q.side j < L) (hY : Y ⊆ Q.sites.image (toTorus L))
    {f : TJConf (Sites d L) → H} (hf : nsq f = 1) :
    singlets d Y f ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) :=
  singlets_le_of_subset_latBox d hQ hY hf

/-- **Nonwrapping Lemma 2.1 (existential boundary constant, `Y ⊆ cube q z` with `q < L`):** -/
theorem lemma_2_1_nonwrapping_cube (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L q : ℕ) [NeZero L] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (z : Sites d L) (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H),
        q < L → Y ⊆ cube q z → nsq f = 1 →
        singlets d Y f ≤
          exchangeDensity d.toNat * (Y.card : ℝ) + C * ((boundary d L Y).card : ℝ) := by
  refine ⟨1, one_pos, fun L q _ _ _ _ z Y f hq hY hf => ?_⟩
  refine (singlets_le_of_subset_cube d hq hY hf).trans ?_
  have h1 : exchangeDensity d.toNat / (2 * d.toReal) ≤ 1 := by
    rw [← dim_toNat_cast]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (boundary d L Y).card)]

/-- **Nonwrapping Lemma 2.1 (existential boundary constant, `latBox` image of sides `< L`):** -/
theorem lemma_2_1_nonwrapping_box (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (c : Fin d.toNat → ℤ) (ℓ : Fin d.toNat → ℕ)
        (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H),
        (∀ j, ℓ j < L) → Y ⊆ (latBox c ℓ).image (toTorus L) → nsq f = 1 →
        singlets d Y f ≤
          exchangeDensity d.toNat * (Y.card : ℝ) + C * ((boundary d L Y).card : ℝ) := by
  refine ⟨1, one_pos, fun L _ _ _ _ c ℓ Y f hℓ hY hf => ?_⟩
  refine (singlets_le_of_subset_latBox d hℓ hY hf).trans ?_
  have h1 : exchangeDensity d.toNat / (2 * d.toReal) ≤ 1 := by
    rw [← dim_toNat_cast]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (boundary d L Y).card)]

/-! #### General torus regions (Lemma 2.1 with `C L^{d - 1}` cut cost) -/

private lemma latBoundary_open_torus_le (d : Dim) (L : ℕ) [NeZero L] :
    (latBoundary (latBox (0 : Fin d.toNat → ℤ) fun _ => L) : ℝ) ≤
      2 * d.toReal * (L : ℝ) ^ (d.toNat - 1) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hbd := ExDensity.latBoundary_box_le (0 : Fin d.toNat → ℤ)
    (fun _ : Fin d.toNat => le_refl L)
  have hcard : ((latBox (0 : Fin d.toNat → ℤ) fun _ => L).card : ℝ) = (L : ℝ) ^ d.toNat := by
    rw [ExDensity.card_latBox]; simp
  have hpow : (L : ℝ) ^ d.toNat = (L : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
    cases d <;> simp [Dim.toNat, pow_succ, mul_assoc]
  rw [hcard, dim_toNat_cast, hpow] at hbd
  exact le_of_mul_le_mul_left (by linarith) hL_pos

/-- General torus subgraph spin maximum bound by cutting `(ℤ / Lℤ)^d` open to `[0, L)^d`. -/
theorem exMax_subGraph_torus_le (d : Dim) {L : ℕ} [NeZero L] (Y : Finset (Sites d L)) :
    exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) +
        4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) := by
  classical
  set Q := latBox (0 : Fin d.toNat → ℤ) (fun _ => L) with hQ
  let e := ExDensity.cubeEquiv d.toNat L
  let S : Finset (Fin d.toNat → ℤ) := Q.filter fun x => BallTrial.toTorus L x ∈ Y
  have hS_sub : S ⊆ Q := Finset.filter_subset _ Q
  let e_SY : {x // x ∈ S} ≃ {y : Sites d L // y ∈ Y} :=
    { toFun := fun x => ⟨e ⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
        (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y => ⟨(e.symm y.1).1, Finset.mem_filter.mpr
        ⟨(e.symm y.1).2, by
          change e (e.symm y.1) ∈ Y
          rw [e.apply_symm_apply]
          exact y.2⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  have hcard : S.card = Y.card := by
    have := Fintype.card_congr e_SY
    simpa using this
  let K : SimpleGraph {x // x ∈ S} := (subGraph (torusGraph d.toNat L) (· ∈ Y)).comap e_SY
  have hK_adj : ∀ u v : {x // x ∈ S},
      K.Adj u v ↔ (torusGraph d.toNat L).Adj (e_SY u).1 (e_SY v).1 := fun _ _ => Iff.rfl
  let _ : DecidableRel K.Adj := fun u v => decidable_of_iff _ (hK_adj u v).symm
  have hex_K : exMax K = exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) :=
    ExDensity.exMax_congr e_SY fun _ _ => Iff.rfl
  have hex_cut : exMax (subGraph (torusGraph d.toNat L) (· ∈ Y)) ≤
      exMax (regionGraph S) + (latBoundary Q : ℝ) := by
    rw [← hex_K]
    refine (ExDensity.exMax_le_add (regionGraph S) K).trans (add_le_add le_rfl ?_)
    have hper_u : ∀ u : {x // x ∈ S},
        (∑ v : {x // x ∈ S}, if K.Adj u v ∧ ¬(regionGraph S).Adj u v then (1 : ℝ) else 0) ≤
          ExDensity.outDeg Q u.1 := by
      intro u
      let uQ : {x // x ∈ Q} := ⟨u.1, hS_sub u.2⟩
      refine ExDensity.sum_dir_le (fun v : {x // x ∈ S} => (e_SY v).1)
        (Subtype.val_injective.comp e_SY.injective) _
        (fun j => e uQ + Pi.single j 1)
        (fun j => e uQ - Pi.single j 1)
        (fun j => u.1 + Pi.single j 1 ∉ Q)
        (fun j => u.1 - Pi.single j 1 ∉ Q) ?_
      rintro v ⟨⟨_, j, hj | hj⟩, hno⟩
      · refine ⟨j, Or.inl ⟨hj, fun hmem => hno ?_⟩⟩
        have h1 : e ⟨_, hmem⟩ = (e_SY v).1 :=
          (ExDensity.cubeEquiv_add d.toNat L uQ ⟨_, hmem⟩ j rfl).trans hj.symm
        have h2 := congrArg Subtype.val (e.injective h1)
        exact ⟨j, Or.inl h2.symm⟩
      · have hj' : e uQ = (e_SY v).1 + Pi.single j 1 := hj
        refine ⟨j, Or.inr ⟨by rw [hj', add_sub_cancel_right], fun hmem => hno ?_⟩⟩
        have h1 : e uQ = e ⟨_, hmem⟩ + Pi.single j 1 :=
          ExDensity.cubeEquiv_add d.toNat L ⟨_, hmem⟩ uQ j (sub_add_cancel _ _).symm
        have h2 := congrArg Subtype.val (e.injective (add_right_cancel (hj.symm.trans h1)))
        exact ⟨j, Or.inr (by rw [h2, sub_add_cancel])⟩
    refine (Finset.sum_le_sum fun u _ => hper_u u).trans ?_
    rw [Finset.sum_coe_sort S, ExDensity.latBoundary_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun x _ _ => ExDensity.outDeg_nonneg Q x
  have hbdry_S : (latBoundary S : ℝ) ≤ ((boundary d L Y).card : ℝ) + (latBoundary Q : ℝ) := by
    have hnat : latBoundary S ≤ (boundary d L Y).card + latBoundary Q := by
      have hsplit_x : ∀ x ∈ S,
          (∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∉ S then 1 else 0) +
              if x - Pi.single j 1 ∉ S then 1 else 0)) ≤
          (∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∉ Q then 1 else 0) +
              if x - Pi.single j 1 ∉ Q then 1 else 0)) +
          (∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∈ Q ∧ x + Pi.single j 1 ∉ S then 1 else 0) +
              if x - Pi.single j 1 ∈ Q ∧ x - Pi.single j 1 ∉ S then 1 else 0)) := by
        intro x _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h1Q : x + Pi.single j 1 ∈ Q <;> by_cases h1S : x + Pi.single j 1 ∈ S <;>
          by_cases h2Q : x - Pi.single j 1 ∈ Q <;> by_cases h2S : x - Pi.single j 1 ∈ S <;>
          simp [h1Q, h1S, h2Q, h2S]
      have hsum_split : latBoundary S ≤
          (∑ x ∈ S, ∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∉ Q then 1 else 0) +
              if x - Pi.single j 1 ∉ Q then 1 else 0)) +
          (∑ x ∈ S, ∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∈ Q ∧ x + Pi.single j 1 ∉ S then 1 else 0) +
              if x - Pi.single j 1 ∈ Q ∧ x - Pi.single j 1 ∉ S then 1 else 0)) := by
        unfold latBoundary
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hsplit_x
      have hout_Q :
          (∑ x ∈ S, ∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∉ Q then 1 else 0) +
              if x - Pi.single j 1 ∉ Q then 1 else 0)) ≤ latBoundary Q := by
        unfold latBoundary
        exact Finset.sum_le_sum_of_subset hS_sub
      have hin_Q :
          (∑ x ∈ S, ∑ j : Fin d.toNat,
            ((if x + Pi.single j 1 ∈ Q ∧ x + Pi.single j 1 ∉ S then 1 else 0) +
              if x - Pi.single j 1 ∈ Q ∧ x - Pi.single j 1 ∉ S then 1 else 0)) ≤
          (boundary d L Y).card := by
        rw [boundary_card_eq_sum]
        have hsum_equiv :
            (∑ y ∈ Y, (Yᶜ.filter fun y' => (torusGraph d.toNat L).Adj y y').card) =
            ∑ u : {x // x ∈ S},
              (Yᶜ.filter fun y' => (torusGraph d.toNat L).Adj (e_SY u).1 y').card := by
          rw [← Finset.sum_coe_sort Y, ← e_SY.sum_comp]
        rw [hsum_equiv, ← Finset.sum_coe_sort S]
        refine Finset.sum_le_sum fun u _ => ?_
        let step : Fin d.toNat ⊕ Fin d.toNat → (Fin d.toNat → ℤ) :=
          Sum.elim (fun j => u.1 + Pi.single j 1) (fun j => u.1 - Pi.single j 1)
        let D : Finset (Fin d.toNat ⊕ Fin d.toNat) :=
          Finset.univ.filter fun s => step s ∈ Q ∧ step s ∉ S
        have hD_card :
            (∑ j : Fin d.toNat,
              ((if u.1 + Pi.single j 1 ∈ Q ∧ u.1 + Pi.single j 1 ∉ S then 1 else 0) +
                if u.1 - Pi.single j 1 ∈ Q ∧ u.1 - Pi.single j 1 ∉ S then 1 else 0)) = D.card := by
          dsimp only [D]
          rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          rfl
        rw [hD_card]
        refine Finset.card_le_card_of_injOn (fun s => BallTrial.toTorus L (step s))
          (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h => ?_)
        · rw [Finset.mem_coe] at hs ⊢
          obtain ⟨hsQ, hsS⟩ := (Finset.mem_filter.mp hs).2
          rw [Finset.mem_filter]
          have hnotY : BallTrial.toTorus L (step s) ∉ Y := fun hy =>
            hsS (Finset.mem_filter.mpr ⟨hsQ, hy⟩)
          refine ⟨Finset.mem_compl.mpr hnotY, ?_⟩
          have hne_Z : u.1 ≠ step s := by
            rcases s with j | j
            · intro he
              have hj := congrFun he j
              simp only [step, Sum.elim_inl, Pi.add_apply, Pi.single_eq_same] at hj
              omega
            · intro he
              have hj := congrFun he j
              simp only [step, Sum.elim_inr, Pi.sub_apply, Pi.single_eq_same] at hj
              omega
          have hne_tor : (e_SY u).1 ≠ BallTrial.toTorus L (step s) := by
            intro he
            have he' : e ⟨u.1, hS_sub u.2⟩ = e ⟨step s, hsQ⟩ := he
            exact hne_Z (congrArg Subtype.val (e.injective he'))
          refine ⟨hne_tor, ?_⟩
          rcases s with j | j
          · exact ⟨j, Or.inl (by
              change BallTrial.toTorus L (u.1 + Pi.single j 1) =
                BallTrial.toTorus L u.1 + Pi.single j 1
              rw [BallTrial.toTorus_add, BallTrial.toTorus_single])⟩
          · exact ⟨j, Or.inr (by
              change BallTrial.toTorus L u.1 =
                BallTrial.toTorus L (u.1 - Pi.single j 1) + Pi.single j 1
              rw [← BallTrial.toTorus_single, ← BallTrial.toTorus_add, sub_add_cancel])⟩
        · rw [Finset.mem_coe] at hs₁ hs₂
          have hs₁Q := (Finset.mem_filter.mp hs₁).2.1
          have hs₂Q := (Finset.mem_filter.mp hs₂).2.1
          have he' : e ⟨step s₁, hs₁Q⟩ = e ⟨step s₂, hs₂Q⟩ := h
          have hstep_eq : step s₁ = step s₂ := congrArg Subtype.val (e.injective he')
          rcases s₁ with j₁ | j₁ <;> rcases s₂ with j₂ | j₂
          · congr 1
            by_contra hne
            have hj := congrFun hstep_eq j₁
            simp only [step, Sum.elim_inl, Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hne] at hj
            omega
          · exfalso
            have hj := congrFun hstep_eq j₁
            by_cases hjj : j₁ = j₂
            · subst hjj
              simp only [step, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
                Pi.single_eq_same] at hj
              omega
            · simp only [step, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
                Pi.single_eq_same, Pi.single_eq_of_ne hjj] at hj
              omega
          · exfalso
            have hj := congrFun hstep_eq j₁
            by_cases hjj : j₁ = j₂
            · subst hjj
              simp only [step, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
                Pi.single_eq_same] at hj
              omega
            · simp only [step, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
                Pi.single_eq_same, Pi.single_eq_of_ne hjj] at hj
              omega
          · congr 1
            by_contra hne
            have hj := congrFun hstep_eq j₁
            simp only [step, Sum.elim_inr, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hne] at hj
            omega
      omega
    exact_mod_cast hnat
  have hex_S := exMax_regionGraph_le_exact d.toNat S
  rw [hcard, dim_toNat_cast] at hex_S
  have hcoeff_nonneg : 0 ≤ exchangeDensity d.toNat / (2 * d.toReal) :=
    div_nonneg (exchangeDensity_nonneg _)
      (mul_nonneg (by norm_num) (Sec1.dim_toReal_pos d).le)
  have hcoeff_le : exchangeDensity d.toNat / (2 * d.toReal) ≤ 1 := by
    rw [← dim_toNat_cast]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  have hQ_bd := latBoundary_open_torus_le d L
  have h1 := mul_le_mul_of_nonneg_left hbdry_S hcoeff_nonneg
  have h2 := mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg (latBoundary Q))
  linarith

/-- **Lemma 2.1 (arbitrary norm, explicit coefficients):**
For every torus subset `Y ⊆ (ℤ / Lℤ)^d` and every real or purified wave `f`,
`singlets d Y f ≤ (a |Y| + (a / (2 d)) |∂Y| + 4 d L^{d - 1}) * nsq f`. -/
theorem singlets_le_nsq (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H) :
    singlets d Y f ≤
      (exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) +
        4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f :=
  (singlets_le_exMax d Y f).trans
    (mul_le_mul_of_nonneg_right (exMax_subGraph_torus_le d Y) (nsq_nonneg f))

/-- **Lemma 2.1 (unit norm, explicit coefficients):**
For every torus subset `Y ⊆ (ℤ / Lℤ)^d` and every unit-norm real or purified wave `f`,
`singlets d Y f ≤ a |Y| + (a / (2 d)) |∂Y| + 4 d L^{d - 1}`. -/
theorem singlets_le (d : Dim) {L : ℕ} [NeZero L]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Finset (Sites d L)) {f : TJConf (Sites d L) → H} (hf : nsq f = 1) :
    singlets d Y f ≤
      exchangeDensity d.toNat * (Y.card : ℝ) +
        exchangeDensity d.toNat / (2 * d.toReal) * ((boundary d L Y).card : ℝ) +
        4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) := by
  simpa [hf] using singlets_le_nsq d Y f

/-- **Lemma 2.1 (existential constant form, unit norm):**
For every torus subset `Y ⊆ (ℤ / Lℤ)^d` and every unit-norm real or purified wave `f`,
`singlets d Y f ≤ a |Y| + C |∂Y| + C L^{d - 1}`. -/
theorem lemma_2_1 (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (Y : Finset (Sites d L)) (f : TJConf (Sites d L) → H),
        nsq f = 1 →
        singlets d Y f ≤
          exchangeDensity d.toNat * (Y.card : ℝ) +
            C * ((boundary d L Y).card : ℝ) +
            C * (L : ℝ) ^ (d.toNat - 1) := by
  have hd_pos := Sec1.dim_toReal_pos d
  refine ⟨4 * d.toReal, by positivity, fun L _ _ _ _ Y f hf => ?_⟩
  refine (singlets_le d Y hf).trans ?_
  have h1 : exchangeDensity d.toNat / (2 * d.toReal) ≤ 1 := by
    rw [← dim_toNat_cast]
    exact exchangeDensity_div_two_mul_le_one d.toNat
  have h4d : (1 : ℝ) ≤ 4 * d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hcoeff : exchangeDensity d.toNat / (2 * d.toReal) ≤ 4 * d.toReal := h1.trans h4d
  linarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (boundary d L Y).card)]

end TorusRegion

end WeakExchange
