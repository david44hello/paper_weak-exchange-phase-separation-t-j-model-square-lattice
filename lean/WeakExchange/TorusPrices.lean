-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.MeanPay
import Mathlib

/-! # The torus cube sum and Lemma 4.4 at a common choice of scales

We allow the cutoff to vanish throughout a strip of width 40wR at the
faces. At fixed R,w this strip fits in the sublinear boundary region.
The event used to average a cube's budget protects its whole 50wR
neighborhood. The estimate of the cutoff cost is uniform in translation.
-/

@[expose] public section
noncomputable section
namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Filter Topology
open scoped Matrix

variable {d : Dim} {L q : ℕ} [NeZero L] {R w μ : ℝ}

/-- A witness cutoff for the finite-volume comparison. The estimates
only use its support and values, so a sharp strip suffices. -/
def faceCut (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (x : Sites d L) : ℝ :=
  if x ∈ Pair.strip d L (Pair.thickness R L) then 0 else 1

lemma faceCut_range (d : Dim) (L : ℕ) [NeZero L] (R : ℝ) (x : Sites d L) :
    faceCut d L R x ∈ Set.Icc (0:ℝ) 1 := by
  unfold faceCut
  split <;> simp

def budget (p : Pair d L) (K : Cells d L R w) (W : Window) (μ η C₂ c₀ : ℝ)
    (q : ℕ) : Sites d L → ℝ :=
  meanCost p K W μ η C₂ c₀ q (faceCut d L R) (faceCut_range d L R)

/-- The admissible balanced scale also supplies the one-body inequality
for all buffered pairs with the actual variable coefficient. -/
theorem balanced_periods_with (d : Dim) (T : Balanced.ScaleTest) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ s m : ℝ → ℕ, T.passes n s ∧ (∀ R, s R = 2 ^ m R) ∧ (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧ Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
        Balanced.SlowScale n s ∧
        Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
        Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s R) (Balanced.balancedMu d R n (s R)))
          atTop (𝓝 (rhoStarConst d)) ∧
        ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s R →
          1-thetaVal d ≤ W.α → balanced d R μ W.n W.s →
          ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L), buffered p t W.stop →
          c * integratedDefect d R μ W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
            p.excess W R μ Finset.univ := by
  obtain ⟨c,hc,h⟩ := Balanced.exists_balanced_scale_with d T
  refine ⟨c,hc,?_⟩
  intro n hn
  obtain ⟨s,m,R₀,hpass,_,hs,hs',ht,_,hm,hl,hk,_,hρ,he⟩ := h n hn
  refine ⟨s,m,hpass,hs,hs',ht,hm,hl,hk,hρ,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro μ W h₁ h₂ hα hb L _ p t hbuf
  refine le_trans ?_ (energy_lift_le hbuf hα R μ)
  rw [h₁,h₂] at hb ⊢
  exact (he R μ (thetaVal d) hR le_rfl hb).2.2.2 _ _ _
    (fun x _ => liftSpin_unit p t x) (lift_admissible p t)

theorem balanced_periods (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ s m : ℝ → ℕ, (∀ R, s R = 2 ^ m R) ∧ (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧ Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
        Balanced.SlowScale n s ∧
        Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
        Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s R) (Balanced.balancedMu d R n (s R)))
          atTop (𝓝 (rhoStarConst d)) ∧
        ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s R →
          1-thetaVal d ≤ W.α → balanced d R μ W.n W.s →
          ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L), buffered p t W.stop →
          c * integratedDefect d R μ W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
            p.excess W R μ Finset.univ := by
  obtain ⟨c,hc,h⟩ := balanced_periods_with d Balanced.ScaleTest.trivial
  refine ⟨c,hc,fun n hn => ?_⟩
  obtain ⟨s,m,_,hs⟩ := h n hn
  exact ⟨s,m,hs⟩

/-- Equation (4.4) via (4.2), all three lower bounds of Lemma 4.4, and the local
cell charge, for the very same budget on the original periodic pair.
The slow scale can be fixed for each n before b, η and w. -/
theorem torus_prices_with (d : Dim) (T : Balanced.ScaleTest) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∃ s : ℕ → ℝ → ℕ, (∀ n : ℕ, 1 ≤ n →
      T.passes n (s n) ∧ Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2^n*s n R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2^m) ∧
      Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s n R)) atTop (𝓝 (kappaConst d)) ∧
      Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s n R) (Balanced.balancedMu d R n (s n R)))
        atTop (𝓝 (rhoStarConst d))) ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ S : ℝ, 0 < c₀ ∧ 1 ≤ S ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
      1 - thetaVal d ≤ W.α → balanced d R μ W.n W.s →
    ∀ q : ℕ, 0 < q → S ≤ (q:ℝ)/R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (p : Pair d L) (K : Cells d L R w) (D : Grid d L q),
      let T := budget p K W μ η C₂ c₀ q
      Pays p D R cp b T ∧
      (∀ a, c₀ * p.gammaCube W R η C₂ q K.k K.large a ≤ T a) ∧
      c * (∑ a ∈ corners d L q, T a) ≤ p.excess W R μ Finset.univ +
        ε * ((torusSites d L:ℝ)/R^d.toNat) := by
  obtain ⟨C₂,c,b₀,cp,hC,hc,hb₀,hb₀',hcp,h⟩ := cut_prices d
  obtain ⟨e,he,hp⟩ := balanced_periods_with d T
  choose σ m hpass hpow hpos ht hm hslow hk hρ hper using hp
  let s := fun (n : ℕ) (R : ℝ) => if hn : 1 ≤ n then σ n hn R else 1
  refine ⟨C₂,e*c/2,b₀,cp/2,hC,by positivity,hb₀,hb₀',by positivity,s,?_,?_⟩
  · intro n hn
    have heq : s n = σ n hn := funext fun _ => dite_eq_left hn
    rw [heq]
    exact ⟨hpass n hn,hslow n hn,ht n hn,hm n hn,fun R => ⟨m n hn R,hpow n hn R⟩,hk n hn,hρ n hn⟩
  intro b hb hb'
  obtain ⟨η₀,hη₀,hη⟩ := h b hb hb'
  refine ⟨η₀,hη₀,?_⟩
  intro η w hηp hη' hw
  obtain ⟨c₀,R₀,u,S,h₀,hr,hu,hS,hcut⟩ := hη η w hηp hη' hw
  refine ⟨c₀,S,h₀,hS,?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop R₀,hper n hn,
    (hm n hn).eventually (gt_mem_nhds (lt_min hu one_pos))] with R hR hperiod hmesh
  intro μ W h₁ h₂ hα hbal q hq hs ε hε
  have hR' : 0 < R := by linarith
  have hμ := Balanced.pos_of_balanced d hR' hbal
  have hw' : 0 < w := by linarith
  have hs' : W.s = σ n hn R := h₂.trans (dite_eq_left hn)
  have hu' : (W.stop:ℝ)/R ≤ min u 1 := by
    rw [Window.stop,h₁,hs']
    exact hmesh.le
  have hwstop : (W.stop:ℝ) ≤ 40*w*R := by
    have hi := (div_le_iff₀ hR').mp (le_min_iff.mp hu').2
    nlinarith
  filter_upwards [eventually_ge_atTop (3*q),thickness_large hR' (40*w*R),
    goodShifts_large d hR' hw'.le hq (by norm_num : (0:ℝ)<1/4),
    Pair.torus_transfer d hR' hμ.le hε] with L hL hth hfreq htransfer
  intro _ p K D T
  let f := faceCut d L R
  have hf := faceCut_range d L R
  have hout : ∀ x ∉ Pair.strip d L (Pair.thickness R L), f x = 1 :=
    fun x hx => ite_eq_right hx
  have hgood (a : Sites d L) : frequent (goodShifts d R w q f a) := by
    unfold frequent
    rw [Phys.card_site]
    exact hfreq f hout a
  have hbuf (t : Sites d L) : buffered (p.translateCut f hf t) t (40*w*R) :=
    buffered_cut p t hth f hf (fun _ hx => ite_eq_left hx)
  have hpc (t : Sites d L) := hcut R μ W hR (le_min_iff.mp hu').1 hbal
    (p.translateCut f hf t) t K D hL hs (hbuf t)
  refine ⟨mean_pays p K D hf hR' hw h₀ hcp hb hgood (fun t => (hpc t).1),
    fun a => gamma_le_mean p K W μ η C₂ c₀ hf hR' hw a (hgood a),?_⟩
  refine mean_sum p K W μ η C₂ hf hR' h₀ hgood (mul_pos he hc) ?_
  intro t
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hpc t).2 he.le).trans
    ((hperiod μ W h₁ hs' hα hbal _ t ((hbuf t).mono hwstop)).trans
      (htransfer W p f hf hout t))

theorem torus_prices (d : Dim) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∃ s : ℕ → ℝ → ℕ, (∀ n : ℕ, 1 ≤ n →
      Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2^n*s n R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2^m) ∧
      Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s n R)) atTop (𝓝 (kappaConst d)) ∧
      Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s n R) (Balanced.balancedMu d R n (s n R)))
        atTop (𝓝 (rhoStarConst d))) ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ S : ℝ, 0 < c₀ ∧ 1 ≤ S ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
      1 - thetaVal d ≤ W.α → balanced d R μ W.n W.s →
    ∀ q : ℕ, 0 < q → S ≤ (q:ℝ)/R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (p : Pair d L) (K : Cells d L R w) (D : Grid d L q),
      let T := budget p K W μ η C₂ c₀ q
      Pays p D R cp b T ∧
      (∀ a, c₀ * p.gammaCube W R η C₂ q K.k K.large a ≤ T a) ∧
      c * (∑ a ∈ corners d L q, T a) ≤ p.excess W R μ Finset.univ +
        ε * ((torusSites d L:ℝ)/R^d.toNat) := by
  obtain ⟨C,c,b,p,hC,hc,hb,hb',hp,s,hs,h⟩ := torus_prices_with d Balanced.ScaleTest.trivial
  exact ⟨C,c,b,p,hC,hc,hb,hb',hp,s,fun n hn => (hs n hn).2,h⟩

lemma gamma_antitone (p : Pair d L) (K : Cells d L R w) (W : Window) (η : ℝ)
    {C C' : ℝ} (h : C ≤ C') (hR : 0 < R) (q : ℕ) (a : Sites d L) :
    p.gammaCube W R η C' q K.k K.large a ≤ p.gammaCube W R η C q K.k K.large a := by
  simp only [Pair.gammaCube]
  gcongr

lemma charge_of_budget (p : Pair d L) (K : Cells d L R w) (hK : K.offset = 0)
    (D : Grid d L q) (W : Window) (η : ℝ)
    {C C' c : ℝ} (hc : 0 ≤ c) (h : C ≤ C') (hR : 0 < R)
    {T : Sites d L → ℝ} (ht : ∀ a, c * p.gammaCube W R η C q K.k K.large a ≤ T a)
    {a : Sites d L} (ha : a ∈ corners d L q) :
    c * K.charge W η (3^d.toNat*C') q p a ≤ T a :=
  le_trans (mul_le_mul_of_nonneg_left
    ((K.charge_le_gamma hK D W η C' p ha).trans (gamma_antitone p K W η h hR q a)) hc) (ht a)

end WeakExchange.Period
