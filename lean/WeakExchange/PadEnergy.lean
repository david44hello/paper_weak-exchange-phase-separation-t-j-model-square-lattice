-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Pad
import Mathlib

/-! # Energy of the occupied extension -/

@[expose] public section
noncomputable section
namespace WeakExchange.Pad
open HubbardCoexistence HubbardCoexistence.Phys

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Renormalize the sign rule without changing any position observable. -/
lemma rephase (s s' : SignRule V) (K : SimpleGraph V) [DecidableRel K.Adj] (J : ℝ)
    (f : TJConf V → ℝ) :
    ∃ f' : TJConf V → ℝ, (∀ η, ‖f' η‖ ^ 2 = ‖f η‖ ^ 2) ∧
      qf (tjMat s' K J) f' = qf (tjMat s K J) f := by
  obtain ⟨g,hg,hx,hh⟩ := holeSign_gauge s' s
  refine ⟨fun η => g η * f η,?_,?_⟩
  · intro η
    simp only [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs,sq (g η),hg,one_mul]
  rw [← Compare.qf_gauge]
  congr 1
  funext ξ η
  have hhop : tjHopMat s K ξ η = g ξ * g η * tjHopMat s' K ξ η := by
    unfold tjHopMat
    rw [mul_neg]
    congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [hh _ _ _ h.2.1 h.2.2.1, h.2.2.2]
    · rw [mul_zero]
  have he : g ξ * g η * exchangeMat K ξ η = exchangeMat K ξ η := by
    by_cases h : holes ξ = holes η
    · rw [hx _ _ h,hg,one_mul]
    have hz : exchangeMat K ξ η = 0 := by
      unfold exchangeMat
      rw [Finset.sum_eq_zero, mul_zero]
      intro x _
      refine Finset.sum_eq_zero fun y _ => ?_
      split
      · unfold singletMat
        split_ifs with h' heq hsw hsw
        · exact (h (by rw [heq])).elim
        · exact (h (by rw [heq])).elim
        · exact (h (by rw [hsw, holes_swapAt_exchange h'.1 h'.2])).elim
        · norm_num
        · rfl
      · rfl
    rw [hz,mul_zero]
  rw [tjMat,tjMat,hhop,mul_sub,mul_left_comm _ J,he]

omit [DecidableEq V] [DecidableEq W] in
lemma sum_embed (e : V ↪ W) (F : W → ℝ) (h : ∀ w, 0 ≤ F w) :
    ∑ v, F (e v) ≤ ∑ w, F w := by
  rw [← Finset.sum_map (f := F) (s := Finset.univ) (e := e)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => h w

variable (e : V ↪ W)

theorem lift_exchange (G : SimpleGraph W) [DecidableRel G.Adj]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hK : ∀ x y, K.Adj x y ↔ G.Adj (e x) (e y))
    (f : TJConf V → ℝ) : qf (exchangeMat K) f ≤ qf (exchangeMat G) (liftWave e f) := by
  have he (x y : V) : qf (singletMat (e x) (e y)) (liftWave e f) = qf (singletMat x y) f := by
    rw [lift_qf]
    congr 1
    funext ξ η
    simp only [singletMat,put_apply,put_swap,(put_inj e).eq_iff]
  let F := fun x y => if G.Adj x y then qf (singletMat x y) (liftWave e f) else 0
  have hn (x y : W) : 0 ≤ F x y := by
    unfold F
    split
    · exact Compare.qf_singletMat_nonneg _ _ _
    · exact le_rfl
  rw [Compare.qf_exchangeMat,Compare.qf_exchangeMat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (sum_embed e (fun x => ∑ y, F x y) (fun x => Finset.sum_nonneg fun y _ => hn x y))
  refine Finset.sum_le_sum fun x _ => le_trans ?_ (sum_embed e (F (e x)) (hn _))
  exact Finset.sum_le_sum fun y _ => by simp only [F,← hK,he,le_refl]

/-- Extending by occupied sites leaves the projected hopping energy
unchanged and costs nothing for a nonnegative exchange. -/
theorem extend_occupied (G : SimpleGraph W) [DecidableRel G.Adj]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hK : ∀ x y, K.Adj x y ↔ G.Adj (e x) (e y))
    {J : ℝ} (hJ : 0 ≤ J) {h : ℕ} {f : TJConf V → ℝ}
    (hf : SuppOn (fun ξ => (holes ξ).card = h) f) (hn : nsq f = 1) :
    ∃ F : TJConf W → ℝ, SuppOn (fun ξ => (holes ξ).card = h) F ∧ nsq F = 1 ∧
      qf (tjMat (stdSign W) G J) F ≤ qf (tjMat (stdSign V) K J) f ∧
      ∀ w : Finset W → ℝ, ∑ ξ, ‖F ξ‖ ^ 2 * w (holes ξ) =
        ∑ η, ‖f η‖ ^ 2 * w ((holes η).map e) := by
  obtain ⟨f',hs,he⟩ := rephase (stdSign V) (sign e (stdSign W)) K J f
  refine ⟨liftWave e f',lift_sector e ?_,?_,?_,?_⟩
  · intro ξ hξ
    have ht := hs ξ
    simpa [hf ξ hξ] using ht
  · rw [lift_norm]
    simpa only [nsq,hs] using hn
  · rw [← he,Compare.qf_tjMat,Compare.qf_tjMat,lift_hopping e _ G K hK]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (lift_exchange e G K hK f') hJ) _
  · intro w
    rw [observable]
    simp only [hs]

end WeakExchange.Pad
