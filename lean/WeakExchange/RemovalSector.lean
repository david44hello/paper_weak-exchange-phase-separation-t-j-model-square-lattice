-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.EdgeRemovals
public import WeakExchange.JointLabelData
import Mathlib

/-! # Hole counts under the removal operation -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

namespace JointState

lemma SectorMixture.remove {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ]
    {f : TJConf V → EuclideanSpace ℂ κ} (hf : SectorMixture f)
    (s : SignRule V) (σ : Fin 2) (θ : V → ℝ) :
    SectorMixture (removeHolesEuclidean s σ θ f) := by
  rintro ⟨A,i⟩
  obtain ⟨h,hh⟩ := hf i
  refine ⟨h - A.card,fun η hn => ?_⟩
  change removeHoles s σ θ f η A i = 0
  by_cases he : ValidRemoval σ A η
  · have hne : (holes (unfillHoles A η)).card ≠ h := by
      rw [holes_unfillHoles, Finset.card_union_of_disjoint (disjoint_holes_of_validRemoval he).symm]
      omega
    simp [removeHoles,he,hh _ hne]
  · simp [removeHoles,he]

end JointState
end WeakExchange
