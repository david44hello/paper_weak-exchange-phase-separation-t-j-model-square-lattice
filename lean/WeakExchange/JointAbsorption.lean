-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Absorb
public import WeakExchange.JointLeaf

/-! # All three conclusions from the finite estimates of Sections 4 and 5 -/

@[expose] public section
namespace WeakExchange

/-- Section 6 supplies the leaf estimate and Section 3 discharges all
reading estimates. The hypotheses still require the actual finite
witnesses of Sections 4 and 5. -/
theorem three_dimensional_of_sections (h : Absorb.Section45Package) :
    JointLaw .d3 ∧ AffineLaw .d3 ∧ LimitingLaw .d3 :=
  three_dimensional_of_leaf (Absorb.leafLaw_of_section45 h)

end WeakExchange
