-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.LargeSquares2D
import SquareTJ.HeadlineFinal2D

/-! # Light doping in the two-dimensional square-lattice t-J model at small positive exchange
Proofs of the statements, numbered as in version 2.
-/

@[expose] public section
noncomputable section
namespace SquareTJ
open SquareTJ.LargeSquares WeakExchange HubbardCoexistence HubbardFerro Filter Topology

/-- Theorems 1.1 and 1.3 on the square lattice at unit hopping. For every
0 < ν < 1 there is a single Jν > 0 for all fixed 0 < J ≤ Jν. For even
sides L ≥ 4 tending to infinity, 0 ≤ h ≤ L² and h/L² tending to δ in [0,1],
the limit of (F_h − F_0 + 4h)/L² exists, with F_h the h-hole ground energy.
It has right derivative μ_J at zero and equals μ_J δ up to density
(1−ν)ρ_* J^(1/2), inclusive.

For each ε > 0 and every real B there are ℓ > 0 with ℓ > B and
integers 0 < q = ℓ J^(−1/4) ≤ L₀.
For every even L ≥ 4 with L ≥ L₀, any ground state with 0 ≤ h ≤ L²
and density at most the same cutoff, and any nonempty set of square
origins, a common translation gives expected fraction at most ε with
hole counts in [ερ_*ℓ², (1−ν)ρ_*ℓ²]. Squares may overlap. Taking B equal
to any prescribed minimum gives the size required by version 2 of
Theorem 1.3. -/
theorem theorems_1_1_and_1_3 : LargeJointLaw .d2 := Headline2D.theorems_1_1_and_1_3_v2_259K

/-- Corollary 1.2 in dimension two at unit hopping. For all sufficiently
small J > 0 let e_J be the limit of (F_h − F_0 + 4h)/L², where F_h is the
h-hole ground energy and h/L² tends to the given density. The joint result
gives this limit and its right derivative μ_J at zero. Its linear interval
from zero has a largest endpoint δ_J. As J tends to zero from above,
μ_J J^(−1/2) tends to κ₂ and δ_J J^(−1/2) tends to ρ_*. -/
theorem corollary_1_2 : LimitingLaw .d2 := Headline2D.corollary_1_2_259K

end SquareTJ
