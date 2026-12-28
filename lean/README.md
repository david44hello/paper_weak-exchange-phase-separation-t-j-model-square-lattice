<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Two Lean declarations prove Theorem 1.1, Corollary 1.2 and Theorem 1.3 using only Lean's three standard axioms. No external result is assumed. The one-hole reduction and singlet estimate are proved in the specialized forms described below.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | Passed |
| nanoda | An independent kernel checked the proofs exported by Comparator. | Passed |
| Comparator | The theorems proved match the separately stated Lean theorems. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-exchange-phase-separation-t-j-model-square-lattice/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Light Doping Splits the Square-Lattice t-J Model into Hole-Free and Hole-Rich Phases at Every Fixed Weak Exchange

[Version 2](https://doi.org/10.5281/zenodo.25703934) is by Dave Goel. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice).

The proof uses specialized forms of Proposition 2.1, Theorem 3.1 and Proposition 4.1. The one-hole reduction uses real wave functions on dyadic base periods. The cell estimate uses α = 0.466 with remainder coefficient 1/2000. The singlet estimate centers the window on a site next to the hole. The [reading guide](WHAT_TO_READ.md#scope-of-intermediate-results) explains the restrictions.

## Results

The hopping amplitude is one. The t-J Hamiltonian acts on an even square torus of side L with at most one electron per site. The excess energy for h holes is the ground energy minus the undoped ground energy plus 4h. Write e_J(δ) for its thermodynamic limit per site at hole density δ.

**Theorem 1.1.** For every 0 < ν < 1 there is a positive threshold Jν. For every fixed 0 < J ≤ Jν the limit exists along every sequence of even sides L ≥ 4 tending to infinity with integer 0 ≤ h ≤ L² and h/L² tending to δ in [0,1]. The right derivative μ_J of e_J at zero exists, and e_J(δ) = μ_J δ throughout 0 ≤ δ ≤ (1−ν)ρ_* J^(1/2).

**Corollary 1.2.** For all sufficiently small J > 0 the interval of linearity from zero has a largest endpoint δ_J. As J decreases to zero, μ_J J^(−1/2) tends to κ₂ and δ_J J^(−1/2) tends to ρ_*. The [guide](WHAT_TO_READ.md) gives the constants.

**Theorem 1.3.** Fix ν and J in the range of Theorem 1.1. For every ε > 0 and every real B, some positive integer square side q = ℓ J^(−1/4) with ℓ > 0 and ℓ > B works on all sufficiently large even tori. Take any ground state, pure or mixed, with h/L² ≤ (1−ν)ρ_* J^(1/2), and any nonempty set of square origins. A common translation, which can depend on the state and origins, makes the expected fraction of squares containing between ερ_*ℓ² and (1−ν)ρ_*ℓ² holes at most ε. Both endpoints count. Squares may overlap. This includes the divisions in the paper. For the prescribed minimum in version 2, take B equal to that minimum. The squares can therefore be arbitrarily large at each fixed J.

[RegistryChallenge.lean](RegistryChallenge.lean) groups Theorems 1.1 and 1.3 to preserve their common threshold Jν and states Corollary 1.2 separately. Its two open proof bodies are the questions for Comparator. [RegistrySolution.lean](RegistrySolution.lean) supplies both proofs. The solution and its dependencies contain no open proof bodies. The [claim map](CLAIM_MAP.tsv) covers only the three Section 1 results. Intermediate results from later sections (such as Proposition 2.1, Theorem 3.1, Proposition 4.1, Proposition 5.5, and Proposition 6.1) are proved inside the library in specialized forms sufficient to imply the Section 1 results, and are outside the separate comparison; see the [reading guide](WHAT_TO_READ.md) for their exact scope.

## How to verify

Install Git, Python 3 and the Lean toolchain manager elan. Allow ample memory for parallel builds. On a smaller machine, set `LEAN_NUM_THREADS=4` in the environment to reduce parallelism. In this folder run

```bash
./scripts/check.sh
```

The script checks the statement manifest, scans the sources, builds the solution with the pinned dependencies, prints the axioms and checks the declarations in the claim map. The final line on success is `PASS Build, source scan and mapped declaration audit.`

To compare the statements and their proofs, run

```bash
lake comparator
```

See the [reading guide](WHAT_TO_READ.md) for the model, the comparison scope and the proof route.

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean work and documentation. The Hubbard modules from revision 595efa3b and the earlier portions listed in NOTICE retain their Apache-2.0 terms. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
