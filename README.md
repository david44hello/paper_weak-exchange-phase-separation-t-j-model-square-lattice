# Emery–Kivelson–Lin (1990) Phase Separation Holds in the Lightly Doped Square-Lattice t-J Model at Fixed Weak Exchange

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/JVJNJ.JWJFB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25747102  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595403  
**Hexagon Math:** https://hexagonmath.org/2612.10693

## Abstract

We prove that the two-dimensional square-lattice t-J model at zero temperature exhibits thermodynamic phase separation at light doping for every fixed sufficiently weak exchange 0 < J/t ≤ J_0, as Emery, Kivelson and Lin proposed in 1990. In the thermodynamic limit, the ground-state energy per site is exactly affine in the hole density on an interval [0, δ_J] with δ_J > 0, and δ_J (J/t)^(-1/2) → (a/2π)^(1/2) as J/t → 0, where a is the undoped nearest-neighbor singlet density per site. The two phases appear in space: for any 0 < ν < 1, fixed 0 < J/t ≤ J_ν and hole density at most (1-ν)(a/2π)^(1/2)(J/t)^(1/2), in every ground state on sufficiently large even tori a suitably translated grid of arbitrarily large squares has arbitrarily small expected fraction of squares with intermediate hole density, separating nearly hole-free squares from squares of density at least (1-ν)(a/2π)^(1/2)(J/t)^(1/2). In two dimensions, higher spin-direction uncertainty breaks the single-scale surface-joining step of our three-dimensional contour proof. We overcome this with a wider spin-direction window, a one-hole reduction across mesoscopic cell scales up to nearly the inter-hole spacing, and an averaged singlet bound controlled by the kinetic energy left over by that reduction.

## Lean 4 Verification

Theorem numbers for the three main results (Theorem 1.1, Corollary 1.2, and Theorem 1.3) are identical in versions 2 and 3; for the intermediate results mentioned in lean/README.md (numbered as in version 2), version 2's Proposition 5.5 is Proposition 5.2 in version 3.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-exchange-phase-separation-t-j-model-square-lattice/

## Contents

- `paper/weak_exchange_t_j_model_square_lattice_v3.pdf`: the paper (v3, 34 pages).
- `paper/weak_exchange_t_j_model_square_lattice_v3.tex`: its LaTeX source.
- `paper/fig1_phase_diagram.pdf, paper/fig2_energy_and_space.pdf, paper/fig3_window_mechanism.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `THIRD_PARTY/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `THIRD_PARTY/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 10:00:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981424** (`2026-12-24 10:06:40 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (1,737 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-28 15:22:23 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-28 15:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 03:35:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981934** (`2026-12-28 03:57:29 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
