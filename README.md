# Light Doping Splits the Square-Lattice t-J Model into Hole-Free and Hole-Rich Phases at Every Fixed Weak Exchange

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/JVJNJ.JWJFB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25703934  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595403

## Abstract

We consider the t-J model on the square lattice in the thermodynamic limit, for a fixed small ratio J/t. We prove that there is J₀ > 0 such that for every fixed 0 < J/t ≤ J₀ the energy per site of the ground states is exactly an affine function of the density of holes on an interval [0, δ_J] with δ_J > 0. So a lightly doped antiferromagnet separates into a phase without holes and a phase that is rich in holes, as Emery, Kivelson and Lin proposed in 1990. As J/t → 0, the number δ_J (J/t)^(-1/2) converges to (a/2π)^(1/2), where a is the largest possible mean number of singlets of neighboring spins per site. The two phases are seen in space. Let ν > 0, let J/t be fixed and small depending on ν, and let the density of holes be at most (1-ν) (a/2π)^(1/2) (J/t)^(1/2). Then in every ground state, for a suitable translation of a grid of large squares, the expected fraction of squares with an intermediate density of holes is as small as we like. So nearly every square has either almost no holes, or at least nearly the density (a/2π)^(1/2) (J/t)^(1/2). In three dimensions the same was proved in a companion paper by a contour argument for strongly correlated states. In two dimensions the direction of the spins in a region of the lattice is more uncertain, and the main step of that proof fails. We replace it by two new results: a sharp reduction of the energy to that of one hole for regions of nearly every size, and a bound for the singlets next to a hole by the part of the kinetic energy that this reduction does not use.

## Contents

- `paper/weak_exchange_t_j_model_square_lattice_v2.pdf`: the paper (v2, 29 pages).
- `paper/weak_exchange_t_j_model_square_lattice_v2.tex`: its LaTeX source.
- [`lean/`](lean/README.md): Lean 4 proof of the Section 1 results (Theorem 1.1, Corollary 1.2, and Theorem 1.3).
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
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 03:35:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981934** (`2026-12-28 03:57:29 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model-square-lattice/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (1,737 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-28 15:22:23 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-28 15:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
