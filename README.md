# The critical connectivity of Kuramoto networks is 0.6929077…: a Lean proof

This project checks, in Lean 4, the main theorem of the paper *The critical connectivity of Kuramoto networks is 0.6929077…* (arXiv:2612.25900):

> **Theorem.** Let G be a finite simple graph on n ≥ 2 vertices with minimum degree at least μ_0 (n − 1), where μ_0 = (4 + 2q\*)/(7 + q\*) = 0.6929077… and q\* is the root in (0, 1) of 9q⁸ + 72q⁷ + 288q⁶ + 448q⁵ + 470q⁴ + 88q³ − 208q² − 128q − 15. Then
> (a) every local minimum of the Kuramoto potential on G is synchronous, and
> (b) almost every initial condition of the Kuramoto flow on G converges to synchrony.
>
> Hence the critical connectivity is μ_c = μ_0.

In Lean these are

- `Kuramoto.Final.critical_connectivity_eq : muC = mu0`, from part (a), and
- `Kuramoto.FinalB.almost_global_sync`, part (b), with Łojasiewicz's gradient inequality (1963) as a named hypothesis.

Neither proof uses `sorry` or `native_decide`. Both depend only on the three standard axioms `propext`, `Classical.choice`, `Quot.sound`.

- [STATEMENT.md](STATEMENT.md): what the two theorems say, definition by definition. Read this first.
- [PROOF.md](PROOF.md): the proof on one page.
- [BUILD.md](BUILD.md): how to build and check it, and what hardware that takes.

## Two parts: this repository and an archive

The proof has 119,126 Lean modules with 35 GB of source, and all but 376 of them are computer-generated certificate data. That is too large for GitHub, so the release has two parts.

- **This repository** holds every hand-written Lean file: the definitions, the statement, the front end, the soundness proofs of the certificate checkers, the assembly and both final theorems (plus `LeanFar/ExteriorLiterals.lean`, which is machine-made but whose generator was not kept). It also holds the programs that generated the certificate modules (`generators/`) and the SHA-256 digest of every Lean source file (`manifest/`).
- **The archive** (https://doi.org/10.5281/zenodo.25394202) holds the generated modules as compressed tarballs; unpacked into this folder, they complete the Lean project. It also holds the inputs of the generators and, separately, the frozen certificate data that the paper's Python checkers read.

To read what is proved, this repository is enough. To build the proof, you need the archive too. The generated files do not need to be trusted: the Lean kernel checks every one of them like any other Lean file. `manifest/` pins them, and `generators/` lets anyone regenerate them and compare the bytes.

## Versions

| | version | pinned in |
|---|---|---|
| Lean | 4.36.0 | `lean-toolchain` |
| Mathlib | commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag v4.36.0) | `lakefile.toml`, `lake-manifest.json` |

## Layout

| path | content |
|---|---|
| `Kuramoto/Defs.lean`, `Algebra.lean`, `Main.lean`, … | definitions and the lower bound μ_c ≥ μ_0 (our earlier Lean proof; identical apart from one comment line) |
| `Kuramoto/Mu0/` | the front end: from a local minimum to a macrostate; the three region interfaces; `critical_connectivity_eq` modulo the regions; part (b) in `Flat.lean`, `PartB.lean` |
| `Kuramoto/Kernel/`, `LeanBench/` | exact checkers and their soundness proofs |
| `Kuramoto/Near/`, `Kuramoto/Middle/`, `Kuramoto/Envelope/` | near and middle regions (hand-written part; certificates in the archive) |
| `LeanFar/`, `Kuramoto/Far/` | far region (hand-written part; certificates in the archive). `HighFar/` and `LowFar/` are entirely generated and come from the archive |
| `Kuramoto/P2/`, `Kuramoto/P3/` | results of our earlier papers (μ_c ≤ 0.717; almost-global synchrony) that the proof reuses; `P3/` is copied unchanged |
| `Assembly.lean`, `Final.lean`, `FinalB.lean` | the final theorems |
| `Axioms.lean` | prints both statements and their axioms |
| `generators/` | the programs that wrote the generated modules, and how to rerun them |
| `manifest/` | SHA-256 of every Lean source, and which are generated |
| `scripts/` | `build.py` (compile), `unpack_archive.sh` (verify and unpack the archive), `compare_regenerated.py` |

## License

Apache License 2.0; see [LICENSE](LICENSE).
