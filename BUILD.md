# Building and checking the proof

Reading the statement needs only this repository (see [STATEMENT.md](STATEMENT.md)). Building the proof needs the archive and a large machine.

## Hardware

These are the numbers from our build, on one desktop: a 24-core Intel Core Ultra 7 270K Plus with 250 GB of RAM, Linux.

| | |
|---|---|
| RAM | **at least 192 GB.** Importing the whole proof (`Assembly`, `Final`, `FinalB`, `Axioms.lean`, `leanchecker` on them) took up to 182 GB of resident memory. The largest ordinary module took 18 GiB. |
| Disk | **about 650 GB**: 36 GB of Lean sources, 546 GiB of compiled `.olean` files (all modules; the closure of the final theorem alone is 507 GiB), about 8 GB for Mathlib and the other Lake packages. |
| Time | **several hundred core-hours** for a cold build. We never built all 119,055 modules in one go: they were compiled in the seven projects they were written in, and then assembled. Measured parts: the low middle-region certificates (`Kuramoto/Middle/LowL*`), 59 core-hours; the high far region (`LeanFar`, `HighFar`), 38 core-hours plus 3 for shared helpers; the largest fragment of the M6 certificate (`M6LowCore1`), 60 hours of wall time on several cores. |
| Final steps | each import of the full closure takes about an hour on our machine, because 507 GiB of `.olean` files do not fit in the page cache. Measured: compiling `Final.lean`, 3,826 s; `FinalB.lean`, 3,856 s; `#print axioms` on the final theorems, 4,129 s; `leanchecker` on `Final`, 3,183 s, and on `FinalB`, 3,105 s. |

## Steps

**1. Get the sources.** Clone this repository. Download every file of the archive https://doi.org/10.5281/zenodo.25394202 into a folder, say `~/dl`. Then, from the repository root:

```
scripts/unpack_archive.sh ~/dl
```

The script checks the SHA-256 of every tarball and unpacks them into the repository. It then checks the SHA-256 of all 119,126 Lean sources against `manifest/SHA256SUMS`. You need `zstd` and GNU `tar`.

**2. Get Lean and Mathlib.** Install [elan](https://github.com/leanprover/elan). It reads `lean-toolchain` and fetches Lean 4.36.0. Then download the compiled Mathlib:

```
lake exe cache get
```

**3. Build.**

```
python3 scripts/build.py -j 8
```

This compiles every module that `Final` and `FinalB` import, in dependency order, with up to 8 Lean processes at a time. Choose `-j` so that `-j` × 20 GB fits in your RAM. Modules that import more than 20,000 others (the last few assembly steps) run alone. A rerun skips modules that are already built and unchanged, so the build can be interrupted and resumed. Each compile is logged, with time and peak memory, to `.lake/build/receipts.jsonl`.

Each module is compiled with the Lean options it was compiled with in our build (column `lean_flags` of `manifest/modules.tsv`). The projects that wrote the modules used different options. If a module fails, `build.py` tries the other option set once before it stops.

Why not `lake build`? It works too, but for every module it also writes a C file and a `.setup.json` file, about 14 MB together. For 119,000 modules that is more than 1.5 TB. `build.py` writes only `.olean` and `.ilean` files, to the same place as Lake, so the commands below work either way.

**4. Check the theorems.**

```
lake env lean Axioms.lean
```

This prints both statements and their axioms (see [STATEMENT.md](STATEMENT.md) for the expected output). Each of the three axiom lines must read `[propext, Classical.choice, Quot.sound]`.

**5. Replay in the kernel** (optional; an independent re-check of the final steps):

```
lake env leanchecker Final
lake env leanchecker FinalB
```

`leanchecker M` re-checks, in Lean's kernel, every declaration of module `M` against `M`'s imports. Do not pass a folder name such as `Kuramoto`: `leanchecker` then checks every module whose name starts with it, all at once, each with its own copy of its imports, and runs out of memory. `lake env leanchecker --fresh FinalB` re-checks every declaration of the whole proof, Mathlib included, starting from an empty environment. We have not run it on this project, and it will take a long time.

`./check.sh` runs steps 1 (the manifest part), 3, 4 and 5, and also searches all sources for `sorry`, `native_decide` and `axiom`.

## Regenerating the generated modules

The 118,750 generated modules were written by the programs in `generators/`, one folder per project. Each folder's README says which program writes which module families, what inputs it needs and how to run it. The large inputs (1.3 GB of frozen certificate data) are in the archive tarball `generator-inputs`, which `unpack_archive.sh` unpacks into `generators/`. `scripts/compare_regenerated.py OUT` compares regenerated files with `manifest/SHA256SUMS`.

You do not need to regenerate anything to trust the proof. Lean checks the generated modules like any other file; regenerating only shows where they came from. Before release we regenerated a random sample of modules from every project, using these folders (not the original scripts), and compared bytes:

| folder in `generators/` | generated modules | regenerated | byte-identical | notes |
|---|---:|---:|---:|---|
| `low` | 36,407 | 92 (random, all 19 families) | 92 | plus all 29,724 modules of the 34 sampled leaves: identical |
| `physical` | 20,383 | 5,810 (whole jobs, 51 of 53 families) | 5,810 | the two seed leaves (903 modules) are not reproduced; see its README |
| `next` | 21,036 | 80 (random, all 64 families) | 79 | `LeanFar.ExteriorLiterals` has no surviving generator; it is kept in this repository as a source file |
| `near` | 38,107 | 130 (random, all 114 families) | 130 | `LowL31.F0`–`F29` (30 modules) differ from what the current emitter writes in one token, `decide` instead of `decide +kernel`: the emitter was changed after they were written |
| `mid2` | 2,645 | 64 (random, all 28 families) | 64 | plus 2,370 more: identical |
| `mid` | 172 | 6 (random, all 3 families) | 6 | plus all 2,108 rational-base files: identical |
| `front` | 0 | | | hand-written only |

In all, 6,182 modules regenerated, 6,181 byte-identical, none different, and one not run.
