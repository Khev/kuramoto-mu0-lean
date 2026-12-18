# Generators for the `next` Lean tree (HIGH far-field route)

These scripts emit every generated module of the `next` tree (HIGH band arithmetic `HighFar.*`,
frozen physical lifts and projections `LeanFar.Frozen.*`, exterior-form caches, shared raw checks,
cap programs and HIGH assembly). They are copies of the worker scripts. The only changes are to
paths and command-line plumbing, plus one reconstruction flag (see "Changes" below).

The scripts are untrusted proposal generators. Lean checks every emitted certificate. A script that
exits with 0 proves nothing.

## Layout

| Path | What it is |
|---|---|
| `highfar/` | Leaf arithmetic pipeline (written by the partner worker `cx_leanfar2`). Emits `HighFar.BxxLyy.*` and `HighFar.Cover.*`. |
| `leanfar/` | Frozen-instance pipeline (worker `cx_leanfar`, `next/` directory, plus `generate_high_semantics.py`, `make_marked.py` and `inventory_round4.py` from its root). |
| `*/farpaths.py` | New. Parses `--work`, `--archive`, `--src` and `--fresh-regeneration` (see its docstring). |
| `setup_work.py` | New. Creates `WORK/lean` and `WORK/results` and copies `data/*.json` into `WORK/results`. |
| `data/selection.json` | The 42 selected HIGH leaves (12 bands). Its `source` fields are now relative to the archive root. |
| `data/projection-registry.json` | The 108 affine projections `PBxxCyySzz`. Its `record` fields are now archive-relative. |
| `data/round3-cap-obligations.json` | The cap-chain inventory used by `generate_cap_programs.py`. Its `record` fields are now archive-relative. |
| `data/round4-inventory.json` | Exact compiler origins of the selected rows (6.9 MB). It is produced by `leanfar/inventory_round4.py`, which was not re-run in the check. |
| `data/Families.lean` | The hand-written `Kuramoto/Far/Families.lean`, the input of `make_marked.py`. |

The frozen archive inputs (87 MB) are not in this directory: 12 band `record.json` files with the
raw/certificate files of the 42 leaves, plus the 108 cap-projection records with their raw and
certificate files. They ship in the archive tarball `generator-inputs`; unpacked in the repository root,
they land in `generators/next/inputs_large/`, with paths such as
`cx_farroot/frozen/<band>/...` and `cx_farroot/caps/<cap>/...`. Pass that directory as `--archive`.

## Module families and generators

| Families | Script (run order) |
|---|---|
| `HighFar.BxxLyy.{U,P,PData,Scalar,Equation,GramMerge,ScalarMerge,Join,FinalSum,Scales,Accept,Accepted}` | `highfar/prepare_leaf.py`, then `highfar/generate_leaf.py ID` |
| `HighFar.BxxLyy.{DecompBatch,Semantic}` | `highfar/generate_decomposition.py ID` with `DECOMP_BATCH_SIZE=64` |
| `HighFar.BxxLyy.Adapter` | `highfar/generate_adapters.py [IDs]` (uses `fold_adapters.py`) |
| `HighFar.Cover.*` | `highfar/generate_cover.py` |
| `HighFar.Caps.PB*.*` arithmetic (same families as the leaves) | `leanfar/prepare_projection.py`, then `generate_projection_arithmetic.py ID` |
| `HighFar.Caps.PB*.Adapter` / `{DecompBatch,Semantic}` / `ObjectiveBound` | `generate_projection_adapter.py`, `generate_projection_decomposition.py`, `generate_projection_objective.py` |
| `LeanFar.Frozen.BxxLyy.{CoordinateData,CoordinateBatch,Coordinates}` | `leanfar/generate_physical_coordinates.py ID` |
| `LeanFar.Frozen.BxxLyy.TransportCache` | `generate_transport_cache.py ID` |
| `LeanFar.Frozen.BxxLyy.{PhysicalGramBatch,PhysicalScalars,PhysicalEquations,PhysicalLift}` | `generate_physical_leaf.py ID` with `PHYSICAL_CACHES_FROM=0`, then the post-processors below |
| `LeanFar.Frozen.PB*.{Coordinate*,TransportCache,Physical*,DualProjection}` | `inventory_projection.py`, `generate_projection_coordinates.py`, `generate_projection_cache.py`, `generate_projection_physical.py` (with `PHYSICAL_CACHES_FROM=0`), `generate_dual_projection.py` |
| `LeanFar.ExteriorForms.K*.{Data,Row*,Cache}` | `generate_exterior_caches.py` (corpus-wide pass over all frozen sources) |
| `LeanFar.SharedRaw.Batch*` | `generate_shared_raw.py` (corpus-wide pass) |
| `LeanFar.Frozen.*.SharedRawTable` | `apply_shared_raw.py` (helper written next to the aliased files) |
| `LeanFar.FrozenCaps.Bxx.{Boxes,Program}` | `generate_cap_programs.py` |
| `LeanFar.High.{Bxx,All}` | `generate_high_semantics.py` |
| `LeanFar.HighConcrete.{Bxx,All}` | `generate_high_assembly.py` (reads `lean/LeanFar/High/Bxx.lean`) |
| `LeanFar.Marked` | `make_marked.py` (a source refactoring of `data/Families.lean`) |

Post-processing of the frozen physical files follows the worker's history. Each step rewrites only
proof scripts and imports, and checks itself by reversing the rewrite:

1. `apply_exterior_caches.py --two-step-history`: exterior/Toeplitz recipes get cached proofs.
2. `upgrade_literal_proofs.py`: named-cache proofs become literal-cache proofs; this step adds `import LeanFar.ExteriorLiterals`.
3. `apply_shared_raw.py`: raw checks that do not depend on the box become aliases of `LeanFar.SharedRaw.*`. This step skips `B05L00` and `PB11C00S00`.

`classification.tsv` in the release work area shows which of these steps each module went through.
The worker drivers `leanfar/prepare_high.py` and `leanfar/prepare_projections.py` are kept so the
original batch order is on record. The check below calls the single scripts directly.

Not reproducible from these scripts: `LeanFar.ExteriorLiterals`. It contains 55 literal-facing
cache aliases and is clearly machine-made, but the worker did not keep the script that wrote it.

## Commands

All scripts take `--work WORK --archive ARCHIVE` and write only below `WORK`. Use one core.

```sh
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
PY=python3.10   # with gmpy2 and numpy, see requirements.txt
G=generators/next; W=/path/to/out; A=generators/next/inputs_large; F="--work $W --archive $A"
$PY $G/setup_work.py $W
# corpus-wide passes, run over a tree of frozen sources (SRC/LeanFar/Frozen/<ID>/...):
$PY $G/leanfar/generate_exterior_caches.py --src SRC $F
$PY $G/leanfar/generate_shared_raw.py --src SRC --fresh-regeneration $F
# one HIGH leaf (record_index from data/selection.json):
$PY $G/highfar/prepare_leaf.py $A/cx_farroot/frozen/band9_sparsecover 6 $W/results/B04L06
$PY $G/highfar/generate_leaf.py B04L06 $F
DECOMP_BATCH_SIZE=64 $PY $G/highfar/generate_decomposition.py B04L06 $F
$PY $G/highfar/generate_adapters.py B04L06 $F
$PY $G/leanfar/generate_physical_coordinates.py B04L06 $F
$PY $G/leanfar/generate_transport_cache.py B04L06 $F
PHYSICAL_CACHES_FROM=0 $PY $G/leanfar/generate_physical_leaf.py B04L06 $F
# one projection (record/index from data/projection-registry.json):
$PY $G/leanfar/prepare_projection.py $A/cx_farroot/caps/<cap> <index> $W/results/PB00C00S02
for s in inventory_projection generate_projection_arithmetic generate_projection_adapter \
         generate_projection_decomposition generate_projection_coordinates generate_projection_cache; do
  $PY $G/leanfar/$s.py PB00C00S02 $F; done
PHYSICAL_CACHES_FROM=0 $PY $G/leanfar/generate_projection_physical.py PB00C00S02 $F
$PY $G/leanfar/generate_projection_objective.py PB00C00S02 $F
$PY $G/leanfar/generate_dual_projection.py PB00C00S02 $F
# post-processing of all frozen files present in WORK:
$PY $G/leanfar/apply_exterior_caches.py --fresh-regeneration --two-step-history $F
$PY $G/leanfar/upgrade_literal_proofs.py --fresh-regeneration $F
$PY $G/leanfar/apply_shared_raw.py --fresh-regeneration --src SRC $F
# assembly-level files:
$PY $G/highfar/generate_cover.py $F
$PY $G/leanfar/generate_high_semantics.py $F
$PY $G/leanfar/generate_high_assembly.py $F
$PY $G/leanfar/generate_cap_programs.py $F
$PY $G/leanfar/make_marked.py $F
```

`SRC` must hold the frozen sources as they stood before the shared-raw adoption. The original
generation used the worker tree itself. The regeneration check used a symlink view: the worker's
archived pre-adoption copies of the 4,370 aliased files, plus the unchanged files.
`apply_shared_raw.py` also reads the `LeanFar.Frozen.{B05L00,PB11C00S00}` anchor files from `SRC`
when they were not regenerated in `WORK`.

## Python

The generation and the check both used CPython 3.10.20 with gmpy2 2.3.0 and numpy 1.26.4 (see
`requirements.txt`). The system python3 (3.12) has no gmpy2.

## Changes from the worker originals

- All scripts: hard-coded worker paths are replaced, and no other behaviour changes:
  - the script directory and the partner-worker directory become `farpaths.WORK` (`--work`);
  - absolute archive paths in the JSON registries are resolved with `farpaths.archive()` (`--archive`);
  - the `inputs/` lookup for `exact_audit.py` becomes the script's own `inputs/`;
  - scripts that use cwd-relative `lean/` and `results/` paths now `import farpaths`, which `chdir`s to `WORK`;
  - in `make_marked.py`, the input `lean/Kuramoto/Far/Families.lean` becomes `data/Families.lean`.
- `highfar/generate_adapters.py`:
  - accepts optional leaf IDs as arguments; the default is still all 42;
  - skips the manifest rows of the hand-written soundness modules when those files are absent.
- `generate_exterior_caches.py`, `generate_shared_raw.py`:
  - scan the input tree `--src`, which defaults to `WORK/lean`;
  - write `occurrences.path` relative to that tree;
  - skip writing the audit-driver templates (`AuditSharedRaw.lean`/`ReplaySharedRaw.lean`) when `AuditHighLifts.lean` is absent;
  - skip the TransportCache `.olean` existence check under `--fresh-regeneration`.
- `apply_exterior_caches.py`, `upgrade_literal_proofs.py`, `apply_shared_raw.py`:
  - checks against the worker's job queue and build receipts (queue files, `*-production/complete.json`, `final-audit.json`, `.olean` hashes) are skipped under `--fresh-regeneration`;
  - the queue path, used only without that flag, comes from `LEANFAR_QUEUE`;
  - under the flag, registry/plan entries whose files are absent from `WORK` are skipped, which allows partial regeneration;
  - `apply_shared_raw.py` falls back to `--src` for reference modules that were not regenerated and does not touch the worker's `high-production-jobs.json`.
- `apply_exterior_caches.py --two-step-history` (a reconstruction, not plumbing):
  - What production did: production ran an earlier version of this script that emitted the named `...form_eq_cache` lemma and imported only the cache module. `upgrade_literal_proofs.py` then switched to `literal_form_eq_cache` and appended `import LeanFar.ExteriorLiterals` after the last import.
  - What the current script does: the worker later changed the script to emit the literal form directly, which orders imports differently in files that use several caches.
  - What the flag does: it restores the earlier emission. With it, the two-step chain reproduces the production bytes. Without it, multi-cache files differ in import order, and `apply_shared_raw.py` then rejects them because they no longer match its pinned pre-adoption hashes.
- `prepare_high.py`, `prepare_projections.py`: sub-scripts are called by path, and the CPU-affinity pinning is removed.
- `generate_all.py` is staged for completeness. `HighFar.All` is not in the assembled tree.
