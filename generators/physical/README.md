# Generators for the physical far lifts (`physical` tree)

These scripts write the 20,383 generated modules of the `physical` tree:

- the frozen physical lifts of the 50 low far boxes (`LeanFar.Frozen.LowBxxLyy.*`, `LeanFar.Frozen.LowProofs.PackedSymCache.*`)
- the 30 low cap projections (`HighFar.Caps.PLxx*`, `LeanFar.Frozen.PLxx*`)
- the low assembly (`LeanFar.Low.*`, `LeanFar.LowFrozenCaps.*`, `LeanFar.LowConcrete.*`)
- the certificates of the far region 1/2 ≤ D_4 ≤ 24/25 that the proof inherits from our earlier upper bound (`Kuramoto.Far.Bd*`, `LeafA`, `LeafB`, `CapR1Cert`)

The scripts are copies of the worker scripts. `regen_physical.py` is a new driver: it rebuilds the worker's directory layout in a private work folder, runs the original chain, and moves the emitted Lean files to the output folder.

The scripts only propose certificates. Lean checks every emitted module, so a script that exits with 0 proves nothing.

## Inputs

- `../low/inputs_large/` (from the archive tarball `generator-inputs`): the frozen far records, shared with the low arithmetic.
- `inputs/caps/`: the five low cap records. Their `record.json` files (one per cap) are in the archive tarball `generator-inputs`, which unpacks them into place. They are kept byte-exact because the generators check their SHA-256.
- `state/`, `templates/`: recorded plan and adoption files of the worker's later passes (exterior-form caches, raw-table aliasing, transport decisions). Their paths are relative.
- `certgen/runs/*.pkl`: the cached SDP solutions from which `certgen/certgen.py` writes the `Kuramoto.Far` certificates; `certgen/commands.txt` holds the original command lines. No SDP is solved again.
- `--lean-root`: the repository with the archive unpacked. It is read only. It supplies the shared exterior-form cache modules (made by `../next`), `LeanFar/ScaledTransport.lean` and the raw-seed modules.
- `extra_lean/`: two small seed sources that are not part of the proof.

## Module families

| Families | Script |
|---|---|
| `LowBxxLyy.{CoordinateData,CoordinateBatch,Coordinates}` | `generate_physical_coordinates.py` |
| `LowBxxLyy.TransportCache`, `ScaledTransport` | `generate_low_cache.py`, `generate_scaled_cache.py` |
| `LowBxxLyy.{PhysicalGramBatch,PhysicalScalars,PhysicalEquations,PhysicalLift}` | `generate_low_physical.py`, which dispatches to `generate_low_physical_unscaled.py`; then the exterior-cache passes (`apply_exterior_caches*.py`, `apply_low_exterior.py`) and `apply_local_raw.py` |
| `LowBxxLyy.SharedLocalRawTable` | `apply_local_raw.py` |
| `LowBxxLyy.PhysicalGramPart` (bands B00, B01) | `split_physical_grams.py` |
| `LowProofs.PackedSymCache.K…` | `make_packed_symmetry_cache.py` (called by the split) |
| `PLxx.*` and `HighFar.Caps.PLxx.*` | `prepare_projection.py`, `generate_projection_{arithmetic,adapter,decomposition,objective}.py`, `generate_low_projection_{coordinates,cache,physical}.py`, `generate_low_dual_projection.py`; then `apply_scaled_transport.py`, the exterior-cache passes and `apply_cap_raw.py` |
| `LeanFar.Low.*` | `../low/generate_physical_adapters.py` |
| `LeanFar.LowFrozenCaps.*`, `LeanFar.LowConcrete.*` | `generate_low_cap_programs.py`, `generate_low_assembly.py` |
| `Kuramoto.Far.{Bd*,LeafA,LeafB,CapR1Cert}` | `certgen/certgen.py` |
| `LowB00L00.RawSeedBatch*`, `LowB01L00.RawSeed*` (110 modules) | the worker's `raw_prefetch_job.py`, **not included**: it was a controller for the local job queue and also ran Lean. These modules are in the archive and are inputs here. |

## Commands

Python 3.10 with gmpy2 2.3.0 and numpy 1.26.4 (`../next/requirements.txt`). Single-threaded. Run from the repository root, with the archive unpacked:

```bash
python3 -B generators/physical/regen_physical.py --low-inputs generators/low/inputs_large --lean-root . \
    --out OUT --certgen Bd45 Bd50 Bd60 Bd784 Bd87 Bd93 LeafA LeafB CapR1Cert --assembly --caps \
    --leaves LowB00L03 LowB02L05
python3 scripts/compare_regenerated.py OUT
```

## Check made for the release

We regenerated whole generator jobs from this folder, not from the worker originals, and compared every emitted file with the released one: the 9 `certgen` runs (33 modules), the low assembly (22), all 30 cap projections (4,374), and the leaves LowB00L03, LowB01L06, LowB02L05 and LowB03L07 (1,381). All 5,810 modules were byte-identical. Together they cover 51 of the 53 module families.

One leaf failed. LowB00L00, drawn at random, stops at an assertion in `make_packed_symmetry_cache.py` during the gram split. LowB00L00 and LowB01L00 are the two seed leaves: they were built with the raw-seed modules of `raw_prefetch_job.py`, which is not included, and the driver does not reproduce that path. Their 466 and 437 modules (among them the 110 raw-seed modules, the two families not covered) are in the archive and are pinned by the manifest; they were not regenerated.

## Changes from the worker scripts

Every script not listed here is byte-identical to the worker's copy (`cx_leanfar2/physical/`; `certgen/` comes from a separate worker folder).

- Paths: the local job-queue folder in `apply_exterior_caches.py`, `apply_local_raw.py`, `raw_prefetch_gate.py` and `seed_ahead_gate.py` is now `$QUEUE_DIR` (default `queue`). `certgen/certgen.py` reads the checker's prime table from `$FAR_CHECKER_LEAN` instead of a fixed home-directory path.
- Source-only regeneration: when `REGEN_SOURCE_ONLY` is set (the driver sets it), `apply_cap_raw.py`, `apply_exterior_caches.py`, `apply_local_raw.py` and `apply_low_exterior.py` skip their checks that compiled `.olean` files of earlier modules exist or have recorded hashes. Those checks guarded the worker's build order. They do not affect the emitted text.
- `apply_exterior_caches_prelit.py` is the worker's `apply_exterior_caches.py` as it was before its literal-proof change (the version that wrote the files on 2026-12-12), reconstructed with the same path and source-only edits. The driver uses it for the cap projections and band B04, as the worker did.
- `regen_physical.py` is new. It applies the worker's later passes in their historical order, using the recorded `state/` files. It also removes the header line `set_option maxHeartbeats 4000000` from `LeafA`, `LeafB` and `CapR1Cert`: those three were written on 2026-12-10, before `certgen.py` began to emit that line. Otherwise they are identical.
