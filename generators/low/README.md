# Generators for the LOW far-band arithmetic (`LowFar.*`)

These scripts write the 36,407 generated modules under `LowFar/`. They prove that the exact dual certificate of each of the 50 low far boxes (0.17 ≤ D_4 ≤ 0.3, bands B00–B04, ten leaves each) makes its semidefinite program infeasible. The scripts are copies of the worker scripts. `regen_low.py` is new: it is a driver that runs them in a private working directory.

The scripts only propose certificates. Lean checks every emitted module, so a script that exits with 0 proves nothing.

## Inputs

The frozen far records (1.07 GB: `historical17/` … `historical268/`, each with `record.json`, `raw_leaf*.json.gz` and `leaf*.rays.json`) are in the archive tarball `generator-inputs`. Unpacked in the repository root, they land in `generators/low/inputs_large/`. `selection.json` lists the 50 leaves and pins the SHA-256 of every record, raw file and certificate it reads.

## Module families

| Families (`LowFar.BxxLyy.*`) | Script |
|---|---|
| `U`, `P`, `PData`, `Scalar`, `Equation`, `GramMerge`, `ScalarMerge`, `Join`, `FinalSum`, `Scales`, `Accept`, `Accepted` | `prepare_leaf.py`, then `generate_leaf.py` |
| `Adapter` | `generate_adapters.py` (uses `fold_adapters.py`) |
| `DecompBatch`, `Semantic` | `generate_decomposition.py` with `DECOMP_BATCH_SIZE=64`. It dispatches to `generate_decomposition_structural.py` for bands B00 and B01 and to `generate_decomposition_legacy.py` for the others |
| `LowFar.Cover.Bxx` | `generate_cover.py` |

## Commands

Python 3.10 with gmpy2 2.3.0 and numpy 1.26.4 (`../next/requirements.txt`). Single-threaded.

```bash
python3 -B regen_low.py --inputs inputs_large --out OUT                   # all 50 leaves
python3 -B regen_low.py --inputs inputs_large --out OUT --leaves B00L03 B04L07 --cover
```

`OUT/LowFar/...` then holds the modules. Compare them with the released files with `python3 scripts/compare_regenerated.py OUT` from the repository root.

## Check made for the release

A random sample of 92 generated modules, covering all 19 families, was regenerated from this folder, not from the worker originals. All 92 were byte-identical to the released files. Each sampled leaf is regenerated whole, so all 29,724 modules emitted for the 34 sampled leaves and the cover were compared as well: 29,724 identical.

## Changes from the worker scripts

None. Every `.py` file here except `regen_low.py` is byte-identical to the worker's copy, including the dispatcher `generate_decomposition.py` and its two variants (`generate_decomposition_structural.py` uses `structural_binding_body.py`). `generate_physical_adapters.py` belongs to the physical lifts and is called from `../physical/regen_physical.py`.
