# Generators for the M6 middle modules (tree `mid2`)

These scripts emit every generated Lean module of the `mid2` tree:
the M6 rational raw bank, the core1 and edge12 split-tree geometry, the low-interface
cell proofs (`MergedC*`), the edge1C fragment (`M6Edge13.*`), the homogeneous source
modules and the M6 root adapters. The only hand-written `mid2` module is
`Kuramoto.Middle.M6Edge13Remaining`.

## Requirements

Python 3.10 with `python-flint==0.9.0` (`requirements.txt`). Run without `-O`: the
arithmetic library refuses to run with assertions disabled. Single process, one core.

## Command

```bash
python -B regenerate.py --out OUTDIR                        # everything
python -B regenerate.py --out OUTDIR --rational             # M6RationalBases/*, M6RationalBank
python -B regenerate.py --out OUTDIR --part edge12 --cells 2,9   # chosen cells only
python -B regenerate.py --out OUTDIR --edge13 --sources --roots
```

The Lean files are written to `OUTDIR/lean/Kuramoto/Middle/`. Intermediate JSON files
(boxes, split trees, cell ledgers) go to `OUTDIR` itself. A full run writes about 11 GB,
most of it core1 (1916 cells). Measured on one core: the rational bank takes 2 min and
a cell takes 2 to 3 s, so the full core1 family takes about 1.5 h.

`regenerate.py` is new release plumbing. It copies `inputs/` into `OUTDIR`, changes
into `OUTDIR`, puts `vendor/ax_g1b/unified` and `scripts/` on `sys.path`, and runs the
original scripts with `runpy`. Order and arguments are those of the worker's own
reproduction drivers (`m6_reproduce_round4.py`, `edge13_reproduce_round4.py`).

| Step (script, args) | Modules written |
|---|---|
| `emit_m6_rational.py` | `M6RationalBases.B{i}`, `B{i}Data`, `B{i}C{4k}` (233 bases), `M6RationalBank`, `m6-rational-index.json`, `m6-rational-stats.json` |
| `prepare_core_geometry_round4.py P` | `m6-P-boxes/tree/geometry-input-round4.json` (P = core1, core2, edge12) |
| `emit_core_geometry_round4.py P` | `M6{Core1,Core2,Edge12}Geometry`, `...GeometryData`, `...Geometry.P{n}` |
| `prepare_core_low_round4.py P` | `round4_templates/P_low_emit.py` (adapts `inputs/round4_templates/near_round5_l31_emit.py`) |
| `emit_low_core_cells_round4.py P --primitives CELLS` | `M6Low*.F{n}`, `F{n}Data` (primitives); per-cell `C{i}*.lean` intermediates. Also applies `patch_low_width_round4.py` and `patch_low_batch_round4.py`. Reads emitted `M6RationalBases/B*Data.lean` via `raw_scalar_reader_round4.py` |
| `merge_low_cells_round4.py P CELLS` | `M6Low*.MergedC{i}` |
| `emit_low_root_round4.py P` | `M6Low*Complete` (and `M6Zone2` for core2) |
| `emit_m6_fragment_round4.py edge13 --width` | `M6Edge13.Moments`, scalar and layout intermediates. Reads `emit_m6_edge23.py` and `emit_edge23_layouts.py` from the current directory as text templates, which is why they live in `inputs/`, and applies `raw_scalar_reader_round4.adapt_fast` and `patch_scalar_width_round4.py` |
| `split_fragment_proxies_round4.py edge13` | `M6Edge13.Proxies`, `ProxiesData`, `ProxiesH{n}` |
| `emit_fragment_geometry_round4.py edge13` | `M6Edge13.Geometry`, `M6Edge13Complete` |
| `merge_fragment_cells_round4.py edge13` | `M6Edge13.MergedC{i}`, `M6Edge13Cells` |
| `make_m6_sources.py` | `M6Sources.F{n}`, `M6SourcesPartial`, `M6SourcesAll` |
| `complete_m6_roots_round4.py` | `M6Complete` |
| `emit_m6_primary_round4.py` | `M6Primary` (reads `inputs/lean/Kuramoto/Middle/Primary.lean`) |

Some modules are emitted here but filed under another tree in the assembly: the core2
family, other `M6RationalBases`, other `M6Sources` and the `F*` primitives. They
regenerate as a by-product.

## Inputs (in this directory, except the M6 packet)

- `vendor/ax_g1b/unified/`: the exact-arithmetic library from the worker project. It holds
  `core.py`, `domains.py`, `fields.py`, `kernels.py`, `prices.py` and `stars.py`, plus
  `pins.json`. These are byte-identical copies, and only the files that are actually
  imported are included. `core.py` resolves each pin relative to `vendor/` and checks
  its SHA-256.
- `vendor/ax_heavyW2/frozen/M6/`: the frozen M6 certificate packet (region, split trees,
  signed and homogeneous fields, 12 MB). It is **not** in the repository: it ships in the
  archive tarball `generator-inputs`, which unpacked in the repository root puts it at this
  path. The packet is byte-identical, `logs/` and `PROOF.md` included, because
  `core.pin('M6')` verifies every file in its `SHA256SUMS`; its `SHA256SUMS` is also the one
  published in the paper's ancillary files (`anc/manifests/nearmiddle/M6/SHA256SUMS`).
- `inputs/m6-inventory.json`: the M6 base list, written by the worker's `inspect_m6.py`
  from the same frozen packet.
- `inputs/m6-hom-reuse.json`: the homogeneous field aliases.
- `inputs/m6-envelope-tags.json`: the homogeneous field tags. This file and
  `m6-hom-reuse.json` come from worker inventory scripts that read other worker trees,
  so they are pinned here as data.
- `inputs/m6-{core1,core2,edge12}-scalar-mode-round4.json`: the frozen scalar mode for
  each fragment, `original` for all three.
- `inputs/round4_templates/near_round5_l31_emit.py`: the low-interface emitter template
  that `prepare_core_low_round4.py` adapts.
- `inputs/emit_m6_edge23.py` and `inputs/emit_edge23_layouts.py`: byte-identical worker emitters for the edge2C fragment. `emit_m6_fragment_round4.py` reads them as text templates from the current directory.
- `inputs/lean/Kuramoto/Middle/Primary.lean`: a hand-written module of the proof, used
  only as input.

## Changes from the worker originals

- `scripts/*.py` and the `.py` files in `inputs/` are byte-identical copies, with one exception.
  `shared_preparation_window_round5.py`, line 23, had an absolute path to a local job-queue
  directory. It now reads `Path('queue')`. That code runs only if
  `shared-preparation-window-round5.json` enables waiting, and that file is not shipped.
  The function was scheduling-only and has no effect on output.
- Several scripts still contain `sys.path.insert(0,'../ax_g1b/unified')`, which is relative
  to the worker directory. In a release run that entry points nowhere and has no effect:
  `regenerate.py` puts the vendored copy first.
- The template still mentions `../cx_leanmid/...` and `round5_import.py`. Those lines are
  replaced by `prepare_core_low_round4.py` before the template runs.
- `prepare_core_low_round4.py` writes a provenance string `../cx_leannear/round5_l31_emit.py`
  into `round4-low-emitter-provenance.json`. The string is informational only.
