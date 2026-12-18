# Generators for the `near` Lean tree

These are the Python scripts that emitted the generated Lean modules of the
`near` tree: `Kuramoto.Near.*`, `Kuramoto.Envelope.*` and most of
`Kuramoto.Middle.*`, 38316 modules in all. `classification.tsv`, which ships
with the release work area, lists every module with its class and its
generator id (`<dir>/<script>:<function>`).
The classification has 38107 generated modules and 209 hand-written ones.

The scripts are copies of the originals. They are laid out by the worker
directory they came from, because they refer to each other by relative paths
such as `../ax_g1b/unified` and `../cx_leanmid/field-aliases.json`:

| directory | origin / role |
|---|---|
| `ax_g1b/unified/` | shared exact-rational certificate library (`core.py` reads the hash-pinned frozen packets) |
| `cx_u1rat/frozen/` | `central.py`, `interval.py` used by `cx_leannear/u1_*.py` |
| `cx_leannear/` | Near round 1–6 emitters: Near data/cones/E3/M1/U1, W14, LowL31/38/50/75 |
| `cx_leannear2/` | U1 emitters (`Kuramoto.Near.U1*` data modules) |
| `cx_leanmid/` | Middle W9 data, Fields, Grams, Minorants, Heavy*, H25/H31/H38/H106/CAPS, Envelope H31/H38/H106/CAPS/U106, LowU106Raw |
| `cx_leanmid2/` | SignedBases, W6/W8/W11 bases/layouts/mesh/assembly, PrismSigned, M6RationalBases, M6Sources, M6Edge23, M6Core2Geometry, M6LowCore2, Envelope.M6 |
| `ax_envelope/` | Envelope.H25 (`emit.py`, `arithmetic.py`, `propose.py`, `batch.py`, `improve.py`, `h25root.py`) |

## Requirements

* Python 3.10. The checks were run with 3.10.20.
* `python-flint==0.9.0` and `mpmath==1.3.0` (see `requirements.txt`). Everything else is the standard library.
* One CPU core is enough, and no Lean is needed. Most jobs take seconds; a full family takes minutes.
* The hash-pinned frozen packets, about 41 MB and 1785 files:
  `ax_g1b/frozen`, `ax_nearpert/frozen`, `ax_heavyW2/frozen`, and
  `ax_fableA/{r3,r5,freeze2,WIDTH.md,mass_bounds.py}`.
  - They are **not** in the repository. They ship in the archive tarball `generator-inputs`;
    unpacked in the repository root, they land in `generators/near/inputs_large/frozen/`.
  - Reason: `ax_g1b/unified/core.py` checks every file listed in each packet's `SHA256SUMS`.
    Some of those pinned files are packet notes (`PROOF.md`, `replay.sh`, `*.log`) that contain
    local absolute paths. They cannot be edited without breaking the pins.
  - Pass the directory with `--frozen`.

## How to run

Every original script writes to `lean/Kuramoto/...` relative to its working
directory. `run.py` is new. It recreates the original worker layout under a
disposable directory, using symlinks to the scripts and copies of the inputs,
and runs one script there. All output lands under `OUT/run/<worker>/lean/`:

```
python generators/near/run.py --out OUT --worker WORKER --frozen FROZEN [--lean-src TREE --lean-input M1,M2,...] -- SCRIPT [ARGS]
```

`--lean-input` copies existing Lean modules from `TREE` into the run tree. Only
some emitters need these modules, because they read framework Lean or earlier
roots.

Example (all commands below run in the same `OUT` unless stated):

```
F=generators/near/inputs_large/frozen; T=.   # run from the repository root, archive unpacked
python generators/near/run.py --out o1 --worker cx_leannear --frozen $F -- emit.py 1 2 3 4 5 6
python generators/near/run.py --out o1 --worker cx_leannear --frozen $F -- finish.py
python generators/near/run.py --out o1 --worker cx_leannear --frozen $F -- low_family.py L50 cell 17
```

### Families, scripts and commands (`worker`: command)

**Near, rounds 1–3** (`cx_leannear`), in this order in one OUT:
`emit.py 1 2 3 4 5 6` (Data#, List#, Chunk#_#, …); `finish.py` (Root, W5);
`e3planes.py`, `e3hull.py`, `e3price.py`, `e3join.py` (E3*);
`-c "from cone_data import *; [emitcone(k) for k in KEYS]"` with KEYS = g1 g4 g5 hn2 hn4 hn5 hn6 hy1 hy2 hy3 hz1 hz2 hz3 hz4 hp hq u6 va vb vc vn vn2 (C*/M*/Wedge* cones);
`cone_finish.py`; `tiles.py`; `mass_span.py`; `route_lean.py`;
`mid.py W14 H106 CAPS` (W14R#, H106R#, CAPSR#, Pack*);
`mid_fast.py L31 L38 L50 L75 U106 H25 H31 H38` (input `Kuramoto.Near.Middle`);
`mid_join.py`; `prices_join.py`;
`fast.py` (inputs `Kuramoto.Near.Clip,Kuramoto.Near.Middle`);
`cone_init.py` (input `Kuramoto.Near.Pack`).
In a separate OUT: `cone_sem.py` (inputs `Kuramoto.Near.Realize,Kuramoto.Near.Pair,Kuramoto.Near.Pack`), then `cone_pair.py`.

**M1** (`cx_leannear`), in this order:
`m1_scalar.py data`; `m1_scalar.py 0 … 41`; `m1_semantic.py 0 … 41`; `m1_fields.py 0 … 14`;
`m1_roots.py`; `m1_gram_data.py`; `m1_cover_data.py`; `create_m1_root.py`;
`m1_produce.py 1`; `m1_produce.py 0 2 3 … 14`.

**U1**:
- `cx_leannear`: `u1_angular.py`, `u1_access.py`, `u1_bounds.py`, `u1_config.py`.
- `cx_leannear2`: one script per module. Each run takes all other `Kuramoto.Near.U1*` modules and `Kuramoto.Near.Slopes` as `--lean-input`:

  | script | module |
  |---|---|
  | `gram.py` | U1GramData |
  | `kernel_emit.py` | U1KernelData |
  | `mixed_emit.py` | U1MixedData |
  | `pure_emit.py` | U1PurePositive |
  | `envelope_emit.py` | U1PairUpper |
  | `error_emit.py` | U1ErrorField |
  | `majorant_emit.py` | U1CanonicalMajorant |
  | `localprice_emit.py` | U1LocalPrice |
  | `quartic.py` | U1Quartic |
  | `quartic_join.py` | U1QuarticJoin |
  | `star_bernstein.py` | U1StarBernstein |
  | `cubic_emit.py` | U1CubicIdentity |
  | `cubic_bounds_emit.py` | U1CubicBounds |
  | `adjacent_identity_emit.py` | U1AdjacentSingular |
  | `adjacent_regular_emit.py` | U1AdjacentRegular |
  | `shifted_emit.py` then `split_adjacent_data.py` | U1AdjacentData |

**W14** (`cx_leannear`):
- Use `round4_regenerate.py`. It writes into `round4-regenerated/Kuramoto/Middle/`.
- Inputs: `Kuramoto.Middle.ReadyH106`, `ReadyCAPS`, `ReadyW14`, plus every
  `Kuramoto.Middle.{SignedBases,W8Bases,W6Bases}.B*Data`. The bases are needed for canonical reuse.
- It runs `w14_exact_emit.emit` (W14RawBases), then `w14_apply_reuse.py`, `w14_hom_emit.py` (W14Dense),
  `w14_members.py`, `make_w14_root.py` (W14Complete), `make_ready_w14.py`, `make_ready_caps.py`,
  and `w14_polygon_emit.emit` (W14Polygons).
- The script's own final assertion compares against its own `lean/` tree and is expected to fail in a fresh run tree.
  Compare `round4-regenerated/` against the assembled tree instead.

**LowL31/38/50/75** (`cx_leannear`, driver `low_family.py`, new):

| command | output (`KEY` = L31/L38/L50/L75) |
|---|---|
| `low_family.py KEY primitives` | `LowKEY.F#`, `F#Data`, `Aux#`. For L31 pass all `Kuramoto.Envelope.*.F*.Complete` as `--lean-input` |
| `low_family.py KEY raw I…` | `LowKEYRaw.B<I>{,Data,C*}` |
| `low_family.py KEY cell C…` | `LowKEY.C<C>{,Moments,Recipes,K*Scalar,K*Layout}` |
| `low_family.py KEY merged C…` | `LowKEY.MergedC<C>` |
| `low_family.py L75 split C…` | `LowL75.SplitC<C>{Base,Part*,Complete}` |
| `low_family.py KEY env TAG…` | `Envelope.LowKEY.<TAG>.*` |
| `low_family.py KEY geometry` | `KEYGeometry` |
| `low_family.py KEY root` | `LowKEYComplete`, `LowKEYLeaves` |

- `geometry` and `root` take inputs `Kuramoto.Near.PackL*`, `Kuramoto.Near.L*R*`, `Kuramoto.Middle.H25` and `Kuramoto.Middle.Primary`.
- For L31, use `round5_l31_root.py` instead of `low_family.py L31 root`.
- Cell indices and envelope tags come from `l*-boxes.json`, `l*-cell-module-map.json` and `l*-sign-source-map.json`.

**cx_leanmid**, in this order in one OUT:
- `gram_inventory.py`; `emit_grams.py` (Grams); `emit_homogeneous.py` (Fields);
  `generate.py I…` and `finish_w9.py` (Middle Data#/List#/Chunk#_#/Root#/W9).
- `minorants.py`; `rational_minorants.py` (input `Kuramoto.Middle.HeavyWeights`).
- `emit_heavy_controls.py KEY[:a:b]` (HeavyControls H25C#/H106C#, `<KEY>Controls`).
- H25: `-c "import h25_data as m; m.sources(); m.geometry(); [m.emit(i) for i in range(86)]"`
  (H25Data, H25Geometry). Then write `H25Matches.lean` as in `check_regeneration_round3.py`.
  Then `h25_sources.py`, `h25_zones.py`, `h25_root.py`.
- With inputs `Kuramoto.Near.Pack*`, `Kuramoto.Near.H*R*`, `Kuramoto.Near.CAPSR*` and `Kuramoto.Middle.Primary`:
  - `emit_heavy_matches.py 0 … 48`; `emit_heavy_moments.py 0 … 48`;
    `h106_assembly_round4.py`; `h106_root_round4.py`.
  - For KEY in H31, H38, CAPS: `heavy_family_round4.py KEY`, `heavy_root_round4.py KEY`,
    `emit_heavy_sources_round4.py KEY sign-source-map-round4.json`, `heavy_remaining_round4.py KEY`.
- Envelopes:
  - H31/H38/CAPS/U106: `-c "from env_extra_round4 import batch, emit_sources; batch((KEY,TAG)); emit_sources(KEY,[TAG])"`.
    Tags are listed in `env_blocks_<KEY>.json`. Create `env_proposals/` first.
  - H106: `-c "import env_batch,env_emit,env_arithmetic; env_batch.batch(T); env_emit.matches(T); env_arithmetic.emit(T)"`.
- LowU106Raw: `-c "import u106_raw_bank as b; b.emit(I, b.reuse[I])"`.

**ax_envelope (Envelope.H25)**:
- Per tag T: `-c "import batch,improve,emit,arithmetic; batch.batch(T); improve.better(T,True); emit.matches(T); arithmetic.emit(T)"`.
- Root: `-c "import h25root; h25root.emit()"`.

**cx_leanmid2**:
- M6RationalBases: `-c "import json,emit_m6_rational as r; r.out.mkdir(parents=True,exist_ok=True); [r.emit('M6',x['name'],x['index']) for x in json.load(open('m6-rational-index.json'))]"`.
- Envelope.M6 per tag: `m6_env_batch.batch(T); m6_env_emit.matches(T); m6_env_arithmetic.emit(T, clean=False)`.
- `make_m6_sources.py`; `emit_m6_edge23.py`; `emit_edge23_layouts.py`; `emit_edge23_geometry.py`.
- M6Core2Geometry and M6LowCore2, in this order:
  `prepare_core_geometry_round4.py core2`, `emit_core_geometry_round4.py core2`,
  `prepare_core_low_round4.py core2`, `emit_low_core_cells_round4.py core2 --primitives --all`,
  `merge_low_cells_round4.py core2`, `emit_low_root_round4.py core2`.
  Inputs: all `Kuramoto.Middle.M6RationalBases.*`.
  This is the sequence of the original `m6_core2_reproduce_round5.py`.
- Signed families, in this order:
  `emit_signed.py W11 k6`; `emit_w8_signed.py W8 t12`; `emit_w6_signed.py W6 t5 t4`.
  W6 reuses W8 roots, so this order is required.
  Then `emit_signed_scalar.py W11 k6`; `emit_w6_scalar.py W6 t5`; `emit_w8_scalar.py W8 t12`; `emit_mesh.py`;
  `emit_catalogue.py`; `make_moment_match.py`; `emit_layouts.py`; `emit_w11_assembly.py`;
  `emit_w{6,8}_mesh.py`; `emit_w{6,8}_layouts.py`; `emit_w{6,8}_assembly.py`.

## Changes made to the originals (paths and plumbing only)

1. `ax_g1b/unified/core.py`, line 32: `ROOT` is now taken from the environment variable
   `UNIFIED_ROOT` when it is set (`run.py` sets it from `--frozen`). Otherwise it is `HERE.parents[1]`, as in the original.
2. `cx_leanmid2/shared_preparation_window_round5.py` is replaced by a stub. The original waited on the
   authors' local job queue, through an absolute path, before the M6 `core1` fragment. It returned
   immediately for `core2`, so it never affected Lean output.
3. New files:
   - `run.py`: run-tree wrapper.
   - `cx_leannear/low_family.py`: CLI driver.
     - It replays the textual family replacement of `round5_l31_emit.py` and `round5_raw_bank.py` from the original `round5_next_family.py`.
     - It copies that file's `geometry`/`root` code verbatim.
     - It calls the original `l31_env_*`, `round5_merge.merge` and `round6_split_production.generate`.
     - Generator ids `cx_leannear/low_family.py:geometry|root` are this code.
     - `round5_next_family.py` itself is not shipped, because it also ran Lean builds and a job queue.
   - `cx_leannear/l75-split-groups.json`: the `{cell: group}` choice of the L75 split plans, extracted
     from the original `round6/split-production-proposals.json`.
4. Not shipped:
   - Build, queue, audit, report and checker scripts.
   - `ax_g1b/unified/{check,inventory,reference,small,annulus,rectangles}.py`, `chains.json`, `freeze2.json` and `u1/`
     (checker-only; never imported by an emitter).
   - The `cover` pin (only used by `small.py`).
5. No script content was otherwise edited.

## Known non-reproducible output

`Kuramoto.Middle.LowL31.F0` … `F29` (`.lean`, not `Data`) differ from the shipped files by one token.
- The current `round5_l31_emit.py` writes `scale (by decide +kernel) 1000 xs0 proxies` in `theorem paid`.
- The shipped L31 files have `(by decide)` there.
- The emitter was edited after L31 was produced. L38/L50/L75 were produced after the edit and match.
- No older copy of the emitter exists.
