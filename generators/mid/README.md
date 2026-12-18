# Generators for tree `mid` (Kuramoto.Middle.M6RationalBases.*)

All 172 `mid` modules are `M6RationalBases.B{i}`, `B{i}Data` and `B{i}C{4k}` for 21 bases.
They are byte-identical to files emitted by the M6 rational-bank emitter of the `mid2`
worker (`emit_m6_rational.py`). The assembly assigned this subset to `mid`. This
directory is the rational-only part of `../mid2`, with the same scripts, vendor packet
and driver.

```bash
pip install -r requirements.txt          # Python 3.10, python-flint 0.9.0
python -B regenerate.py --out OUTDIR --rational
```

This writes all 233 bases, about 31 MB in 2 minutes on one core, to
`OUTDIR/lean/Kuramoto/Middle/M6RationalBases/`, together with `M6RationalBank.lean`,
`m6-rational-index.json` and `m6-rational-stats.json`.

- `scripts/emit_m6_rational.py`, `m6_rational_helpers.py` and `scalar_inventory.py` are
  byte-identical worker originals.
- `inputs/m6-inventory.json` holds the M6 base list.
- `vendor/` is described in `../mid2/README.md`: the exact-arithmetic library and the
  pinned frozen M6 packet, both byte-identical. The packet (`vendor/ax_heavyW2/frozen/M6/`)
  ships in the archive tarball `generator-inputs`; unpacked in the repository root, it lands here.
- `regenerate.py` is the shared release driver. Only `--rational` works here, because
  the other steps need scripts that ship only in `../mid2`.
