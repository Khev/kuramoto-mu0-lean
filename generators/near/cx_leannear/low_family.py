"""Release driver for the LowL31/38/50/75 source generators (no Lean, no queue).

This file is NEW (written for the release).  It only replays, without the build
and acceptance steps, the way the original drivers called the original emitters:

  * round5_next_family.py: textual family replacement of round5_l31_emit.py /
    round5_raw_bank.py ('L31'->KEY, 'l31-'->key-) executed under a private
    namespace, with SOURCE_MAP = <key>-sign-source-map.json for L38/L50/L75;
  * l31_env_batch.py / round5_next_family.py: l31_env_propose + l31_env_emit +
    l31_env_arithmetic for the canonical PacketSigns roots Envelope.LowL31/LowL38;
  * round5_merge.merge (MergedC*), round6_split_production.generate (SplitC*);
  * the LowL<key>Leaves / LowL<key>Raw aggregate import lists.

usage (cwd = this directory or a run.py run tree):
  python low_family.py KEY primitives
  python low_family.py KEY raw I [I ...]          # LowL<key>Raw.B<I>{Data,,C*}
  python low_family.py KEY cell C [C ...]         # C<C>{Moments,Recipes,K*Scalar,K*Layout,}
  python low_family.py KEY merged C [C ...]       # emit cell then MergedC<C>
  python low_family.py L75 split C [C ...]        # emit cell then SplitC<C>{Base,Part*,Complete}
  python low_family.py KEY env TAG [TAG ...]      # Envelope.Low<key>.<TAG>.*
  python low_family.py KEY geometry               # <KEY>Geometry (reads Near.Pack<KEY>, Near.<KEY>R*)
  python low_family.py KEY root                   # Low<KEY>Complete, Low<KEY>Leaves (reads H25, Primary)
  python low_family.py KEY raw                    # Low<KEY>Raw aggregate
"""
import json, sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)


def family_namespace(key):
    low = key.lower()
    if key == 'L31':
        import round5_l31_emit as g
        return vars(g)
    source_map = json.loads(Path(low + '-sign-source-map.json').read_text())
    # verbatim from round5_next_family.py
    code = Path('round5_l31_emit.py').read_text().replace('L31', key).replace('l31-', low + '-')
    a0 = code.index("  if tag in ['F5'"); b0 = code.index("  s=f'import Kuramoto.Middle.Low", a0)
    code = code[:a0] + "  source=SOURCE_MAP[tag]\n" + code[b0:]
    space = {'__name__': 'low_family_' + key, 'SOURCE_MAP': source_map}
    exec(compile(code, 'round5_l31_emit.py:' + key, 'exec'), space)
    return space


def raw_namespace(key):
    low = key.lower()
    code = Path('round5_raw_bank.py').read_text().replace('L31', key).replace('l31-', low + '-')
    space = {'__name__': 'low_raw_' + key}
    exec(compile(code, 'round5_raw_bank.py:' + key, 'exec'), space)
    return space


def main():
    key, what, args = sys.argv[1], sys.argv[2], sys.argv[3:]
    assert key in ('L31', 'L38', 'L50', 'L75')
    low = key.lower()
    if what == 'primitives':
        family_namespace(key)['primitives']()
    elif what == 'raw':
        space = raw_namespace(key)
        meta = json.loads(Path('round5-raw-reuse.json').read_text())[key]
        for i in map(int, args):
            print(space['emit'](i, meta[i]), flush=True)
        if not args:  # aggregate
            Path(f'lean/Kuramoto/Middle/Low{key}Raw.lean').write_text(
                ''.join(f'import Kuramoto.Middle.Low{key}Raw.B{i}\n' for i in range(len(meta))))
    elif what in ('cell', 'merged', 'split'):
        space = family_namespace(key)
        import round5_merge
        groups = json.loads(Path('l75-split-groups.json').read_text()) if what == 'split' else {}
        for c in map(int, args):
            space['emit'](c)
            if what == 'merged':
                r = round5_merge.merge(key, c); round5_merge.verify(r)
            elif what == 'split':
                import round6_split_production as sp
                r = round5_merge.merge(key, c); round5_merge.verify(r)
                sp.generate(r, groups[str(c)])
                # the selected split modules replace the merged proposal, which is not shipped
                Path(r['module'].replace('.', '/').join(['lean/', '.lean'])).unlink()
    elif what == 'env':
        import l31_env_propose as prop, l31_env_emit as ee, l31_env_arithmetic as aa
        proposals = Path(low + '-env-proposals'); proposals.mkdir(exist_ok=True)
        for tag in args:  # as l31_env_batch.batch / round5_next_family
            d = prop.packet(tag, key); rows = [prop.make(d, i) for i in range(40)]
            checks = [prop.pair(d, rows, i, j) for i in range(40) for j in range(i, 40)]
            (proposals / (tag + '.json')).write_text(json.dumps(dict(rows=rows, checks=checks)))
        if key != 'L31':
            def load(t): return json.loads((proposals / (t + '.json')).read_text())
            def dep(t, s): return f'import Kuramoto.Envelope.Low{key}.{t}.{s}\n'
            ee.out = aa.out = Path(f'lean/Kuramoto/Envelope/Low{key}'); ee.dep = aa.dep = dep; ee.load = aa.load = load
        for tag in args:
            ee.matches(tag); aa.emit(tag)
    elif what == 'geometry':  # verbatim from round5_next_family.py (KEY{Geometry}.lean)
        import re
        pack = Path(f'lean/Kuramoto/Near/Pack{key}.lean').read_text(); rr = []
        for idx in re.findall(r'^  r(\d+) :', pack, re.M):
            name = key + 'R' + idx; text = Path(f'lean/Kuramoto/Near/{name}.lean').read_text()
            m0 = re.search(r'def Left : Prop := Eliminated (\d+) \(T.leaves ⟨(\d+),(\d+),vs⟩\)', text); assert m0, name
            rr.append((name, *map(int, m0.groups())))
        n = len(json.loads(Path(low + '-boxes.json').read_text()))  # == len(rectangular(KEY))
        s = f'import Kuramoto.Near.Pack{key}\nnamespace Kuramoto.Middle.{key}Geometry\nopen Kuramoto.Near.Poly\ndef allBoxes : List Box :=\n'
        s += ' ++\n'.join(f'  (Kuramoto.Near.Middle.{r}.T.leaves ⟨{lo},{hi},Kuramoto.Near.Middle.{r}.vs⟩)' for r, j, lo, hi in rr) + '\n'
        s += f'def boxes : List Box := allBoxes.filter (fun b => !b.vs.isEmpty)\ntheorem count : boxes.length={n} := by decide +kernel\nend Kuramoto.Middle.{key}Geometry\n'
        Path(f'lean/Kuramoto/Middle/{key}Geometry.lean').write_text(s)
    elif what == 'root':  # verbatim from round5_next_family.py (Low{KEY}Complete / Low{KEY}Leaves)
        import re
        assert key != 'L31', 'use round5_l31_root.py'
        n = len(json.loads(Path(low + '-boxes.json').read_text()))
        module_map = json.loads(Path(low + '-cell-module-map.json').read_text())
        pack = Path(f'lean/Kuramoto/Near/Pack{key}.lean').read_text()
        rr = re.findall(r'^  r(\d+) :', pack, re.M)
        s = Path('lean/Kuramoto/Middle/H25.lean').read_text().split('theorem residual')[0]
        s = s.replace('H25Leaves', 'Low' + key + 'Leaves').replace('H25Geometry', key + 'Geometry').replace('namespace Kuramoto.Middle.H25', 'namespace Kuramoto.Middle.Low' + key + 'Complete').replace('Fin 86', 'Fin ' + str(n)).replace('<86', '<' + str(n))
        a0 = s.index('theorem item'); b0 = s.index('theorem positive', a0)
        s = s[:a0] + f'theorem item (i : Fin {n}) : Exclusion ({key}Geometry.boxes.getD i.val ⟨0,0,[]⟩) := by\n  fin_cases i\n' + ''.join(f'  · intro V _ _ s hd O hp hb\n    rw [← Low{key}.C{i}.geometry] at hb\n    exact Low{key}.C{i}.exclude O hd hp hb\n' for i in range(n)) + s[b0:]
        s += f'theorem residual : Middle.Pack{key}.Residual := by\n  constructor\n'
        for _ in rr: s += f'  · apply eliminated\n    intro b hb\n    simp only [{key}Geometry.allBoxes,List.mem_append]\n    tauto\n'
        for line in Path('lean/Kuramoto/Middle/Primary.lean').read_text().splitlines():
            m0 = re.match(r'  (' + key + r'_\d+) : (.*)', line)
            if m0:
                f, ty = m0.groups(); idx = int(f.rsplit('_', 1)[1])
                s += f'theorem {f} : {ty} := Middle.Pack{key}.reduce{idx}_{1 if idx == 0 else 2} residual\n'
        s += f'end Kuramoto.Middle.Low{key}Complete\n'
        Path(f'lean/Kuramoto/Middle/Low{key}Complete.lean').write_text(s)
        Path(f'lean/Kuramoto/Middle/Low{key}Leaves.lean').write_text(''.join('import ' + module_map[str(i)] + '\n' for i in range(n)))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
