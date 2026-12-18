"""CERTIFIED exact packed triangular data; every original row gets a Lean binding."""
import hashlib, json, re, fcntl
from make_symmetry_cache import list_items, split_top

def _ensure_cache(H, chunk):
    R = H / 'lean'
    source = re.search(r'FrozenGram.of_reused_check (\S+) rawTable box (\d+) ', chunk)
    assert source
    ref, n = source[1].removeprefix('_root_.'), int(source[2])
    plan = json.loads((H / 'results/local-raw-plan.json').read_text())
    entry = next(c for c in plan['classes'].values() if c['raw_ref'] == ref)
    assert entry['dimension'] == n
    src = R / (entry['import_module'].replace('.', '/') + '.lean')
    name = entry['data_ref'].split('.')[-1]
    literal = re.search(r'^def ' + re.escape(name) + r' : List \(List ReadRow\) := (.*)$', src.read_text(), re.M)[1]
    catalog, matrix = {}, []
    for row in list_items(literal):
        cells = []
        for cell in list_items(row):
            assert cell.startswith('⟨') and cell.endswith('⟩')
            fields = split_top(cell[1:-1])
            assert len(fields) == 2
            encoded = []
            for term in list_items(fields[0]):
                assert term.startswith('(') and term.endswith(')')
                coefficient, variable = split_top(term[1:-1])
                assert variable.isdigit()
                encoded.append((catalog.setdefault(coefficient, len(catalog)), int(variable)))
            cells.append(encoded)
        matrix.append(cells)
    assert len(matrix) == n and all(len(r) == n for r in matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(n)), 'Raw row literal order is not symmetric'
    maxvar = max((v for row in matrix for cell in row for _, v in cell), default=0)
    radix = 1 << maxvar.bit_length()
    base = 1 << ((radix * max(1, len(catalog))).bit_length() + 1)
    fuel = max((len(cell) for row in matrix for cell in row), default=0)
    def pack(cell):
        word, place = 0, 1
        for c, v in cell:
            token = c * radix + v + 1
            assert 0 < token < base
            word += token * place
            place *= base
        original = word
        back = []
        for _ in range(fuel):
            if not word:
                break
            token = word % base - 1
            back.append((token // radix, token % radix))
            word //= base
        assert back == cell and word == 0
        return original
    packed = [[pack(matrix[i][j]) for j in range(i, n)] for i in range(n)]
    key = 'K' + hashlib.sha256(ref.encode()).hexdigest()[:20]
    module = 'LeanFar.Frozen.LowProofs.PackedSymCache.' + key
    namespace = 'Kuramoto.Mu0.LeanFar.Frozen.LowProofs.PackedSymCache.' + key
    imports = ['LeanFar.Frozen.LowProofs.PackedSymmetry', entry['import_module']]
    root = '_root_.' + ref
    decoder = '_root_.Kuramoto.Mu0.LeanFar.Frozen.LowProofs.packedTriangular catalog radix base fuel codes'
    s = ''.join('import ' + m + '\n' for m in imports)
    s += 'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ' + namespace + '\n'
    s += 'def catalog (key : Nat) : ℚ := ' + ''.join(f'if key = {i} then {c} else ' for c, i in catalog.items()) + '0\n'
    for name, value in [('radix', radix), ('base', base), ('fuel', fuel)]:
        s += f'def {name} : Nat := nat_lit {value}\n'
    s += 'def codes : List (List Nat) := [' + ','.join('[' + ','.join('nat_lit ' + str(w) for w in row) + ']' for row in packed) + ']\n'
    def statement(i):
        return (f'({root}.data.getD {i} []).map _root_.Kuramoto.Mu0.LeanFar.ReadRow.row = '
                f'(List.range {root}.dimension).map (fun j => {decoder} {i} j)')
    for i in range(n):
        s += f'theorem bindingRow{i:03d} : {statement(str(i))} := by rfl\n'
    s += f'theorem binding (i : Nat) (hi : i < {root}.dimension) : {statement("i")} := by\n'
    s += f'  have hin : i < {n} := hi\n  match i with\n'
    for i in range(n):
        s += f'  | {i} => exact bindingRow{i:03d}\n'
    s += f'  | k + {n} => omega\n'
    s += (f'theorem symmetric : ∀ i j, {root}.row i j = {root}.row j i :=\n'
          f'  _root_.Kuramoto.Mu0.LeanFar.Frozen.LowProofs.raw_symmetric_of_packed_rows {root} catalog radix base fuel codes binding\n'
          '#print axioms symmetric\nend ' + namespace + '\n')
    p = R / (module.replace('.', '/') + '.lean')
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not p.exists() or p.read_text() == s
    if not p.exists():
        p.write_text(s)
    row = dict(module=module, imports=imports, sha256=hashlib.sha256(s.encode()).hexdigest(),
               bytes=len(s.encode()), kind='exact-packed-triangle-with-kernel-row-bindings',
               dimension=n, radix=radix, base=base, fuel=fuel, coefficient_catalog=len(catalog))
    return namespace + '.symmetric', row

def ensure_cache(H, chunk):
    """Memoize untrusted source exports, never bypass any Lean proof check."""
    source = re.search(r'FrozenGram.of_reused_check (\S+) rawTable box (\d+) ', chunk)
    assert source
    ref, n = source[1].removeprefix('_root_.'), int(source[2])
    plan = json.loads((H / 'results/local-raw-plan.json').read_text())
    entry = next(c for c in plan['classes'].values() if c['raw_ref'] == ref)
    assert entry['dimension'] == n
    src = H / 'lean' / (entry['import_module'].replace('.', '/') + '.lean')
    source_sha = hashlib.sha256(src.read_bytes()).hexdigest()
    assert source_sha == plan['source_inputs'][entry['import_module']]['source_sha256']
    generator_sha = hashlib.sha256(__file__.encode() + open(__file__, 'rb').read()).hexdigest()
    lock = (H / 'results/round6-packed-cache-index.lock').open('a')
    fcntl.flock(lock, fcntl.LOCK_EX)
    path = H / 'results/round6-packed-cache-index.json'
    index = json.loads(path.read_text()) if path.exists() else {}
    old = index.get(ref)
    if old and old['source_sha256'] == source_sha and old['generator_sha256'] == generator_sha and old['dimension'] == n:
        row = old['row']
        target = H / 'lean' / (row['module'].replace('.', '/') + '.lean')
        assert hashlib.sha256(target.read_bytes()).hexdigest() == row['sha256']
        return old['symmetry_ref'], row
    symmetry_ref, row = _ensure_cache(H, chunk)
    index[ref] = dict(source_sha256=source_sha, generator_sha256=generator_sha, dimension=n,
                      symmetry_ref=symmetry_ref, row=row, scope='source-only export; Lean acceptance always pending')
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(index, indent=2) + '\n')
    tmp.replace(path)
    return symmetry_ref, row
