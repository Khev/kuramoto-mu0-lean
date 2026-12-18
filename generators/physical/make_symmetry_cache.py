"""CERTIFIED untrusted source export; every proposed raw symmetry is kernel-checked."""
from pathlib import Path
import hashlib, json, re

def split_top(s):
    out, stack, start = [], [], 0
    pairs = {')': '(', ']': '[', '⟩': '⟨'}
    for i, char in enumerate(s):
        if char in '([⟨':
            stack.append(char)
        elif char in ')]⟩':
            assert stack and stack.pop() == pairs[char]
        elif char == ',' and not stack:
            out.append(s[start:i].strip())
            start = i + 1
    assert not stack
    if s[start:].strip():
        out.append(s[start:].strip())
    return out

def list_items(s):
    s = s.strip()
    assert s.startswith('[') and s.endswith(']')
    return split_top(s[1:-1])

def ensure_cache(H, chunk):
    R = H / 'lean'
    source = re.search(r'FrozenGram.of_reused_check (\S+) rawTable box (\d+) ', chunk)
    assert source
    ref = source[1].removeprefix('_root_.')
    plan = json.loads((H / 'results/local-raw-plan.json').read_text())
    entry = next(c for c in plan['classes'].values() if c['raw_ref'] == ref)
    assert entry['dimension'] == int(source[2])
    key = 'K' + hashlib.sha256(ref.encode()).hexdigest()[:20]
    module = 'LeanFar.Frozen.LowProofs.SymCache.' + key
    namespace = 'Kuramoto.Mu0.LeanFar.Frozen.LowProofs.SymCache.' + key
    imports = ['LeanFar.Frozen.LowProofs.SymmetricCompiler', entry['import_module']]
    # Compare syntax-indexed coefficients, avoiding numeric equality reduction
    # of irreducible Rat.inv literals. Lean's binding below proves that this
    # finite natural-number encoding decodes to the EXACT accepted raw rows.
    src = R / (entry['import_module'].replace('.', '/') + '.lean')
    data_name = entry['data_ref'].split('.')[-1]
    literal = re.search(r'^def ' + re.escape(data_name) + r' : List \(List ReadRow\) := (.*)$', src.read_text(), re.M)[1]
    catalog, codes = {}, []
    for row in list_items(literal):
        encoded_row = []
        for cell in list_items(row):
            assert cell.startswith('⟨') and cell.endswith('⟩')
            fields = split_top(cell[1:-1])
            assert len(fields) == 2
            encoded = []
            for term in list_items(fields[0]):
                assert term.startswith('(') and term.endswith(')')
                coefficient, variable = split_top(term[1:-1])
                assert variable.isdigit()
                code = catalog.setdefault(coefficient, len(catalog))
                encoded.append(f'({code},{variable})')
            encoded_row.append('[' + ','.join(encoded) + ']')
        codes.append('[' + ','.join(encoded_row) + ']')
    assert len(codes) == int(source[2])
    s = ''.join('import ' + m + '\n' for m in imports)
    s += 'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ' + namespace + '\n'
    s += 'def catalog (key : Nat) : ℚ := ' + ''.join(f'if key = {i} then {c} else ' for c, i in catalog.items()) + '0\n'
    s += 'def codes : List (List (List (Nat × Nat))) := [' + ','.join(codes) + ']\n'
    s += (f'theorem binding : (_root_.{ref}).data.map (fun row => row.map Kuramoto.Mu0.LeanFar.ReadRow.row) = '
          'Kuramoto.Mu0.LeanFar.Frozen.LowProofs.decodeMatrix catalog codes := by rfl\n')
    s += (f'theorem checked : ((List.range (_root_.{ref}).dimension).all fun i => '
          f'(List.range (_root_.{ref}).dimension).all fun j => '
          'decide ((codes.getD i []).getD j [] = (codes.getD j []).getD i [])) = true := by decide +kernel\n')
    s += (f'theorem symmetric : ∀ i j, (_root_.{ref}).row i j = (_root_.{ref}).row j i :=\n'
          f'  Kuramoto.Mu0.LeanFar.Frozen.LowProofs.row_symmetric_of_codes (_root_.{ref}) catalog codes binding checked\n'
          '#print axioms symmetric\nend ' + namespace + '\n')
    p = R / (module.replace('.', '/') + '.lean')
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not p.exists() or p.read_text() == s
    p.write_text(s)
    row = dict(module=module, imports=imports, sha256=hashlib.sha256(s.encode()).hexdigest(),
               bytes=len(s.encode()), kind='independently-kernel-checked-raw-row-symmetry')
    return namespace + '.symmetric', row
