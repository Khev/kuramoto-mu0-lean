"""CERTIFIED prove the original FULL predicate from checked source symmetry."""
import re

def transform(chunk, n, symmetry_ref, max_cells=3350):
    m = re.search(r'  ScaledTransport\.compiledGram[^\n]* scaled_cache_eq (gram\d+)Raw (\[.*\])\n'
                  r'    \(by decide \+kernel\) \(by decide \+kernel\) \(by decide \+kernel\)', chunk)
    assert m and chunk.count(m[0]) == 1
    g, rows = m.groups()
    source = re.search(r'FrozenGram.of_reused_check (\S+) rawTable box (\d+) ', chunk)
    assert source and int(source[2]) == n
    source = source[1]
    rows_name = g + 'FrameRows'
    def predicate(i, j):
        return (f'checkQEq (asRational (triangularKernel {rows_name} {i} {j})) '
                f'(substitute scaledCache ({g}Raw.row {i} {j}))')
    helpers = (f'theorem {g}RawSym : ∀ i j, {g}Raw.row i j = {g}Raw.row j i :=\n'
               f'  _root_.Kuramoto.Mu0.LeanFar.Frozen.LowProofs.row_symmetric_of_same_data {source} {g}Raw (by rfl) (by rfl) {symmetry_ref}\n')
    helpers += f'noncomputable def {rows_name} : List (List Lin) := {rows}\n'
    blocks = []
    start = 0
    while start < n:
        length = 1
        while length < n - start and (length + 1) * (2 * (n - start) - length) // 2 <= max_cells:
            length += 1
        blocks.append((start, length))
        start += length
    for b, (start, length) in enumerate(blocks):
        helpers += (f'theorem {g}FrameBlock{b:03d} : '
                    f'((List.range {length}).all fun di => '
                    f'(List.range ({n} - ({start} + di))).all fun dj => '
                    f'{predicate(f"({start} + di)", f"({start} + di + dj)")}) = true := by decide +kernel\n')
    helpers += (f'theorem {g}FrameUpper (i j : Nat) (hin : i < {g}Raw.dimension) '
                f'(hij : i ≤ j) (hjn : j < {g}Raw.dimension) : {predicate("i", "j")} = true := by\n'
                f'  have hi : i < {n} := hin\n  have hj : j < {n} := hjn\n')
    for b, (start, length) in enumerate(blocks):
        helpers += (f'  by_cases hb{b} : i < {start + length}\n'
                    f'  · have hlo : {start} ≤ i := by omega\n'
                    f'    have hdi : i - {start} < {length} := by omega\n'
                    f'    have heq : {start} + (i - {start}) = i := by omega\n'
                    f'    have hr := List.all_eq_true.mp {g}FrameBlock{b:03d} (i - {start}) (List.mem_range.mpr hdi)\n'
                    '    rw [heq] at hr\n'
                    f'    have hdj : j - i < {n} - i := by omega\n'
                    '    have hc := List.all_eq_true.mp hr (j - i) (List.mem_range.mpr hdj)\n'
                    '    have hcol : i + (j - i) = j := by omega\n'
                    '    simpa only [hcol] using hc\n')
    helpers += '  omega\n'
    helpers += (f'theorem {g}FrameCheck : '
                f'((List.range {g}Raw.dimension).all fun i => '
                f'(List.range {g}Raw.dimension).all fun j => {predicate("i", "j")}) = true :=\n'
                f'  _root_.Kuramoto.Mu0.LeanFar.Frozen.LowProofs.coefficient_checks_of_upper {g}Raw {rows_name} scaledCache {g}RawSym {g}FrameUpper\n')
    original = m[0]
    replacement = original.removesuffix('(by decide +kernel)') + g + 'FrameCheck'
    replacement = replacement.replace(g + 'Raw ' + rows, g + 'Raw ' + rows_name)
    result = chunk.replace(original, replacement)
    anchor = f'noncomputable def {g} :'
    assert result.count(anchor) == 1
    result = result.replace(anchor, helpers + anchor)
    assert result.replace(helpers, '').replace(replacement, original) == chunk
    return result, dict(gram=g, dimension=n, maximum_upper_cells_per_block=max_cells, row_partition=blocks,
                        independently_checked_upper_blocks=len(blocks),
                        directly_checked_upper_coefficients=n*(n+1)//2,
                        proved_full_coefficient_obligations=n*n,
                        full_kernel_checked_source_symmetry=True,
                        exact_reverse_check=True, original_constructor_unchanged=True,
                        original_full_all_pairs_predicate=True,
                        target_rows_definitional_alias=True)
