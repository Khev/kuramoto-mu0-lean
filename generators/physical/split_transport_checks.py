"""CERTIFIED exact original table checks with bounded finite proof blocks."""
import re

def transform(source, width=128):
    pattern = (r'theorem (cache_check|raw_cache_check) : \(\(List.range (\d+)\).all fun (key|idx) => '
               r'(.*)\) = true := by decide \+kernel')
    replacements = []
    metadata = []
    for m in re.finditer(pattern, source):
        name, length, variable, predicate = m.groups()
        n = int(length)
        helpers = ''
        blocks = [(start, min(width, n-start)) for start in range(0, n, width)]
        for b, (start, count) in enumerate(blocks):
            pred = re.sub(r'\b' + variable + r'\b', f'({start} + di)', predicate)
            helpers += f'theorem {name}_block{b:03d} : ((List.range {count}).all fun di => {pred}) = true := by decide +kernel\n'
        replacement = helpers + m[0].removesuffix('by decide +kernel') + 'by\n'
        replacement += (f'  apply List.all_eq_true.mpr\n  intro {variable} hm\n'
                        f'  have hn : {variable} < {n} := List.mem_range.mp hm\n')
        for b, (start, count) in enumerate(blocks):
            replacement += (f'  by_cases hb{b} : {variable} < {start + count}\n'
                            f'  · have hd : {variable} - {start} < {count} := by omega\n'
                            f'    have he : {start} + ({variable} - {start}) = {variable} := by omega\n'
                            f'    have hh := List.all_eq_true.mp {name}_block{b:03d} ({variable} - {start}) (List.mem_range.mpr hd)\n'
                            '    simpa only [he] using hh\n')
        replacement += '  omega'
        replacements.append((m[0], replacement))
        metadata.append(dict(name=name, original_keys=n, block_width=width, blocks=len(blocks)))
    assert len(replacements) == 2
    after = source
    for old, new in replacements:
        assert after.count(old) == 1
        after = after.replace(old, new)
    reverse = after
    for old, new in reversed(replacements):
        reverse = reverse.replace(new, old)
    assert reverse == source
    return after, dict(exact_reverse_source_check=True, original_predicates_unchanged=True, checks=metadata)
