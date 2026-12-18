"""Exact minorants used by the new packed heavy controls, rechecked in Lean."""
from pathlib import Path
code=Path('minorants.py').read_text()
code=code.replace('from generate import tree','from generate import tree\nfrom emit_heavy_controls import rational_y')
code=code.replace('namespace Kuramoto.Middle.Heavy','namespace Kuramoto.Middle.Heavy.Rational')
code=code.replace('end Kuramoto.Middle.Heavy','end Kuramoto.Middle.Heavy.Rational')
code=code.replace("  gap=c-O*y","  y=rational_y(lo,hi,first)\n  gap=c-O*y")
code=code.replace("out/'Minorants.lean'","out/'RationalMinorants.lean'")
exec(compile(code,'minorants.py+quantized','exec'))
s=Path('lean/Kuramoto/Middle/HeavyWeights.lean').read_text()
s=s.replace('import Kuramoto.Middle.Minorants','import Kuramoto.Middle.RationalMinorants\nimport Kuramoto.Middle.HeavyWeights')
s=s.replace('namespace Kuramoto.Middle.Heavy','namespace Kuramoto.Middle.Heavy.Rational')
s=s.replace('end Kuramoto.Middle.Heavy','end Kuramoto.Middle.Heavy.Rational')
Path('lean/Kuramoto/Middle/RationalWeights.lean').write_text(s)
