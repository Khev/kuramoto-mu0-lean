from pathlib import Path
out=Path("lean/Kuramoto/Near")
s=(out/'Pack.lean').read_text()
s='import Kuramoto.Near.Pair\nnamespace Kuramoto.Near.Cone\nopen Finset\n'+s[s.index('def slot'):].replace('17','37').replace('end Kuramoto.Near','end Kuramoto.Near.Cone')
s=s.replace('noncomputable def wt','noncomputable def wt')
(out/'Wide.lean').write_text(s)
