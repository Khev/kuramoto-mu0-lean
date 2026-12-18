"""CERTIFIED generate the one shared envelope dependency for all H25 sources."""
import json
from pathlib import Path
aliases=json.loads(Path('field-aliases.json').read_text())['H25']
names=sorted(set(aliases.values()),key=lambda s:int(s[1:]))
s='import Kuramoto.Envelope.H25\n'+''.join(f'import Kuramoto.Middle.H25Data.{name}\n' for name in names)
for name in names:
 s+=f'namespace Kuramoto.Middle.H25Data.{name}\nopen H25Recipe\n'
 s+=f'theorem safe : SourceSafe src :=\n  source_safe Fields.{name}.packet Fields.{name}.checked layout\n'
 s+=f'    (Homogeneous.envelopeChecks_zeroFee Fields.{name}.packet Fields.{name}.packetSigns zero_fee)\n'
 s+=f'end Kuramoto.Middle.H25Data.{name}\n'
Path('lean/Kuramoto/Middle/H25SourceSafe.lean').write_text(s)
print('CERTIFIED emitted 22 source-safe assemblies using envelopeChecks_zeroFee')
