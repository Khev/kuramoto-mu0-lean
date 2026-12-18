"""Concrete safety applications of the single shared envelope bridge."""
from pathlib import Path
import json,sys

def emit(key,mapping):
 aliases=json.load(open('field-aliases.json'))[key]
 old=set(json.load(open('field-aliases.json'))['H106'].values())
 out=Path(f'lean/Kuramoto/Middle/{key}Source');out.mkdir(exist_ok=True)
 aggregate=''
 for tag in sorted(set(aliases.values())):
  if tag in old:
   s=f'import Kuramoto.Middle.H106Source.{tag}\nnamespace Kuramoto.Middle.{key}Sources\n'
   s+=f'theorem safe{tag} : HeavySource.SourceSafe (HeavyPrice.source Fields.{tag}.packet) := H106Sources.safe{tag}\n'
  else:
   s=f'import {mapping[tag]}\nimport Kuramoto.Middle.HeavySource\nnamespace Kuramoto.Middle.{key}Sources\nopen Homogeneous HeavyChart\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
   s+=f'theorem layout{tag} : layoutCheck Fields.{tag}.packet.pieces=true := by decide +kernel\n'
   s+=f'theorem safe{tag} : HeavySource.SourceSafe (HeavyPrice.source Fields.{tag}.packet) :=\n  HeavySource.source_safe Fields.{tag}.packet Fields.{tag}.checked layout{tag}\n    (envelopeChecks_of_signs Fields.{tag}.packet Fields.{tag}.packetSigns)\n'
  s+=f'end Kuramoto.Middle.{key}Sources\n';(out/f'{tag}.lean').write_text(s)
  aggregate+=f'import Kuramoto.Middle.{key}Source.{tag}\n'
 Path(f'lean/Kuramoto/Middle/{key}Sources.lean').write_text(aggregate)
 print('CERTIFIED source safety proposals',key,len(set(aliases.values())),flush=True)
if __name__=='__main__':emit(sys.argv[1],json.load(open(sys.argv[2])))
