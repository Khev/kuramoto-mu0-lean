"""Emit all H25 applications including their zero-fee identities."""
from emit import out, tags, dep, write
def emit():
 s=''.join(dep(t,'Complete') for t in tags)
 s+='''
/-! PROVED. Concrete H25 signs on every signed chart pair. -/
namespace Kuramoto.Envelope.H25
open Kuramoto.Near Kuramoto.Middle.Homogeneous Kuramoto.Middle.Fields

'''
 for t in tags:
  s+=f'''theorem opposite{t} :
    EnvelopeChecks {t}.packet (fun l a => ({t}.packet.omega:ℝ) * Bounds.opp l.j a.j) :=
  envelopeChecks_zeroFee {t}.packet {t}.packetSigns (by decide +kernel)

'''
 s+='end Kuramoto.Envelope.H25\n'
 write(out.with_suffix('.lean'),s)

def audit():
 from pathlib import Path
 s=Path('lean/AuditInterfaces.lean').read_text().replace('import Kuramoto.Envelope.Interfaces','import Kuramoto.Envelope.All')
 s+='#print axioms M1Bridge.actual_0\n#print axioms M1Bridge.actual_2\n'
 for f in ['F76','F79']:
  for i,j in [(1,11),(1,21),(11,21)]:
   s+=f'#print axioms Kuramoto.Middle.Fields.{f}.Signs.charged_{i}_{j}\n'
 for f in tags:
  s+=f'#print axioms Kuramoto.Middle.Fields.{f}.packetSigns\n'
  s+=f'#print axioms Kuramoto.Envelope.H25.opposite{f}\n'
 write(Path('lean/AuditEnvelope.lean'),s)
if __name__=='__main__':emit();audit()
