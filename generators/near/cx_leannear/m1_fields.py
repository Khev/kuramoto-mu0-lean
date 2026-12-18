from m1_scalar import *
import inspect
source=inspect.getsource(c.patchset).replace('def patchset(', 'def rawpatches(')
needle="yield factors(t,16,'weak',x*x*b,tau,v,v,F,J,[O*f for f in U],[2*O*f for f in WU],rat('.0014'))"
assert needle in source
source=source.replace(needle,'t.torque,t.v,t.shift=tau,v,WU\n            yield t')
exec(compile(source,'<own-memory-patchset>','exec'),c.__dict__)
raw=[list(c.rawpatches(k)) for k in D['names']]

def emit(d):
 s='import Kuramoto.Near.M1FieldBounds\nimport Kuramoto.Near.M1Data\n'+head
 for f,t in enumerate(raw[d]):
  s+=f'def raw{d}_{f} : ReducedField := ⟨'+','.join(map(poly,[t.b,t.torque,*t.v]))+',!['+','.join(poly(x) for x in t.shift)+']⟩\n'
  tr1,tr2=cert(t.b),cert(t.tests[3])
  s+=f'theorem degree{d}_{f} : check raw{d}_{f}.degree {tr1} = true := by decide +kernel\n'
  s+=f'theorem shift{d}_{f} : check (retained (packet {f}).radius raw{d}_{f}) {tr2} = true := by decide +kernel\n'
 (out/f'M1Raw{d}.lean').write_text(s+end)
 print('CERTIFIED generated M1 raw bounds',d,42,flush=True)
if __name__=='__main__':
 for d in map(int,sys.argv[1:]):emit(d)
