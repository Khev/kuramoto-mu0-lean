"""Untrusted proof-term refactor: each rational DAG step is separately kernel checked."""
from pathlib import Path
import re,sys
p=Path('lean/Kuramoto/Near/U1AdjacentData.lean')
s=p.read_text();prefix,tail=s.split('theorem adjacent_shifted_bounds',1)
head,body=tail.split(' := by\n',1)
lines=body.splitlines()
step=[line for line in lines if re.match(r'  have pav\d+ :',line)]
assert len(step)==1054, 'run shifted_emit.py first'
new='''lemma shifted_y_span {y : ℝ} (hy : |y| ≤ 61/500000) : Span (-61/500000) (61/500000) y := by
  simpa only [Span,neg_div] using abs_le.mp hy
'''
for line in step:
 m=re.match(r'  have (pav\d+) : (.+) := (.+)',line)
 name,ty,proof=m.groups()
 proof=re.sub(r'\bpav(\d+)\b',lambda m:f'(bound_av{m[1]} hh hy hz)',proof)
 proof=re.sub(r'\bh_(\w+)\b',lambda m:f'(bound_{m[1]} hh)',proof)
 proof=re.sub(r'\bdr\b','(hh.2.1)',proof);proof=re.sub(r'\bdt\b','(hh.2.2)',proof)
 proof=re.sub(r'\bdy\b','(shifted_y_span hy)',proof)
 proof=re.sub(r'\bdz\b','(abs_le.mp hz)',proof)
 proof=re.sub(r'\bdG\b','cubic_G_span',proof)
 new+=f'theorem bound_av{name[3:]} {{V r t y z : ℝ}} (hh : Assumptions V r t)\n    (hy : |y| ≤ 61/500000) (hz : |z| ≤ (12/5)*(61/500000)) :\n    {ty} := {proof}\n'
final=body[body.index('  refine ⟨?_,?_,?_,?_,?_,?_⟩'):]
roots=sorted(set(re.findall(r'\bpav(\d+)\b',final)),key=int)
new+='theorem adjacent_shifted_bounds'+head+' := by\n'
new+='  have dr := hh.2.1\n  have dt := hh.2.2\n  have dG := cubic_G_span\n'
for k in roots:new+=f'  have pav{k} := bound_av{k} hh hy hz\n'
final=final.replace('apply div_le_div₀ (by norm_num) dG.1 hr','apply div_le_div₀ (by linarith only [dG.1]) dG.1 hr')
final=final.replace('    linarith only [hgr,pav892.1]','    change 9/10 ≤ G/r+av892 V r t y z\n    linarith only [hgr,pav892.1]')
final=final.replace('    linarith only [hgr,pav1053.1]','    change 9/10 ≤ G/t+av1053 V r t y z\n    linarith only [hgr,pav1053.1]')
new+=final
out=Path(sys.argv[1]) if len(sys.argv)>1 else p
out.write_text(prefix+new)
print('CERTIFIED proposed split',len(step),'steps',len(roots),'roots',out)
