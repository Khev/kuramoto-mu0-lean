"""Emit the canonical four-sheet majorant and its actual-kernel upper bounds."""
exec(Path('kernel_emit.py').read_text().split("s='''")[0]) if False else None
from pathlib import Path
import re
S=Path('lean/Kuramoto/Near/U1AngularData.lean').read_text()
D=dict(re.findall(r'^def (\w+) \(V r t : ℝ\) := (.+)$',S,re.M))
stops=set()
for k in D:
 if re.fullmatch(r'(B|kap|k3|b3|u|L)\d+',k):stops.update(re.findall(r'\bn\d+\b',D[k]))
def deps(keys):
 seen=set()
 def visit(k):
  if k in seen or k in stops:return
  seen.add(k)
  for d in re.findall(r'\bn\d+\b',D[k]):visit(d)
 for k in keys:visit(k)
 return sorted(seen,reverse=True)
P='(61/500000:ℝ)'
s='''import Kuramoto.Near.U1Opposite
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000
'''
for i in range(4):
 for fam in ['pure','err']:
  left=f'same{i}_'+('pureRightEval' if fam=='pure' else 'rightEval')
  right=f'same{i}_'+('pureLeftEval' if fam=='pure' else 'leftEval')
  s+=f'lemma same{i}_{fam}_symmetry (V r t y z : ℝ) : {left} V r t y z = {right} V r t z y := by\n'
  keys=[k for k in D if re.fullmatch(rf'same{i}_\d_\d',k)]
  s+='  simp only ['+','.join([left,right]+deps(keys))+']\n  ring\n'
fields=[]
for i in range(4):
 fields.append('!['+','.join(f'same{i}_pureLeftEval V r t y 0/chartD y' if j==i else f'adj{i}_pureLeftEval V r t y 0/chartD y' if j==(i+1)%4 else f'adj{(i-1)%4}_pureRightEval V r t 0 y/chartD y' if j==(i-1)%4 else '0' for j in range(4))+']')
s+='def rawPrice (V r t : ℝ) (i : Fin 4) (y : ℝ) : Fin 4 → ℝ :=\n  !['+','.join(fields)+'] i\n'
s+='''def canonicalBound (V r t : ℝ) (i : Fin 4) (u : ℝ) (j : Fin 4) (v : ℝ) :=
  rawPrice V r t i (chart u) j+rawPrice V r t j (chart v) i+
  rawError V r t i (chart u) j*inner2 u*Real.sin v+
  rawError V r t j (chart v) i*inner2 v*Real.sin u+
  2*(Real.sin u*Real.sin v)-(32/10)*(if i=j then Real.sin u*Real.sin v else 0)-
  (∑ k, gramFactor V r t i k*gramFactor V r t j k)*(Real.sin u*Real.sin v)+
  4*(inner2 u*inner2 v)
'''
for mode in ['same','adj']:
 kernel='sameKernel' if mode=='same' else 'adjacentKernel'
 j='i' if mode=='same' else '(i+1)'
 s+=f'theorem canonical_{mode}_upper {{V r t u v : ℝ}} (hh : Assumptions V r t) (i : Fin 4)\n    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)\n    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :\n    {kernel} V r t i u v ≤ canonicalBound V r t i u {j} v := by\n'
 s+='  obtain ⟨hU,hZ⟩ := parameter_weights hh\n  have hU0 : 0<a+V := by linarith only [hU.1]\n  have hZ0 : 0<b-V := by linarith only [hZ.1]\n  fin_cases i\n'
 for i in range(4):
  s+=f'  · have h := {mode}{i}_upper hh hU0 hZ0 hu0 hv0 hu hv\n'
  s+='    apply h.trans_eq\n'
  s+='    rw [canonicalBound,gram_factor hh]\n'
  if mode=='same':
   s+=f'    rw [same{i}_pure_symmetry,same{i}_err_symmetry]\n'
  defs=['rawPrice','rawError','gramQ','q00_eq','q11_eq','q22_eq','q33_eq','q01_eq','q12_eq','q23_eq','q03_eq']
  # Only the relevant finite evaluations survive; including all eight eval definitions remains small.
  for k in range(4):
   for fam in ['pureLeftEval','pureRightEval','leftEval','rightEval']:
    defs.append(f'{mode}{k}_{fam}')
  s+='    norm_num ['+','.join(defs)+',inner2,chart_sin,div_eq_mul_inv]\n    <;> ring\n'
s+='''theorem canonical_same_nonnegative {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    0 ≤ canonicalBound V r t i u i v :=
  (same_nonnegative hh i hu0 hv0 hu hv).trans (canonical_same_upper hh i hu0 hv0 hu hv)

theorem canonical_opposite_nonnegative {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4) :
    0 ≤ canonicalBound V r t i u (i+2) v := by
  rw [canonicalBound,gram_factor hh]
  have h := mul_nonneg (inner2_pos u) (inner2_pos v)
  fin_cases i <;> norm_num [rawPrice,rawError,gramQ,q02,q13] <;> nlinarith only [h]

theorem canonical_opposite_upper {V r t u v : ℝ} (hh : Assumptions V r t) (i : Fin 4)
    (hu0 : |u| ≤ Real.pi/4) (hv0 : |v| ≤ Real.pi/4)
    (hu : |u| ≤ 60/500000) (hv : |v| ≤ 60/500000) :
    oppositeKernel V r t i u v ≤ canonicalBound V r t i u (i+2) v :=
  (opposite_nonpositive hh i hu0 hv0 hu hv).trans (canonical_opposite_nonnegative hh i)
end
end Kuramoto.Near.Ultra.AngularData
'''
Path('lean/Kuramoto/Near/U1CanonicalMajorant.lean').write_text(s)
