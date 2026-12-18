"""Untrusted exact polynomial reconstruction emitter; Lean checks every identity."""
from pathlib import Path
import re

src = Path('lean/Kuramoto/Near/U1AngularData.lean').read_text()
defs = dict(re.findall(r'^def (\w+) \(V r t : ℝ\) := (.+)$',src,re.M))
aliases = [k for k in defs if re.fullmatch(r'(B|kap|k3|b3|u|L)\d+',k)]
stops = set()
for k in aliases:
    stops.update(re.findall(r'\bn\d+\b',defs[k]))

def deps(names):
    seen=set()
    def rec(k):
        if k in seen or k in stops:return
        seen.add(k)
        for d in re.findall(r'\bn\d+\b',defs[k]):rec(d)
    for k in names:rec(k)
    return sorted(seen,key=lambda k:(not k.startswith('n'),int(k[1:]) if re.fullmatch('n[0-9]+',k) else k),reverse=True)

s='''import Kuramoto.Near.U1InnerSame
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def shearGram (V r t : ℝ) (i j : Fin 4) :=
  ![![L00 V r t,L01 V r t,L02 V r t,L03 V r t],
    ![L10 V r t,L11 V r t,L12 V r t,L13 V r t],
    ![L20 V r t,L21 V r t,L22 V r t,L23 V r t],
    ![L30 V r t,L31 V r t,L32 V r t,L33 V r t]] i j

def sineNumerator (y z : ℝ) := z*chartC y-y*chartC z
def cosineNumerator (y z : ℝ) := chartC y*chartC z+y*z
def sameNumerator (V r t : ℝ) (i : Fin 4) (y z : ℝ) :=
  (beta V r t i y+beta V r t i z)*chartD y*chartD z+
  (torque V r t i y-torque V r t i z)*sineNumerator y z+
  shear V r t i*(y-z)^2*cosineNumerator y z

def crossShear (i j k : Fin 4) :=
  2*((E i 0-E j 0)*L k 0+(E i 1-E j 1)*L k 1)
def adjacentNumerator (V r t : ℝ) (i : Fin 4) (y z : ℝ) :=
  (beta V r t i y+beta V r t (i+1) z)*chartD y*chartD z+
  (torque V r t i y-torque V r t (i+1) z)*cosineNumerator y z-
  (1+crossShear i (i+1) i*y-crossShear i (i+1) (i+1)*z+
    shear V r t i*y^2+shear V r t (i+1)*z^2-
    2*shearGram V r t i (i+1)*y*z)*sineNumerator y z
'''
for mode in ['same','adj']:
    for i in range(4):
        cs=[(k,*map(int,k.split('_')[1:])) for k in defs if re.fullmatch(f'{mode}{i}_\d_\d',k)]
        expr='+'.join(f'{k} V r t*y^{e}*z^{j}' for k,e,j in cs) or '0'
        s+=f'\ndef {mode}Poly{i} (V r t y z : ℝ) := {expr}\n'
        s+=f'lemma {mode}Poly{i}_eq (V r t y z : ℝ) : {mode}Poly{i} V r t y z = '+('sameNumerator' if mode=='same' else 'adjacentNumerator')+f' V r t {i} y z := by\n'
        names=deps([k for k,_,_ in cs])
        s+='  norm_num only ['+','.join([f'{mode}Poly{i}',('sameNumerator' if mode=='same' else 'adjacentNumerator'),'beta','torque','sineNumerator','cosineNumerator','chartD','chartC','B','kap','k3','b3','u','shear','shearGram','crossShear','E','L']+aliases+['Fin.reduceFinMk','Fin.isValue','Fin.reduceAdd','Matrix.cons_val_zero','Matrix.cons_val_one','Matrix.cons_val_two','Matrix.cons_val_three','Matrix.cons_val_succ','Matrix.vecHead','Matrix.vecTail']+names)+']\n'
        s+='  norm_num\n  ring\n'
for mode in ['same','adj']:
    s+=f'\ndef {mode}Poly (V r t : ℝ) (i : Fin 4) (y z : ℝ) := !['+','.join(f'{mode}Poly{i} V r t y z' for i in range(4))+'] i\n'
    s+=f'lemma {mode}Poly_eq (V r t : ℝ) (i : Fin 4) (y z : ℝ) : {mode}Poly V r t i y z = '+('sameNumerator' if mode=='same' else 'adjacentNumerator')+' V r t i y z := by\n  fin_cases i\n'
    for i in range(4):s+=f'  · simpa only [{mode}Poly,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk] using {mode}Poly{i}_eq V r t y z\n'
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1KernelData.lean').write_text(s)
