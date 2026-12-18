"""Untrusted source refactoring of existing kernel-checked family proofs.
Generalize one Fourier anchor to an arbitrary complex state constant.
Lean, not this script, checks every resulting theorem.
"""
from pathlib import Path
import farpaths
src=(farpaths.CODE.parent/'data/Families.lean').read_text()
parts=[]
# Extract complete independent family sections, leaving the inherited auxiliary NB lemmas intact.
a=src.index('noncomputable def Hdeg');b=src.index('/--',a+1)
# The next section begins at HB, whose documentation starts just before its definition.
b=src.index('noncomputable def HB');begin_hb=src.rfind('/--',a,b)
parts.append(src[a:begin_hb])
a=b;b=src.index('/-! ### Hessian Grams',a);parts.append(src[a:b])
a=src.index('noncomputable def Hhess');b=src.index('/-! ### Torque',a);parts.append(src[a:b])
s='\n'.join(parts)
s=s.replace('Hdeg','markedDegree').replace('psd_deg','markedDegree_psd').replace('Hhess','markedHessian').replace('psd_hess','markedHessian_psd').replace('HB','markedCapacity').replace('psd_markedCapacity','markedCapacity_psd')
s=s.replace('ℤ × ℤ × ℤ','ℤ × ℤ × ℂ').replace('ℤ × ℤ','ℤ × ℂ')
# Correct the triple types after the broad pair replacement.
s=s.replace('ℤ × ℂ × ℂ','ℤ × ℤ × ℂ')
for old,new in [('s.rho (-f.2.2)','conj f.2.2'),('s.rho g.2.2','g.2.2'),('s.rho f.2.2','f.2.2'),('s.rho (-f.2)','conj f.2'),('s.rho g.2','g.2'),('s.rho f.2','f.2'),('s.rho (-r)','conj r'),('s.rho r','r'),('s.rho t','t')]:s=s.replace(old,new)
s=s.replace(', conj_rho', '').replace('conj_rho, ', '')
s=s.replace('s.markedDegree mu','markedDegree s mu').replace('s.markedHessian','(markedHessian s)').replace('s.markedCapacity','markedCapacity s')
s=s.replace('simp [markedDegree, N, rho]','simp [markedDegree, Far.St.N, Far.St.rho]')
# Remaining unqualified base names are supplied by opening the original namespaces.
header='''import LeanFar.Rows

/-! PROVED after compilation: degree/Hessian/capacity kernels with arbitrary complex
anchor constants, including products and normalized marks. No frequency restrictions. -/
open Finset ComplexConjugate
namespace Kuramoto.Mu0.LeanFar
open Kuramoto.Far Kuramoto.Far.St
variable {V : Type} [Fintype V] (s : Far.St V)
'''
Path('lean/LeanFar/Marked.lean').write_text(header+s+'''
#print axioms markedDegree_psd
#print axioms markedCapacity_psd
#print axioms markedHessian_psd
end Kuramoto.Mu0.LeanFar
''')
