"""CERTIFIED proposed finite-model objective bound; no physical model assumed."""
from pathlib import Path
import json,pickle,hashlib,sys
from fractions import Fraction as Q
from physical_recipe_export import rat
H=Path(__file__).resolve().parent;ID=sys.argv[1] if len(sys.argv)>1 else 'CP11S00';D=pickle.loads((H/'results'/ID/'prepared.pkl').read_bytes());C,K,E=D['expected'],D['objective_scale'],D['E'];upper=Q(D['projection']['cap_out']);obj='['+','.join('('+rat(Q(c))+','+str(i)+')' for c,i in D['objective'])+']';NS='HighFar.Caps.'+ID
B=f'''import {NS}.Semantic
import LeanFar.PhysicalCaps

namespace {NS}.Semantic
open LeanFar LeanBench LeanBench.Sound

def objective : QLin := {obj}

theorem affineIdentity (v : Nat → ℝ) : ev v {NS}.JoinL =
    ({C}:ℝ)*v 2-({K}:ℝ)*qev v objective := by
  rw [{NS}.exactObjective]
  norm_num [objective,qev,ev_cons,ev_nil]
  <;> ring

theorem objective_bound_of_feasible (v : Nat → ℝ)
    (hf : Feasible packet.finiteModel.toModel v) : qev v objective ≤ ({C}:ℝ)/({K}:ℝ) := by
  have hn := packet.expression_nonneg v hf ({E}:Int) (by norm_num) scalarWeights
  norm_num only [Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat] at hn
  rw [← packetIdentity,affineIdentity,hf.one] at hn
  have hk : (0:ℝ) < ({K}:ℝ) := by norm_num
  apply (le_div_iff₀ hk).mpr
  nlinarith only [hn]

theorem rounded_bound_of_feasible (v : Nat → ℝ)
    (hf : Feasible packet.finiteModel.toModel v) : qev v objective ≤ ({upper.numerator}/{upper.denominator}:ℝ) := by
  apply (objective_bound_of_feasible v hf).trans
  norm_num

#print axioms affineIdentity
#print axioms rounded_bound_of_feasible
end {NS}.Semantic
''';p=H/'lean'/NS.replace('.','/')/'ObjectiveBound.lean';p.write_text(B);m=H/'results'/ID/'objective-manifest.json';M=dict(label='CERTIFIED',modules=[dict(module=NS+'.ObjectiveBound',imports=[NS+'.Semantic','LeanFar.PhysicalCaps'],sha256=hashlib.sha256(B.encode()).hexdigest(),bytes=len(B.encode()),kind='finite-objective-bound')]);m.write_text(json.dumps(M,indent=2)+'\n');print('CERTIFIED proposed objective bound',ID,upper)
