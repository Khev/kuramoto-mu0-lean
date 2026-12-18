"""CERTIFIED untrusted typed physical affine projection proposal."""
from pathlib import Path
import json,hashlib,sys
from fractions import Fraction as Q
from low_projection_inputs import load,H
from physical_recipe_export import rat,integer
ID=sys.argv[1];z,leaf,raw,D=load(ID);NS='LeanFar.Frozen.'+ID;N='Kuramoto.Mu0.LeanFar.Frozen.'+ID;A=z['arithmetic'];C,K,E=D['expected'],D['objective_scale'],D['E'];i=D['objective_raw']+3;k=leaf['k'];cap=Q(leaf['cap_out'])
B=f'''import {NS}.PhysicalLift
import {A}.ObjectiveBound
import LeanFar.PhysicalCaps

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace {N}
open _root_.LeanFar LeanBench LeanBench.Sound

def objectiveRaw : QLin := [(1,{i})]
def objectiveReader : ReadRow := ⟨objectiveRaw,[(.vertex [{integer(-k)},{integer(k)}],{i})]⟩

noncomputable def projection : DualProjection box where
  harmonic := {integer(k)}
  upper := {rat(cap)}
  packet := {A}.Semantic.packet
  lift := compiled.lift
  objectiveRaw := objectiveRaw
  objective := {A}.Semantic.objective
  objectiveBinding := by
    change FormBinding (coordinates.bindings.map Prod.fst) objectiveRaw (formInvariant {integer(k)})
    rw [rawTable_eq]
    exact objectiveReader.binding rawTable (formInvariant {integer(k)}) (by decide +kernel)
  objectiveCoefficients := by
    change checkQEq {A}.Semantic.objective (substitute (forwardTable coordinates.bindings) objectiveRaw) = true
    rw [transport_eq_cache]
    decide +kernel
  C := {C}
  K := {K}
  E := {E}
  positiveK := by decide +kernel
  nonnegativeE := by decide +kernel
  rounding := by decide +kernel
  weights := {A}.Semantic.scalarWeights
  identity := by
    intro v
    norm_num only [Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat]
    calc
      ev v [({C},2)] - ({K}:ℝ)*qev v {A}.Semantic.objective = ev v {A}.JoinL := by
        rw [{A}.Semantic.affineIdentity]
        norm_num only [ev_cons,ev_nil,Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat,add_zero]
      _ = _ := {A}.Semantic.packetIdentity v

#print axioms projection
end {N}
''';p=H/'lean'/NS.replace('.','/')/'DualProjection.lean';p.write_text(B);M=dict(label='CERTIFIED',scope='typed projection proposal; not accepted until kernel build/replay',modules=[dict(module=NS+'.DualProjection',imports=[NS+'.PhysicalLift',A+'.ObjectiveBound','LeanFar.PhysicalCaps'],sha256=hashlib.sha256(B.encode()).hexdigest(),bytes=len(B.encode()),kind='physical-projection')]);(H/'results'/ID/'dual-projection-manifest.json').write_text(json.dumps(M,indent=2)+'\n');print('CERTIFIED projection proposal',ID)
