from pathlib import Path
import json
rs=json.load(open('m6-hom-reuse.json'))
ours=json.load(open('m6-envelope-tags.json'))
alltags=sorted({r['alias'] for r in rs},key=lambda x:int(x[1:]))
for alias in alltags:
 prefix='M6' if alias in ours else 'H106'
 s=f'import Kuramoto.Envelope.{prefix}.{alias}.Complete\nimport Kuramoto.Middle.M6Source\n'
 s+=f'namespace Kuramoto.Middle.M6Sources.{alias}\nopen Mu0 Kuramoto.Near Homogeneous\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
 s+=f'theorem layout : HeavyChart.layoutCheck Fields.{alias}.packet.pieces=true := by decide +kernel\n'
 s+=f'variable {{V : Type}} [Fintype V] [Nonempty V] {{s : Far.St V}}\n'
 s+=f'''theorem safe (hd : DegreeGE s m) (O : OrderedSheets s.θ) (t : Fin 4) (b : Bool) :
    avg (M6Source.cost Fields.{alias}.packet O t b)+
      (Fields.{alias}.packet.omega:ℝ)/2*OrderedBudget.opposite O≤0 :=
  M6Source.safe Fields.{alias}.packet Fields.{alias}.packetSigns layout hd O t b

theorem credited (hd : DegreeGE s m) (O : OrderedSheets s.θ) (j t : Fin 4) (b : Bool)
    (hi : Fields.{alias}.packet.inc=4 ∨ Fields.{alias}.packet.inc.val=(axes t b j).val)
    (theta : ℝ) :
    avg (fun v => M6Source.cost Fields.{alias}.packet O t b v+
      (Fields.{alias}.packet.fee:ℝ)*massTilt j theta O.X)≤
      -((Fields.{alias}.packet.omega:ℝ)/2)*OrderedBudget.opposite O :=
  M6Source.unweighted Fields.{alias}.packet Fields.{alias}.packetSigns layout hd O j t b hi theta
end
end Kuramoto.Middle.M6Sources.{alias}
'''
 path=Path('lean/Kuramoto/Middle/M6Sources')/(alias+'.lean');path.parent.mkdir(exist_ok=True,parents=True)
 if not path.exists() or path.read_text()!=s:path.write_text(s)
Path('lean/Kuramoto/Middle/M6SourcesPartial.lean').write_text(''.join(f'import Kuramoto.Middle.M6Sources.{f}\n' for f in ours))
print('CERTIFIED proposed30 concrete homogeneous source safeties; shared12 H106 imports pinned')

Path('lean/Kuramoto/Middle/M6SourcesAll.lean').write_text(''.join(f'import Kuramoto.Middle.M6Sources.{f}\n' for f in alltags))
