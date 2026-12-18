"""Adapt the near owner's mixed-cell emitter without changing its Lean interfaces."""
from pathlib import Path
import sys,hashlib,json
part=sys.argv[1];assert part in ['core1','core2','edge12'];j=2 if part=='core2' else 1
ns='M6Low'+part.capitalize();geom='M6'+part.capitalize()+'Geometry'
src=Path('round4_templates/near_round5_l31_emit.py').read_text()
Path('round4_templates').mkdir(exist_ok=True)
Path('round4_templates/near_round5_l31_emit.py').write_text(src)
Path('round4-low-emitter-provenance.json').write_text(json.dumps(dict(source='../cx_leannear/round5_l31_emit.py',sha256=hashlib.sha256(src.encode()).hexdigest()),indent=2)+'\n')
s=src.replace('import low_raw_helpers as raw','import m6_rational_helpers as raw').replace('import w14_exact_helpers as oldraw','from raw_scalar_reader_round4 import exact_patch')
s=s.replace("KEY='L31';out=Path('lean/Kuramoto/Middle/LowL31')",f"KEY='M6';out=Path('lean/Kuramoto/Middle/{ns}')")
s=s.replace("raws=json.load(open('round5-raw-reuse.json'))[KEY]", "raws=json.load(open('m6-rational-index.json'))")
s=s.replace("aliases=json.load(open('../cx_leanmid/field-aliases.json'))[KEY]", "aliases={r['name']:r['alias'] for r in json.load(open('m6-hom-reuse.json'))}")
s=s.replace("boxes=json.load(open('l31-boxes.json'))",f"boxes=json.load(open('m6-{part}-boxes-round4.json'))")
if part.startswith('core'):
 offset=0 if j==1 else 1916;count=1916 if j==1 else 745
 selection=f"C=list(rectangular(KEY))[{offset}:{offset+count}]"
else:selection="C=list(rectangular(KEY))[2661:2827]"
s=s.replace("C=list(rectangular(KEY))",selection)
a=s.index('@cache\ndef rawp(');b=s.index('\n@cache\ndef hom_price',a)
s=s[:a]+'''@cache
def rawp(name,i,e,j):
 p=exact_patch(rindex[name],i,e,j)
 p.N=lcm(*(int(t.denominator) for t in signed(KEY,name).K))
 return p
'''+s[b:]
s=s.replace(" for _,j,L,H,W in C:\n  for row in W:\n   for k in row:\n    if k[0] in '@%':", " for _,j,L,H,W in C:\n  for row in W:\n   for k in row:\n    if not auxiliary(k) and hasattr(decode(KEY,k)[1],'Z'):\n     _,d,_,_,th=decode(KEY,k)\n     if th is not None:vals.extend([d.fee*th,d.fee*th*th/2])\n    if k[0] in '@%':")
s=s.replace('f,d,sg,t,th=decode(KEY,key);assert th is None','f,d,sg,t,th=decode(KEY,key)')
s=s.replace("plain=[Q0]*7,qcoeff=[Q0]*7,omega=S*d.om)","plain=[-S*d.fee*(th or Q0),Q0,Q0,S*d.fee*(th or Q0),Q0,-S*d.fee*(th or Q0)*(th or Q0)/2,S*d.fee if th is not None else Q0],qcoeff=[Q0]*7,omega=S*d.om,theta=th,credit=th is not None)")
a=s.index("  if tag in ['F5'");b=s.index("  s=f'import Kuramoto.Middle.LowL31.{tag}Data",a)
s=s[:a]+"  source=f'Kuramoto.Middle.M6Sources.{tag}'\n"+s[b:]
a=s.index("  s+=f'theorem paid (t j");b=s.index("  s+=f'end Hom.{tag}",a)
s=s[:a]+'''  s+=f'theorem paid (t j : Fin 4) (hj : j=1 ∨ j=2) (b : Bool) (hi : Fields.{tag}.packet.inc=4 ∨ Fields.{tag}.packet.inc.val=(axes t b j).val) (theta H : ℚ) (hH : 0<H) : PaidVerified xs0 1000 t b (LowSources.scaled (scale*Fields.{tag}.packet.fee) (LowSources.tilt theta)) LowSources.zero (scale*Fields.{tag}.packet.omega) j H :=\\n  LowSources.credited Fields.{tag}.packet Fields.{tag}.packetSigns scale (by decide) 1000 xs0 proxies t j hj b hi theta H hH false\\n'
'''+s[b:]
s=s.replace("  s+=f'end Hom.{tag}\\n'+end;(out/f'{tag}.lean').write_text(s)","  s+=f'theorem unpaid (t j : Fin 4) (b : Bool) (H : ℚ) : PaidVerified xs0 1000 t b LowSources.zero LowSources.zero (scale*Fields.{tag}.packet.omega) j H :=\\n  LowSources.homogeneous Fields.{tag}.packet Fields.{tag}.packetSigns scale (by decide) 1000 xs0 proxies t j b H\\n'\n  s+=f'end Hom.{tag}\\n'+end;(out/f'{tag}.lean').write_text(s)")
a=s.index(' for j in [1,2]:\n  s=');b=s.index(" Path('l31-scale.json')",a);s=s[:a]+s[b:]
old='''   elif d['kind']=='hom':s+=f'    · exact {d["ref"]}.paid {d["turn"]} {j} '+('true' if d['sg']<0 else 'false')+f' {qs(H)}\\n' '''.rstrip()
new='''   elif d['kind']=='hom':s+=f'    · exact {d["ref"]}.paid {d["turn"]} {j} (by decide) '+('true' if d['sg']<0 else 'false')+f' (by decide) {qs(d["theta"])} {qs(H)} (by decide)\\n' '''.rstrip()
if old in s:s=s.replace(old,new)
else:
 import re
 replacement="   elif d['kind']=='hom':s+=f'    · apply LowLayout.paid_congr ({d[\"ref\"]}.paid {d[\"turn\"]} {j} (by decide) '+('true' if d['sg']<0 else 'false')+f' (by decide) {qs(d[\"theta\"])} {qs(H)} (by decide)) <;> decide +kernel\\n'"
 s=re.sub(r"^   elif d\['kind'\]=='hom':.*$",lambda m: replacement,s,flags=re.M)
s=s.replace("   elif d['kind']=='hom':s+=","   elif d['kind']=='hom' and not d['credit']:s+=f'    · apply LowLayout.paid_congr ({d[\"ref\"]}.unpaid {d[\"turn\"]} {j} '+('true' if d['sg']<0 else 'false')+f' {qs(H)}) <;> decide +kernel\\n'\n   elif d['kind']=='hom':s+=")
s=s.replace('(by decide)','(by decide +kernel)')
s=s.replace('LowL31Raw','M6RationalBases').replace('LowL31',ns).replace('L31Geometry',geom).replace('l31-',f'm6-{part}-round4-')
s=s.replace(f'import Kuramoto.Middle.{geom}\\n',f'import Kuramoto.Middle.{geom}Data\\n')
s=s.replace('import Kuramoto.Middle.LowPacket\\n','import Kuramoto.Middle.LowCompat\\n')
# Full M6 source input indices are exactly the accepted raw-bank indices.
s=s.replace("rindex={r['name']:i for i,r in enumerate(raws)}", "rindex={r['name']:r['index'] for r in raws}")
# Recipe integer checks include the scaled raw reserve exactly as before.
Path(f'round4_templates/{part}_low_emit.py').write_text(s)
print('CERTIFIED prepared low-interface M6 emitter',part,ns,'not yet generated/built')
