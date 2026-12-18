from pathlib import Path
out=Path('lean/Kuramoto/Near')
s=''.join(f'import Kuramoto.Near.M1Valid{i}\n' for i in range(42))+'import Kuramoto.Near.M1Graph\nnamespace Kuramoto.Near.Central.Certificate\nopen Mu0 RPoly\nnoncomputable section\nset_option maxHeartbeats 0\n'
s+='def packets (i : Fin 42) : Packet := packet i.val\n'
s+='theorem all_good (i : Fin 42) : Good (packets i) := by\n  fin_cases i\n'
for i in range(42):s+=f'  · exact good{i}\n'
s+='theorem strongTests (h : Fields packets) : StrongTests := strongTests_of_fields all_good h\nend\nend Kuramoto.Near.Central.Certificate\n'
(out/'M1Certified.lean').write_text(s)
s=''.join(f'import Kuramoto.Near.M1Raw{i}\n' for i in range(15))+'namespace Kuramoto.Near.Central.Certificate\nopen RPoly\nnoncomputable section\nset_option maxHeartbeats 0\n'
s+='def rawFields (d : Fin 15) (i : Fin 42) : ReducedField := !['+','.join('!['+','.join(f'raw{d}_{f}'for f in range(42))+']'for d in range(15))+'] d i\n'
for name,target,apply in [
 ('all_degree','0 ≤ (ev (packet i.val).radius t)^2*ev (rawFields d i).degree t','degree_sound'),
 ('all_shift','(∑ j : Fin 4, (ev ((rawFields d i).shift j) t)^2) ≤ (6/5)^2*(ev (packet i.val).radius t)^4','retained_sound')]:
 s+=f'theorem {name} (d : Fin 15) (i : Fin 42) {{t : ℝ}} (ht : t ∈ UnitI) : {target} := by\n  fin_cases d <;> fin_cases i\n'
 for d in range(15):
  for f in range(42):s+=f'  · exact {apply} {"degree" if name=="all_degree" else "shift"}{d}_{f} ht\n'
s+='end\nend Kuramoto.Near.Central.Certificate\n'
(out/'M1RawAll.lean').write_text(s)
