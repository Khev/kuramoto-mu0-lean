from m1_scalar import *
def emit(f):
 s=f'import Kuramoto.Near.M1Signs{f}\nimport Kuramoto.Near.M1Schema\n'+head+'open Kuramoto.Near.Poly\n'
 s+=f'theorem derivatives{f} : Derivatives (packet {f}) := by\n  intro d t ht\n  fin_cases d\n'
 for d in range(15):
  p=P([8])-(C[d][f][1]-C[d][f][2]);tr=cert(p)
  s+=f'  · exact deriv_sound (ts:={tr}) (by decide +kernel) ht\n'
 for r,row in enumerate(D['rows']):
  lo,hi=[qr(Q(ep,10000)**2) for ep in (row['lo'],row['hi'])]
  s+=f'theorem rowBound{f}_{r} {{z t : ℝ}} (hz : z ∈ Set.Icc (({lo}:ℚ):ℝ) (({hi}:ℚ):ℝ)) (ht : t ∈ UnitI) : Polar (packet {f}) card{r} z t := by\n  intro i j\n  fin_cases i <;> fin_cases j\n'
  for i,j in product(range(4),repeat=2):
   u,v=max(i,j),min(i,j)
   special=row['tile'][i]==row['tile'][j]=='O' and row['lo']==0
   k=Q(row['k'][u*(u+1)//2+v],10000)
   if special:
    s+=f'  · change Exceptional (packet {f}) card{r} ⟨{i},by decide⟩ ⟨{j},by decide⟩ z t\n'
    s+='    apply exceptional_interpolate '
   else:
    s+=f'  · change Normal (packet {f}) card{r} ⟨{i},by decide⟩ ⟨{j},by decide⟩ z (Card.mult card{r} ⟨{i},by decide⟩ ⟨{j},by decide⟩) t\n'
    s+=f'    rw [show Card.mult card{r} ⟨{i},by decide⟩ ⟨{j},by decide⟩ = ({qr(k)}:ℚ) by decide +kernel]\n'
    s+='    apply normal_interpolate '
   proofs=[]
   for ep in (row['lo'],row['hi']):
    pr=f'scalar{f}_{r}_{ep}_{u}_{v}'
    if special:pr=f'(exceptional_sound (by norm_num [Card.pt,card{r},Point.atVec]) (by norm_num [Card.pt,card{r},Point.atVec]) (by norm_num) derivatives{f} {pr} ht)'
    else:pr=f'(normal_{"full" if k else "zero"} {pr} ht)'
    if i<j:pr+=' .swap' if False else '.swap'
    proofs.append(pr)
   s+=' '.join(proofs)+' hz\n'
 s+=f'theorem good{f} : Good (packet {f}) := by\n  refine ⟨derivatives{f},?_⟩\n  intro c hc z hz t ht\n  simp only [cards,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hc\n  rcases hc with '+ '|'.join(['rfl']*13)+'\n'
 for r,row in enumerate(D['rows']):
  s+=f'  · exact rowBound{f}_{r} (by norm_num [lower,upper,card{r}] at hz ⊢; exact hz) ht\n'
 (out/f'M1Valid{f}.lean').write_text(s+end)
if __name__=='__main__':
 for f in map(int,sys.argv[1:]):emit(f)
