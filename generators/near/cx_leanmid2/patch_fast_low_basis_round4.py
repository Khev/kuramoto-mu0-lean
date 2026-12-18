"""Proposal-only formatter; the actual source rows and target inequalities stay fixed."""
def adapt_fast_basis(s):
    needle="   s+=f'theorem checked{ch} : LowScalar.checkAll {wbits}"
    a=s.index(needle)
    b=s.index("   s+=f'theorem fee{ch}",a)
    s=s[:a]+'''   co,cp,cq=pc.chart(wbits,zd,int(a*zd),int(b*zd));ca=(pc.common(wbits)*pc.K(den)).fourth()*pc.K(10**24)
   caches=[]
   for ts,ii,pl,qc in rowobjs:
    base=pc.rowcache(wbits,den,zd,int(a*zd),int(b*zd),label,e,ts,ii,0)
    caches.append([v+ca*(co*pc.K(pl[d])+cq*pc.K(qc[d])) for d,v in enumerate(base)])
   tau=(pc.common(wbits).sq()*pc.common(wbits)).fourth()
   mm=lambda ee,ii:[int(M[d,2*ii+ee]) for d in range(7)]
   assert all(pc.accept(wbits,pc.dot(caches[ii],mm(ee,kk))+pc.dot(caches[kk],mm(ee,ii))-tau) for ii in range(n) for kk in range(ii,n) for ee in range(2)),('cached positive proposal failed',idx,ki,ch)
   lit=lambda p:'⟨('+('Int.ofNat '+str(p.z) if p.z>=0 else 'Int.negSucc '+str(-p.z-1))+'),'+str(p.mag)+'⟩'
   s+=f'def caches{ch} : Fin box.vs.length → Fin 7 → Pack := '+vec([vec([lit(p) for p in ps]) for ps in caches])+'\\n'
   s+=f'theorem linked{ch} : ∀ i,FastLowBasis.checkCache {wbits} source{ch} (rows{ch} i) (caches{ch} i)=true := by decide +kernel\\n'
   s+=f'theorem checked{ch} : CachedLowScalar.checkAll {wbits} caches{ch} moments=true := by decide +kernel\\n'
   s+=f'theorem positive{ch} : ∀ i k e,∀ u∈UnitI,0<(rows{ch} i).value source{ch} (moments e k) u+(rows{ch} k).value source{ch} (moments e i) u := CachedLowScalar.checkAll_sound source{ch} rows{ch} caches{ch} moments (by decide +kernel) (by decide +kernel) (by intro i; rw [← FastLowBasis.checkCache_eq]; exact linked{ch} i) checked{ch}\\n'
'''+s[b:]
    # Only scalar modules need the new helper. Existing layout/public interfaces are untouched.
    needle="  s=f'import Kuramoto.Middle."
    a=s.index(needle,s.index('def emit(idx):'))
    # This is the scalar header preceding source0; its text is one Python source line.
    e=s.index('\n',a)
    line=s[a:e]
    assert 'Moments' in line,line
    s=s[:a]+line.replace("s=f'import ","s=f'import Kuramoto.Middle.FastLowBasis\\nimport ",1)+s[e:]
    return s
