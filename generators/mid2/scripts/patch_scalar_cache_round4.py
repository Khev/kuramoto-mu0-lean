"""Template adaptation, retaining actual source rows and existing interfaces."""
def adapt(base):
 base=base.replace("import sys,json,time", "import sys,json,time\nimport scalar_pack_cache_round4 as pc")
 base=base.replace("st='import Kuramoto.Middle.M6Edge23.Proxies", "st='import Kuramoto.Middle.CachedTiltedScalar\\nimport Kuramoto.Middle.M6Edge23.Proxies")
 # Namespace replacement is performed by caller after this adaptation.
 base=base.replace("   e=1-2*(ch%2);label=e*(ch//2)%4\n   st+=", "   e=1-2*(ch%2);label=e*(ch//2)%4; rowobjs=[]\n   st+=")
 base=base.replace("    terms=[];rr=", "    termobjs=[];terms=[];rr=")
 needle="     terms.append('⟨'+f'{name}"
 i=base.index(needle)
 base=base[:i]+'''     if hasattr(d,'Z'):
      qa,qd=proxy(k,perm[label],sg*e,ii);qa=[S*z for z in qa];qd=S*qd
     else:
      pr=rawpatch(f,ii,sg*e,perm[label]);qa=pr.row[2];qd=pr.row[4]
     coeff=lambda p: [int((p[r]*10**24+Q(1,2)).floor()) for r in range(5)]
     termobjs.append(([coeff(qa[r]) for r in perm],coeff(qd),int(weight),int(l*den),int(h*den)))
'''+base[i:]
 base=base.replace("    assert fee.denominator==1", "    rowobjs.append((termobjs,list(map(int,rr)),int(fee)))\n    assert fee.denominator==1")
 a=base.index("   st+=f'theorem checked{ch} : TiltedScalar.checkAll")
 b=base.index("   st+=f'theorem fee{ch}",a)
 base=base[:a]+'''   wbits=1600
   packs=[pc.rowcache(wbits,den,zd,int(a*zd),int(b*zd),label,e,*obj) for obj in rowobjs]
   mm=lambda ee,i:[int(M[d,2*i+ee]) for d in range(7)]
   strict=pc.common(wbits);strict=((strict.sq()*strict).fourth())
   assert all(pc.accept(wbits,pc.dot(packs[i],mm(ee,jj))+pc.dot(packs[jj],mm(ee,i))-strict) for i in range(len(V)) for jj in range(i,len(V)) for ee in range(2)),('cached scalar proposal failed',ci,ki,ch)
   for ri,pack in enumerate(packs):
    st+=f'def cache{ch}_{ri} : Fin 7 → Pack := '+vec([p.lean() for p in pack])+'\\n'
    st+=f'theorem cached{ch}_{ri} : CachedTiltedScalar.checkCache {wbits} source{ch} row{ch}_{ri} cache{ch}_{ri}=true := by decide +kernel\\n'
   st+=f'def caches{ch} : Fin {len(V)} → Fin 7 → Pack := '+vec([f'cache{ch}_{i}' for i in range(len(V))])+'\\n'
   st+=f'theorem cached{ch} : ∀ i,CachedTiltedScalar.checkCache {wbits} source{ch} (rows{ch} i) (caches{ch} i)=true := by\\n    intro i; fin_cases i\\n'+''.join(f'    · exact cached{ch}_{i}\\n' for i in range(len(V)))
   st+=f'theorem checked{ch} : CachedTiltedScalar.checkAll {wbits} caches{ch} moments=true := by decide +kernel\\n'
   st+=f'theorem positive{ch} : ∀ i j e, ∀ u ∈ UnitI, 0<(rows{ch} i).value source{ch} (moments e j) u+(rows{ch} j).value source{ch} (moments e i) u :=\\n  CachedTiltedScalar.checkAll_sound source{ch} rows{ch} caches{ch} moments (by decide) (by decide) cached{ch} checked{ch}\\n'
'''+base[b:]
 return base
