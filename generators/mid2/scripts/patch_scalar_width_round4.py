"""Choose guarded radix widths from exact source/moment bounds (untrusted)."""
def adapt_width(base):
 from patch_scalar_cache_round4 import adapt
 base=adapt(base)
 base=base.replace('import Kuramoto.Middle.CachedTiltedScalar\\n','')
 a=base.index('   wbits=1600\n')
 b=base.index("   st+=f'theorem fee{ch}",a)
 base=base[:a]+'''   boundpacks=[pc.rowcache(0,den,zd,int(a*zd),int(b*zd),label,e,*obj) for obj in rowobjs]
   mag=lambda ps,ee,i: sum(p.mag*abs(int(M[d,2*i+ee])) for d,p in enumerate(ps))
   maxbound=max(mag(boundpacks[i],ee,jj)+mag(boundpacks[jj],ee,i)+4096 for i in range(len(V)) for jj in range(i,len(V)) for ee in range(2))
   wbits=int(maxbound).bit_length()+1
   active_widths.append(wbits)
   st+=f'theorem checked{ch} : TiltedScalar.checkAll {wbits} source{ch} rows{ch} moments=true := by decide +kernel\\n'
   st+=f'theorem positive{ch} : ∀ i j e, ∀ u ∈ UnitI, 0<(rows{ch} i).value source{ch} (moments e j) u+(rows{ch} j).value source{ch} (moments e i) u :=\\n  TiltedScalar.checkAll_sound source{ch} rows{ch} moments (by decide) (by decide) checked{ch}\\n'
'''+base[b:]
 base=base.replace(" M=moments(V,L,H,j);parts=[]", " M=moments(V,L,H,j);parts=[];active_widths=[]")
 base=base.replace('stats.append(dict(cell=ci,vertices=', 'stats.append(dict(min_radix_bits=min(active_widths),max_radix_bits=max(active_widths),cell=ci,vertices=')
 return base
