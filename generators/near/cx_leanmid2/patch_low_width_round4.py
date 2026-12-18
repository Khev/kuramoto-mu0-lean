"""Low-interface M6 scalar width proposal from exact integer bounds."""
def adapt_low_width(s):
 s=s.replace('import sys,json,time,subprocess,os','import sys,json,time,subprocess,os\nimport scalar_pack_cache_round4 as pc')
 s=s.replace('    ts=[]\n', '    ts=[];termobjs=[]\n')
 needle="     ts.append('⟨'+f'{d[\"ref\"]}.p{pi}"
 a=s.index(needle)
 s=s[:a]+'''     coeff=lambda p:[int((p[r]*10**24+Q(1,2)).floor()) for r in range(5)]
     termobjs.append(([coeff(pp.row[2][r]) for r in perm],coeff(pp.row[4]),int(wt*d['weight']),int(l*den),int(h*den)))
'''+s[a:]
 s=s.replace("e=1-2*(ch%2);label=e*(ch//2)%4;s+=", "e=1-2*(ch%2);label=e*(ch//2)%4;rowobjs=[];s+=")
 s=s.replace('    pl,qc=extras(row,j,H)\n', '    pl,qc=extras(row,j,H)\n    rowobjs.append((termobjs,ids_for(row),pl,qc))\n')
 needle="   s+=f'theorem checked{ch} : LowScalar.checkAll 1600"
 a=s.index(needle)
 s=s[:a]+'''   boundpacks=[];o,pp0,qq=pc.chart(0,zd,int(a*zd),int(b*zd));aa=(pc.common(0)*pc.K(den)).fourth()*pc.K(10**24)
   for ts,ii,pl,qc in rowobjs:
    base=pc.rowcache(0,den,zd,int(a*zd),int(b*zd),label,e,ts,ii,0)
    boundpacks.append([p+aa*(o*pc.K(pl[d])+qq*pc.K(qc[d])) for d,p in enumerate(base)])
   mag=lambda ps,ee,k:sum(p.mag*abs(int(M[d,2*k+ee])) for d,p in enumerate(ps))
   maxbound=max(mag(boundpacks[i],ee,k)+mag(boundpacks[k],ee,i)+4096 for i in range(n) for k in range(i,n) for ee in range(2))
   wbits=int(maxbound).bit_length()+1
'''+s[a:]
 s=s.replace('LowScalar.checkAll 1600 source{ch}', 'LowScalar.checkAll {wbits} source{ch}')
 # Monotonicity keeps the actual upper width explicit.
 s=s.replace("    have hw := O.sheets.width_nonneg\\n    change O.sheets.width*10000≤{hi} at hh\\n    nlinarith only [hh,hw]", "    apply pow_le_pow_left₀ O.sheets.width_nonneg\\n    change O.sheets.width*10000≤{hi} at hh\\n    norm_num\\n    linarith only [hh]")
 s=s.replace(':= by intro c; fin_cases c\\n',':= by\\n    intro c; fin_cases c\\n')
 return s
