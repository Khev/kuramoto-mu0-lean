from mid import *
def cut(U,T):
    L,R=T['kids']
    if 'h' in T:return (U,L),(U,R),None
    p=plane(T['p'])
    v,w=split(U,p)
    return (v,L),(w,R),p
def size(T):
    return sum(size(v) for v in T['kids']) if type(T)==dict else 1
def node(U,T):
    if type(T)!=dict:return '.endp'
    X,Y,p=cut(U,T)
    base=f'.height {T["h"]}' if p==None else f'.plane {pp(p)} {pts(X[0],False)} {pts(Y[0],False)}'
    return '('+base+'\n '+node(*X)+'\n '+node(*Y)+')'
def stage(key):
  emit(key)
  for id,(i,j,l,h,a,b,lines,U,T) in enumerate(sections(key)):
    if T is None:continue
    name=f'{key}R{id}'
    path=out/f'{name}.lean'
    s=path.read_text().replace('import Kuramoto.Near.Middle','import Kuramoto.Near.Pieces').replace('Root.verify','Root.fast').replace('via_root','via_fast')
    if not lines:s=re.sub(r'  simp only \[ts,List.mem_cons,List.not_mem_nil,or_false\]\n  simp\n','  simp [ts]\n',s)
    if size(T)>105 and key not in heavykeys:
        imports=[];decls=[];total=0
        def part(U,T,ps):
            nonlocal total
            n=total;total+=1
            pat=f'Split.fast ({ps}) {pts(U,False)} part{n} = true'
            if size(T)<=105:
                m=f'{name}P{n}'
                z=f'def part{n} : Split := '+node(U,T)+f'\ntheorem ok{n} : {pat} := by decide +kernel\n'
                if size(T)<16:decls.append(z)
                else:
                    imports.append(f'import Kuramoto.Near.{m}\n')
                    (out/f'{m}.lean').write_text('import Kuramoto.Near.Pieces\n'+pre+f'namespace {name}\n'+z+f'end {name}\n'+post)
            else:
                X,Y,p=cut(U,T)
                if p==None:
                    a1=part(*X,ps);b1=part(*Y,ps)
                    nd=f'.height {T["h"]} part{a1} part{b1}'
                    pf=f'fastHeight ok{a1} ok{b1}'
                else:
                    a1=part(*X,f'{pp(p)}::{ps}');b1=part(*Y,f'rev {pp(p)}::{ps}')
                    nd=f'.plane {pp(p)} {pts(X[0],False)} {pts(Y[0],False)} part{a1} part{b1}'
                    pf=f'by\n  apply fastPlane\n  · decide +kernel\n  · decide +kernel\n  · exact ok{a1}\n  · exact ok{b1}'
                decls.append(f'def part{n} : Split := {nd}\ntheorem ok{n} : {pat} := {pf}\n')
            return n
        part(U,T,f'planes {j} {num(a,100000)} {num(b,100000)} []')
        s=''.join(imports)+s[:s.index('def T :')]+'\n'.join(decls)+'def T : Split := part0\n'+s[s.index('theorem valid'):]
        s=s.replace('vs,T⟩ = true := by decide +kernel','vs,T⟩ = true := by\n  apply fastRoot\n  · decide +kernel\n  · exact ok0')
        print('CERTIFIED',name,len(imports),'pieces',total)
    path.write_text(s)
if __name__=='__main__':
 for k in sys.argv[1:]:stage(k)
