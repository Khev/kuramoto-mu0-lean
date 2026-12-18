from mid import *
def emitjoin():
    keys=[k for k in alternate if k!='W5']
    s=''.join('import Kuramoto.Near.Pack'+key+'\n' for key in keys)+pre
    s+='open Mu0\nstructure Tasks : Prop where\n'
    s+=''.join(f'  {k} : Pack{k}.Residual\n' for k in keys)
    s+='\ntheorem scalar_tasks (d : Tasks) : Remaining := by\n  constructor\n'
    for k in keys:
        for i,(j,*_) in enumerate(getrows(k)):
            if j:s+=f'  · exact Pack{k}.reduce{i}_{j} d.{k}\n'
            else:
                s+=f'  · intro j hj\n    rcases hj with rfl|rfl\n    · exact Pack{k}.reduce{i}_1 d.{k}\n    · exact Pack{k}.reduce{i}_2 d.{k}\n'
    s+='\ntheorem assemble (d : Tasks) : MiddleExclusion :=\n  middle_assembly Bounds.width (scalar_tasks d)\n'
    (out/'MiddleJoin.lean').write_text(s+post)
if __name__=='__main__':emitjoin()
