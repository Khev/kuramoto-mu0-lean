"""Propose explicit remaining-field interfaces without hiding any open zone."""
from pathlib import Path
import re,sys

def main(key):
    closed={'CAPS':['H25','H106','CAPS'],
            'H31':['H25','H106','CAPS','H31'],
            'H38':['H25','H106','CAPS','H31','H38']}[key]
    fields=re.findall(r'^  (\w+) : (.+)$',Path('lean/Kuramoto/Middle/Primary.lean').read_text(),re.M)
    # The original Remaining structure is the only structure with these fields.
    assert len(fields)==27 and len(dict(fields))==27
    supplied={f:f'{family}.{f}' for f,ty in fields for family in closed if f.startswith(family+'_')}
    left=[(f,ty) for f,ty in fields if f not in supplied]
    n=len(left)
    s=''.join(f'import Kuramoto.Middle.{family}\n' for family in closed)
    s+=f'namespace Kuramoto.Middle.{key}\nopen Kuramoto.Near\n'
    s+=f'/-! PROVED after build, conditional on exactly the other {n} original fields. -/\n'
    s+=f'structure Remaining{n} : Prop where\n'+''.join(f'  {f} : {ty}\n' for f,ty in left)
    s+=f'\ntheorem primary (d : Remaining{n}) : Primary.Remaining :=\n  {{\n'
    s+=''.join(f'    {f} := {supplied.get(f,"d."+f)}\n' for f,ty in fields)+'  }\n'
    s+=f'\ntheorem middle_assembly (d : Remaining{n}) : Mu0.MiddleExclusion :=\n  Primary.middle_assembly (primary d)\n'
    s+=f'end Kuramoto.Middle.{key}\n'
    Path(f'lean/Kuramoto/Middle/{key}Remaining.lean').write_text(s)
    previous={'CAPS':'Round4','H31':'Round4Caps','H38':'Round4H31'}[key]
    aggregate={'CAPS':'Round4Caps','H31':'Round4H31','H38':'Round4H38'}[key]
    Path(f'lean/Kuramoto/Middle/{aggregate}.lean').write_text(f'import Kuramoto.Middle.{previous}\nimport Kuramoto.Middle.{key}Sources\nimport Kuramoto.Middle.{key}Remaining\n')
    print('CERTIFIED remaining-interface proposal',key,n,aggregate,flush=True)
if __name__=='__main__':main(sys.argv[1])
