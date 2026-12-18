"""Inline unchanged cell declarations under a separate module name.

Only import statements are removed.  The original proposal modules stay intact.
The merged module must pass the usual compiler and final replay gates before use.
"""
from pathlib import Path
import hashlib,json,re
import round5_write

def merge(key,cell):
    base=Path('lean/Kuramoto/Middle')/('Low'+key)
    prefix='Kuramoto.Middle.Low'+key+'.'
    scalar=sorted(base.glob(f'C{cell}K*Scalar.lean'),
                  key=lambda p:int(re.search(r'K(\d+)',p.name)[1]))
    assert scalar
    files=[base/f'C{cell}Moments.lean',base/f'C{cell}Recipes.lean']
    for p in scalar:
        files += [p,base/p.name.replace('Scalar','Layout')]
    files += [base/f'C{cell}.lean']
    internal={prefix+p.stem for p in files}
    headers=set();bodies=[];pins=[]
    for p in files:
        source=p.read_text()
        imports=re.findall(r'^import (\S+)\s*$',source,re.M)
        assert all(len(line.split())==2 for line in source.splitlines() if line.startswith('import '))
        headers.update(imports)
        bodies.append(re.sub(r'^import .*\n','',source,flags=re.M))
        pins.append(dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()))
    text=''.join('import '+m+'\n' for m in sorted(headers-internal))+'\n'.join(bodies)
    target=base/f'MergedC{cell}.lean'
    target.write_text(text)
    receipt=dict(family=key,cell=cell,module=prefix+target.stem,
                 original_modules=pins,merged_sha256=hashlib.sha256(text.encode()).hexdigest(),
                 intervals=len(scalar),status='proposal; all original declaration bodies retained')
    return receipt

def verify(receipt):
    for pin in receipt['original_modules']:
        assert hashlib.sha256(Path(pin['path']).read_bytes()).hexdigest()==pin['sha256']
    p=Path('lean')/(receipt['module'].replace('.','/')+'.lean')
    assert hashlib.sha256(p.read_bytes()).hexdigest()==receipt['merged_sha256']

if __name__=='__main__':
    import sys
    key=sys.argv[1];assert key in ['L31','L38','L50','L75']
    result=merge(key,int(sys.argv[2]));verify(result)
    print(json.dumps(result))
