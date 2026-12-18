"""Read exact scalar fields from accepted raw Data sources; no kernel claim."""
from pathlib import Path
from functools import lru_cache
import re
from types import SimpleNamespace
@lru_cache(None)
def read_base(index):
 text=Path(f'lean/Kuramoto/Middle/M6RationalBases/B{index}Data.lean').read_text()
 out={}
 for m in re.finditer(r'def p(\d+) : Patch := (.*?)(?=\ndef |\nend )',text,re.S):
  pol=[tuple(map(int,x)) for x in re.findall(r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',m[2])]
  assert len(pol)==55,(index,m[1],len(pol))
  out[int(m[1])]=pol
 return out

def exact_patch(index,i,e,j):
 from prices import P,Q
 pol=read_base(index)[i*8+int(e<0)*4+j]
 pp=[P([Q(x,10**24) for x in p]) for p in pol]
 return SimpleNamespace(row=(pp[0],pp[1],pp[2:6],pp[6],pp[7],pp[8:31],pp[31:]))

def adapt_fast(base):
 base=base.replace('def proxy(k,j,e,i):','@cache\ndef proxy(k,j,e,i):')
 base=base.replace("def rawpatch(f,i,e,j):return patch(signed('M6',f),i,e,j)","def rawpatch(f,i,e,j):\n from raw_scalar_reader_round4 import exact_patch\n return exact_patch(rawaliases[f],i,e,j)")
 return base
