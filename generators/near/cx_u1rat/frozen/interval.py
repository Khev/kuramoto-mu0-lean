"""CERTIFIED arithmetic semantics: integer endpoints / 2**128, rounded outward.
No floating point, external arithmetic package, square root, or hidden precision.
"""
from fractions import Fraction as F
S = 1 << 128

def ceildiv(a, b): return -((-a)//b)

class R:
    __slots__ = ('lo', 'hi')
    def __init__(self, x=0):
        if isinstance(x, R): self.lo, self.hi = x.lo, x.hi; return
        if isinstance(x, float): raise TypeError('floating input')
        x = F(x); self.lo = x.numerator*S//x.denominator
        self.hi = ceildiv(x.numerator*S, x.denominator)
    @classmethod
    def ends(cls, lo, hi):
        assert lo <= hi
        o = object.__new__(cls); o.lo, o.hi = lo, hi; return o
    def union(self, other):
        other=R(other); return R.ends(min(self.lo,other.lo),max(self.hi,other.hi))
    def __add__(self, other):
        other=R(other); return R.ends(self.lo+other.lo,self.hi+other.hi)
    __radd__=__add__
    def __neg__(self): return R.ends(-self.hi,-self.lo)
    def __sub__(self, other): return self+-R(other)
    def __rsub__(self, other): return R(other)+-self
    def __mul__(self, other):
        other=R(other); v=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return R.ends(min(v)//S,ceildiv(max(v),S))
    __rmul__=__mul__
    def __truediv__(self, other):
        other=R(other); assert not other.lo<=0<=other.hi, 'division through zero'
        lows=[]; highs=[]
        for a in (self.lo,self.hi):
            for b in (other.lo,other.hi):
                aa,bb=(a,b) if b>0 else (-a,-b)
                lows.append(aa*S//bb); highs.append(ceildiv(aa*S,bb))
        return R.ends(min(lows),max(highs))
    def __rtruediv__(self, other): return R(other)/self
    def __pow__(self, n):
        assert isinstance(n,int) and n>=0
        if not n:return R(1)
        # Powers use monotonicity, including the even-power crossing-zero case.
        if n%2: low,high=self.lo**n,self.hi**n
        else:
            low=0 if self.lo<=0<=self.hi else min(self.lo**n,self.hi**n)
            high=max(self.lo**n,self.hi**n)
        den=S**(n-1); return R.ends(low//den,ceildiv(high,den))
    def __abs__(self):
        return R.ends(0 if self.lo<=0<=self.hi else min(abs(self.lo),abs(self.hi)),max(abs(self.lo),abs(self.hi)))
    def abs_upper(self): return abs(self).upper()
    def upper(self): return R.ends(self.hi,self.hi)
    def lower(self): return R.ends(self.lo,self.lo)
    def __lt__(self, other): return self.hi<R(other).lo
    def __le__(self, other): return self.hi<=R(other).lo
    def __gt__(self, other): return R(other).hi<self.lo
    def __ge__(self, other): return R(other).hi<=self.lo
    def __eq__(self, other):
        other=R(other); return self.lo==self.hi==other.lo==other.hi
    def __repr__(self): return f'R[{F(self.lo,S)},{F(self.hi,S)}]'
